module

public import ProverAsm.Bus.X64.LeafFill.Start

/-!
# `LeafBlock::fill`: the coefficients' buffer, asked for and given back

- `pw_step`: with no term there is nothing to ask for; else `posix_memalign(56(%rsp), 32, 96 T)`, which answers a new block or an error.
- `free_step`: `free` takes the block back.

`rtpre_call` is a callee's precondition on the runtime, from the frame's base; `call_off` says that the callee's footprint misses a cut's
common regions.
-/

namespace ProverAsm.Bus.X64.LeafFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Term)
open ProverX64V3Clmul.Bus.LeafBlockFill (code)
open ProverAsm.Bus.X64.LayoutTables (NewBlk)

set_option Elab.async false

@[expose] public section

/-- Term `j`. -/
def Ctx.tm (x : Ctx) (j : Nat) : Term := x.lb.terms.getD j default

/-- **The first `c` coefficients**, each limb on four lanes, in the buffer at `p`. -/
def Coef (x : Ctx) (d : DataMem) (p : BitVec 64) (c : Nat) : Prop :=
  ∀ j < c, ∀ q < 3, ∀ l < 4, ∀ t < 8, d.get? (p + BitVec.ofNat 64 (96 * j + 32 * q + 8 * l + t)) = some (byteOf (lm (x.tm j).2 q) t)

/-- The buffer's address and capacity in the ghosts: capacity `0` without terms. -/
def BufG (x : Ctx) (bf : Option (BitVec 64)) (g : Nat → BitVec 64) : Prop :=
  match bf with
  | none => x.T = 0 ∧ g 39 = 0
  | some p => 0 < x.T ∧ p ≠ 0 ∧ g 38 = p ∧ g 39 = BitVec.ofNat 64 x.T

/-- The terms' buffer and number. -/
def TmG (x : Ctx) (g : Nat → BitVec 64) : Prop := g 35 = x.tp ∧ g 36 = BitVec.ofNat 64 x.T

/-- After `posix_memalign`. -/
def AmQ [Host] (x : Ctx) (bf : Option (BitVec 64)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PwQ x g d ∧ TmG x g ∧ 0 < x.T ∧ match bf with
    | none => (g 34).setWidth 32 ≠ 0 ∧ Host.refuses
    | some p => (g 34).setWidth 32 = 0 ∧ g 38 = p ∧ p ≠ 0

/-- The block's constant and its flag's word. -/
def KG (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  g 71 = lm x.lb.constPart 0 ∧ g 72 = lm x.lb.constPart 1 ∧ g 73 = lm x.lb.constPart 2 ∧ (g 49).toNat % 2 = if x.lb.onto then 1 else 0

/-- The model's columns. -/
abbrev Ctx.colsA (x : Ctx) : Array (Array K) := (x.cols.map List.toArray).toArray

/-- The output after the lanes. -/
def Ctx.lanes (x : Ctx) : Array (Option E) := x.lb.fillLanes x.z0 x.colsA (x.ones x.N) x.n

/-- The lanes are done. -/
def LnQ (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 4 = reg x.m0 .rsi ∧ g 30 = BitVec.ofNat 64 x.n ∧ TmG x g ∧ KG x g ∧ SlotsAt d.dmem x.op x.lanes

/-- The coefficients are there. -/
def CdQ (x : Ctx) (bf : Option (BitVec 64)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PwQ x g d ∧ TmG x g ∧ BufG x bf g ∧ Coef x d.dmem (g 38) x.T

end

public section

section
variable [Host] {k : Nat} {x : Ctx} {bf : Option (BitVec 64)} {A B : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {Sr : Nat} {σ : RtState}

theorem Same.core (hx : Ok x) {d1 d2 : MachineData} (hS : Same x d1 d2) (hdf : d2.df = d1.df) (hk : KeptRel (rtRel x.σ0.own) x.m0.dmem d1.dmem)
    (hn : Now x σ d1) (hb : BfAt x bf σ d1) : Now x σ d2 ∧ BfAt x bf σ d2 :=
  ⟨hn.write hS.1 hS.2 hdf (fun _ h ↦ (write_ok hx hn hb hk (.inl h)).1) (fun _ h ↦ (write_ok hx hn hb hk (.inl h)).2.1)
    fun l hl i hi h ↦ (write_ok hx hn hb hk (.inl h)).2.2 l hl i hi rfl, hb.write hS.2⟩

/-- **A callee's precondition**, entered from the frame's base. -/
theorem rtpre_call (hx : Ok x) {d : MachineData} (hn : Now x σ d) (hk : KeptRel (rtRel x.σ0.own) x.m0.dmem d.dmem)
    (hd : rspOf d = x.fb) (hS : Sr + 320 ≤ x.S) : RtPre x.rt Sr σ d ∧ CallRule d := by
  have hst := hx.pre.1
  have hret : ∀ q, scratchRet d Sr q → scratchRet x.m0 x.S q := fun q hq ↦ callee_ret hst hS hd hq
  refine ⟨⟨callee_stackOk hst hS hd fun q hq ↦ hk.getRt (hx.pre.2.2.2.1 q hq) (stack_mapped hst hq), hn.inv, hn.live, fun q hq ho ↦ ?_,
    hn.tail.1, fun l hl i hi hq ↦ hx.pre.2.2.2.2.2 l hl i hi (hret _ hq)⟩, ?_, hn.df⟩
  · exact not_heap (stack_mapped hst (hret q hq)) (hx.pre.2.2.2.1 q (hret q hq)) (hn.own q ho)
  · have h16 := hx.rsp16
    have := hx.fb_nat
    rw [hd]
    omega

/-- **The callee's footprint misses the common regions.** -/
theorem call_off (hx : Ok x) (hA : At k x bf A Q g st) (h : A.rs.take 8 = rs0) (h8 : A.rs.length = 8) {d : MachineData}
    (hn : Now x σ d) (hk : KeptRel (rtRel x.σ0.own) x.m0.dmem d.dmem) (hd : rspOf d = x.fb) (hS : Sr + 320 ≤ x.S) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      (d.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬ x.HeapB (b + BitVec.ofNat 64 i) ∧ ¬ σ.own (b + BitVec.ofNat 64 i) ∧
        ¬ scratch d Sr (b + BitVec.ofNat 64 i) := fun r b n hr i hi ↦ by
  have hr8 : r < 8 := by
    have h' : (A.regions g)[r]? = some (b, n) := hr
    rw [Cut.regions_get] at h'
    obtain ⟨q, hq, -⟩ := Option.map_eq_some_iff.mp h'
    have := (List.getElem?_eq_some_iff.mp hq).1
    omega
  rw [base_region h hr8] at hr
  have hkb := (base_inK hx hA.p.1.1 hA.g17 hA.g5 hr8 hr).1.2 i hi
  have hown : ∀ a, (x.m0.dmem.get? a).isSome → ¬ x.σ0.own a → (d.dmem.get? a).isSome ∧ ¬ x.HeapB a ∧ ¬ σ.own a := fun a h1 h2 ↦
    ⟨hk.getRt h2 h1, not_heap h1 h2, fun h3 ↦ not_heap h1 h2 (hn.own a h3)⟩
  have hsc := (callee_nat hx.pre.1 hS hd).2.2.2
  unfold kindOf at hkb
  split at hkb
  · have hs := hx.frm_stack hkb
    obtain ⟨h1, h2, h3⟩ := hown _ (stack_mapped hx.pre.1 hs) (hx.pre.2.2.2.1 _ hs)
    refine ⟨h1, h2, h3, fun hc ↦ ?_⟩
    have := (hsc _).mp hc
    have hfb := hx.fb_nat
    simp only [KB] at hkb
    omega
  · obtain ⟨h1, h2, h3, -⟩ := hx.rd hkb
    obtain ⟨h4, h5, h6⟩ := hown _ h1 h2
    refine ⟨h4, h5, h6, fun hc ↦ h3 (callee_ret hx.pre.1 hS hd (BarFix.toRet hc))⟩

/-- **The output's bytes across a call**, whose footprint is the runtime's, its stack and `G`. -/
theorem call_out (hx : Ok x) {d1 d2 : MachineData} (hn : Now x σ d1) (hk : KeptRel (rtRel x.σ0.own) x.m0.dmem d1.dmem)
    (hd : rspOf d1 = x.fb) (hS : Sr + 320 ≤ x.S) {G : BitVec 64 → Prop}
    (hs : SameOutside d1.dmem d2.dmem fun p ↦ σ.own p ∨ scratch d1 Sr p ∨ G p ∨ (d1.dmem.get? p).isNone) (hG : ∀ a, x.OutB a → ¬ G a)
    {X : Array (Option E)} (hN : X.size = x.N) (h : SlotsAt d1.dmem x.op X) : SlotsAt d2.dmem x.op X := by
  have e : ∀ a, x.OutB a → d2.dmem.get? a = d1.dmem.get? a := fun a ha ↦ by
    obtain ⟨h1, h2, h3⟩ := hx.out ha
    have hm := hk.getRt h2 h1
    refine hs a fun hc ↦ ?_
    rcases hc with hc | hc | hc | hc
    · exact not_heap h1 h2 (hn.own a hc)
    · exact h3 (callee_ret hx.pre.1 hS hd (BarFix.toRet hc))
    · exact hG a ha hc
    · rw [Option.isNone_iff_eq_none.mp hc] at hm; cases hm
  have hin : ∀ i < 24 * X.size, x.OutB (x.op + BitVec.ofNat 64 i) := fun i hi ↦ (inRange_base_add (by rw [← hN]; exact hi))
  refine ⟨h.1, fun i hi ↦ by rw [e _ (hin i hi)]; exact h.2.1 i hi, fun i hi v hv t ht ↦ ?_⟩
  have hl : v.toBytes.length = 24 := ProverAsm.Bus.X64.LayoutTables.E_toBytes_length v
  have := h.2.2 i hi v hv t ht
  unfold off at this ⊢
  rw [e _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hin _ (by omega))]
  exact this

/-! ## The allocation -/

/-- The terms' buffer's address and number, loaded from the block. -/
theorem load_terms (hx : Ok x) (hA : At k x bf A Q g st) (h : A.rs.take 8 = rs0) (hd : ∀ q ∈ A.dirty, q = (0, 0, 320)) :
    (Sym.load 1 8 8).eval (A.envAt k g st.data) = x.tp ∧
      (Sym.load 1 16 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 x.T := by
  obtain ⟨⟨cap, -, h2, h3, -⟩, -⟩ := hx.blk.1
  refine ⟨(load_blk hx hA h hd (by decide) h2).trans (BitVec.eq_of_toNat_eq (by rw [nat64 x.tp.isLt])), load_blk hx hA h hd (by decide) h3⟩

theorem tri_eval {env : Env} {v : Sym} {n : Nat} (h : v.eval env = BitVec.ofNat 64 n) : (tri v).eval env = BitVec.ofNat 64 (3 * n) := by
  show BinOp.apply .add .W64 (v.eval env) (BinOp.apply .mul .W64 (v.eval env) (BitVec.ofNat 64 2)) = _
  rw [h, add64, mul64', ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1
  omega

theorem shlL_eval {env : Env} {v : Sym} {n c : Nat} (hs : shiftCount .W64 (BitVec.ofNat 64 c) = c) (h : v.eval env = BitVec.ofNat 64 n) :
    (shlL v c).eval env = BitVec.ofNat 64 (n * 2 ^ c) := by
  show BinOp.apply .shl .W64 (v.eval env) (BitVec.ofNat 64 c) = _
  simp only [BinOp.apply, low_W64, ext_W64, hs, h]
  rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 c = BitVec.ofNat 64 (2 ^ c) from by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_twoPow, BitVec.toNat_ofNat], ← BitVec.ofNat_mul]

theorem PwQ.move (hx : Ok x) {g g' : Nat → BitVec 64} {d d' : MachineData} (h : PwQ x g d) (h4 : g' 4 = g 4) (h30 : g' 30 = g 30)
    (h54 : g' 54 = g 54) (h55 : g' 55 = g 55) (h56 : g' 56 = g 56) (h57 : g' 57 = g 57) (hS : Same x d d') : PwQ x g' d' :=
  ⟨⟨⟨⟨h.1.1.1.1.move hx h4 h30 hS, h54.trans h.1.1.1.2⟩, h55.trans h.1.1.2⟩, h56.trans h.1.2⟩, h57.trans h.2⟩

@[expose] def zeroS (v : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 v v) (.lit 0)

theorem zero_eval {env : Env} {v : Sym} {n : Nat} (hn : n < 2 ^ 64) (h : v.eval env = BitVec.ofNat 64 n) :
    (zeroS v).eval env = decide (n = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (v.eval env) (v.eval env)) (BitVec.ofNat 64 0) = _
  rw [h, and64, eq64, nat64 hn]
  rfl

/-- The buffer's size as the code computes it. -/
theorem size_eval {env : Env} (h : (Sym.load 1 16 8).eval env = BitVec.ofNat 64 x.T) :
    (tri (shlL (.load 1 16 8) 5)).eval env = BitVec.ofNat 64 x.H := by
  rw [tri_eval (shlL_eval rfl h)]
  congr 1
  show 3 * (x.T * 2 ^ 5) = 96 * x.T
  omega

/-- **The runtime after a call.** -/
theorem Now.call {σ' : RtState} {d1 d2 : MachineData} (hn : Now x σ d1) (hk : KeptRel (rtRel x.σ0.own) x.m0.dmem d1.dmem)
    {G Gr : BitVec 64 → Prop} (hp : RtPostRel x.rt Sr σ σ' G Gr d1 d2) (hG : ∀ p, σ'.own p → σ.own p ∨ (d1.dmem.get? p).isNone ∨ x.HeapB p)
    (hh : HoleKept d1 d2) (hdf : d2.df = false) : Now x σ' d2 :=
  ⟨hdf, hp.2.1, hp.2.2.1, hn.tail.trans hp.tail, fun q hq ↦ (hG q hq).elim (hn.own q) fun h ↦ h.elim hk.isNoneRt id, fun q h1 h2 ↦
    hh q h1 (hn.hole q h1 h2)⟩

omit [Host] in
theorem word_at {d : DataMem} {a : BitVec 64} {v : BitVec 64} (h : WordAt d a 8 v.toNat) : word d a = v :=
  ProverAsm.Bus.X64.LayoutTables.word_of_bytes fun i hi ↦ by
    rw [ProverAsm.Bus.X64.LayoutTables.WordAt.byte h hi, byteOf, show 256 ^ i = 2 ^ (8 * i) by rw [Nat.pow_mul]]

omit [Host] in
/-- A cut with the common regions alone has no heap region. -/
theorem no_heap {r : Nat} (h1 : 8 ≤ r) (h2 : kindOf [] r = .heap) : False := by
  simp [kindOf, show r ≠ 0 by omega, show ¬ r < 8 by omega] at h2

/-- **Before the coefficients**: no term, the coefficients' start at once; else `posix_memalign`'s answer. -/
theorem pw_step {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) (hS : Sr + 320 ≤ x.S)
    (hA : At k x none pw (fun g d ↦ PwQ x g d) g st) :
    Eventually ρ.tr (fun st' ↦ (∃ g', At k x none cd (CdQ x none) g' st') ∨ ∃ bf g', At k x bf am (AmQ x bf) g' st') st := by
  obtain ⟨⟨hl1, σ, hn, hb⟩, hQ⟩ := hA.p
  obtain ⟨ltp, lT⟩ := load_terms hx hA (by decide) (by decide)
  have hsz := size_eval (x := x) lT
  have hfew := hx.few
  have hT : x.T < 2 ^ 64 := by omega
  have hH : x.H < 2 ^ 64 := by show 96 * x.T < _; omega
  have c1 := zero_eval hT lT
  have c2 := zero_eval hH hsz
  refine hA.walk hr hp hx wPw ⟨trivial, trivial, trivial, rfl, trivial, trivial⟩
    ⟨fun st' h ↦ ?_, fun st' h ↦ ?_, fun st' h ↦ ?_, fun st' h ↦ ?_, fun st' h ↦ ?_, trivial⟩
  · have h0 := c1.symm.trans (holds_cond h (c := zeroS (.load 1 16 8)) (b := true) (by decide +kernel))
    rw [decide_eq_true_eq] at h0
    refine .done _ (.inl ⟨_, edge0 (B := cd) hx hA h.1 h.2.2 ePwD rfl rfl fun hS ↦ ?_⟩)
    exact ⟨hQ.move hx rfl rfl rfl rfl rfl rfl hS, ⟨ltp, lT⟩, ⟨h0, rfl⟩, fun j hj ↦ absurd hj (by omega)⟩
  · have h0 := c1.symm.trans (holds_cond h (c := zeroS (.load 1 16 8)) (b := false) (by decide +kernel))
    have h1 := c2.symm.trans (holds_cond h (c := zeroS (tri (shlL (.load 1 16 8) 5))) (b := true) (by decide +kernel))
    rw [decide_eq_false_iff_not] at h0
    rw [decide_eq_true_eq] at h1
    exact absurd (show 96 * x.T = 0 from h1) (by omega)
  · have h0 := c1.symm.trans (holds_cond h (c := zeroS (.load 1 16 8)) (b := false) (by decide +kernel))
    have h1 := c2.symm.trans (holds_cond h (c := zeroS (tri (shlL (.load 1 16 8) 5))) (b := true) (by decide +kernel))
    rw [decide_eq_false_iff_not] at h0
    rw [decide_eq_true_eq] at h1
    exact absurd (show 96 * x.T = 0 from h1) (by omega)
  · have h1 := c2.symm.trans (holds_cond h (c := zeroS (tri (shlL (.load 1 16 8) 5))) (b := false) (by decide +kernel))
    rw [decide_eq_false_iff_not] at h1
    have hT0 : 0 < x.T := Nat.pos_of_ne_zero fun e ↦ h1 (show 96 * x.T = 0 by omega)
    have hm := h.1
    obtain ⟨r1, r2, r3, r4⟩ := rPw
    have hw : writesWithin wPw.S3 [(0, 0, 320)] = true := ProverAsm.Bus.X64.LayoutTables.callOk2_within cPw
    have hsm := same_of hA hm hw (by decide)
    obtain ⟨hn1, hb1⟩ := hsm.core hx hm.df hA.kept hn hb
    have hk1 : KeptRel (rtRel x.σ0.own) x.m0.dmem st'.data.dmem := hA.kept.trans hsm.2
    have hb0 : (pw.envAt k g st.data).base 0 = x.fb := by
      rw [Env.base_eq (b := g 17) (n := 328) rfl, hA.g17]
    have hrsp : rspOf st'.data = x.fb := by
      rw [show rspOf st'.data = _ from hm.regs .rsp _ r4]
      show (pw.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [hb0]; exact BitVec.add_zero _
    have hrdi : reg st'.data .rdi = x.fb + BitVec.ofNat 64 64 := by
      rw [show reg st'.data .rdi = _ from hm.regs .rdi _ r1]
      show (pw.envAt k g st.data).base 0 + BitVec.ofInt 64 64 = _
      rw [hb0]; rfl
    have hrsi : reg st'.data .rsi = BitVec.ofNat 64 32 := hm.regs .rsi _ r2
    have hrdx : (reg st'.data .rdx).toNat = x.H := by
      rw [show reg st'.data .rdx = _ from hm.regs .rdx _ r3, hsz, nat64 hH]
    have hfb := hx.fb_nat
    have hfbS := hx.frame
    have hslot : ∀ i < 8, KB x .frm (x.fb + BitVec.ofNat 64 64 + BitVec.ofNat 64 i) ∧
        (x.fb + BitVec.ofNat 64 64 + BitVec.ofNat 64 i).toNat = x.fb.toNat + 64 + i := fun i hi ↦ by
      have e : (x.fb + BitVec.ofNat 64 64 + BitVec.ofNat 64 i).toNat = x.fb.toNat + 64 + i := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega
      exact ⟨by simp only [KB]; omega, e⟩
    have hnw : NoWrap (x.fb + BitVec.ofNat 64 64) 8 := by
      unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
    obtain ⟨hpre, hcr⟩ := rtpre_call hx hn1 hk1 hrsp hS
    have hretd := (callee_nat hx.pre.1 hS hrsp).2.2.1
    have hPc : PosixMemalignPre x.rt Sr σ st'.data ∧ CallRule st'.data := by
      refine ⟨⟨hpre, ⟨5, by decide, by rw [hrsi]; rfl⟩, fun i hi ↦ ?_, by rw [hrdi]; exact hnw, fun i hi ↦ ⟨?_, fun hc ↦ ?_⟩,
        fun l hl i hi hc ↦ ?_, by rw [hrdx]; exact Nat.pos_of_ne_zero h1⟩, hcr⟩
      · rw [hrdi]; exact (write_ok hx hn1 hb1 hk1 (.inl (hslot i hi).1)).2.1
      · rw [hrdi]; exact (write_ok hx hn1 hb1 hk1 (.inl (hslot i hi).1)).1
      · rw [hrdi] at hc
        have := (hretd _).mp hc
        rw [(hslot i hi).2] at this
        omega
      · rw [hrdi] at hc
        have := (Sym.inRange_iff hnw).mp hc
        obtain ⟨j, hj, e⟩ := addr_of_range (b := x.fb + BitVec.ofNat 64 64) (a := gotAddr l + BitVec.ofNat 64 i) (n := 8)
          (by omega) (by omega)
        exact (hx.got hl hi).2.2.1 (hx.frm_stack (e ▸ (hslot j hj).1))
    have hoff := call_off hx hA (by decide) (by decide) hn1 hk1 hrsp hS
    have hsc := fun a (ha : scratch st'.data Sr a) ↦ callee_low hx.pre.1 hS hrsp ha
    have hlim : ∀ a, InRange (reg st'.data .rdi) 8 a → InLim (pw.envAt k g st.data) [(0, 64, 72)] a := fun a ha ↦ by
      rw [hrdi] at ha
      have := (Sym.inRange_iff hnw).mp ha
      rw [toNat_add_ofNat _ _ (by omega)] at this
      exact ⟨_, List.mem_singleton_self _, x.fb, 328, by rw [← hA.g17]; rfl, by simp only; omega, by simp only; omega⟩
    have hgO : ∀ a, x.OutB a → ¬ InRange (reg st'.data .rdi) 8 a := fun a ha hc ↦ by
      rw [hrdi] at hc
      have := (Sym.inRange_iff hnw).mp hc
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := x.fb + BitVec.ofNat 64 64) (a := a) (n := 8) (by omega) (by omega)
      exact kb_disj hx (k1 := .frm) (k2 := .out) (by decide) (hslot i hi).1 ha
    have hOn : ρ.OnStk Sr st'.data := fun q hq ↦ hr.stk q (callee_ret hx.pre.1 hS hrsp hq)
    have hwStk : ∀ q, InRange (reg st'.data .rdi) 8 q → ρ.Stk q := fun q hq ↦ by
      rw [hrdi] at hq
      have := (Sym.inRange_iff hnw).mp hq
      obtain ⟨j, hj, e⟩ := addr_of_range (b := x.fb + BitVec.ofNat 64 64) (a := q) (n := 8) (by omega) (by omega)
      exact hr.stk q (hx.frm_stack (e ▸ (hslot j hj).1))
    refine (At2.callR (tr := ρ.tr) (B := am) (P' := fun g d ↦ ∃ bf, Core x bf g d ∧ AmQ x bf g d) (H' := Hh x) hA.toAt2 hm h.2.2 (hr.heap.memalign σ).spec ⟨⟨hPc, hwStk⟩, hOn⟩ rfl
      (σ := sCall) (res := [(.rax, 34)]) (resM := [(0, 64, 38)]) (p := 8) (lim := [(0, 0, 320)]) (clim := [(0, 64, 72)]) (cp := [])
      (Rc := fun a ↦ σ.own a ∨ scratch st'.data Sr a ∨ False ∨ (st'.data.dmem.get? a).isNone) cPw fun st2 ⟨⟨σ', hpost, hng, hres, hhk⟩, hdf2⟩ ↦ ?_).monoR
      fun st2 h2 ↦ .inr ?_
    · have hn2 : Now x σ' st2.data := hn1.call hk1 hpost (fun p hp ↦ (hng p hp).imp_right .inl) hhk hdf2
      let g2 := gC sCall [(.rax, 34)] [(0, 64, 38)] (pw.envAt k g st.data) st2.data
      have low : ∀ j < 24, g2 j = g j := fun j hj ↦ by
        have h34 : ¬ 34 = j := by omega
        have h38 : ¬ 38 = j := by omega
        have h35 : ¬ j = 35 := by omega
        have h36 : ¬ j = 36 := by omega
        have h37 : ¬ j = 37 := by omega
        simp [g2, gC, h34, h38, sCall, sv, List.lookup, beq_false_of_ne h35, beq_false_of_ne h36, beq_false_of_ne h37, Sym.eval]
        rfl
      have hlab : ∀ j, 18 ≤ j → j < 24 → g2 j = Ctx.lab j := fun j h1 h2 ↦ (low j h2).trans (hl1 j h1 h2)
      have hslots : SlotsAt st2.data.dmem x.op (x.ones x.N) :=
        call_out hx hn1 hk1 hrsp hS hpost.2.2.2.1 hgO (ones_size x x.N)
          (hsm.slots hx (ones_size x x.N) hQ.1.1.1.1.2.2)
      have hPw : PwQ x g2 st2.data := ⟨⟨⟨⟨⟨hQ.1.1.1.1.1, hQ.1.1.1.1.2.1, hslots⟩, hQ.1.1.1.2⟩, hQ.1.1.2⟩, hQ.1.2⟩, hQ.2⟩
      refine ⟨CallEff.of_rt_mix hpost hk1 hn1.own (fun a h ↦ .inl (.inl h)) (fun a h ↦ .inl (.inr (hsc a h)))
          (fun a h ↦ .inl (hlim a h)) (fun a h ↦ h.elim) (fun r b n hr i hi ↦ (hoff r b n hr i hi).1)
          (fun r b n hr i hi h ↦ h.elim (hoff r b n hr i hi).2.2.1 fun h ↦ h.elim (hoff r b n hr i hi).2.2.2 id),
        fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq ↦ absurd hq List.not_mem_nil,
        labB_ok (A := am) hx (by decide) hlab ((low 17 (by decide)).trans hA.g17),
        fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := exOf [(.rax, 34)] [(0, 64, 38)]) (gC_gok _ _ _ _ _) (by decide +kernel) h))
          fun h ↦ .inr (.inl h), ?_⟩
      have hT1 : TmG x g2 := ⟨ltp, lT⟩
      have g34 : g2 34 = reg st2.data .rax := rfl
      have hb1' : σ.live = x.σ0.live := hb1
      rcases hres with ⟨h34, q, hwd, hnd, hq0, hal, hlv⟩ | ⟨h34, hlv⟩
      · have g38 : g2 38 = q := by
          have : g2 38 = word st2.data.dmem ((pw.envAt k g st.data).base 0 + BitVec.ofNat 64 64) := rfl
          rw [this, hb0, ← hrdi]
          exact word_at hwd
        rw [hrdx] at hnd hlv
        refine ⟨some q, ⟨hlab, σ', hn2, by rw [hlv, hb1'], ⟨hnd.1, hnd.2.1, fun i hi ↦ ⟨?_, (hnd.2.2 i hi).2.1⟩⟩, by rw [hrsi] at hal; exact hal⟩,
          hPw, hT1, hT0, h34, g38, hq0⟩
        rcases (hnd.2.2 i hi).1 with h | h | h
        · exact hn1.own _ h
        · exact hk1.isNoneRt h
        · exact h.elim
      · exact ⟨none, ⟨hlab, σ', hn2, hlv.1.trans hb1'⟩, hPw, hT1, hT0, h34, hlv.2⟩
    · obtain ⟨bf, hc, hq⟩ := h2.p
      exact ⟨bf, _, ⟨h2.pc, h2.fixed, h2.wf, h2.m, h2.kept, h2.frame, h2.outer, h2.born, hc, hq⟩, regIn_of (B := am) (ks := []) (p := 8) (bd := []) hx (by decide +kernel) hc.1 h2.fixed.base_eq (h2.fixed.regs .rdi) (flat_reg rfl) (fun r h1 h2 ↦ (no_heap h1 h2).elim)⟩
  · have h1 := holds_cond h (c := .cmp .ult .W64 (.load 1 16 8) (.lit 96076792050570582)) (b := false) (by decide +kernel)
    have : CmpOp.apply .ult .W64 ((Sym.load 1 16 8).eval (pw.envAt k g st.data)) (BitVec.ofNat 64 96076792050570582) = false := h1
    rw [lT, ult64, nat64 hT, nat64 (by decide), decide_eq_false_iff_not] at this
    omega

/-! ## The release -/

theorem LnQ.move (hx : Ok x) {g g' : Nat → BitVec 64} {d d' : MachineData} (h : LnQ x g d) (hN : x.lanes.size = x.N)
    (hg : ∀ j ∈ [4, 30, 35, 36, 71, 72, 73, 49], g' j = g j) (hS : Same x d d') : LnQ x g' d' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨(hg 4 (by simp)).trans h1, (hg 30 (by simp)).trans h2, ⟨(hg 35 (by simp)).trans h3.1, (hg 36 (by simp)).trans h3.2⟩,
    ⟨(hg 71 (by simp)).trans h4.1, (hg 72 (by simp)).trans h4.2.1, (hg 73 (by simp)).trans h4.2.2.1, ?_⟩, hS.slots hx hN h5⟩
  rw [hg 49 (by simp)]
  exact h4.2.2.2

/-- **After the lanes**: the buffer given back, if there is one. -/
theorem fr_step {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) (hS : Sr + 320 ≤ x.S) (hN : x.lanes.size = x.N)
    (hA : At k x bf fr (fun g d ↦ LnQ x g d ∧ BufG x bf g) g st) :
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x none fd (LnQ x) g' st') st := by
  obtain ⟨⟨hl1, σ, hn, hb⟩, hQ, hB⟩ := hA.p
  have hT : x.T < 2 ^ 64 := by have := hx.few; omega
  refine hA.walk hr hp hx wFr ⟨trivial, rfl, trivial⟩ ⟨fun st' h ↦ ?_, fun st' h ↦ ?_, trivial⟩
  · have h0 : CmpOp.apply .eq .W64 (g 39) (BitVec.ofNat 64 0) = true :=
      holds_cond h (c := .cmp .eq .W64 (.var 39) (.lit 0)) (b := true) (by decide +kernel)
    cases bf with
    | none => exact .done _ ⟨_, edge0 (B := fd) hx hA h.1 h.2.2 eFrD rfl rfl fun hS ↦ hQ.move hx hN (fun _ _ ↦ rfl) hS⟩
    | some p =>
      rw [hB.2.2.2, eq64, nat64 hT, decide_eq_true_eq] at h0
      exact absurd (show x.T = 0 from h0) (by have := hB.1; omega)
  · have h0 : CmpOp.apply .eq .W64 (g 39) (BitVec.ofNat 64 0) = false :=
      holds_cond h (c := .cmp .eq .W64 (.var 39) (.lit 0)) (b := false) (by decide +kernel)
    cases bf with
    | none => rw [hB.2] at h0; cases h0
    | some p =>
      obtain ⟨hT0, hp0, h38, -⟩ := hB
      have hm := h.1
      obtain ⟨r1, r4⟩ := rFr
      have hw : writesWithin wFr.S1 [(0, 0, 320)] = true := ProverAsm.Bus.X64.LayoutTables.callOk2_within cFr
      have hsm := same_of hA hm hw (by decide)
      obtain ⟨hn1, hb1⟩ := hsm.core hx hm.df hA.kept hn hb
      have hk1 : KeptRel (rtRel x.σ0.own) x.m0.dmem st'.data.dmem := hA.kept.trans hsm.2
      have hrsp : rspOf st'.data = x.fb := by
        rw [show rspOf st'.data = _ from hm.regs .rsp _ r4]
        show (fr.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
        rw [Env.base_eq (b := g 17) (n := 328) rfl, hA.g17]; exact BitVec.add_zero _
      have hrdi : reg st'.data .rdi = p := (hm.regs .rdi _ r1).trans h38
      obtain ⟨hpre, hcr⟩ := rtpre_call hx hn1 hk1 hrsp hS
      obtain ⟨hlv, hblk, -⟩ := hb1
      have hheap : ∀ a, InRange p x.H a → x.HeapB a := fun a ha ↦ by
        have := (Sym.inRange_iff hblk.2.1).mp ha
        obtain ⟨i, hi, rfl⟩ := addr_of_range (b := p) (a := a) (n := x.H) (by omega) (by omega)
        exact (hblk.2.2 i hi).1
      have hoffS : ∀ i < x.H, ¬ scratchRet st'.data Sr (reg st'.data .rdi + BitVec.ofNat 64 i) := fun i hi hc ↦ by
        rw [hrdi] at hc
        have hs := callee_ret hx.pre.1 hS hrsp hc
        exact not_heap (stack_mapped hx.pre.1 hs) (hx.pre.2.2.2.1 _ hs) (hblk.2.2 i hi).1
      have hoff := call_off hx hA (by decide) (by decide) hn1 hk1 hrsp hS
      have hsc := fun a (ha : scratch st'.data Sr a) ↦ callee_low hx.pre.1 hS hrsp ha
      refine (At2.callR (tr := ρ.tr) (B := fd) (P' := fun g d ↦ Core x none g d ∧ LnQ x g d) (H' := Hh x) hA.toAt2 hm h.2.2 (hr.heap.free σ x.H).spec
        ⟨⟨hpre, by rw [hrdi, hlv]; exact List.mem_cons_self .., hoffS, hcr, fun q _ ↦ hr.heap.thaw _ q⟩, fun q hq ↦ hr.stk q (callee_ret hx.pre.1 hS hrsp hq)⟩ rfl
        (σ := []) (res := []) (resM := []) (p := 8) (lim := [(0, 0, 320)]) (clim := []) (cp := [])
        (Rc := fun a ↦ σ.own a ∨ scratch st'.data Sr a ∨ InRange p x.H a ∨ (st'.data.dmem.get? a).isNone) cFr
        fun st2 ⟨⟨σ', hres, hhk⟩, hdf2⟩ ↦ ?_).monoR fun st2 h2 ↦ ⟨_, h2, regIn_of (B := fd) (ks := []) (p := 8) (bd := []) hx (by decide +kernel) h2.p.1.1 h2.fixed.base_eq (h2.fixed.regs .rdi) (flat_reg rfl) (fun r h1 h2 ↦ (no_heap h1 h2).elim)⟩
      rw [hrdi] at hres
      obtain ⟨-, hpost, hlv2⟩ := hres.resolve_left fun h ↦ hp0 h.1
      have hn2 : Now x σ' st2.data := hn1.call hk1 hpost
        (fun q hq ↦ (hpost.2.2.2.2.1 q hq).imp_right fun h ↦ h.imp_right (hheap q)) hhk hdf2
      have hslots : SlotsAt st2.data.dmem x.op x.lanes :=
        call_out hx hn1 hk1 hrsp hS hpost.2.2.2.1 (fun a h1 h2 ↦ kb_disj hx (k1 := .out) (k2 := .heap) (by decide) h1 (hheap a h2)) hN
          (hsm.slots hx hN hQ.2.2.2.2)
      refine ⟨CallEff.of_rt_free hpost hk1 hn1.own (fun a h ↦ .inl (.inl h)) (fun a h ↦ .inl (.inr (hsc a h))) (fun a h ↦ hheap a h)
          (fun r b n hr i hi ↦ (hoff r b n hr i hi).1)
          (fun r b n hr i hi h ↦ h.elim (hoff r b n hr i hi).2.2.1 fun h ↦ h.elim (hoff r b n hr i hi).2.2.2 fun h ↦ (hoff r b n hr i hi).2.1 (hheap _ h)),
        fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq ↦ absurd hq List.not_mem_nil,
        labB_ok (A := fd) hx (by decide) hl1 hA.g17,
        fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel) h)) fun h ↦ .inr (.inl h), ?_⟩
      refine ⟨⟨hl1, σ', hn2, ?_⟩, hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1, hslots⟩
      show σ'.live = x.σ0.live
      rw [hlv2, hlv, List.erase_cons_head]

end

end

end ProverAsm.Bus.X64.LeafFill
