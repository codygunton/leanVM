module

public import ProverAsm.Whir.Open.Target.Middle
public import ProverAsm.Whir.Open.Target.Loops
import all ProverAsm.Whir.Open.Target.Loops
import ProverAsm.Whir.X64.FoldRows.Body
import ProverAsm.Model.RingSwitch.Bits
import ProverAsm.Heavy

/-!
# The loops over the slices (x86-64)

From directive 1760 to 1833. The bits of the 64 slices go into 192 words at 11864, and the products of these words with the coordinate weights are added up. The sum is a part of the target, so these loops have no result here:
they end, they write only these words, and they keep the rest (`Tr`).
-/

namespace ProverAsm.Whir.Open.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Whir.X64.FoldRows (add64)
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- A vector register of two lanes, whatever they are. -/
def TwoLanes [Host] (m : MachineData) (r : RegMm) : Prop := ∃ (env : Sym.Env) (x y : Sym), VecOk env [x, y] (m.zmms.get512 r)

/-- **What the loops over the slices keep.** -/
structure Tr [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (d1 : DataMem) (kb : List (BitVec 64 × Nat))
    (fs : List (Nat × Nat)) (σ' : RtState) (own : List (BitVec 64 × Nat)) (s : Sponge) (ws : List (Nat × Nat)) (v13 v14 vbp : BitVec 64) (m : MachineData) : Prop where
  bag : Bag rt S σ T pool wp tb cell sc a m0 d1 kb fs openFrame σ' own s ws m
  r12 : reg m .r12 = 1#64
  r13 : reg m .r13 = v13
  r14 : reg m .r14 = v14
  rbp : reg m .rbp = vbp
  r15 : reg m .r15 = 1#64
  mm5 : TwoLanes m .mm5

/-- The ghosts of the loops' templates, from 18 on: two regions, six registers, the kept ones, XMM5 and XMM0. -/
def trG (b1 b2 x20 x21 x22 x23 x24 x25 v13 v14 vbp m0 m1 n0 n1 : BitVec 64) : List (BitVec 64) := [b1, b2, x20, x21, x22, x23, x24, x25, 0, 0, 0, 0, v13, v14, vbp, 0, m0, m1, n0, n1]

/-- A template's ghosts without a GOT slot. -/
def gh (m0 : MachineData) (vs : List (BitVec 64)) : Nat → BitVec 64 := ghosts m0 openFrame vs

/-- The words and the ranges to keep are off the transposition's words. -/
def ClearT (ws fs : List (Nat × Nat)) : Prop := ∃ wo, ws.map (·.1) = wo ∧ (clearOffs [(11864, 13400)] wo && clearRanges [(11864, 13400)] fs) = true

/-- What a leaf of these loops is checked for. -/
def trOk (lf : Leaf) (lim : List (Nat × Nat × Nat)) : Bool :=
  decide (lf.S.reg .rsp = some (.ptr 0 8)) && writesWithin lf.S lim && decide (lf.S.reg .r12 = some (.lit 1)) && decide (lf.S.reg .r13 = some (.var 30)) && decide (lf.S.reg .r14 = some (.var 31)) &&
    decide (lf.S.reg .rbp = some (.var 32)) && decide (lf.S.reg .r15 = some (.lit 1)) && decide (lf.S.vreg .mm5 = some [.var 34, .var 35])

end

public section

/-! ## Arithmetic -/

/-- The bits of a word, taken off one by one from the lowest: a loop over them ends. -/
theorem bits_all {P : BitVec 64 → MachineState → Prop} {Q : MachineState → Prop} [Host]
    (step : ∀ x st, x ≠ 0 → P x st → Eventually (step1 Host.exe) (fun st' ↦ Q st' ∨ (x &&& (x - 1#64) ≠ 0 ∧ P (x &&& (x - 1#64)) st')) st) :
    ∀ x st, x ≠ 0 → P x st → Eventually (step1 Host.exe) Q st := by
  have h : ∀ n (x : BitVec 64) st, x.toNat ≤ n → x ≠ 0 → P x st → Eventually (step1 Host.exe) Q st := by
    intro n
    induction n with
    | zero => exact fun x st hn h0 _ ↦ absurd (BitVec.eq_of_toNat_eq (Nat.le_zero.mp hn)) h0
    | succ n ih =>
      intro x st hn h0 hP
      refine (step x st h0 hP).bind fun st' h ↦ h.elim (fun h ↦ .done _ h) fun ⟨h1, h2⟩ ↦ ih _ st' ?_ h1 h2
      have hx : 0 < x.toNat := Nat.pos_of_ne_zero fun h ↦ h0 (BitVec.eq_of_toNat_eq h)
      have h3 : (x &&& (x - 1#64)).toNat ≤ (x - 1#64).toNat := by rw [BitVec.toNat_and]; exact Nat.and_le_right
      have h4 : (x - 1#64).toNat = x.toNat - 1 := by
        rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by simpa using Nat.succ_le_of_lt hx)]
        rfl
      omega
  exact fun x st ↦ h x.toNat x st (Nat.le_refl _)

/-- The offset of a word by the index of a word's lowest bit. -/
theorem ctz_off {x : BitVec 64} (h : x ≠ 0) : ∃ c < 64, BinOp.apply .mul .W64 (UnOp.apply .ctz .W64 x) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * c) := by
  refine ⟨x.ctz.toNat, ?_, ?_⟩
  · have := BitVec.ctz_lt_iff_ne_zero.mpr h
    rw [BitVec.lt_def] at this
    simpa using this
  · have e : UnOp.apply .ctz .W64 x = BitVec.ofNat 64 x.ctz.toNat := by
      show BitVec.setWidth 64 (BitVec.setWidth 64 x).ctz = _
      rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [e]
    show BitVec.setWidth 64 (BitVec.setWidth 64 _ * BitVec.setWidth 64 _) = _
    rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq, ← BitVec.ofNat_mul, Nat.mul_comm]

/-- The lowest bit off. -/
theorem blsr_eval (x : BitVec 64) : BinOp.apply .and .W64 x (BinOp.apply .sub .W64 x (BitVec.ofNat 64 1)) = x &&& (x - 1#64) := by
  simp [BinOp.apply, ext, low]

/-- An address in the frame, as an alias has it. -/
theorem alias_add (f : BitVec 64) (x y z : Nat) (d : Int) (h : BitVec.ofNat 64 8 + BitVec.ofNat 64 x = BitVec.ofNat 64 z + BitVec.ofInt 64 d) :
    BinOp.apply .add .W64 (f + BitVec.ofInt 64 8) (BitVec.ofNat 64 (x + y)) = f + BitVec.ofNat 64 (z + y) + BitVec.ofInt 64 d := by
  rw [add64, BitVec.ofNat_add, BitVec.ofNat_add, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl]
  generalize BitVec.ofNat 64 y = w
  generalize BitVec.ofInt 64 d = v at *
  generalize BitVec.ofNat 64 z = u at *
  calc f + BitVec.ofNat 64 8 + (BitVec.ofNat 64 x + w) = f + (BitVec.ofNat 64 8 + BitVec.ofNat 64 x) + w := by ac_rfl
    _ = f + (u + w) + v := by rw [h]; ac_rfl

/-- The condition of a loop's last test. -/
theorem not_eq_test {x y : BitVec 64} {t : Bool} (h : (!CmpOp.apply .eq .W64 x y) = t) : t = decide (x ≠ y) := by
  rw [← h]
  show (!(BitVec.setWidth 64 x == BitVec.setWidth 64 y)) = _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq]
  by_cases h : x = y <;> simp [h]

theorem eq_test' {x y : BitVec 64} {t : Bool} (h : CmpOp.apply .eq .W64 x y = t) : t = decide (x = y) := by
  rw [← h]
  show (BitVec.setWidth 64 x == BitVec.setWidth 64 y) = _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq]
  by_cases h : x = y <;> simp [h]

theorem ofNat_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : BitVec.ofNat 64 x = BitVec.ofNat 64 y ↔ x = y :=
  ⟨fun h ↦ by have := congrArg BitVec.toNat h; rwa [ofNat_nat hx, ofNat_nat hy] at this, fun h ↦ h ▸ rfl⟩

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 : MachineData} {d1 : DataMem} {k : Nat}
  {kb own : List (BitVec 64 × Nat)} {fs : List (Nat × Nat)} {s : Sponge} {ws : List (Nat × Nat)} {s0 st st' : MachineState} {R : MachineState → Prop} {v13 v14 vbp : BitVec 64}
  {A : Cut2} {vs : List (BitVec 64)}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Env'" => RingEnv rt S Sr σ T pool wp tb cell sc a m0 k
local notation "Tr'" => Tr rt S σ T pool wp tb cell sc a m0 d1 kb fs σ' own s ws v13 v14 vbp

/-- **The places of a template on pieces of the frame**, by their offsets from `fb`. -/
theorem fr_places (E : Env') (h : Tr' st.data) {L : List (Nat × Nat)} (hr : A.regions (gh m0 vs) = L.map fun x ↦ (fb m0 + BitVec.ofNat 64 x.1, x.2)) (hb : ∀ x ∈ L, x.1 + x.2 ≤ openFrame + 16)
    (hp : L.Pairwise fun x y ↦ x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1) : Places st.data.dmem (A.regions (gh m0 vs)) := by
  rw [hr]
  refine ⟨fun r hr ↦ ?_, List.pairwise_map.mpr (hp.imp_of_mem fun hx hy h ↦ fr_apart E (hb _ hx) (hb _ hy) h)⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  exact fr_region E h.bag.hold.kept (hb x hx)

/-- **A leaf of these loops**, which writes only the words at 11864. -/
theorem Tr.leaf (E : Env') (h : Tr' st.data) (hP : Places st.data.dmem (A.regions (gh m0 vs))) {lf : Leaf} (hl : lf.Holds (A.envAt k (gh m0 vs) st.data) k st') {n : Nat}
    (h0 : (A.regions (gh m0 vs))[0]? = some (fb m0, n)) (hg : vs.getD 12 0 = v13 ∧ vs.getD 13 0 = v14 ∧ vs.getD 14 0 = vbp) (lim : List (Nat × Nat × Nat)) (hok : trOk lf lim = true)
    (hlim : ∀ p ∈ lim, ∀ r n, (A.regions (gh m0 vs))[p.1]? = some (r, n) → ∃ o, o ≤ openFrame + 16 ∧ r = fb m0 + BitVec.ofNat 64 o ∧ 11864 + 8 ≤ o + p.2.1 ∧ o + p.2.2 ≤ 13400 + 8)
    (hk : ClearT ws fs) : Tr' st'.data := by
  obtain ⟨wo, hwo, hc⟩ := hk
  simp only [trOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hok
  exact ⟨(h.bag.leafF E hP hl h0 h1 lim 11864 13400 (by decide) h2 hlim (fun _ h ↦ h) (fun _ h ↦ h) hwo hc).1, hl.1.regs _ _ h3, (hl.1.regs _ _ h4).trans hg.1, (hl.1.regs _ _ h5).trans hg.2.1, (hl.1.regs _ _ h6).trans hg.2.2,
    hl.1.regs _ _ h7, ⟨_, _, _, hl.1.vregs _ _ h8⟩⟩

omit [Host] in
/-- The start of the frame's region with no offset. -/
theorem fb_zero (m0 : MachineData) : fb m0 = fb m0 + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm

/-- RSP, as these templates have it. -/
theorem rsp_at (h : Tr' st.data) {n : Nat} (h0 : (A.regions (gh m0 vs))[0]? = some (fb m0, n)) : reg st.data .rsp = (Sym.ptr 0 8).eval (A.envAt k (gh m0 vs) st.data) := by
  have h5 : (A.envAt k (gh m0 vs) st.data).base 0 = fb m0 := by show (((A.regions (gh m0 vs))[0]?).map (·.1)).getD 0 = _; rw [h0]; rfl
  show rspOf st.data = (A.envAt k (gh m0 vs) st.data).base 0 + BitVec.ofInt 64 8
  rw [h5, h.bag.hold.kept.rsp]
  exact body_rsp openFrame

/-- **A walk of these loops.** -/
theorem Tr.walk (E : Env') (h : Tr' st.data) (hP : Places st.data.dmem (A.regions (gh m0 vs))) {n : Nat} (h0 : (A.regions (gh m0 vs))[0]? = some (fb m0, n)) {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv)
    (hpc : st.pc = Host.addrOf (k + A.i)) {regs : List (Reg64 × Sym)} (hAr : A.regs = (.rsp, .ptr 0 8) :: regs) (hregs : AllOf (fun p ↦ reg st.data p.1 = p.2.eval (A.envAt k (gh m0 vs) st.data)) regs)
    (hwd : AllOf (fun w ↦ w.n = 8 ∧ WordAt st.data.dmem ((A.envAt k (gh m0 vs) st.data).base w.r + BitVec.ofNat 64 w.off) 8 (w.v.eval (A.envAt k (gh m0 vs) st.data)).toNat) A.words) (hlab : A.labels = [])
    (hal : AllOf (fun p ↦ p.1.eval (A.envAt k (gh m0 vs) st.data) = (A.envAt k (gh m0 vs) st.data).base p.2.1 + BitVec.ofInt 64 p.2.2) A.aliases)
    (hv : AllOf (fun p ↦ VecOk (A.envAt k (gh m0 vs) st.data) p.2 (st.data.zmms.get512 p.1)) A.vregs) (hb : AllOf (fun p ↦ (p.1.eval (A.envAt k (gh m0 vs) st.data)).toNat < p.2) A.bounds)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k (gh m0 vs) st.data) k) lv)
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k (gh m0 vs) st.data) k st' → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  refine any_walk (s0 := st) E.placed hw hP hpc (fun p hp ↦ ?_) (fun _ h ↦ mem_of_allOf hwd h) (fun p hp ↦ by rw [hlab] at hp; cases hp) (fun _ h ↦ mem_of_allOf hal h) (fun _ h ↦ mem_of_allOf hv h) (fun _ h ↦ mem_of_allOf hb h) hret
    (ProverAsm.Runtime.Reaches.refl st) (allOf_imp (fun _ h st' hl _ ↦ h st' hl) cont)
  rw [hAr] at hp
  exact (List.mem_cons.mp hp).elim (fun e ↦ e ▸ rsp_at h h0) fun hp ↦ mem_of_allOf hregs hp

/-- **At a cut of the transposition**, slice `j`. -/
@[expose] def At (k i j : Nat) (P : MachineData → Prop) (st : MachineState) : Prop := st.pc = Host.addrOf (k + i) ∧ P st.data ∧ reg st.data .rax = BitVec.ofNat 64 (24 * j) ∧ reg st.data .rcx = BitVec.ofNat 64 j

/-- The regions of a cut with one word of the transposition. -/
theorem word_places (E : Env') (h : Tr' st.data) {c : Nat} (hc : c < 64) {z : Nat} (hz : z = 11872 ∨ z = 12384 ∨ z = 12896) {vs : List (BitVec 64)} (hr : A.regions (gh m0 vs) = [(fb m0, 16), (fb m0 + BitVec.ofNat 64 (z + 8 * c), 8)]) :
    Places st.data.dmem (A.regions (gh m0 vs)) := by
  have hF : openFrame = 18056 := rfl
  have e : A.regions (gh m0 vs) = ([(0, 16), (z + 8 * c, 8)] : List (Nat × Nat)).map fun x ↦ (fb m0 + BitVec.ofNat 64 x.1, x.2) := by
    rw [hr]
    exact congrArg (fun x ↦ [(x, 16), (fb m0 + BitVec.ofNat 64 (z + 8 * c), 8)]) (fb_zero m0)
  refine fr_places E h e ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp only <;> omega
  · exact List.pairwise_cons.mpr ⟨fun y hy ↦ by rw [List.mem_singleton.mp hy]; exact .inl (by simp only; omega), List.pairwise_singleton _ _⟩

/-- A cut with no region but the frame's start. -/
theorem one_place (E : Env') (h : Tr' st.data) {vs : List (BitVec 64)} (hr : A.regions (gh m0 vs) = [(fb m0, 16)]) : Places st.data.dmem (A.regions (gh m0 vs)) :=
  fr_places E h (L := [(0, 16)]) (hr.trans (congrArg (fun x ↦ [(x, 16)]) (fb_zero m0))) (fun x hx ↦ by rw [List.mem_singleton.mp hx]; decide) (List.pairwise_singleton _ _)

/-- A bit of the first limb. -/
theorem bit_one (E : Env') (hk : ClearT ws fs) {j : Nat} (x : BitVec 64) (st : MachineState) (h0 : x ≠ 0) (h : At k 1768 j (Tr') st ∧ reg st.data .r8 = x) :
    Eventually (step1 Host.exe) (fun st' ↦ At k 1773 j (Tr') st' ∨ (x &&& (x - 1#64) ≠ 0 ∧ At k 1768 j (Tr') st' ∧ reg st'.data .r8 = x &&& (x - 1#64))) st := by
  obtain ⟨⟨hpc, ht, hax, hcx⟩, h8⟩ := h
  obtain ⟨c, hc64, hce⟩ := ctz_off h0
  obtain ⟨env, y0, y1, hv⟩ := ht.mm5
  let vs := trG (fb m0 + BitVec.ofNat 64 (11872 + 8 * c)) 0 (BitVec.ofNat 64 (24 * j)) (BitVec.ofNat 64 j) x (reg st.data .rdi) (reg st.data .rdx) (reg st.data .rsi) v13 v14 vbp (y0.eval env) (y1.eval env) 0 0
  have hP : Places st.data.dmem (l1.regions (gh m0 vs)) := word_places (z := 11872) E ht hc64 (.inl rfl) rfl
  have leaf : ∀ st' cs stp, (⟨cs, v1.S0, stp⟩ : Leaf).Holds (l1.envAt k (gh m0 vs) st.data) k st' → Tr' st'.data ∧ reg st'.data .rax = BitVec.ofNat 64 (24 * j) ∧ reg st'.data .rcx = BitVec.ofNat 64 j ∧ reg st'.data .r8 = x &&& (x - 1#64) :=
    fun st' cs stp hl ↦ ⟨ht.leaf E hP hl rfl ⟨rfl, rfl, rfl⟩ [(1, 0, 8)] (show trOk ⟨[], v1.S0, .ret (.lit 0)⟩ [(1, 0, 8)] = true by decide +kernel) (fun p hp r n hr ↦ by
        obtain rfl := List.mem_singleton.mp hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
        have hF : openFrame = 18056 := rfl
        exact ⟨_, by omega, rfl, by simp only; omega, by simp only; omega⟩) hk,
      hl.1.regs .rax (.var 20) (show v1.S0.reg .rax = some (.var 20) by decide +kernel), hl.1.regs .rcx (.var 21) (show v1.S0.reg .rcx = some (.var 21) by decide +kernel), (hl.1.regs .r8 (.bin .and .W64 (.var 22) (.bin .sub .W64 (.var 22) (.lit 1))) (show v1.S0.reg .r8 = some (.bin .and .W64 (.var 22) (.bin .sub .W64 (.var 22) (.lit 1))) by decide +kernel)).trans (blsr_eval x)⟩
  refine ht.walk E hP rfl v1 hpc rfl ⟨hax, hcx, ht.r12, ht.r13, ht.r14, ht.rbp, ht.r15, h8, rfl, rfl, rfl, trivial⟩ trivial rfl ⟨?_, trivial⟩ ⟨vec_two hv rfl rfl, trivial⟩ trivial ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ .done _ (.inr ?_), fun st' hl ↦ .done _ (.inl ?_), trivial⟩
  · show BinOp.apply .add .W64 (fb m0 + BitVec.ofInt 64 8) (BinOp.apply .mul .W64 (UnOp.apply .ctz .W64 x) (BitVec.ofNat 64 8)) = fb m0 + BitVec.ofNat 64 (11872 + 8 * c) + BitVec.ofInt 64 (-11864)
    have h := alias_add (fb m0) 0 (8 * c) 11872 (-11864) (by decide)
    rw [Nat.zero_add] at h
    rw [hce]
    exact h
  · obtain ⟨h1, h2, h3, h4⟩ := leaf st' _ _ hl
    have ht := not_eq_test (x := BinOp.apply .and .W64 x (BinOp.apply .sub .W64 x (BitVec.ofNat 64 1))) (y := BitVec.ofNat 64 0) hl.2.1.1
    rw [blsr_eval] at ht
    exact ⟨of_decide_eq_true ht.symm, ⟨hl.2.2, h1, h2, h3⟩, h4⟩
  · obtain ⟨h1, h2, h3, -⟩ := leaf st' _ _ hl
    exact ⟨hl.2.2, h1, h2, h3⟩

/-- A bit of the second limb. -/
theorem bit_two (E : Env') (hk : ClearT ws fs) {j : Nat} (x : BitVec 64) (st : MachineState) (h0 : x ≠ 0) (h : At k 1777 j (Tr') st ∧ reg st.data .rdi = x) :
    Eventually (step1 Host.exe) (fun st' ↦ At k 1782 j (Tr') st' ∨ (x &&& (x - 1#64) ≠ 0 ∧ At k 1777 j (Tr') st' ∧ reg st'.data .rdi = x &&& (x - 1#64))) st := by
  obtain ⟨⟨hpc, ht, hax, hcx⟩, h8⟩ := h
  obtain ⟨c, hc64, hce⟩ := ctz_off h0
  obtain ⟨env, y0, y1, hv⟩ := ht.mm5
  let vs := trG (fb m0 + BitVec.ofNat 64 (12384 + 8 * c)) 0 (BitVec.ofNat 64 (24 * j)) (BitVec.ofNat 64 j) 0 x (reg st.data .rdx) (reg st.data .rsi) v13 v14 vbp (y0.eval env) (y1.eval env) 0 0
  have hP : Places st.data.dmem (l3.regions (gh m0 vs)) := word_places (z := 12384) E ht hc64 (.inr (.inl rfl)) rfl
  have leaf : ∀ st' cs stp, (⟨cs, v3.S0, stp⟩ : Leaf).Holds (l3.envAt k (gh m0 vs) st.data) k st' → Tr' st'.data ∧ reg st'.data .rax = BitVec.ofNat 64 (24 * j) ∧ reg st'.data .rcx = BitVec.ofNat 64 j ∧ reg st'.data .rdi = x &&& (x - 1#64) :=
    fun st' cs stp hl ↦ ⟨ht.leaf E hP hl rfl ⟨rfl, rfl, rfl⟩ [(1, 0, 8)] (show trOk ⟨[], v3.S0, .ret (.lit 0)⟩ [(1, 0, 8)] = true by decide +kernel) (fun p hp r n hr ↦ by
        obtain rfl := List.mem_singleton.mp hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
        have hF : openFrame = 18056 := rfl
        exact ⟨_, by omega, rfl, by simp only; omega, by simp only; omega⟩) hk,
      hl.1.regs .rax (.var 20) (show v3.S0.reg .rax = some (.var 20) by decide +kernel), hl.1.regs .rcx (.var 21) (show v3.S0.reg .rcx = some (.var 21) by decide +kernel), (hl.1.regs .rdi (.bin .and .W64 (.var 23) (.bin .sub .W64 (.var 23) (.lit 1))) (show v3.S0.reg .rdi = some (.bin .and .W64 (.var 23) (.bin .sub .W64 (.var 23) (.lit 1))) by decide +kernel)).trans (blsr_eval x)⟩
  refine ht.walk E hP rfl v3 hpc rfl ⟨hax, hcx, ht.r12, ht.r13, ht.r14, ht.rbp, ht.r15, h8, rfl, rfl, trivial⟩ trivial rfl ⟨?_, trivial⟩ ⟨vec_two hv rfl rfl, trivial⟩ trivial ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ .done _ (.inr ?_), fun st' hl ↦ .done _ (.inl ?_), trivial⟩
  · show BinOp.apply .add .W64 (fb m0 + BitVec.ofInt 64 8) (BinOp.apply .mul .W64 (UnOp.apply .ctz .W64 x) (BitVec.ofNat 64 8)) = fb m0 + BitVec.ofNat 64 (12384 + 8 * c) + BitVec.ofInt 64 (-12376)
    have h := alias_add (fb m0) 0 (8 * c) 12384 (-12376) (by decide)
    rw [Nat.zero_add] at h
    rw [hce]
    exact h
  · obtain ⟨h1, h2, h3, h4⟩ := leaf st' _ _ hl
    have ht := not_eq_test (x := BinOp.apply .and .W64 x (BinOp.apply .sub .W64 x (BitVec.ofNat 64 1))) (y := BitVec.ofNat 64 0) hl.2.1.1
    rw [blsr_eval] at ht
    exact ⟨of_decide_eq_true ht.symm, ⟨hl.2.2, h1, h2, h3⟩, h4⟩
  · obtain ⟨h1, h2, h3, -⟩ := leaf st' _ _ hl
    exact ⟨hl.2.2, h1, h2, h3⟩

/-- A bit of the third limb. -/
theorem bit_three (E : Env') (hk : ClearT ws fs) {j : Nat} (x : BitVec 64) (st : MachineState) (h0 : x ≠ 0) (h : At k 1786 j (Tr') st ∧ reg st.data .rdx = x) :
    Eventually (step1 Host.exe) (fun st' ↦ At k 1755 j (Tr') st' ∨ (x &&& (x - 1#64) ≠ 0 ∧ At k 1786 j (Tr') st' ∧ reg st'.data .rdx = x &&& (x - 1#64))) st := by
  obtain ⟨⟨hpc, ht, hax, hcx⟩, h8⟩ := h
  obtain ⟨c, hc64, hce⟩ := ctz_off h0
  obtain ⟨env, y0, y1, hv⟩ := ht.mm5
  let vs := trG (fb m0 + BitVec.ofNat 64 (12896 + 8 * c)) 0 (BitVec.ofNat 64 (24 * j)) (BitVec.ofNat 64 j) 0 0 x (reg st.data .rsi) v13 v14 vbp (y0.eval env) (y1.eval env) 0 0
  have hP : Places st.data.dmem (l5.regions (gh m0 vs)) := word_places (z := 12896) E ht hc64 (.inr (.inr rfl)) rfl
  have leaf : ∀ st' cs stp, (⟨cs, v5.S0, stp⟩ : Leaf).Holds (l5.envAt k (gh m0 vs) st.data) k st' → Tr' st'.data ∧ reg st'.data .rax = BitVec.ofNat 64 (24 * j) ∧ reg st'.data .rcx = BitVec.ofNat 64 j ∧ reg st'.data .rdx = x &&& (x - 1#64) :=
    fun st' cs stp hl ↦ ⟨ht.leaf E hP hl rfl ⟨rfl, rfl, rfl⟩ [(1, 0, 8)] (show trOk ⟨[], v5.S0, .ret (.lit 0)⟩ [(1, 0, 8)] = true by decide +kernel) (fun p hp r n hr ↦ by
        obtain rfl := List.mem_singleton.mp hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
        have hF : openFrame = 18056 := rfl
        exact ⟨_, by omega, rfl, by simp only; omega, by simp only; omega⟩) hk,
      hl.1.regs .rax (.var 20) (show v5.S0.reg .rax = some (.var 20) by decide +kernel), hl.1.regs .rcx (.var 21) (show v5.S0.reg .rcx = some (.var 21) by decide +kernel), (hl.1.regs .rdx (.bin .and .W64 (.var 24) (.bin .sub .W64 (.var 24) (.lit 1))) (show v5.S0.reg .rdx = some (.bin .and .W64 (.var 24) (.bin .sub .W64 (.var 24) (.lit 1))) by decide +kernel)).trans (blsr_eval x)⟩
  refine ht.walk E hP rfl v5 hpc rfl ⟨hax, hcx, ht.r12, ht.r13, ht.r14, ht.rbp, ht.r15, h8, rfl, trivial⟩ trivial rfl ⟨?_, trivial⟩ ⟨vec_two hv rfl rfl, trivial⟩ trivial ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ .done _ (.inr ?_), fun st' hl ↦ .done _ (.inl ?_), trivial⟩
  · show BinOp.apply .add .W64 (fb m0 + BitVec.ofInt 64 8) (BinOp.apply .mul .W64 (UnOp.apply .ctz .W64 x) (BitVec.ofNat 64 8)) = fb m0 + BitVec.ofNat 64 (12896 + 8 * c) + BitVec.ofInt 64 (-12888)
    have h := alias_add (fb m0) 0 (8 * c) 12896 (-12888) (by decide)
    rw [Nat.zero_add] at h
    rw [hce]
    exact h
  · obtain ⟨h1, h2, h3, h4⟩ := leaf st' _ _ hl
    have ht := not_eq_test (x := BinOp.apply .and .W64 x (BinOp.apply .sub .W64 x (BitVec.ofNat 64 1))) (y := BitVec.ofNat 64 0) hl.2.1.1
    rw [blsr_eval] at ht
    exact ⟨of_decide_eq_true ht.symm, ⟨hl.2.2, h1, h2, h3⟩, h4⟩
  · obtain ⟨h1, h2, h3, -⟩ := leaf st' _ _ hl
    exact ⟨hl.2.2, h1, h2, h3⟩

/-- **From the second limb's test to the slice's end.** -/
theorem from_two (E : Env') (hk : ClearT ws fs) {j : Nat} (h : At k 1773 j (Tr') st) : Eventually (step1 Host.exe) (At k 1755 j (Tr')) st := by
  have third : ∀ st, At k 1782 j (Tr') st → Eventually (step1 Host.exe) (At k 1755 j (Tr')) st := fun st h ↦ by
    obtain ⟨hpc, ht, hax, hcx⟩ := h
    obtain ⟨env, y0, y1, hv⟩ := ht.mm5
    let vs := trG 0 0 (BitVec.ofNat 64 (24 * j)) (BitVec.ofNat 64 j) 0 0 (reg st.data .rdx) (reg st.data .rsi) v13 v14 vbp (y0.eval env) (y1.eval env) 0 0
    have hP : Places st.data.dmem (l4.regions (gh m0 vs)) := one_place E ht rfl
    have leaf : ∀ st' cs stp, (⟨cs, v4.S0, stp⟩ : Leaf).Holds (l4.envAt k (gh m0 vs) st.data) k st' → Tr' st'.data ∧ reg st'.data .rax = BitVec.ofNat 64 (24 * j) ∧ reg st'.data .rcx = BitVec.ofNat 64 j :=
      fun st' cs stp hl ↦ ⟨ht.leaf E hP hl rfl ⟨rfl, rfl, rfl⟩ [] (show trOk ⟨[], v4.S0, .ret (.lit 0)⟩ [] = true by decide +kernel) (fun p hp ↦ by cases hp) hk,
        hl.1.regs .rax (.var 20) (show v4.S0.reg .rax = some (.var 20) by decide +kernel), hl.1.regs .rcx (.var 21) (show v4.S0.reg .rcx = some (.var 21) by decide +kernel)⟩
    refine ht.walk E hP rfl v4 hpc rfl ⟨hax, hcx, ht.r12, ht.r13, ht.r14, ht.rbp, ht.r15, rfl, rfl, trivial⟩ trivial rfl trivial ⟨vec_two hv rfl rfl, trivial⟩ trivial ⟨trivial, trivial, trivial⟩
      ⟨fun st' hl ↦ .done _ ⟨hl.2.2, leaf st' _ _ hl⟩, fun st' hl ↦ ?_, trivial⟩
    have h0 : reg st.data .rdx ≠ 0 := of_decide_eq_false ((test_zero _).symm.trans hl.2.1.1)
    exact bits_all (P := fun x st ↦ At k 1786 j (Tr') st ∧ reg st.data .rdx = x) (bit_three E hk) _ st' h0 ⟨⟨hl.2.2, leaf st' _ _ hl⟩, hl.1.regs .rdx (.var 24) (show v4.S0.reg .rdx = some (.var 24) by decide +kernel)⟩
  obtain ⟨hpc, ht, hax, hcx⟩ := h
  obtain ⟨env, y0, y1, hv⟩ := ht.mm5
  let vs := trG 0 0 (BitVec.ofNat 64 (24 * j)) (BitVec.ofNat 64 j) 0 (reg st.data .rdi) (reg st.data .rdx) (reg st.data .rsi) v13 v14 vbp (y0.eval env) (y1.eval env) 0 0
  have hP : Places st.data.dmem (l2.regions (gh m0 vs)) := one_place E ht rfl
  have leaf : ∀ st' cs stp, (⟨cs, v2.S0, stp⟩ : Leaf).Holds (l2.envAt k (gh m0 vs) st.data) k st' → Tr' st'.data ∧ reg st'.data .rax = BitVec.ofNat 64 (24 * j) ∧ reg st'.data .rcx = BitVec.ofNat 64 j :=
    fun st' cs stp hl ↦ ⟨ht.leaf E hP hl rfl ⟨rfl, rfl, rfl⟩ [] (show trOk ⟨[], v2.S0, .ret (.lit 0)⟩ [] = true by decide +kernel) (fun p hp ↦ by cases hp) hk,
      hl.1.regs .rax (.var 20) (show v2.S0.reg .rax = some (.var 20) by decide +kernel), hl.1.regs .rcx (.var 21) (show v2.S0.reg .rcx = some (.var 21) by decide +kernel)⟩
  refine ht.walk E hP rfl v2 hpc rfl ⟨hax, hcx, ht.r12, ht.r13, ht.r14, ht.rbp, ht.r15, rfl, rfl, rfl, trivial⟩ trivial rfl trivial ⟨vec_two hv rfl rfl, trivial⟩ trivial ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ third st' ⟨hl.2.2, leaf st' _ _ hl⟩, fun st' hl ↦ ?_, trivial⟩
  have h0 : reg st.data .rdi ≠ 0 := of_decide_eq_false ((test_zero _).symm.trans hl.2.1.1)
  exact (bits_all (P := fun x st ↦ At k 1777 j (Tr') st ∧ reg st.data .rdi = x) (bit_two E hk) _ st' h0 ⟨⟨hl.2.2, leaf st' _ _ hl⟩, hl.1.regs .rdi (.var 23) (show v2.S0.reg .rdi = some (.var 23) by decide +kernel)⟩).bind fun st2 h2 ↦ third st2 h2

/-- **One slice.** -/
theorem slice_step (E : Env') (hk : ClearT ws fs) {j : Nat} (hj : j < 64) (h : At k 1760 j (Tr') st) :
    Eventually (step1 Host.exe) (fun st' ↦ (j + 1 < 64 ∧ At k 1760 (j + 1) (Tr') st') ∨ (st'.pc = Host.addrOf (k + 1793) ∧ Tr' st'.data)) st := by
  have hF : openFrame = 18056 := rfl
  have last : ∀ st, At k 1755 j (Tr') st → Eventually (step1 Host.exe) (fun st' ↦ (j + 1 < 64 ∧ At k 1760 (j + 1) (Tr') st') ∨ (st'.pc = Host.addrOf (k + 1793) ∧ Tr' st'.data)) st := fun st h ↦ by
    obtain ⟨hpc, ht, hax, hcx⟩ := h
    obtain ⟨env, y0, y1, hv⟩ := ht.mm5
    let vs := trG 0 0 (BitVec.ofNat 64 (24 * j)) (BitVec.ofNat 64 j) 0 0 0 0 v13 v14 vbp (y0.eval env) (y1.eval env) 0 0
    have hP : Places st.data.dmem (l6.regions (gh m0 vs)) := one_place E ht rfl
    have e24 : BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 (24 * j)) = BitVec.ofNat 64 (24 * (j + 1)) := by rw [add64, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm]
    have leaf : ∀ st' cs stp, (⟨cs, v6.S0, stp⟩ : Leaf).Holds (l6.envAt k (gh m0 vs) st.data) k st' → Tr' st'.data ∧ reg st'.data .rax = BitVec.ofNat 64 (24 * (j + 1)) ∧ reg st'.data .rcx = BitVec.ofNat 64 (j + 1) :=
      fun st' cs stp hl ↦ ⟨ht.leaf E hP hl rfl ⟨rfl, rfl, rfl⟩ [] (show trOk ⟨[], v6.S0, .ret (.lit 0)⟩ [] = true by decide +kernel) (fun p hp ↦ by cases hp) hk,
        (hl.1.regs .rax (.bin .add .W64 (.lit 24) (.var 20)) (show v6.S0.reg .rax = some (.bin .add .W64 (.lit 24) (.var 20)) by decide +kernel)).trans e24, (hl.1.regs .rcx (.bin .add .W64 (.var 21) (.lit 1)) (show v6.S0.reg .rcx = some (.bin .add .W64 (.var 21) (.lit 1)) by decide +kernel)).trans ((add64 _ _).trans (BitVec.ofNat_add _ _).symm)⟩
    refine ht.walk E hP rfl v6 hpc rfl ⟨hax, hcx, ht.r12, ht.r13, ht.r14, ht.rbp, ht.r15, trivial⟩ trivial rfl trivial ⟨vec_two hv rfl rfl, trivial⟩ trivial ⟨trivial, trivial, trivial⟩
      ⟨fun st' hl ↦ .done _ (.inr ⟨hl.2.2, (leaf st' _ _ hl).1⟩), fun st' hl ↦ .done _ (.inl ⟨?_, hl.2.2, leaf st' _ _ hl⟩), trivial⟩
    have ht := eq_test' (x := BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 (24 * j))) (y := BitVec.ofNat 64 1536) hl.2.1.1
    rw [e24] at ht
    have hn := of_decide_eq_false ht.symm
    rw [ofNat_inj (by omega) (by decide)] at hn
    omega
  obtain ⟨hpc, ht, hax, hcx⟩ := h
  obtain ⟨env, y0, y1, hv⟩ := ht.mm5
  let vs := trG (fb m0 + BitVec.ofNat 64 (10312 + 24 * j)) 0 (BitVec.ofNat 64 (24 * j)) (BitVec.ofNat 64 j) 0 0 0 0 v13 v14 vbp (y0.eval env) (y1.eval env) 0 0
  have hP : Places st.data.dmem (l0.regions (gh m0 vs)) := by
    refine fr_places E ht (L := [(0, 16), (10312 + 24 * j, 24)]) (congrArg (fun x ↦ [(x, 16), (fb m0 + BitVec.ofNat 64 (10312 + 24 * j), 24)]) (fb_zero m0)) (fun x hx ↦ ?_)
      (List.pairwise_pair.mpr (.inl (by simp only; omega)))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp only <;> omega
  have leaf : ∀ st' cs stp, (⟨cs, v0.S0, stp⟩ : Leaf).Holds (l0.envAt k (gh m0 vs) st.data) k st' → Tr' st'.data ∧ reg st'.data .rax = BitVec.ofNat 64 (24 * j) ∧ reg st'.data .rcx = BitVec.ofNat 64 j :=
    fun st' cs stp hl ↦ ⟨ht.leaf E hP hl rfl ⟨rfl, rfl, rfl⟩ [] (show trOk ⟨[], v0.S0, .ret (.lit 0)⟩ [] = true by decide +kernel) (fun p hp ↦ by cases hp) hk,
      hl.1.regs .rax (.var 20) (show v0.S0.reg .rax = some (.var 20) by decide +kernel), hl.1.regs .rcx (.var 21) (show v0.S0.reg .rcx = some (.var 21) by decide +kernel)⟩
  refine ht.walk E hP rfl v0 hpc rfl ⟨hax, hcx, ht.r12, ht.r13, ht.r14, ht.rbp, ht.r15, trivial⟩ trivial rfl ⟨?_, trivial⟩ ⟨vec_two hv rfl rfl, trivial⟩ trivial ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ (from_two E hk ⟨hl.2.2, leaf st' _ _ hl⟩).bind last, fun st' hl ↦ ?_, trivial⟩
  · show BinOp.apply .add .W64 (fb m0 + BitVec.ofInt 64 8) (BitVec.ofNat 64 (24 * j)) = fb m0 + BitVec.ofNat 64 (10312 + 24 * j) + BitVec.ofInt 64 (-10304)
    have := alias_add (fb m0) 0 (24 * j) 10312 (-10304) (by decide)
    rwa [Nat.zero_add] at this
  · have h0 : (l0.envAt k (gh m0 vs) st.data).load 1 0 8 ≠ 0 := of_decide_eq_false ((test_zero _).symm.trans hl.2.1.1)
    exact (bits_all (P := fun x st ↦ At k 1768 j (Tr') st ∧ reg st.data .r8 = x) (bit_one E hk) _ st' h0 ⟨⟨hl.2.2, leaf st' _ _ hl⟩, hl.1.regs .r8 (.load 1 0 8) (show v0.S0.reg .r8 = some (.load 1 0 8) by decide +kernel)⟩).bind fun st2 h2 ↦
      (from_two E hk h2).bind last

/-- **All slices.** -/
theorem slices_all (E : Env') (hk : ClearT ws fs) : ∀ n j (st : MachineState), 64 - j = n → j < 64 → At k 1760 j (Tr') st → Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 1793) ∧ Tr' st'.data) st
  | 0, j, _, hn, hj, _ => by omega
  | n + 1, j, st, hn, hj, h => (slice_step E hk hj h).bind fun st' h' ↦ h'.elim (fun ⟨h1, h2⟩ ↦ slices_all E hk n (j + 1) st' (by omega) h1 h2) fun h' ↦ .done _ h'

end

#guard_axioms slices_all

end

end ProverAsm.Whir.Open.Target
