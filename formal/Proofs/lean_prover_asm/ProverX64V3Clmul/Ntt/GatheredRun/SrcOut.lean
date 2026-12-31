module

public import ProverX64V3Clmul.Ntt.GatheredRun.SrcPlain
public import ProverX64V3Clmul.Ntt.GatheredRun.SrcStage
public import ProverX64V3Clmul.Ntt.GatheredRun.SrcStream
public import ProverAsm.Runtime.X64.CallRule
import all ProverX64V3Clmul.Ntt.GatheredRun.SrcOutWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.SrcWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.StreamWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure, for a source in the window: the way to its copies with `memcpy`

`plain_out` runs a copy with `memcpy` from its start (635 or 654) to the end of the block. The code divides the
group's words by a row's words, then a row's words by a piece's words. For these sources a piece is a row. Each division
is 64 or 32 bits wide, by the size of the two numbers.

- `div_reg`: a division by a register, as a change of RAX and RDX only.
- `PlainPre`: what the way reads.
- `plain_first`, `plain_second`: the two divisions. `plain_enter`: from the second one to the first row.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet

set_option Elab.async false

@[expose] public section

/-- The environment of the way: the frame and the pass. -/
def envU (b pass : BitVec 64) (d : MachineData) : Env :=
  { Env.ofMachine d [(b, 520), (pass, 193)] with roRegions := [1] }

/-- **What the way to a copy reads**: the frame's words, the pass's words. -/
structure PlainPre [Kraken.Labels] (c : PlainOut) (d : DataMem) (b pass s v12 : BitVec 64) (R n : Nat)
    (Stk Rd : BitVec 64 → Prop) : Prop where
  pmap : Mapped d pass 193
  pnw : NoWrap pass 193
  poff : ∀ q, InRange pass 193 q → Rd q ∧ ¬ Stk q
  row : WordAt d (pass + BitVec.ofNat 64 144) 8 n
  piece : WordAt d (pass + BitVec.ofNat 64 176) 8 n
  saved : ∀ e ∈ c.saved, WordAt d (b + BitVec.ofNat 64 e.2) 8 v12.toNat
  words : WordAt d (b + BitVec.ofNat 64 c.on) 8 (n * R)
  group : WordAt d (b + BitVec.ofNat 64 c.os) 8 s.toNat

/-- **On the way**, memory as at the start: the frame, a row's words in RSI, the rows' stride in its
register, `v13` in R13. -/
structure PWay (c : PlainOut) (d0 : DataMem) (b : BitVec 64) (n I : Nat) (v13 : BitVec 64) (m : MachineData) :
    Prop where
  rsp : reg m .rsp = b + 8#64
  rsi : reg m .rsi = BitVec.ofNat 64 n
  rI : reg m c.rI = BitVec.ofNat 64 I
  r13 : reg m .r13 = v13
  df : m.df = false
  mem : ∀ q, m.dmem.get? q = d0.get? q

end

public section

/-! ## Divisions and tests -/

/-- **A division by a register** changes RAX and RDX only. -/
theorem div_reg [Host] {k i : Nat} {Rd Wr : BitVec 64 → Prop} {st : MachineState}
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) {w : Width} (hw : w = .W32 ∨ w = .W64)
    {r : Reg64} (hc : ProverX64V3Clmul.Ntt.RunClosure0.code[i]? = some (divDir w r)) {a d : Nat} (h0 : 0 < d)
    (ha : a < 2 ^ w.bits) (hd : d < 2 ^ w.bits) (hpc : st.pc = Host.addrOf (k + i))
    (hax : reg st.data .rax = BitVec.ofNat 64 a) (hdx : reg st.data .rdx = 0#64)
    (hr : reg st.data r = BitVec.ofNat 64 d) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s => s.pc = Host.addrOf (k + (i + 1)) ∧
      reg s.data .rax = BitVec.ofNat 64 (a / d) ∧ reg s.data .rdx = BitVec.ofNat 64 (a % d) ∧
      (∀ r', r' ≠ .rax → r' ≠ .rdx → reg s.data r' = reg st.data r') ∧ s.data.df = st.data.df ∧
      ∀ q, s.data.dmem.get? q = st.data.dmem.get? q) st := by
  obtain ⟨d1, pc1⟩ := st
  simp only at hpc
  subst hpc
  let env : Env := { Env.ofMachine d1 [] (fun j => if j = 0 then BitVec.ofNat 64 (a / d) else BitVec.ofNat 64 (a % d))
    with roRegions := [] }
  have hwf : env.WFRo := Env.wf_of_ro trivial fun r _ _ _ _ _ _ _ hr _ => by simp [env, Env.ofMachine] at hr
  have hm0 : Match env (initRo [] []) d1 := match_ofMachine_ro trivial trivial trivial trivial trivial
  have hax' : d1.regs.get64 .rax = BitVec.ofNat 64 a := hax
  have hdx' : d1.regs.get64 .rdx = 0#64 := hdx
  have hr' : d1.regs.get64 r = BitVec.ofNat 64 d := hr
  have hqr : udivW w (BitVec.ofNat 64 a) (BitVec.ofNat 64 d) = BitVec.ofNat 64 (a / d) ∧
      umodW w (BitVec.ofNat 64 a) (BitVec.ofNat 64 d) = BitVec.ofNat 64 (a % d) := by
    rcases hw with rfl | rfl
    · exact ProverAsm.Commit.X64.Keep.udiv32_nat ha hd
    · exact ProverAsm.Commit.X64.Absorb.div64_apply a d ha hd
  have hne : low w (BitVec.ofNat 64 d) ≠ 0 := by
    rcases hw with rfl | rfl
    · exact ProverAsm.Commit.X64.Absorb.low32_ne hd h0
    · exact ProverAsm.Commit.X64.Absorb.ofNat_ne hd h0
  refine (step_divAcc (Rd := Rd) (Wr := Wr) hw (r := r) (i := 0) (j := 1)
    (NativeRustcX64.Sym.Cfg.placed_infix hk hc) hm0 (by rw [hdx']; rcases hw with rfl | rfl <;> rfl)
    (by rw [hr']; exact hne) (by rw [hax', hr']; exact hqr.1.symm) (by rw [hax', hr']; exact hqr.2.symm)).monoR
    fun s ⟨hpc2, hm⟩ => ?_
  refine ⟨hpc2, hm.regs .rax (.var 0) rfl, hm.regs .rdx (.var 1) rfl, fun r' h1 h2 => ?_, hm.df, fun q => ?_⟩
  · refine hm.regs r' (.reg r') ?_
    revert h1 h2
    cases r' <;> intro h1 h2 <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl
  · exact congrArg (fun d : DataMem => d.get? q) (hm.dmem_eq_ro hwf rfl)

section
variable [Kraken.Labels] {env : Env} {x y : Sym} {m n : Nat}

/-- A number that is not 0 does not pass the test for 0. -/
theorem cZeroO_eval (hx : x.eval env = BitVec.ofNat 64 n) (h0 : 0 < n) (hn : n < 2 ^ 64) :
    (cZeroO x).eval env = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  have h : (low .W64 (BinOp.apply .and .W64 (x.eval env) (x.eval env)) == low .W64 (BitVec.ofNat 64 0)) = true := h
  rw [hx] at h
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.zero_mod] at h1
  omega

/-- The test for two numbers below `2 ^ 32`. -/
theorem cThinO_eval (hx : x.eval env = BitVec.ofNat 64 m) (hy : y.eval env = BitVec.ofNat 64 n) (hm : m < 2 ^ 64)
    (hn : n < 2 ^ 64) : (cThinO x y).eval env = decide (m < 2 ^ 32 ∧ n < 2 ^ 32) := by
  refine Eq.trans ?_ (ProverAsm.Commit.X64.Absorb.shr_or_eq_zero hm hn)
  show CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (x.eval env) (y.eval env))
    (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = _
  rw [hx, hy]

/-- A register with `m` is not above `m * n` if `n` is not 0. -/
theorem cAboveO_eval {r : Reg64} (hx : env.regs r = BitVec.ofNat 64 m) (hy : y.eval env = BitVec.ofNat 64 (m * n))
    (hm : 0 < m) (h0 : 0 < n) (hmn : m * n < 2 ^ 64) : (cAboveO r y).eval env = false := by
  have h1 : m * 1 ≤ m * n := Nat.mul_le_mul_left m h0
  have hle := (le_test (m := m) (n := n) hm (by omega) hmn hx hy).mpr h0
  refine Bool.eq_false_iff.mpr fun h => ?_
  have h : ((!((low .W64 (env.regs r)).ult (low .W64 (y.eval env)))) &&
    (!(low .W64 (env.regs r) == low .W64 (y.eval env)))) = true := h
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at h
  rw [h.1, h.2] at hle
  exact Bool.false_ne_true hle

end

/-! ## The way -/

section
variable [Host] {k : Nat} {c : PlainOut} {rt : Runtime} {st : MachineState} {d0 : DataMem}
  {b pass x s v12 v13 : BitVec 64} {R n I S : Nat} {Stk Rd Wr : BitVec 64 → Prop}

/-- The environment of the way is well formed. -/
theorem envU_wf {d : MachineData} (E : SpreadEnv d0 x s b R n I S Stk Rd Wr)
    (P : PlainPre c d0 b pass s v12 R n Stk Rd) (hd : ∀ q, d.dmem.get? q = d0.get? q) :
    (envU b pass d).WFRo := by
  refine Env.wf_of_ro ⟨⟨fun j hj => ?_, E.high⟩, ⟨fun j hj => ?_, P.pnw⟩, trivial⟩ fun r r' a a' m m' hr hne e1 e2 => ?_
  · show (d.dmem.get? (b + BitVec.ofNat 64 j)).isSome
    rw [hd, frame_shift b S j]
    exact E.fmap _ (by omega)
  · show (d.dmem.get? (pass + BitVec.ofNat 64 j)).isSome
    rw [hd]
    exact P.pmap j hj
  · have h3 : r < 2 := (List.getElem?_eq_some_iff.mp e1).1
    have h3' : r' < 2 := (List.getElem?_eq_some_iff.mp e2).1
    rcases (show r = 1 ∨ (r = 0 ∧ r' = 1) by omega) with rfl | ⟨rfl, rfl⟩
    · exact absurd List.mem_cons_self hr
    · cases e1
      cases e2
      refine ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun j hj hin => ?_
      refine (P.poff _ (ProverAsm.Runtime.inRange_ofLt hj)).2 (E.stk _ ?_)
      have hlt : (pass + BitVec.ofNat 64 j - b).toNat < 520 := hin
      rw [← BarFix.at_off b (pass + BitVec.ofNat 64 j)]
      exact stk_frame b S hlt

/-- The accesses of the way. -/
theorem envU_acc {d : MachineData} (E : SpreadEnv d0 x s b R n I S Stk Rd Wr)
    (P : PlainPre c d0 b pass s v12 R n Stk Rd) :
    (∀ (r : Nat) (a : BitVec 64) (m : Nat), (envU b pass d).regions[r]? = some (a, m) → ∀ j < m,
      Rd (a + BitVec.ofNat 64 j)) ∧
    ∀ (r : Nat) (a : BitVec 64) (m : Nat), (envU b pass d).regions[r]? = some (a, m) →
      r ∉ (envU b pass d).roRegions → ∀ j < m, Wr (a + BitVec.ofNat 64 j) := by
  refine ⟨fun r a m hb j hj => ?_, fun r a m hb hr j hj => ?_⟩
  · rcases r with _ | _ | r
    · cases hb
      exact (E.facc _ (E.stk _ (stk_frame b S hj))).1
    · cases hb
      exact (P.poff _ (ProverAsm.Runtime.inRange_ofLt hj)).1
    · simp [envU, Env.ofMachine] at hb
  · rcases r with _ | _ | r
    · cases hb
      exact (E.facc _ (E.stk _ (stk_frame b S hj))).2
    · exact absurd List.mem_cons_self hr
    · simp [envU, Env.ofMachine] at hb

omit [Host] in
/-- A word that the way reads, from the frame (region 0) or the pass (region 1). -/
theorem envU_load [Kraken.Labels] {d : MachineData} (hd : ∀ q, d.dmem.get? q = d0.get? q) {o v : Nat} :
    (WordAt d0 (b + BitVec.ofNat 64 o) 8 v → (envU b pass d).load 0 o 8 = BitVec.ofNat 64 v) ∧
      (WordAt d0 (pass + BitVec.ofNat 64 o) 8 v → (envU b pass d).load 1 o 8 = BitVec.ofNat 64 v) :=
  ⟨fun h => ProverX64V3Clmul.Trace.eval_load (h.of_agree fun _ _ => hd _),
    fun h => ProverX64V3Clmul.Trace.eval_load (h.of_agree fun _ _ => hd _)⟩

/-- The state of the way's walks. -/
theorem envU_match {d : MachineData} (hp : WordAt d0 (b + BitVec.ofNat 64 32) 8 pass.toNat)
    (hd : ∀ q, d.dmem.get? q = d0.get? q) (hsp : reg d .rsp = b + 8#64) : Match (envU b pass d) sSaved d := by
  refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨hsp, trivial⟩ trivial trivial ⟨?_, trivial⟩
  show (envU b pass d).load 0 32 8 = pass + BitVec.ofInt 64 0
  rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
  exact ((envU_load hd).1 hp).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)

/-- The group's words are below `2 ^ 64`. -/
theorem group_lt (P : PlainPre c d0 b pass s v12 R n Stk Rd) (hR : 0 < R) :
    n * R < 2 ^ 64 ∧ n < 2 ^ 64 := by
  have h1 := ProverX64V3Clmul.Trace.lt_of_wordAt P.words
  have h2 : n * 1 ≤ n * R := Nat.mul_le_mul_left n hR
  exact ⟨h1, by omega⟩

/-- **From the start to the end of the first division**, of the group's words by a row's words. -/
theorem plain_first (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (C : PlainOutCode c)
    (E : SpreadEnv st.data.dmem x s b R n I S Stk Rd Wr)
    (P : PlainPre c st.data.dmem b pass s v12 R n Stk Rd) (hR : 0 < R)
    (hpc : st.pc = Host.addrOf (k + c.start)) (hm0 : Match (envU b pass st.data) c.st0 st.data)
    (hI : reg st.data c.rI = BitVec.ofNat 64 I) (h13 : reg st.data .r13 = v13)
    (hdf : st.data.df = false) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s1 => ∃ i ∈ [c.a64, c.a32], s1.pc = Host.addrOf (k + (i + 1)) ∧
      PWay c st.data.dmem b n I v13 s1.data ∧ reg s1.data .rcx = BitVec.ofNat 64 (n * R) ∧
      reg s1.data .rdx = 0#64) st := by
  obtain ⟨S0, S1, S2, hw, ⟨z1, r1⟩, z2, r2⟩ := C.start
  obtain ⟨dv1, dv2, -, -⟩ := C.div
  simp only [groupRegs, regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at r1 r2
  obtain ⟨hnR, hn⟩ := group_lt P hR
  have hn0 := E.pos
  have hwf := envU_wf (d := st.data) E P fun _ => rfl
  obtain ⟨hRd, hWr⟩ := envU_acc (d := st.data) E P
  have vw : widthO.eval (envU b pass st.data) = BitVec.ofNat 64 n := (envU_load fun _ => rfl).2 P.row
  have vg : (envU b pass st.data).load 0 c.on 8 = BitVec.ofNat 64 (n * R) := (envU_load fun _ => rfl).1 P.words
  have t1 := cZeroO_eval vw hn0 hn
  have t2 := cThinO_eval (x := .load 0 c.on 8) vg vw hnR hn
  -- from a division on
  have go : ∀ {w' : Width} {i : Nat} {S' : SState} {ax : Sym} {s1 : MachineState}, (w' = .W32 ∨ w' = .W64) →
      i ∈ [c.a64, c.a32] → ProverX64V3Clmul.Ntt.RunClosure0.code[i]? = some (divDir w' .rsi) → n * R < 2 ^ w'.bits →
      n < 2 ^ w'.bits → Match (envU b pass st.data) S' s1.data → S'.mem = [] →
      (S'.reg .rsp = some (.ptr 0 8) ∧ S'.reg .rax = some ax ∧ S'.reg .rdx = some (.lit 0) ∧
        S'.reg .rsi = some widthO ∧ S'.reg .rcx = some (.load 0 c.on 8) ∧ S'.reg c.rI = some (.reg c.rI) ∧
        S'.reg .r13 = some (.reg .r13)) → ax.eval (envU b pass st.data) = BitVec.ofNat 64 (n * R) →
      s1.pc = Host.addrOf (k + i) → Eventually (step1Acc Rd Wr Host.exe) (fun s1 => ∃ i ∈ [c.a64, c.a32],
        s1.pc = Host.addrOf (k + (i + 1)) ∧ PWay c st.data.dmem b n I v13 s1.data ∧
        reg s1.data .rcx = BitVec.ofNat 64 (n * R) ∧ reg s1.data .rdx = 0#64) s1 := by
    intro w' i S' ax s1 hw' hi hc h1 h2 hm hz ⟨g1, g2, g3, g4, g5, g6, g7⟩ hax hpc1
    refine (div_reg hk hw' hc hn0 h1 h2 hpc1 ((hm.regs .rax _ g2).trans hax) (hm.regs .rdx _ g3)
      ((hm.regs .rsi _ g4).trans vw)).monoR fun s2 ⟨hpc2, _, hdx, hkeep, hdf2, hd⟩ => ?_
    refine ⟨i, hi, hpc2, ⟨(hkeep _ (by decide) (by decide)).trans (hm.regs .rsp _ g1),
      (hkeep _ (by decide) (by decide)).trans ((hm.regs .rsi _ g4).trans vw),
      (hkeep _ C.keeps.2.1.1 C.keeps.2.1.2).trans ((hm.regs _ _ g6).trans hI),
      (hkeep _ (by decide) (by decide)).trans ((hm.regs .r13 _ g7).trans h13), hdf2.trans (hm.df.trans hdf),
      fun q => (hd q).trans (congrArg (fun d : DataMem => d.get? q) (hm.dmem_eq_ro hwf hz))⟩,
      (hkeep _ (by decide) (by decide)).trans ((hm.regs .rcx _ g5).trans vg), ?_⟩
    rw [hdx, Nat.mul_mod_right]
  refine walk_thenAcc hk hw hwf ⟨trivial, trivial, trivial, trivial⟩ hRd hWr hpc hm0
    ⟨?_, ?_, ?_, trivial⟩
  · rintro s1 ⟨-, hcs, -⟩
    exact absurd (t1.symm.trans hcs.1) Bool.false_ne_true
  · rintro s1 ⟨hm, hcs, hpc1⟩
    obtain ⟨l1, l2⟩ := of_decide_eq_true (t2.symm.trans hcs.1)
    refine go (.inl rfl) (by simp) dv2 l1 l2 hm z1 r1 ?_ hpc1
    show UnOp.apply .trunc .W32 ((envU b pass st.data).load 0 c.on 8) = _
    rw [vg]
    exact ProverAsm.Commit.X64.Absorb.trunc32_apply l1
  · rintro s1 ⟨hm, -, hpc1⟩
    exact go (.inr rfl) (by simp) dv1 hnR hn hm z2 r2 vg hpc1

/-- **From the first division to the end of the second one**, of a row's words by a piece's. -/
theorem plain_second (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (C : PlainOutCode c)
    (E : SpreadEnv d0 x s b R n I S Stk Rd Wr) (P : PlainPre c d0 b pass s v12 R n Stk Rd) (hR : 0 < R)
    {i : Nat} (hi : i ∈ [c.a64, c.a32]) (hpc : st.pc = Host.addrOf (k + (i + 1)))
    (hp : WordAt d0 (b + BitVec.ofNat 64 32) 8 pass.toNat) (W : PWay c d0 b n I v13 st.data)
    (hcx : reg st.data .rcx = BitVec.ofNat 64 (n * R)) (hdx : reg st.data .rdx = 0#64) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s1 => ∃ i ∈ [c.b64, c.b32], s1.pc = Host.addrOf (k + (i + 1)) ∧
      PWay c d0 b n I v13 s1.data ∧ reg s1.data .rdi = BitVec.ofNat 64 (n * R) ∧ reg s1.data c.rP = BitVec.ofNat 64 n ∧
      reg s1.data .rdx = 0#64) st := by
  obtain ⟨S0, S1, S2, S3, hw, ⟨z1, r1⟩, z2, r2⟩ := C.way i hi
  obtain ⟨-, -, dv1, dv2⟩ := C.div
  simp only [pieceRegs, regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at r1 r2
  obtain ⟨hnR, hn⟩ := group_lt P hR
  have hn0 := E.pos
  have hwf := envU_wf E P W.mem
  obtain ⟨hRd, hWr⟩ := envU_acc (d := st.data) E P
  have vp : pieceO.eval (envU b pass st.data) = BitVec.ofNat 64 n := (envU_load W.mem).2 P.piece
  have hleft : leftP.eval (envU b pass st.data) = BitVec.ofNat 64 (n * R) := by
    show BinOp.apply .sub .W64 (reg st.data .rcx) (reg st.data .rdx) = _
    rw [hcx, hdx]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.sub_zero _
  have t1 : (cAboveO .rsi leftP).eval (envU b pass st.data) = false := cAboveO_eval W.rsi hleft hn0 hR hnR
  have t2 := cZeroO_eval vp hn0 hn
  have t3 := cThinO_eval (x := .reg .rsi) (env := envU b pass st.data) W.rsi vp hn hn
  have go : ∀ {w' : Width} {i : Nat} {S' : SState} {ax : Sym} {s1 : MachineState}, (w' = .W32 ∨ w' = .W64) →
      i ∈ [c.b64, c.b32] → ProverX64V3Clmul.Ntt.RunClosure0.code[i]? = some (divDir w' c.rP) → n < 2 ^ w'.bits →
      Match (envU b pass st.data) S' s1.data → S'.mem = [] →
      (S'.reg .rsp = some (.ptr 0 8) ∧ S'.reg .rax = some ax ∧ S'.reg .rdx = some (.lit 0) ∧
        S'.reg .rsi = some (.reg .rsi) ∧ S'.reg .rdi = some leftP ∧ S'.reg c.rP = some pieceO ∧
        S'.reg c.rI = some (.reg c.rI) ∧ S'.reg .r13 = some (.reg .r13)) →
      ax.eval (envU b pass st.data) = BitVec.ofNat 64 n →
      s1.pc = Host.addrOf (k + i) → Eventually (step1Acc Rd Wr Host.exe) (fun s1 => ∃ i ∈ [c.b64, c.b32],
        s1.pc = Host.addrOf (k + (i + 1)) ∧ PWay c d0 b n I v13 s1.data ∧ reg s1.data .rdi = BitVec.ofNat 64 (n * R) ∧
        reg s1.data c.rP = BitVec.ofNat 64 n ∧ reg s1.data .rdx = 0#64) s1 := by
    intro w' i S' ax s1 hw' hi hc h2 hm hz ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ hax hpc1
    refine (div_reg hk hw' hc hn0 h2 h2 hpc1 ((hm.regs .rax _ g2).trans hax) (hm.regs .rdx _ g3)
      ((hm.regs _ _ g6).trans vp)).monoR fun s2 ⟨hpc2, _, hdx, hkeep, hdf2, hd⟩ => ?_
    refine ⟨i, hi, hpc2, ⟨(hkeep _ (by decide) (by decide)).trans (hm.regs .rsp _ g1),
      (hkeep _ (by decide) (by decide)).trans ((hm.regs .rsi _ g4).trans W.rsi),
      (hkeep _ C.keeps.2.1.1 C.keeps.2.1.2).trans ((hm.regs _ _ g7).trans W.rI),
      (hkeep _ (by decide) (by decide)).trans ((hm.regs .r13 _ g8).trans W.r13), hdf2.trans (hm.df.trans W.df),
      fun q => (hd q).trans ((congrArg (fun d : DataMem => d.get? q) (hm.dmem_eq_ro hwf hz)).trans (W.mem q))⟩,
      (hkeep _ (by decide) (by decide)).trans ((hm.regs .rdi _ g5).trans hleft),
      (hkeep _ C.keeps.1.1 C.keeps.1.2).trans ((hm.regs _ _ g6).trans vp), ?_⟩
    rw [hdx, Nat.mod_self]
  refine walk_thenAcc hk hw hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ hRd hWr hpc
    (envU_match hp W.mem W.rsp) ⟨?_, ?_, ?_, ?_, trivial⟩
  · rintro s1 ⟨-, hcs, -⟩
    exact absurd (t1.symm.trans hcs.1) Bool.false_ne_true
  · rintro s1 ⟨-, hcs, -⟩
    exact absurd (t2.symm.trans hcs.1) Bool.false_ne_true
  · rintro s1 ⟨hm, hcs, hpc1⟩
    obtain ⟨l1, -⟩ := of_decide_eq_true (t3.symm.trans hcs.1)
    refine go (.inl rfl) (by simp) dv2 l1 hm z1 r1 ?_ hpc1
    show UnOp.apply .trunc .W32 (reg st.data .rsi) = _
    rw [W.rsi]
    exact ProverAsm.Commit.X64.Absorb.trunc32_apply l1
  · rintro s1 ⟨hm, -, hpc1⟩
    exact go (.inr rfl) (by simp) dv1 hn hm z2 r2 W.rsi hpc1

/-- **The address of the block's first row**, as the code computes it: the block `bl` has its first row at the window's
word `(t + B * bl - fr) * n`. -/
theorem dstP_eval {d : MachineData} {w : BitVec 64} {t B bl fr : Nat}
    (base : WordAt d0 (b + BitVec.ofNat 64 24) 8 w.toNat) (width : WordAt d0 (b + BitVec.ofNat 64 40) 8 n)
    (first : WordAt d0 (b + BitVec.ofNat 64 48) 8 fr) (task : WordAt d0 (b + BitVec.ofNat 64 64) 8 t)
    (block : WordAt d0 (b + BitVec.ofNat 64 88) 8 bl) (start : fr ≤ t + B * bl)
    (hd : ∀ q, d.dmem.get? q = d0.get? q) (h13 : reg d .r13 = BitVec.ofNat 64 B) :
    dstP.eval (envU b pass d) = w + BitVec.ofNat 64 (8 * ((t + B * bl - fr) * n)) := by
  have load : ∀ {o v : Nat}, WordAt d0 (b + BitVec.ofNat 64 o) 8 v → (envU b pass d).load 0 o 8 = BitVec.ofNat 64 v :=
    fun h => (envU_load hd).1 h
  show BinOp.apply .add .W64 ((envU b pass d).load 0 24 8) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64
    ((envU b pass d).load 0 40 8) (BinOp.apply .sub .W64 (BinOp.apply .add .W64 ((envU b pass d).load 0 64 8)
      (BinOp.apply .mul .W64 (reg d .r13) ((envU b pass d).load 0 88 8))) ((envU b pass d).load 0 48 8)))
        (BitVec.ofNat 64 8)) = _
  rw [load base, load width, load task, load block, load first, h13,
    ProverX64V3Clmul.Ntt.GatheredRun.mul_apply, ProverX64V3Clmul.Trace.add_apply (BitVec.ofNat 64 t),
    ← BitVec.ofNat_add, ProverX64V3Clmul.Ntt.GatheredRun.sub_ofNat start,
    ProverX64V3Clmul.Ntt.GatheredRun.mul_apply, ProverX64V3Clmul.Ntt.GatheredRun.mul_apply,
    ProverX64V3Clmul.Trace.add_apply, ProverX64V3Clmul.Trace.ofNat_toNat', Nat.mul_comm n, Nat.mul_comm _ 8]

/-- **From the second division to the copy's first row.** -/
theorem plain_enter (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (C : PlainOutCode c)
    (E : SpreadEnv d0 x s b R n I S Stk Rd Wr)
    (P : PlainPre c d0 b pass s v12 R n Stk Rd) (hR : 0 < R) {i : Nat} (hi : i ∈ [c.b64, c.b32])
    (hpc : st.pc = Host.addrOf (k + (i + 1))) (hp : WordAt d0 (b + BitVec.ofNat 64 32) 8 pass.toNat)
    (W : PWay c d0 b n I v13 st.data)
    (hx : c.dst.eval (envU b pass st.data) = x) (hdi : reg st.data .rdi = BitVec.ofNat 64 (n * R))
    (h14 : reg st.data c.rP = BitVec.ofNat 64 n)
    (hdx : reg st.data .rdx = 0#64) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s1 => s1.pc = Host.addrOf (k + c.head) ∧
      PRow c d0 x s b v12 R n I S 0 s1.data) st := by
  obtain ⟨S0, S1, hw, hs, hr⟩ := C.enter i hi
  obtain ⟨gs, gw, gm⟩ := slots_get hs
  simp only [plainRegs, regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at hr
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hr
  obtain ⟨hnR, hn⟩ := group_lt P hR
  have hn0 := E.pos
  have h2 := E.high
  have hwf := envU_wf E P W.mem
  obtain ⟨hRd, hWr⟩ := envU_acc (d := st.data) E P
  have hb0 : (envU b pass st.data).regions[0]? = some (b, 520) := rfl
  have hleft : leftO.eval (envU b pass st.data) = BitVec.ofNat 64 n := by
    show BinOp.apply .sub .W64 (reg st.data .rsi) (reg st.data .rdx) = _
    rw [W.rsi, hdx]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.sub_zero _
  have t1 : (cAtMostO (.reg c.rP) leftO).eval (envU b pass st.data) = true := by
    have e : (cAtMostO (.reg c.rP) leftO).eval (envU b pass st.data) = ((low .W64 (reg st.data c.rP)).ult
      (low .W64 (leftO.eval (envU b pass st.data))) || low .W64 (reg st.data c.rP) ==
        low .W64 (leftO.eval (envU b pass st.data))) := rfl
    rw [e, h14, hleft, beq_self_eq_true, Bool.or_true]
  refine walk_thenAcc hk hw hwf ⟨trivial, trivial, trivial⟩ hRd hWr hpc (envU_match hp W.mem W.rsp) ⟨?_, ?_, trivial⟩
  · rintro s1 ⟨hm, -, hpc1⟩
    have hm : Match (envU b pass st.data) S0 s1.data := hm
    have four : ∀ u, u = (96, BitVec.ofNat 64 n) ∨ u = (120, BitVec.ofNat 64 (8 * n)) ∨
        u = (136, BitVec.ofNat 64 (8 * I)) ∨ u = (128, BitVec.ofNat 64 n) →
        WordAt s1.data.dmem (b + BitVec.ofNat 64 u.1) 8 u.2.toNat := by
      rintro u (rfl | rfl | rfl | rfl)
      · exact wrote_word hm hb0 (show 96 + 8 ≤ 520 by decide) (gs (96, leftO) (by simp [plainSlots])) hleft
      · refine wrote_word hm hb0 (show 120 + 8 ≤ 520 by decide)
          (gs (120, .bin .mul .W64 (.reg .rsi) (.lit 8)) (by simp [plainSlots])) ?_
        show BinOp.apply .mul .W64 (reg st.data .rsi) (BitVec.ofNat 64 8) = _
        rw [W.rsi, ProverX64V3Clmul.Ntt.GatheredRun.mul_apply, Nat.mul_comm]
      · refine wrote_word hm hb0 (show 136 + 8 ≤ 520 by decide)
          (gs (136, .bin .shl .W64 (.reg c.rI) (.lit 3)) (by simp [plainSlots])) ?_
        show BinOp.apply .shl .W64 (reg st.data c.rI) (BitVec.ofNat 64 3) = _
        rw [W.rI, shl3_apply, Nat.mul_comm]
      · exact wrote_word hm hb0 (show 128 + 8 ≤ 520 by decide) (gs (128, .reg .rsi) (by simp [plainSlots])) W.rsi
    refine .done _ ⟨hpc1, hm.regs .rsp _ g1, (hm.regs _ _ g2).trans ?_, (hm.regs .r13 _ g6).trans ?_,
      (hm.regs .rdi _ g3).trans hdi, (hm.regs _ _ g4).trans h14, (hm.regs .r15 _ g5).trans ?_, hm.df.trans W.df,
      fun u hu => ?_, fun _ h => absurd h (Nat.not_lt_zero _), fun p hp => ?_, fun p hp => hm.kept_ro hwf p ?_⟩
    · rw [hx]
      unfold outRow
      rw [Nat.zero_mul, Nat.mul_zero]
      exact (BitVec.add_zero _).symm
    · rw [Nat.zero_mul]
      exact (((envU_load W.mem).1 P.group).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)).trans (BitVec.add_zero s).symm
    · show BinOp.apply .mul .W64 (reg st.data c.rP) (BitVec.ofNat 64 8) = _
      rw [h14, ProverX64V3Clmul.Ntt.GatheredRun.mul_apply, Nat.mul_comm]
    · unfold plainWords at hu
      rcases List.mem_append.mp hu with hu | hu
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        exact four u hu
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
        obtain ⟨h1, h2'⟩ := C.slots e he
        refine (P.saved e he).of_agree fun j hj => ?_
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        refine (keep_byte hm hb0 gm (by omega) ?_).trans (W.mem _)
        simp only [plainSlots, List.map_cons, List.map_nil, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
        rintro ab (rfl | rfl | rfl | rfl) <;> simp only <;> omega
    · refine Eq.trans ?_ (W.mem p)
      have hp : ¬ CopyMem b S p := fun h => hp (.inr h)
      by_cases hin : InRange b 520 p
      · rw [← BarFix.at_off b p] at hp ⊢
        have hlt : (p - b).toNat < 520 := hin
        refine keep_byte hm hb0 gm hin ?_
        simp only [plainSlots, List.map_cons, List.map_nil, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
        rintro ab (rfl | rfl | rfl | rfl) h'
        · exact hp (.inr ⟨96, by decide, (frame_iff h2 hlt (by decide) (by decide)).mpr h'⟩)
        · exact hp (.inr ⟨120, by decide, (frame_iff h2 hlt (by decide) (by decide)).mpr h'⟩)
        · exact hp (.inr ⟨136, by decide, (frame_iff h2 hlt (by decide) (by decide)).mpr h'⟩)
        · exact hp (.inr ⟨128, by decide, (frame_iff h2 hlt (by decide) (by decide)).mpr h'⟩)
      · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf gw fun r hr a m hb hin' => ?_
        obtain rfl := List.mem_singleton.mp hr
        rw [hb0] at hb
        cases hb
        exact hin hin'
    · show (st.data.dmem.get? p).isSome
      rw [W.mem p]
      exact hp
  · rintro s1 ⟨-, hcs, -⟩
    exact absurd (hcs.1.symm.trans t1) Bool.false_ne_true

/-- **A copy with `memcpy`**, from its start (635 or 654) to the end of the block. -/
theorem plain_out (hS : rt.budget ≤ S) (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (C : PlainOutCode c)
    (E : SpreadEnv st.data.dmem x s b R n I S Stk Rd Wr)
    (P : PlainPre c st.data.dmem b pass s v12 R n Stk Rd) (hR : 0 < R)
    (hpc : st.pc = Host.addrOf (k + c.start)) (hm0 : Match (envU b pass st.data) c.st0 st.data)
    (hI : reg st.data c.rI = BitVec.ofNat 64 I) (h13 : reg st.data .r13 = v13)
    (hdf : st.data.df = false) (hp : WordAt st.data.dmem (b + BitVec.ofNat 64 32) 8 pass.toNat)
    (hx : ∀ d : MachineData, (∀ q, d.dmem.get? q = st.data.dmem.get? q) → reg d .r13 = v13 →
      c.dst.eval (envU b pass d) = x) :
    Eventually (RunStepIn Host.exe rt.loose Rd Wr) (PlainEnd c k st.data.dmem x s b v12 R n I S) st := by
  refine (toRun (plain_first hk C E P hR hpc hm0 hI h13 hdf)).bindR fun s1 ⟨i, hi, hpc1, W, hcx, hdx⟩ => ?_
  refine (toRun (plain_second hk C E P hR hi hpc1 hp W hcx hdx)).bindR fun s2 ⟨j, hj, hpc2, W2, hdi, h14, hdx2⟩ => ?_
  refine (toRun (plain_enter hk C E P hR hj hpc2 hp W2 (hx _ W2.mem W2.r13) hdi h14 hdx2)).bindR fun s3 ⟨hpc3, A⟩ => ?_
  exact plain_rows hS hk C E (R - 1) 0 s3 (by omega) hpc3 A

end

end

#guard_axioms plain_out

end ProverX64V3Clmul.Ntt.GatheredRun
