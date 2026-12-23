module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.A4
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.X

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: `written(b)`, its own cell

`observe(ab)` on the machine `written(a)` left (`sA`), `a`'s state code in ghost 64 (`XJ`) and
at `64(%rsp)`: from `J` (7620) the own ranges' tests, the page table's slot (`PB1`, `PB2`), the
own cell (`CB1`) or `Segment::over` (`OB`); from `CB1` the exits.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (wordAt_lt toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Segments (SegMem inRange)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell CellState)

@[expose] public section

/-- At `PB1`, `PB2` (`b` own, its page in range, region 2 its slot), BL `0`. -/
def QPB [Kraken.Labels] (r : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac (sA r) d ∧ (sA r).own r.ab = true ∧ r.ab / 65536 < r.c.n ∧
    g 60 = r.c.pgt + BitVec.ofNat 64 (8 * (r.ab / 65536)) ∧ XJ r g

/-- At `CB1` (6283): `b` own, its page in range, region 2 the cell. -/
def QCB1 [Kraken.Labels] (r : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac (sA r) d ∧ (sA r).own r.ab = true ∧ r.ab / 65536 < r.c.n ∧
    g 63 = cellAddr r.c.pg r.ab ∧ XJ r g

end

public section

variable [Host] {k : Nat} {r : PC} {g : Nat → BitVec 64} {st st1 : MachineState}

omit [Host] in
theorem hasB_eq (r : PC) :
    hasB r.s r.aa r.ab = (((sA r).observe r.ab).1.state == .written) := rfl

omit [Host] in
theorem obsAB_eq (r : PC) : obsAB r.s r.aa r.ab = ((sA r).observe r.ab).2 := rfl

omit [Host] in
/-- **`a` written**, the code's test (`cmpb $2`). -/
theorem code2_eval [Kraken.Labels] {env : Env} (hX : (env.vars 64).toNat % 256 =
    stateCode (r.s.observe r.aa).1.state) :
    (SBool.cmp .eq .W8 (.un .trunc .W32 (.var 64)) (.lit 2)).eval env = hasA r.s r.aa := by
  have e : (low .W8 (UnOp.apply .trunc .W32 (env.vars 64))).toNat = (env.vars 64).toNat % 256 := by
    simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
    omega
  show (low .W8 (UnOp.apply .trunc .W32 (env.vars 64)) == low .W8 (BitVec.ofNat 64 2)) = _
  apply Bool.eq_iff_iff.2
  rw [beq_iff_eq, hasA_iff, ← stateCode_two, ← hX, ← e]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)

omit [Host] in
/-- A state byte's test for `2` (written). -/
theorem st2_eval [Kraken.Labels] {env : Env} {x : Sym} {st' : CellState}
    (hx : x.eval env = BitVec.ofNat 64 (stateCode st')) :
    (SBool.cmp .eq .W8 x (.lit 2)).eval env = decide (st' = .written) := by
  simp only [SBool.eval, Sym.eval, hx]
  cases st' <;> decide

omit [Host] in
/-- Two flags' bytes compared (`cmpb`): different exactly when the flags are. -/
theorem flags_ne_eval [Kraken.Labels] {env : Env} {y z : Sym} {c c' : SBool} :
    (SBool.not (.cmp .eq .W8 (.bin .merge .W8 y (.ite c (.lit 1) (.lit 0)))
      (.bin .merge .W8 z (.ite c' (.lit 1) (.lit 0))))).eval env = (c.eval env != c'.eval env) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply]
  show (!(low .W8 (BinOp.apply .merge .W8 _ _) == low .W8 (BinOp.apply .merge .W8 _ _))) = _
  rw [low8_merge, low8_merge]
  cases c.eval env <;> cases c'.eval env <;> decide

/-! ## The exits -/

/-- **A leaf at `XK`**, `a`'s and `b`'s written different: `KPre`. -/
theorem to_XK {A : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop} {more : List (Nat × Nat)}
    (hA : AtP k r A Q g st) (hAk : CutOk A more) (hg : r.Gh g) (hX : XJ r g) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data) (hpc : st1.pc = Host.addrOf (k + 7713))
    (hok : edgeOk2 [] A XK 2 S A.dirty = true)
    (hQ : rspOf st1.data = r.c.R → st1.data.df = st.data.df →
      reg st1.data .r12 = reg st.data .r12 → reg st1.data .rbp = reg st.data .rbp →
      reg st1.data .r15 = reg st.data .r15 →
      MulMid r.c r.aa r.ab r.ac (obsAB r.s r.aa r.ab) st1.data)
    (hne : hasA r.s r.aa ≠ hasB r.s r.aa r.ab) : Eventually (step1 Host.exe) (TX k r) st1 := by
  have hg' : r.Gh (gOf [] (A.envAt k g st.data)) := gh_of hg ⟨rfl, rfl, rfl, rfl⟩
  exact .done _ (exitK (AtP.step (B := XK) (σ := []) (p := 2) hA hm hpc hok hAk XK_ok
    (fresh_le (by decide)) (no_alias rfl) hg' fun hr hdf h12 hbp h15 ↦
      ⟨hg', hQ hr hdf h12 hbp h15, by unfold XJ; rw [gOf_var rfl]; exact hX⟩) hne)

/-- **A leaf at `XR`**, `a`'s and `b`'s written the same: `ReadsPre`. -/
theorem to_XR {A : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop} {more : List (Nat × Nat)}
    (hA : AtP k r A Q g st) (hAk : CutOk A more) (hg : r.Gh g) (hX : XJ r g) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data) (hpc : st1.pc = Host.addrOf (k + 8895))
    (hok : edgeOk2 [] A XR 2 S A.dirty = true)
    (hQ : rspOf st1.data = r.c.R → st1.data.df = st.data.df →
      reg st1.data .r12 = reg st.data .r12 → reg st1.data .rbp = reg st.data .rbp →
      reg st1.data .r15 = reg st.data .r15 →
      MulMid r.c r.aa r.ab r.ac (obsAB r.s r.aa r.ab) st1.data)
    (heq : hasA r.s r.aa = hasB r.s r.aa r.ab) : Eventually (step1 Host.exe) (TX k r) st1 := by
  have hg' : r.Gh (gOf [] (A.envAt k g st.data)) := gh_of hg ⟨rfl, rfl, rfl, rfl⟩
  exact .done _ (exitR (AtP.step (B := XR) (σ := []) (p := 2) hA hm hpc hok hAk XR_ok
    (fresh_le (by decide)) (no_alias rfl) hg' fun hr hdf h12 hbp h15 ↦
      ⟨hg', hQ hr hdf h12 hbp h15, by unfold XJ; rw [gOf_var rfl]; exact hX⟩) heq)

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
