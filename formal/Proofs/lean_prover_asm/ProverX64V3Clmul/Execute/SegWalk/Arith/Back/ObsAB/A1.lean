module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Vals

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: `written(a)`, first own range

`observe(aa)` from 6275 (`E1`, `a` in the first own range): its page's bound, the page table's
slot (`PA1`), the cell (`CA1`), then `J` (7620) with the machine `observe` leaves and `a`'s
state code in ghost 64 (`QJ`), or the bounds panic.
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

/-- **At `J`** (7620): `a` observed, `a`'s state code in ghost 64's low byte. -/
def QJ [Kraken.Labels] (r : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac (r.s.observe r.aa).2 d ∧
    (g 64).toNat % 256 = stateCode (r.s.observe r.aa).1.state

/-- `written(a)`'s end: at `J`, or a stop entry. -/
def TA [Host] (k : Nat) (r : PC) (st : MachineState) : Prop :=
  (∃ g, AtP k r J (QJ r) g st) ∨ AtStop st

/-- At `E1` (6275): `a` in the first own range. -/
def QE1 [Kraken.Labels] (r : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac r.s d ∧ inRange r.s.seg.own.1 r.aa = true

/-- At `PA1` (6280): `a` own, its page in range, region 2 the page table's slot. -/
def QPA1 [Kraken.Labels] (r : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac r.s d ∧ r.s.own r.aa = true ∧ r.aa / 65536 < r.c.n ∧
    g 60 = r.c.pgt + BitVec.ofNat 64 (8 * (r.aa / 65536))

/-- At `CA1` (6283): `a` own, its page in range, region 2 the cell. -/
def QCA1 [Kraken.Labels] (r : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac r.s d ∧ r.s.own r.aa = true ∧ r.aa / 65536 < r.c.n ∧
    g 63 = cellAddr r.c.pg r.aa

end

public section

variable [Host] {k : Nat} {r : PC} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
theorem stateCode_lt (x : CellState) : stateCode x < 256 := by cases x <;> decide

omit [Host] in
theorem no_alias {B : Cut2} {P : Sym × Nat × Int → Prop} (h : B.aliases = []) :
    ∀ q ∈ B.aliases, P q := by
  rw [h]; intro q hq; cases hq

omit [Host] in
/-- A slot's own cell, through `slot`. -/
theorem slot_own_fst {s : SegMem GPow} {c : Nat} (h : s.own c = true) :
    (s.slot c).1 = s.mem.cells c := by rw [slot_own_eq h]

/-- **A leaf at `J`** (7620) from a cut over the frame, the segment and `more`, ghost 64 the
value `v`: `MulMid` at `observe(aa)`'s machine and the code's low byte, given the leaf's RSP,
direction flag and registers. -/
theorem to_J {A : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop} {more : List (Nat × Nat)}
    (hA : AtP k r A Q g st) (hAk : CutOk A more) (hg : r.Gh g) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) (hpc : st1.pc = Host.addrOf (k + 7620))
    {v : Sym} (hok : edgeOk2 [(64, v)] A J 2 S A.dirty = true)
    (hQ : rspOf st1.data = r.c.R → st1.data.df = st.data.df →
      reg st1.data .r12 = reg st.data .r12 → reg st1.data .rbp = reg st.data .rbp →
      MulMid r.c r.aa r.ab r.ac (r.s.observe r.aa).2 st1.data ∧
        (v.eval (A.envAt k g st.data)).toNat % 256 = stateCode (r.s.observe r.aa).1.state) :
    TA k r st1 := by
  have hg' : r.Gh (gOf [(64, v)] (A.envAt k g st.data)) := gh_of hg ⟨rfl, rfl, rfl, rfl⟩
  refine .inl ⟨_, AtP.step (B := J) (σ := [(64, v)]) (p := 2) hA hm hpc hok hAk J_ok
    (fresh_le (by decide)) (no_alias rfl) hg' fun hr hdf h12 hbp ↦ ?_⟩
  obtain ⟨M, hc⟩ := hQ hr hdf h12 hbp
  exact ⟨hg', M, hc⟩

/-- **From `CA1`**: `a`'s cell's state decides; linked, the segment given up on. -/
theorem from_CA1 (hp : Placed code k) (P : r.Pre) (hA : AtP k r CA1 (QCA1 r) g st) :
    Eventually (step1 Host.exe) (TA k r) st := by
  obtain ⟨hg, M, hown, hpg, h63⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  obtain ⟨-, hcell, -⟩ := slot_own H hown hpg
  have hrs : CA1.rs = rsFS ++ cellR := rfl
  have hb2 : (CA1.envAt k g st.data).base 2 = cellAddr r.c.pg r.aa := (base2 hrs).trans h63
  have hst : (Sym.load 2 28 1).eval (CA1.envAt k g st.data) =
      BitVec.ofNat 64 (stateCode (r.s.slot r.aa).1.state) := Get.load_of hb2 hcell.state
  have hz := zext8_eval hst (stateCode_lt _)
  have hobs := observe_own (s := r.s) hown
  rw [← slot_own_fst hown] at hobs
  refine hA.walk hp wCA1 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · -- linked: given up on
    obtain ⟨hm, hc, hpc⟩ := hl
    have h0 : (SBool.cmp .eq .W8 (Sym.un (.zext .W8) .W32 (.load 2 28 1)) (.lit 1)).eval
        (CA1.envAt k g st.data) = true := hc.1
    rw [Get.st1b_eval hz] at h0
    have hlk : (r.s.slot r.aa).1.state = .linked := of_decide_eq_true h0
    simp only [hlk, ↓reduceIte] at hobs
    refine .done _ (to_J hA CA1_ok hg hm hpc ok_CA1_J0.1 fun hr hdf h12 hbp ↦ ⟨?_, ?_⟩)
    · rw [hobs]
      exact MulMid.abandon P.op M (leaf_kept' hA hm)
        ((flag_same hA hrs hg hm wr_ab.1.1).mono fun _ h ↦ .inr h)
        (flag_byte hrs hg hm wr_ab.1.2) hr (hdf.trans M.df) h12 hbp
    · rw [hobs, hlk]
      rw [mod256_low]
      show (low .W8 (BinOp.apply .merge .W8 _ (BitVec.ofNat 64 1))).toNat = 1
      rw [low8_merge]
      rfl
  · -- not linked: kept
    obtain ⟨hm, hc, hpc⟩ := hl
    have h0 : (SBool.cmp .eq .W8 (Sym.un (.zext .W8) .W32 (.load 2 28 1)) (.lit 1)).eval
        (CA1.envAt k g st.data) = false := hc.1
    rw [Get.st1b_eval hz] at h0
    have hlk : ¬ (r.s.slot r.aa).1.state = .linked := of_decide_eq_false h0
    simp only [hlk, ↓reduceIte] at hobs
    refine .done _ (to_J hA CA1_ok hg hm hpc ok_CA1_J1.1 fun hr hdf h12 hbp ↦ ⟨?_, ?_⟩)
    · rw [hobs]
      exact MulMid.frame P.op M (leaf_kept' hA hm) (fun p _ ↦ leaf_none hA hm wr_none.2.2.2.1 p)
        hr (hdf.trans M.df) h12 hbp
    · rw [hobs]
      rw [show (stS 2).eval (CA1.envAt k g st.data) = _ from hz,
        toNat_ofNat_lt (by have := stateCode_lt (r.s.slot r.aa).1.state; omega)]
      exact Nat.mod_eq_of_lt (stateCode_lt _)

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
