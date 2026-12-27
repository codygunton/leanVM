module

public import ProverAsm.Commit.X64.Keep.BlockSegs
public import ProverAsm.Commit.X64.Keep.SegCont

/-!
# A block's steps with the flags' publication apart, cut into segments

The published model (`pSteps`) puts the flags' allocation `pstep` before each task's `131` steps. A block's cut is
then the segment `[pstep]` and, after it, the segments of `mSegs` with no change.

- `pSplit`, `mBl0`, `pFlat`: the fields `split`, `bl0` and `flat` of `SinkCodeSteps` for this cut (`pFields` has the
  three). The state at a block's start is still `mBl`: it does not speak of the steps.
- `pSegs_zero`, `pSegs_succ`, `pSegs_length`: segment `0` is `[pstep]`, segment `j + 1` is the old segment `j`, and
  there is one segment more, so `67` (`pSegs_length_eq`).
- `pSegs_zero_warm`, `samePRep_seg0`: with the flags allocated, in the model or in the machine's memory, segment `0`
  does not change the model's state. A warm call is thus at boundary `0` and at boundary `1` in one machine state.
- `seg0_warm`: the field `seg` permits this. Its `Eventually` can end before the first step, so a warm call goes from
  boundary `0` to boundary `1` with no machine step, for all boundaries `At` that hold of its state at `1`.

Not here: the boundaries `At`, and the cold call's segment `0`, which ends after its `Once::call` (`claim_pstep_read`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-! ## The cut -/

section
variable (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (Arena : BitVec 64 → Prop)
  (fa : DataMem → BitVec 64) (first0 : Nat)

/-- Block `i`'s steps of claim `c`: the flags' allocation, then the `131` steps of task `first0 + i`. -/
noncomputable def pBsteps (c : Claim) (i : Nat) : List (DataMem × MLoc → DataMem × MLoc) :=
  pstep cx p Arena fa (first0 + i) :: mBsteps (cstep cx p base uptr N cut Arena fa) first0 c i

/-- Block `i`'s segments of claim `c`: the flags' allocation, then the segments of `mSegs`. -/
noncomputable def pSegs (c : Claim) (i : Nat) : List (List (DataMem × MLoc → DataMem × MLoc)) :=
  [pstep cx p Arena fa (first0 + i)] :: mSegs (cstep cx p base uptr N cut Arena fa) first0 c i

/-- `SinkCodeSteps.split`. -/
theorem pSplit (c : Claim) :
    pSteps cx p base uptr N cut Arena fa first0 c =
      (List.range' c.start (c.stop - c.start)).flatMap (pBsteps cx p base uptr N cut Arena fa first0 c) :=
  rfl

/-- `SinkCodeSteps.flat`. -/
theorem pFlat (c : Claim) (i : Nat) :
    (pSegs cx p base uptr N cut Arena fa first0 c i).flatten = pBsteps cx p base uptr N cut Arena fa first0 c i := by
  unfold pSegs pBsteps
  rw [List.flatten_cons, mFlat, List.singleton_append]

/-- **The fields `split`, `bl0` and `flat` of `SinkCodeSteps`** for the published steps, with the block starts `mBl`. -/
theorem pFields :
    (∀ c, pSteps cx p base uptr N cut Arena fa first0 c =
      (List.range' c.start (c.stop - c.start)).flatMap (pBsteps cx p base uptr N cut Arena fa first0 c)) ∧
    (∀ c, mBl first0 c c.start (MerkleInst.l0 c)) ∧
    ∀ c i, (pSegs cx p base uptr N cut Arena fa first0 c i).flatten =
      pBsteps cx p base uptr N cut Arena fa first0 c i :=
  ⟨pSplit cx p base uptr N cut Arena fa first0, mBl0 first0, pFlat cx p base uptr N cut Arena fa first0⟩

/-! ## The numbering -/

/-- Segment `0` is the flags' allocation. -/
theorem pSegs_zero (c : Claim) (i : Nat) :
    (pSegs cx p base uptr N cut Arena fa first0 c i).getD 0 [] = [pstep cx p Arena fa (first0 + i)] := by
  unfold pSegs
  exact List.getD_cons_zero

/-- Segment `j + 1` is segment `j` of `mSegs`. -/
theorem pSegs_succ (c : Claim) (i j : Nat) :
    (pSegs cx p base uptr N cut Arena fa first0 c i).getD (j + 1) [] =
      (mSegs (cstep cx p base uptr N cut Arena fa) first0 c i).getD j [] := by
  unfold pSegs
  exact List.getD_cons_succ

/-- There is one segment more than in `mSegs`. -/
theorem pSegs_length (c : Claim) (i : Nat) :
    (pSegs cx p base uptr N cut Arena fa first0 c i).length =
      (mSegs (cstep cx p base uptr N cut Arena fa) first0 c i).length + 1 := by
  unfold pSegs
  exact List.length_cons

/-- `67` segments. -/
theorem pSegs_length_eq (c : Claim) (i : Nat) :
    (pSegs cx p base uptr N cut Arena fa first0 c i).length = 67 := by
  have h : (mSegs (cstep cx p base uptr N cut Arena fa) first0 c i).length = 66 := blockSegs_length _
  have e := pSegs_length cx p base uptr N cut Arena fa first0 c i
  omega

/-- The run of segment `0`, on the state of all claims, is the allocation's one step. -/
theorem pSegs_zero_run (c : Claim) (i : Nat) (s : DataMem × (Claim → MLoc)) :
    runSteps (((pSegs cx p base uptr N cut Arena fa first0 c i).getD 0 []).map (liftStep c)) s =
      liftStep c (pstep cx p Arena fa (first0 + i)) s := by
  simp only [pSegs_zero, List.map_cons, List.map_nil, runSteps]

end

/-! ## The first boundary of a warm call -/

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {f0 wt : Nat} {J : BitVec 64 → Prop}
  {s : DataMem × (Claim → MLoc)}

/-- **With the flags allocated in the model, the run of segment `0` is the identity.** -/
theorem pSegs_zero_warm (ho : OnceDone p s.1) (fa : DataMem → BitVec 64) (first0 : Nat) (c : Claim) (i : Nat) :
    runSteps (((pSegs cx p base uptr N cut Arena fa first0 c i).getD 0 []).map (liftStep c)) s = s := by
  rw [pSegs_zero_run]
  refine liftStep_self ?_
  unfold pstep preClaim; dsimp only; rw [ite_eq_left ho, ite_self]

/-- **With the flags allocated in the machine's memory `M`, the run of segment `0` is the identity** on each model state
that `M` represents: `M` represents the state before the segment and the state after it, which are one state. -/
theorem samePRep_seg0 {M : DataMem} (hJ : ∀ i < mbBytes, J (p + BitVec.ofNat 64 i))
    (h : samePRep cx p base units uptr N cut lh tabs Arena Free f0 wt J (merkleHeap p) M s) (ho : OnceDone p M)
    (fa : DataMem → BitVec 64) (first0 : Nat) (c : Claim) (i : Nat) :
    runSteps (((pSegs cx p base uptr N cut Arena fa first0 c i).getD 0 []).map (liftStep c)) s = s :=
  (pSegs_zero_run cx p base uptr N cut Arena fa first0 c i s).trans (samePRep_warm (J := J) hJ h ho fa c (first0 + i))

/-- **A warm call passes from boundary `0` to boundary `1` with no machine step**: the conclusion of
`SinkCodeSteps.seg` at `b = 0`, for any boundaries `At` of the call, from the flags allocated in the machine's memory
and `At 1` of the same machine state and model state. -/
theorem seg0_warm [Kraken.Labels] {exe : Executable} {rt : Runtime} {Rd Wr : BitVec 64 → Prop}
    {L : DataMem → List (BitVec 64 × Nat)} {At : Nat → MachineState → DataMem × (Claim → MLoc) → Prop}
    {st : MachineState} (hJ : ∀ i < mbBytes, J (p + BitVec.ofNat 64 i))
    (h : samePRep cx p base units uptr N cut lh tabs Arena Free f0 wt J (merkleHeap p) st.data.dmem s)
    (ho : OnceDone p st.data.dmem) (hAt : At 1 st s) (fa : DataMem → BitVec 64) (first0 : Nat) (c : Claim) (i : Nat) :
    let segs := pSegs cx p base uptr N cut Arena fa first0 c i
    let s' := runSteps ((segs.getD 0 []).map (liftStep c)) s
    Eventually (SegStepIn exe rt Rd Wr)
      (fun st₁ ↦ AtStop st₁ ∨
        (0 + 1 < segs.length ∧ AtomicAt exe (L st₁.data.dmem) st₁ ∧ step1 exe st₁ (At (0 + 1) · s')) ∨
        At (0 + 1) st₁ s') st := by
  intro segs s'
  have e : s' = s := samePRep_seg0 (J := J) hJ h ho fa first0 c i
  rw [e]
  exact .done _ (.inr (.inr hAt))

end

end

#guard_axioms pSplit
#guard_axioms pFlat
#guard_axioms pFields
#guard_axioms pSegs_succ
#guard_axioms pSegs_length_eq
#guard_axioms pSegs_zero_warm
#guard_axioms samePRep_seg0
#guard_axioms seg0_warm

end ProverAsm.Commit.X64.Keep
