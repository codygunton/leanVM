module

public import ProverX64V3Clmul.Runtime.RealRun.Regions
public import ProverX64V3Clmul.Runtime.RealRun.Rt
public import ProverAsm.Runtime.Fragment

/-!
# Checks of a block of the allocator's trace at a stop

The live blocks are the trace's (`heap.live`, `Stop.σ`): a block's size is the one the trace gives its address
(`liveSizeOf`).

- `liveBlockB` (`liveBlock_of`): `(p, n) ∈ σ.live`, `Mapped d p n`, `NoWrap p n`, no byte the scratch stack's (`scratchRet`).
- `freeArgB` (`freeArg_of`): `free(p)`'s argument, `p = 0` or such a block, `n` its traced size.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.X64

@[expose] public section

/-- The traced size of the live block at `p`. -/
def liveSizeOf (s : Stop) (p : BitVec 64) : Option Nat := (((s.liveBV).getD []).find? (·.1 == p)).map (·.2)

/-- **The block `(p, n)`** is live, data memory, not wrapping, off the `S` bytes of scratch stack and its return address. -/
def liveBlockB (R : Rec) (s : Stop) (S : Nat) (p : BitVec 64) (n : Nat) : Bool :=
  decide ((p, n) ∈ (s.σ R).live) && mappedAtB s p n && decide (n < 2 ^ 64) && stackB s S && offStackRangeB s S p n

/-- `free(p)`'s argument: `p = 0` or a live block, `n` its traced size. -/
def freeArgB (R : Rec) (s : Stop) (S : Nat) (p : BitVec 64) : Bool :=
  p == 0 || match liveSizeOf s p with
    | some n => liveBlockB R s S p n
    | none => false

end

public section

theorem liveBlock_of {R : Rec} {s : Stop} {S : Nat} {p : BitVec 64} {n : Nat} (h : liveBlockB R s S p n = true) :
    (p, n) ∈ (s.σ R).live ∧ Mapped s.data.dmem p n ∧ NoWrap p n ∧
      ∀ i < n, ¬ ProverAsm.Runtime.scratchRet s.data S (p + BitVec.ofNat 64 i) := by
  simp only [liveBlockB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hl, hm⟩, hn⟩, hs⟩, ho⟩ := h
  have ho' := offStackRange_of ho
  exact ⟨hl, mappedAt_of hm, ho'.1, fun i hi ↦
    ProverAsm.Runtime.Fragment.not_scratchRet_of_offStack (stack_of hs) ho' (inRange_add hn hi)⟩

/-- **`freeArgB` gives `free(p)`'s argument clause**, of the traced size. -/
theorem freeArg_of {R : Rec} {s : Stop} {S : Nat} {p : BitVec 64} (h : freeArgB R s S p = true) :
    p = 0 ∨ ((p, (liveSizeOf s p).getD 0) ∈ (s.σ R).live ∧ Mapped s.data.dmem p ((liveSizeOf s p).getD 0) ∧
      NoWrap p ((liveSizeOf s p).getD 0) ∧
      ∀ i < (liveSizeOf s p).getD 0, ¬ ProverAsm.Runtime.scratchRet s.data S (p + BitVec.ofNat 64 i)) := by
  unfold freeArgB at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  refine h.imp id fun h ↦ ?_
  revert h
  cases liveSizeOf s p with
  | none => intro h; exact absurd h Bool.false_ne_true
  | some n => intro h; exact liveBlock_of h

end

end ProverX64V3Clmul.Runtime.RealRun
