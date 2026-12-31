module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.Kit

/-!
# The checks that the P and C12 rows share

Each check with the lemma that its `true` gives the premise.

- `ownedOffB` (`ownedOff_of`): `∀ p, InRange a n p → ¬ σ.own p ∧ ¬ scratchRet m S p`, for the chosen `σ`.
- `wordIn`: the word at `a`, as a `Nat` below `2^64`, to give a ghost its value (`wordFun_of`).
- `rspModB`, `rsp8B`: `RSP % 16 = 8`.
- `rtPreOf`: the premise `RtPre rt S σ m` of the row, for the stack `S` (the invariant is free).
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.X64
open ProverAsm.Statement.Commit.X64 (RegionsApart InRegions)

@[expose] public section

/-- The `n` bytes from `a`: none is the chosen runtime's, none is on the stack of `S` bytes or the return address. -/
def ownedOffB (R : Rec) (s : Stop) (S : Nat) (a : BitVec 64) (n : Nat) : Bool :=
  regionsApartB [(a, n)] (s.ownRanges R) && offStackB s S [(a, n)]

/-- The word of `n ≤ 8` bytes at `a` is below `2^64`: a pointer's value, as the ghost of the theorem. -/
def wordBelowB (s : Stop) (a : BitVec 64) (n : Nat) : Bool := decide (wordVal s a n < 2 ^ 64)

end

public section

theorem ownedOff_of {R : Rec} {s : Stop} {S : Nat} {a : BitVec 64} {n : Nat} (h : ownedOffB R s S a n = true) :
    ∀ p, InRange a n p → ¬ (s.σ R).own p ∧ ¬ scratchRet s.data S p := by
  simp only [ownedOffB, Bool.and_eq_true] at h
  intro p hp
  exact ⟨fun ho ↦ regionsApart_of h.1 p ⟨_, List.mem_singleton_self _, hp⟩ ho.1,
    offStack_of h.2 p ⟨_, List.mem_singleton_self _, hp⟩⟩

/-- The word of 8 bytes at `a` is the word of a pointer `f`, when `wordAtB` and `wordBelowB` hold. -/
theorem wordFun_of {s : Stop} {a : BitVec 64} (h : wordAtB s a 8 (wordVal s a 8) = true)
    (hb : wordBelowB s a 8 = true) : ∃ f : Int64, WordAt s.data.dmem a 8 f.toBitVec.toNat := by
  refine ⟨Int64.ofBitVec (BitVec.ofNat 64 (wordVal s a 8)), ?_⟩
  have : (Int64.ofBitVec (BitVec.ofNat 64 (wordVal s a 8))).toBitVec.toNat = wordVal s a 8 := by
    show (BitVec.ofNat 64 (wordVal s a 8)).toNat = _
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (of_decide_eq_true hb)
  rw [this]
  exact wordAt_of h

end

end ProverX64V3Clmul.Runtime.RealRun
