module

public import ProverAsm.Contract.Prove.HoldWarm
import ProverAsm.Heavy

/-!
# The pool's memory in the warm set

`warm_pool`: the memory that the pool's threads use is in the warm set, at each memory where the set is held.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Contract.Layout (PoolAtStart)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64

@[expose] public section

section
variable {cold : Option Nat}
variable [Kraken.Labels] {H : HoldSet} {E : BitVec 64 → Prop} {S : Nat} {σ σ' : RtState} {m : MachineData}
  {d : DataMem}

variable {σ1 : RtState} {tb pool wp cell : BitVec 64} {T : Nat} {sc : Scratches} {d1 : DataMem} {q : BitVec 64}

/-- **The pool's memory and its threads' records are held**, read in the memory `d1` where the set is held. -/
theorem warm_pool (hP : PoolAtStart cold σ T pool wp cell sc d)
    (h : ProverAsm.Runtime.Held (warmHold σ tb T pool wp sc d) σ1 d1)
    (hq : PoolMem pool wp T d1 q ∨ ∃ i, 0 < i ∧ i < T ∧ InRange (σ1.thr i) threadBytes q) :
    (warmHold σ tb T pool wp sc d).F q := by
  rcases hq with ⟨hT, hq⟩ | ⟨i, h0, hi, hq⟩
  · obtain ⟨h1, h2, h3, -⟩ := hP.live hT
    have hwp : ∀ i < T, ∀ j < workerBytes, d1.get? (wp + BitVec.ofNat 64 (workerBytes * i + j)) =
        d.get? (wp + BitVec.ofNat 64 (workerBytes * i + j)) := fun i hi j hj ↦
      h.same _ (.inr (.inr ⟨_, h2, .inl ⟨hT, .inr (.inl rfl)⟩, inRange_offset (by
        have := Nat.mul_le_mul_left workerBytes (show i + 1 ≤ T from hi)
        rw [Nat.mul_succ] at this
        show workerBytes * i + j < workerBytes * T
        omega)⟩))
    rcases hq with hq | hq | ⟨i, hi, ho, hq⟩
    · exact .inr (.inr ⟨_, h1, .inl ⟨hT, .inl rfl⟩, hq⟩)
    · exact .inr (.inr ⟨_, h2, .inl ⟨hT, .inr (.inl rfl)⟩, hq⟩)
    · have ho' : WordAt d (wp + BitVec.ofNat 64 (workerBytes * i + workerOnce)) 4 0 := ho.of_agree fun j hj ↦ by
        rw [ProverAsm.Runtime.add_ofNat_add, Nat.add_assoc]
        exact (hwp i hi _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (by decide))).symm
      have hw : wordOf d1 (wp + BitVec.ofNat 64 (workerBytes * i)) 8 =
          wordOf d (wp + BitVec.ofNat 64 (workerBytes * i)) 8 :=
        ProverAsm.Runtime.wordOf_congr fun j hj ↦ by
          rw [ProverAsm.Runtime.add_ofNat_add]
          exact hwp i hi j (Nat.lt_of_lt_of_le hj (by decide))
      rw [hw] at hq
      exact .inr (.inr ⟨_, (h3 i hi ho').1, .inl ⟨hT, .inr (.inr (.inl ⟨i, hi, ho', rfl⟩))⟩, inRange_parker hq⟩)
  · have hT : 2 ≤ T := by omega
    obtain ⟨-, -, -, h4⟩ := hP.live hT
    rw [h.threads.2] at hq
    exact .inr (.inr ⟨_, (h4 i h0 hi).1, .inl ⟨hT, .inr (.inr (.inr ⟨i, h0, hi, rfl⟩))⟩, hq⟩)

end

end

#guard_axioms warm_pool

end ProverAsm.Contract.Prove.EntryImage
