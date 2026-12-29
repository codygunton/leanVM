module

public import ProverAsm.Contract.Prove.HoldWarm
import ProverAsm.Heavy

/-!
# More held bytes, for one stage

`HoldSet.add` adds bytes to a held set: a caller's object that is in no heap block and that the code reads again later.
`HeldAt.add` starts it, `Held.drop` gives the first set back. The memory that the pool's threads use is in the warm set,
at each memory where the set is held (`warm_pool`).
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Contract.Layout (PoolAtStart BuildPreAt)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64

@[expose] public section

/-- `H` with the bytes `E` too, as in `d`. -/
def _root_.ProverAsm.Runtime.HoldSet.add (H : HoldSet) (E : BitVec 64 → Prop) (d : DataMem) : HoldSet :=
  { H with F := fun q ↦ H.F q ∨ E q, d₀ := d }

section
variable {cold : Option Nat}
variable [Kraken.Labels] {H : HoldSet} {E : BitVec 64 → Prop} {S : Nat} {σ σ' : RtState} {m : MachineData}
  {d : DataMem}

/-- **More bytes are held from here on**: data memory, none of the runtime's, in no live heap block, off the call's
stack and the GOT slots. -/
theorem _root_.ProverAsm.Runtime.HeldAt.add (h : HeldAt H S σ m) (hn : ∀ q, E q → ¬ InHole q)
    (hm : ∀ q, E q → (m.dmem.get? q).isSome) (ho : ∀ q, E q → ¬ σ.own q)
    (hl : ∀ q, E q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) (hs : ∀ q, E q → ¬ scratchRet m S q)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ E (gotAddr l + BitVec.ofNat 64 i)) : HeldAt (H.add E m.dmem) S σ m where
  same _ _ := rfl
  mapped q hq hx := by
    rcases hq with hq | hq
    · show (m.dmem.get? q).isSome
      rw [h.same q hq]
      exact h.mapped q hq hx
    · exact hm q hq
  hole q hq hx := by
    rcases hq with hq | hq
    · show (m.dmem.get? q).isNone
      rw [h.same q hq]
      exact h.hole q hq hx
    · exact absurd hx (hn q hq)
  own q hq hx := hq.elim (fun hq ↦ h.own q hq hx) (ho q)
  vis b hb hL i hi hq := hq.elim (h.vis b hb hL i hi) fun hq ↦ hl _ hq b hb (inRange_offset hi)
  hid b hb := ⟨(h.hid b hb).1, (h.hid b hb).2.1, fun i hi ↦
    ⟨.inl ((h.hid b hb).2.2 i hi).1, ((h.hid b hb).2.2 i hi).2⟩⟩
  disj := h.disj
  threads := h.threads
  stack q hq := hq.elim (h.stack q) (hs q)
  got l hl i hi hq := hq.elim (h.got l hl i hi) (hg l hl i hi)

omit [Kraken.Labels] in
/-- **The first set is still held** where the larger one is. -/
theorem _root_.ProverAsm.Runtime.Held.drop {d1 : DataMem} (h : ProverAsm.Runtime.Held (H.add E d) σ' d1)
    (h0 : ProverAsm.Runtime.Held H σ d) :
    ProverAsm.Runtime.Held H σ' d1 where
  same q hq := (h.same q (.inl hq)).trans (h0.same q hq)
  mapped := h0.mapped
  hole := h0.hole
  own q hq := h.own q (.inl hq)
  vis b hb hL i hi hq := h.vis b hb hL i hi (.inl hq)
  hid b hb := ⟨(h.hid b hb).1, h0.hid b hb |>.2⟩
  disj := h.disj
  threads := h.threads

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

#guard_axioms ProverAsm.Runtime.HeldAt.add
#guard_axioms warm_pool

end ProverAsm.Contract.Prove.EntryImage
