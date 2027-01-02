module

public import ProverAsm.Witness.Commit

/-!
# A codeword kept before its deep layers

`CodewordAt`'s second case holds of a state in which every layer is deep (`deep_start = start`): the encoder keeps one replica of the message, here two words for a codeword of four.
This is the smallest buffer that the case allows, `2 ^ (N - deep)` rows.
-/

@[expose] public section

namespace ProverAsm.Witness.KeptCodeword

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Parameters LeanVM.Protocol.KeccakHash XmssAsm.Witness ProverAsm.Witness.Commit

/-- The message: one lane of two words. -/
def msg : List K := [⟨3⟩, ⟨5⟩]

/-- The `Codeword` at `0x1000`: the tag `1`, the plan of `2 ^ 2` positions from layer `1`, all deep, one word a row, and the `Vec`; the message at `0x2000`. -/
def ents : List Ent :=
  [(0x1000, 72, [1, 2, 1, 1, 1, 0, 2, 0x2000, 2].flatMap fun n : Nat ↦ wordBytes n.toUInt64), (0x2000, 16, msg.flatMap K.toBytes)]

def dm : DataMem := storeAll {} ents

theorem hold (i : Nat) (h : i < ents.length) : HoldsAt dm ents[i].1 ents[i].2.2 :=
  holdsAt_storeAll ents {} (by decide +kernel) (by decide +kernel) _ (List.getElem_mem h)

theorem word (o n : Nat) (hn : n < 2 ^ 64) (ho : o + 8 ≤ 72) (h : ((ents[0].2.2.drop o).take 8) = wordBytes n.toUInt64) : UsizeAt dm (off 0x1000 o) n :=
  ⟨hn, h ▸ hold_sub (hold 0 (by decide)) o 8 ho⟩

/-- **The state, in the case of one replica.** -/
theorem codewordAt_replica : CodewordAt dm 0x1000 2 1 1 (fun _ ↦ msg.toArray) msg := by
  refine ⟨word 8 2 (by decide) (by decide) (by decide +kernel), word 16 1 (by decide) (by decide) (by decide +kernel), word 24 1 (by decide) (by decide) (by decide +kernel), 1, 0,
    word 32 1 (by decide) (by decide) (by decide +kernel), word 40 0 (by decide) (by decide) (by decide +kernel), le_refl _, by decide,
    .inr (.inl ⟨word 0 1 (by decide) (by decide) (by decide +kernel), 0x2000, msg,
      ⟨⟨2, word 48 2 (by decide) (by decide) (by decide +kernel), word 56 0x2000 (by decide) (by decide) (by decide +kernel), word 64 2 (by decide) (by decide) (by decide +kernel),
        by decide, by decide, by decide, by decide⟩, by unfold NoWrap; decide, hold 1 (by decide)⟩,
      by decide, ⟨1, by decide, by decide⟩, fun r hr l hl ↦ ?_⟩)⟩
  obtain rfl : l = 0 := by omega
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

end ProverAsm.Witness.KeptCodeword

#guard_axioms ProverAsm.Witness.KeptCodeword.codewordAt_replica
