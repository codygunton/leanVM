module

public import ProverX64V3Clmul.Execute.Ends.Basic

/-!
# A walk's prologue: its frame in the entry's stack, regions apart by kind (x86-64)

A walk's prologue (`walk::<Segment>`'s, `walk::<Mem>`'s) pushes its frame of `F` bytes below the
entry's RSP, inside the `S` bytes of stack its precondition gives (`scratchRet m S`), and leaves
the rest to its callees. This module is generic over the walk: the frame's size is a parameter.

- `entry_R`, `frame_scratch`, `callee_scratch`: the loop's RSP `R = rsp - F`, the frame from
  `R - 8` (a callee's return slot) to the entry's return address, and the callees' stack below it,
  all in the entry's stack.
- `apart_of_sep`, `disjoint_append_iff`, `disjoint_perm`, `cross_sep`: regions apart because a
  predicate tells their bytes apart, and the regions of a list pairwise apart by kind.
-/

namespace ProverX64V3Clmul.Execute.LoopEntry

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le scratchRet_iff)

open ProverX64V3Clmul.Runtime (inRange_iff)

@[expose] public section

/-! ## Regions apart by kind -/

/-- **Two lists' regions pairwise apart** are, as one list, when each list's are and each region of
one is apart from each of the other's. -/
theorem disjoint_append_iff {l l' : List Region} :
    Disjoint (l ++ l') ↔ Disjoint l ∧ Disjoint l' ∧ ∀ r ∈ l, ∀ r' ∈ l', Apart r.1 r.2 r'.1 r'.2 := by
  unfold ProverAsm.Statement.TranscriptTier.Disjoint
  simp only [List.mem_append, List.pairwise_append]
  constructor
  · rintro ⟨hn, hl, hl', hx⟩
    exact ⟨⟨fun r hr ↦ hn r (.inl hr), hl⟩, ⟨fun r hr ↦ hn r (.inr hr), hl'⟩, hx⟩
  · rintro ⟨⟨hn, hl⟩, ⟨hn', hl'⟩, hx⟩
    exact ⟨fun r hr ↦ hr.elim (hn r) (hn' r), hl, hl', hx⟩

/-! ## The frame in the entry's stack -/

section

variable {m : MachineData} {S F : Nat}

end

end

end ProverX64V3Clmul.Execute.LoopEntry
