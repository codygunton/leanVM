module

public import ProverX64V3Clmul.Execute.ExecOnce.MarkRun
public import ProverX64V3Clmul.Execute.ExecOnce.Inv2
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Hints
import ProverX64V3Clmul.Execute.ExecOnce.Glue2
import ProverX64V3Clmul.Execute.WalkMem.RowChunkProof
import ProverAsm.Heavy

/-!
# The lists that the hint map's loop left (x86-64)

`listsAt_events`: the events' slots (`EventsOk`) are the lists as the marks' loop takes them (`ListsAt`): list `i`'s
hints at `hintPtr`, their count, and its first hint's index. `listFirst_le`: the lists' hints are among all the hints.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (hintPtr hint_vec)

@[expose] public section

/-- List `i`'s number of hints. -/
def listLen (hs : List (Nat × List RHint)) (i : Nat) : Nat := (hs.getD i (0, [])).2.length

/-- List `i`'s first hint's index. -/
def listFirst (nc : Nat) (hs : List (Nat × List RHint)) (i : Nat) : Nat := (hmFold nc hs i).2.2

end

public section

variable [Kraken.Labels] {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64} {N : Nat}
  {R : BitVec 64 → Prop} {d : DataMem} {lp : BitVec 64}

omit [Kraken.Labels] in
/-- The first index of list `t` is the number of hints before it, at most all of them. -/
theorem listFirst_le {t : Nat} (ht : t < hs.length) :
    listFirst nc hs t + listLen hs t ≤ (hmFold nc hs hs.length).2.2 := by
  unfold listFirst listLen
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some, hmFold_k (Nat.le_of_lt ht),
    hmFold_k (Nat.le_refl _)]
  have e : hs.take hs.length = hs.take t ++ hs[t] :: hs.drop (t + 1) := by
    rw [List.take_length, ← List.drop_eq_getElem_cons ht, List.take_append_drop]
  rw [e, List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append]
  omega

/-- **The events' slots are the lists.** -/
theorem listsAt_events (hR : HintMapAt R c.m0.dmem c.prog hs ctrl N) (hk : (hmFold nc hs hs.length).2.2 < 2 ^ 64)
    (h : EventsOk c nc hs ctrl N d lp hs.length) :
    ListsAt d lp hs.length (hintPtr c ctrl N) (listLen hs) (listFirst nc hs) := by
  intro i hi
  obtain ⟨h1, h2, -⟩ := h i hi
  obtain ⟨-, -, -, -, ⟨v, hv, -⟩, -⟩ := hR.bkt i hi
  have hp := (hint_vec hR hi).1
  have hl : WordAt c.m0.dmem (bucketAt c ctrl N i + 8#64 + 16#64) 8 hs[i].2.length := hv.2.2.1
  -- Byte `j` of the slot is byte `16 + j` of the bucket.
  have key : ∀ {o v : Nat}, o + 8 ≤ 16 → WordAt c.m0.dmem (bucketAt c ctrl N i + BitVec.ofNat 64 (16 + o)) 8 v →
      WordAt d (lp + BitVec.ofNat 64 (32 * i + o)) 8 v := fun {o v} ho hw ↦ by
    have hag : ∀ j < 8, d.get? (lp + BitVec.ofNat 64 (32 * i + o) + BitVec.ofNat 64 j) =
        c.m0.dmem.get? (bucketAt c ctrl N i + BitVec.ofNat 64 (16 + o) + BitVec.ofNat 64 j) := fun j hj ↦ by
      have := h1 (o + j) (by omega)
      rwa [← Nat.add_assoc, ← Nat.add_assoc, BitVec.ofNat_add _ j, BitVec.ofNat_add _ j, ← BitVec.add_assoc,
        ← BitVec.add_assoc] at this
    exact WalkMem.WordAt.of_shift hw hag
  have e24 : bucketAt c ctrl N i + 8#64 + 16#64 = bucketAt c ctrl N i + BitVec.ofNat 64 (16 + 8) := by
    rw [BitVec.add_assoc]
    rfl
  refine ⟨key (o := 0) (by decide) hp, ?_, ?_⟩
  · have := key (o := 8) (by decide) (e24 ▸ hl)
    unfold listLen
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  · have hle := listFirst_le (nc := nc) hi
    unfold listFirst at hle ⊢
    rwa [Nat.mod_eq_of_lt (by omega)] at h2

#guard_axioms listFirst_le
#guard_axioms listsAt_events

end

end ProverX64V3Clmul.Execute.ExecOnce
