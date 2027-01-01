import ProverX64V3Clmul.Runtime.RealRun.Rows.C12_09Start
import ProverX64V3Clmul.Runtime.Threads.Start.Statement

/-!
# The row C12_09Start's box check gives `StartBoxApart`

`boxApartB` at `thread_start`'s entry gives `StartBoxApart` of the box, the closure's data, the pool, the name and its
length that the row reads from the stop (`boxOf`, `dpOf`, `poolOf`, `npOf`, `nlOf`).
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads.Start

/-- A region that `boxApartR` puts apart from the box, the box not wrapping, holds none of the box's bytes. -/
theorem not_in_box {b q : BitVec 64} {r : BitVec 64 × Nat} (hb : b.toNat + 24 ≤ 2 ^ 64)
    (h : boxApartR b r = true) (hq : InRange b 24 q) : ¬ InRange r.1 r.2 q := by
  obtain ⟨a, n⟩ := r
  simp only [boxApartR, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  unfold InRange at *
  bv_omega

variable [Kraken.Labels]

/-- `StartImage`'s bytes are in the regions of `startImageR`. -/
theorem startImage_mem {q : BitVec 64} (h : StartImage q) : ∃ r ∈ startImageR, InRange r.1 r.2 q := by
  unfold startImageR
  rcases h with ⟨l, hl, hq⟩ | ⟨l, hl, hq⟩ | hq | hq | ⟨l, hl, hq⟩ | hq
  · exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨l, hl, rfl⟩)))), hq⟩
  · exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨l, hl, rfl⟩)))), hq⟩
  · exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (.head _))), hq⟩
  · exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (.tail _ (.head _)))), hq⟩
  · exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨l, hl, rfl⟩)), hq⟩
  · exact ⟨_, List.mem_append_right _ (.head _), hq⟩

/-- **The row's box check gives `StartBoxApart`** at the stop. -/
theorem boxApart_of {s : Stop} (h : boxApartB s = true) :
    StartBoxApart (boxOf s) (dpOf s) (poolOf s) (npOf s) (nlOf s) := by
  simp only [boxApartB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hb, ho⟩ := h
  have hr : ∀ r ∈ [(dpOf s, 56), (poolOf s + BitVec.ofNat 64 poolWorkers, 16), (npOf s, min (nlOf s - 1) 15)] ++
      startImageR, ∀ q, InRange (boxOf s) 24 q → ¬ InRange r.1 r.2 q := fun r hm q hq ↦
    not_in_box hb (ho r hm) hq
  intro q hq
  exact ⟨hr _ (List.mem_append_left _ (.head _)) q hq, hr _ (List.mem_append_left _ (.tail _ (.head _))) q hq,
    hr _ (List.mem_append_left _ (.tail _ (.tail _ (.head _)))) q hq,
    fun hi ↦ let ⟨r, hm, hin⟩ := startImage_mem hi; hr r (List.mem_append_right _ hm) q hq hin⟩

end ProverX64V3Clmul.Runtime.RealRun.Rows
