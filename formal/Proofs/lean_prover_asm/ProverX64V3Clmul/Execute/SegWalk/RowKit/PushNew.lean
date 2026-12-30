module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.PushE4

/-!
# An opcode handler's row (x86-64): one row pushed

`Push.rowNew`: from the piece's entry to the push's end, the rows' tables hold the old rows, their
bytes kept, and one new row, the last of table `t`, its fields the ones the entry gives (`RowNew`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome)

public section

/-- A row's address, from its chunk's header in another table. -/
theorem rowAt_prefix {x x' : RowTable} {t n : Nat} (hn : n / chunkRows < x.chunks.length)
    (h : x.chunks.map Prod.fst <+: x'.chunks.map Prod.fst) : rowAt x' t n = rowAt x t n := by
  have hn1 : n / chunkRows < (x.chunks.map Prod.fst).length := by simpa using hn
  have hn' : n / chunkRows < x'.chunks.length := by
    have := h.length_le
    simp only [List.length_map] at this
    omega
  rw [rowAt_eq hn, rowAt_eq hn']
  have := h.getElem hn1
  simp only [List.getElem_map] at this
  rw [this]

variable [Host] {r : DC}

namespace DC

variable {b : PB} {σc : RtState} {d : MachineData}

/-- The rows' bytes at the drain's end are the piece's entry's. -/
theorem BaseOk.rowByte (P : r.Loc) (hb : r.BaseOk b) :
    ∀ p, InRegions (rowBlocks r.c.rs) p → b.m1.dmem.get? p = r.m.dmem.get? p :=
  Arith.rowBytes_of_step hb.seg.step P.on.held P.on.rt.2.2.1 P.rows P.off fun _ h ↦ (RC.W_rows P h).2

/-- A byte of another table's block is kept by the push. -/
theorem Push.othByte (P : r.Loc) (hb : r.BaseOk b) {nb : List Region} (H : r.Push b σc nb d)
    {p : BitVec 64} (hp : InRegions r.oth p) : d.dmem.get? p = b.m1.dmem.get? p := by
  obtain ⟨y, hyo, hin⟩ := hp
  obtain ⟨RA, -⟩ := hb.rows P
  have hyr := oth_rows hyo
  have hnot : ¬ InRegions r.ob p := fun ⟨z, hz, hin'⟩ ↦
    not_inRange_of_apart' (RA.live y hyr).2.2 (RA.live z (mem_ob hz)).2.2
      ((List.pairwise_append.1 (oth_disj P).2).2.2 y hyo z hz) hin hin'
  refine H.frame.2.2.2.1 p fun hc ↦ ?_
  rcases hc with h | (h | h) | h | h
  · exact not_own_of_live (hb.on P).rt.2.2.1 (RA.live y hyr).1 hin h
  · rcases h with h | h
    · exact BaseOk.rb_not_scratch P hyr hin h
    · exact BaseOk.rb_not_frame P hyr hin h.1
  · exact hnot h
  · exact hnot h
  · exact not_isNone_of_isSome (mapped_byte (RA.live y hyr).2.1 hin) h

/-- A byte of an old row is none of the new row's slot. -/
theorem row_not_slot (P : r.Loc) {n i : Nat} (hn : n < r.nR) (hi : i < rowBytes r.t) :
    ¬ r.Slot (rowAt r.xT r.t n + BitVec.ofNat 64 i) := by
  rintro ⟨h0, hs⟩
  have RT := P.rows.tables r.t r.Tok.ht
  have hcnt : r.xT.count = r.nR := P.rows.counts r.t r.Tok.ht
  obtain ⟨hk, hmem, hin⟩ := row_in (t := r.t) RT (n := n) (by rw [hcnt]; exact hn)
  have hk' : r.nR / chunkRows < r.xT.chunks.length := by
    rw [RT.nChunks, hcnt]; unfold chunkRows at *; omega
  have hcap := RT.caps _ hk'
  have hne : r.xT.chunks[r.nR / chunkRows].1.cap ≠ 0 := fun h ↦ by rw [h] at hcap; cases hcap
  have hmem' : (r.xT.chunks[r.nR / chunkRows].1.ptr, rowBytes r.t * chunkRows) ∈
      r.xT.chunks[r.nR / chunkRows].1.block (rowBytes r.t) := by
    simp only [VecHdr.block, hne, ↓reduceIte, hcap, List.mem_singleton]
  have hnw := (P.rows.live _ (mem_ob (chunk_mem hk hmem))).2.2
  have hnw' := (P.rows.live _ (mem_ob (chunk_mem hk' hmem'))).2.2
  have hmod : r.nR % chunkRows < chunkRows := Nat.mod_lt _ (by decide)
  have hle : ∀ m < chunkRows, rowBytes r.t * m + rowBytes r.t ≤ rowBytes r.t * chunkRows :=
    fun m hm ↦ slot_le _ hm
  rw [rowAt_eq hk'] at hs
  have hsB := inRange_of_off hnw' (hle _ hmod) hs
  by_cases hc : n / chunkRows = r.nR / chunkRows
  · have hmn : n % chunkRows < r.nR % chunkRows := by unfold chunkRows at *; omega
    have h1 := (inR_num hnw' (hle _ hmod) (rowBytes_bounds _).1 hs).1
    rw [rowAt_eq hk, BitVec.add_assoc, ← BitVec.ofNat_add] at h1
    have hlt : rowBytes r.t * (n % chunkRows) + i < rowBytes r.t * (r.nR % chunkRows) :=
      Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; omega) (Nat.mul_le_mul_left _ hmn)
    have h2 := hle _ hmod
    simp only [hc] at h1
    rw [toNat_off hnw' (by omega)] at h1
    dsimp only at h1
    omega
  · exact not_inRange_of_apart' hnw hnw'
      (chunks_apart (List.pairwise_append.1 (List.pairwise_append.1 (oth_disj P).2).2.1).2.1
        hk hk' hc hmem hmem') (hin i hi) hsB

/-- **One row pushed**, from the piece's entry to the push's end. -/
theorem Push.rowNew (P : r.Loc) (hb : r.BaseOk b) {x : RowTable} (H : r.Push b σc (x.blocks r.t) d)
    (hcnt : x.count = r.nR + 1) (hp : r.Post d.dmem x) {fs : List (Nat × Nat × Nat)}
    (hfs : r.Src fs) :
    RowNew r.m.dmem d.dmem r.c.rs (Function.update r.c.rs r.t x) r.t fs := by
  have hc0 : r.xT.count = r.nR := P.rows.counts r.t r.Tok.ht
  refine ⟨fun u hu n hn ↦ ?_, fun u hu ↦ ?_, fun f hf ↦ ?_⟩
  · obtain ⟨hk, hmem, hin⟩ := row_in (t := u) (P.rows.tables u hu) hn
    by_cases hut : u = r.t
    · subst hut
      rw [Function.update_self, rowAt_prefix hk hp.1]
      refine ⟨rfl, fun i hi ↦ ?_⟩
      have hcb : InRegions r.cBk (rowAt r.xT r.t n + BitVec.ofNat 64 i) :=
        ⟨_, List.mem_flatMap.2 ⟨_, List.getElem_mem hk, hmem⟩, hin i hi⟩
      rw [H.old _ hcb (row_not_slot P (hc0 ▸ hn) hi)]
      exact hb.rowByte P _ ⟨_, mem_ob (chunk_mem hk hmem), hin i hi⟩
    · rw [Function.update_of_ne hut]
      refine ⟨rfl, fun i hi ↦ ?_⟩
      have hyo := mem_othersOf.2 ⟨u, hu, hut, chunk_mem hk hmem⟩
      rw [H.othByte P hb ⟨_, hyo, hin i hi⟩]
      exact hb.rowByte P _ ⟨_, oth_rows hyo, hin i hi⟩
  · by_cases hut : u = r.t
    · subst hut
      rw [Function.update_self, ite_eq_left rfl, hcnt]
      exact congrArg (· + 1) hc0.symm
    · rw [Function.update_of_ne hut, ite_eq_right hut, Nat.add_zero]
  · rw [Function.update_self, show (r.c.rs r.t).count = r.nR from hc0]
    exact hp.2 fs hfs f hf

end DC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
