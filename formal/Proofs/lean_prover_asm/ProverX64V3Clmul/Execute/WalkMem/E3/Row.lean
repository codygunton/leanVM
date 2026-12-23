module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Common
public import ProverX64V3Clmul.Execute.WalkMem.RowHeld

/-!
# B-E3's op handlers: a row pushed into the last chunk (x86-64)

An op handler pushes its step's row onto table `j` of the `RowSet` (`c.rows + 32 j`, `RowsAt`).
With `n` rows and `n % CHUNK ≠ 0`, the last chunk (`k = n / CHUNK`) has room: the code reads its
header (`outer.ptr + 24 k`, 24 bytes in the chunks' `Vec`'s block) and writes the row at
`rowAddr` (`size` bytes in the chunk's block). `rowEx` are those two regions, `On.rowEx_ok` their
facts for a walk's environment (`On.env_wf`).

- `On.rowsAt`: table `j`'s `RowsAt` from `Held`.
- `On.rowEx_ok`: the header and the row mapped, not wrapping, apart from the fixed regions and from
  each other.
- `Held.rowsDisj`: the `RowSet` and its blocks pairwise apart, as `RowPushed.of_inChunk` takes it.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- **A push into the last chunk's regions**: table `h`'s last chunk's header (24 bytes) and its
row `n` (`size` bytes). -/
def rowEx (h : RowsHdr) (size n : Nat) : List Region :=
  [(h.outer.ptr + BitVec.ofNat 64 (24 * (n / chunkRows)), 24), (rowAddr h size n, size)]

variable [Host] {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

/-- Table `j`'s rows, from `Held`. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.rowsAt (h : On c s L m) {j : Nat} (hj : j < 6) :
    ∃ n, RowsAt m.dmem (c.rows + BitVec.ofNat 64 (32 * j)) (tableHdr s.rh j) n := by
  obtain ⟨hl, hall⟩ := h.held.rows
  have hj' : j < s.rh.length := by omega
  obtain ⟨n, hn⟩ := hall j hj'
  have hh : tableHdr s.rh j = s.rh[j] := by simp [tableHdr, List.getD_eq_getElem?_getD, hj']
  exact ⟨n, by rw [hh]; exact hn⟩

omit [Host] in
/-- The `RowSet`'s blocks are some of the loop's regions. -/
theorem rowSet_sublist (c : Ctx) (s : LS) : (rowSetBlocks s.rh).Sublist (s.regions c) := by
  unfold LS.regions LS.blocks
  exact ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _)).trans
    (List.sublist_append_right _ _)

/-- **The `RowSet` and its blocks are pairwise apart** (`RowPushed.of_inChunk`'s `hdisj`): the
`RowSet` in the frame, its blocks apart from the frame. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.rowsDisj (h : On c s L m) :
    Disjoint ((c.rows, 192) :: rowSetBlocks s.rh) := by
  have H := h.held
  have hnwF := h.frame_noWrap
  have hsub := rowSet_sublist c s
  have hpw := H.disj.2
  have hrows : NoWrap c.rows 192 := by
    have hr : c.rows = c.slot 1488 := rfl
    rw [hr, show c.slot 1488 = c.R - 8#64 + BitVec.ofNat 64 1496 by simpa using c.slot_add 1488 0]
    exact sub_noWrap hnwF (by decide) (by decide)
  -- A block apart from the frame is apart from the `RowSet` in it.
  have hap : ∀ b ∈ rowSetBlocks s.rh, Apart c.rows 192 b.1 b.2 := by
    intro b hb
    have hbF : Apart (c.R - 8#64) frameBytes b.1 b.2 := by
      unfold LS.regions at hpw
      exact (List.pairwise_append.mp hpw).2.2 c.frameReg (by simp [Ctx.fixedRegs]) b
        (LS.mem_blocks.2.2.2.1 hb)
    have hr : c.rows = c.R - 8#64 + BitVec.ofNat 64 1496 := by
      show c.slot 1488 = _
      simpa using c.slot_add 1488 0
    rw [hr]
    exact sub_apart hnwF (by decide) (by decide) hbF
  refine ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨hap, hpw.sublist hsub⟩⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hrows
  · exact H.disj.1 r (hsub.subset hr)

/-- **A push into the last chunk's regions are a walk's**: table `j`'s last chunk's header and the
row `n`, `n % CHUNK ≠ 0`, mapped, not wrapping, apart from the fixed regions and from each other. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.rowEx_ok (h : On c s L m) {j n : Nat} (hj : j < 6)
    (hn : RowsAt m.dmem (c.rows + BitVec.ofNat 64 (32 * j)) (tableHdr s.rh j) n)
    (hmod : n % chunkRows ≠ 0) :
    (∀ e ∈ rowEx (tableHdr s.rh j) (rowBytes.getD j 0) n, (Mapped m.dmem e.1 e.2 ∧ NoWrap e.1 e.2) ∧
      ∀ r ∈ c.fixedRegs, Apart e.1 e.2 r.1 r.2) ∧
    Apart ((tableHdr s.rh j).outer.ptr + BitVec.ofNat 64 (24 * (n / chunkRows))) 24
      (rowAddr (tableHdr s.rh j) (rowBytes.getD j 0) n) (rowBytes.getD j 0) := by
  have H := h.held
  obtain ⟨hl, -⟩ := H.rows
  have hj' : j < s.rh.length := by omega
  have hh : tableHdr s.rh j = s.rh[j] := by simp [tableHdr, List.getD_eq_getElem?_getD, hj']
  have hpw : (rowSetBlocks s.rh).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 :=
    H.disj.2.sublist (rowSet_sublist c s)
  -- The table's blocks: the loop's, the chunks' `Vec`'s apart from each chunk's.
  have hblk : ∀ {b : Region}, b ∈ (tableHdr s.rh j).blocks (rowBytes.getD j 0) → b ∈ s.blocks :=
    fun hb ↦ LS.mem_blocks.2.2.2.1 (mem_rowSetBlocks hl hj (by rw [← hh]; exact hb))
  have hOC : ∀ {x y : Region}, x ∈ (tableHdr s.rh j).outer.block 24 →
      y ∈ (tableHdr s.rh j).chunks.flatMap (·.block (rowBytes.getD j 0)) → Apart x.1 x.2 y.1 y.2 :=
    fun hx hy ↦ rowSet_apart hl hpw hj hj (by rw [← hh]; exact hx) (.inr (by rw [← hh]; exact hy))
  generalize tableHdr s.rh j = T at hn hblk hOC ⊢
  generalize hsize : rowBytes.getD j 0 = size at hblk hOC ⊢
  have hsz : 16 ≤ size ∧ size ≤ 176 := by rw [← hsize]; interval_cases j <;> decide
  obtain ⟨hout, -, hlen, hch⟩ := hn
  have hlenk : T.chunks.length = n / chunkRows + 1 := by rw [hlen]; unfold chunkRows at *; omega
  have hkl : n / chunkRows < T.chunks.length := by omega
  obtain ⟨hcapk, -⟩ := hch (n / chunkRows) hkl
  have hcap : n / chunkRows + 1 ≤ T.outer.cap.toNat := by have := hout.2.2.2; omega
  have hc0 : T.outer.cap ≠ 0 := fun h0 ↦ by rw [h0] at hcap; simp at hcap
  have hOb : (T.outer.ptr, 24 * T.outer.cap.toNat) ∈ T.outer.block 24 := by
    rw [VecHdr.block, ite_eq_right_of_eq_false _ _ (eq_false hc0)]; exact List.mem_singleton_self _
  have hCk0 : T.chunks[n / chunkRows].cap ≠ 0 := fun h0 ↦ by rw [h0] at hcapk; simp at hcapk
  have hCb : (T.chunks[n / chunkRows].ptr, size * T.chunks[n / chunkRows].cap.toNat) ∈
      T.chunks.flatMap (·.block size) :=
    List.mem_flatMap.mpr ⟨_, List.getElem_mem hkl, by
      rw [VecHdr.block, ite_eq_right_of_eq_false _ _ (eq_false hCk0)]; exact List.mem_singleton_self _⟩
  have hO := hblk (List.mem_append_left _ hOb)
  have hC := hblk (List.mem_append_right _ hCb)
  have hliveO := H.live _ hO
  have hliveC := H.live _ hC
  have hfixB : ∀ {bl : Region}, bl ∈ s.blocks → ∀ r ∈ c.fixedRegs, Apart bl.1 bl.2 r.1 r.2 := by
    intro bl hbl r hr
    have hp := H.disj.2
    unfold LS.regions at hp
    exact ((List.pairwise_append.mp hp).2.2 r hr bl hbl).symm
  have hleO : 24 * (n / chunkRows) + 24 ≤ 24 * T.outer.cap.toNat := by omega
  have hleC : size * (n % chunkRows) + size ≤ size * T.chunks[n / chunkRows].cap.toNat := by
    rw [hcapk]
    have := Nat.mod_lt n (show 0 < chunkRows by decide)
    have e : size * (n % chunkRows) + size = size * (n % chunkRows + 1) := by ring
    rw [e]
    exact Nat.mul_le_mul_left _ (by omega)
  have hrow : rowAddr T size n =
      T.chunks[n / chunkRows].ptr + BitVec.ofNat 64 (size * (n % chunkRows)) := by
    simp [rowAddr, List.getD_eq_getElem?_getD, hkl]
  have hOC' := hOC hOb hCb
  have hs0 : 0 < size := by omega
  refine ⟨fun e he ↦ ?_, ?_⟩
  · simp only [rowEx, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨⟨sub_mapped hliveO.2.1 hleO, sub_noWrap (n := 24) hliveO.2.2 hleO (by decide)⟩,
        fun r hr ↦ sub_apart (n := 24) hliveO.2.2 hleO (by decide) (hfixB hO r hr)⟩
    · rw [hrow]
      exact ⟨⟨sub_mapped hliveC.2.1 hleC, sub_noWrap hliveC.2.2 hleC hs0⟩,
        fun r hr ↦ sub_apart hliveC.2.2 hleC hs0 (hfixB hC r hr)⟩
  · rw [hrow]
    exact (sub_apart hliveC.2.2 hleC hs0
      (sub_apart (n := 24) hliveO.2.2 hleO (by decide) hOC').symm).symm

end

end ProverX64V3Clmul.Execute.WalkMem.E3
