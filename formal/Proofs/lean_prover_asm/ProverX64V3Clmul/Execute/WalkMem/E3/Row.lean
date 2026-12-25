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
- `Held.rows_le`: a table's `n` rows of `size` bytes fit memory, `size · n ≤ 2^64`.
- `On.withPc`, `Step.withR`: the loop's state and a step do not read the pc, the run.
- `Held.rowW_not_slot`: a byte a push writes is off the frame slots below or above the `RowSet`.
- `PushRun`, `PushPost`: an op handler's state at its push, from its entry, and past it at the back
  edge; `rows_slot`: table `j`'s 32 bytes are the frame slot `1488 + 32 j`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- **A push into the last chunk's regions**: table `h`'s last chunk's header (24 bytes) and its
row `n` (`size` bytes). -/
def rowEx (h : RowsHdr) (size n : Nat) : List Region :=
  [(h.outer.ptr + BitVec.ofNat 64 (24 * (n / chunkRows)), 24), (rowAddr h size n, size)]

end

public section

/-! ## Apart regions hold at most `2^64` bytes -/

/-- **Apart regions that do not wrap** cover a set of their total size below `2^64`. -/
theorem cover_of_disjoint : ∀ {l : List Region}, (∀ r ∈ l, NoWrap r.1 r.2) →
    l.Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2) →
    ∃ U : Finset Nat, U ⊆ Finset.range (2 ^ 64) ∧ U.card = (l.map (·.2)).sum ∧
      ∀ x ∈ U, ∃ r ∈ l, r.1.toNat ≤ x ∧ x < r.1.toNat + r.2
  | [], _, _ => ⟨∅, by simp, by simp, by simp⟩
  | r :: l, hnw, hp => by
    obtain ⟨hr, hl⟩ := List.pairwise_cons.mp hp
    obtain ⟨U, hU, hc, hm⟩ := cover_of_disjoint (fun x hx ↦ hnw x (List.mem_cons_of_mem _ hx)) hl
    have hnr : r.1.toNat + r.2 ≤ 2 ^ 64 := hnw r List.mem_cons_self
    have hdj : Disjoint (Finset.Ico r.1.toNat (r.1.toNat + r.2)) U := by
      rw [Finset.disjoint_left]
      intro x hx hxU
      obtain ⟨r', hr', h1, h2⟩ := hm x hxU
      have := hr r' hr'
      rw [Finset.mem_Ico] at hx
      unfold Apart at this
      omega
    refine ⟨Finset.Ico r.1.toNat (r.1.toNat + r.2) ∪ U, Finset.union_subset (fun x hx ↦ ?_) hU,
      ?_, fun x hx ↦ ?_⟩
    · rw [Finset.mem_Ico] at hx
      rw [Finset.mem_range]
      omega
    · rw [Finset.card_union_of_disjoint hdj, Nat.card_Ico, hc, List.map_cons, List.sum_cons]
      omega
    · rcases Finset.mem_union.mp hx with hx | hx
      · rw [Finset.mem_Ico] at hx
        exact ⟨r, List.mem_cons_self, hx⟩
      · obtain ⟨r', hr', h⟩ := hm x hx
        exact ⟨r', List.mem_cons_of_mem _ hr', h⟩

/-- **Apart regions that do not wrap hold at most `2^64` bytes.** -/
theorem sum_le_of_disjoint {l : List Region} (hnw : ∀ r ∈ l, NoWrap r.1 r.2)
    (hp : l.Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2)) : (l.map (·.2)).sum ≤ 2 ^ 64 := by
  obtain ⟨U, hU, hc, -⟩ := cover_of_disjoint hnw hp
  rw [← hc, ← Finset.card_range (2 ^ 64)]
  exact Finset.card_le_card hU

/-- Chunks of `CHUNK` elements of `size` bytes: their blocks' sizes add to `size · CHUNK` each. -/
theorem chunks_sum {size : Nat} : ∀ {l : List VecHdr}, (∀ ch ∈ l, ch.cap.toNat = chunkRows) →
    ((l.flatMap (·.block size)).map (·.2)).sum = size * chunkRows * l.length
  | [], _ => by simp
  | ch :: l, h => by
    have hc1 := h ch List.mem_cons_self
    have hc : ch.cap ≠ 0 := fun h0 ↦ by simp [h0] at hc1
    rw [List.flatMap_cons, List.map_append, List.sum_append,
      chunks_sum fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]
    simp only [VecHdr.block, hc, ite_false, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, hc1, List.length_cons]
    ring

/-! ## A word's low bytes -/

theorem wordOf_split (d : DataMem) (a : BitVec 64) (n m : Nat) :
    wordOf d a (n + m) = wordOf d a n + 256 ^ n * wordOf d (a + BitVec.ofNat 64 n) m := by
  unfold wordOf
  rw [List.range_add, List.map_append, List.sum_append, List.map_map, ← List.sum_map_mul_left]
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.add_assoc, ← BitVec.ofNat_add, pow_add]
  ring

theorem wordOf_lt_pow (d : DataMem) (a : BitVec 64) (n : Nat) : wordOf d a n < 256 ^ n := by
  induction n with
  | zero => simp [wordOf]
  | succ n ih =>
    rw [wordOf_split, pow_succ]
    have h1 : wordOf d (a + BitVec.ofNat 64 n) 1 < 256 := by
      simp only [wordOf, List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        pow_zero, mul_one, add_zero]
      exact UInt8.toNat_lt _
    nlinarith

/-- **A word's low bytes**: the first `n` of its `n + m` bytes hold it modulo `256 ^ n`. -/
theorem wordAt_low {d : DataMem} {a : BitVec 64} {n m v : Nat} (h : WordAt d a (n + m) v) :
    WordAt d a n (v % 256 ^ n) := by
  refine ⟨fun i hi ↦ h.1 i (by omega), ?_⟩
  rw [← h.2, wordOf_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (wordOf_lt_pow d a n)]

end

@[expose] public section

variable [Host] {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

omit [Host] in
/-- The `RowSet`'s blocks are some of the loop's regions. -/
theorem rowSet_sublist (c : Ctx) (s : LS) : (rowSetBlocks s.rh).Sublist (s.regions c) := by
  unfold LS.regions LS.blocks
  exact ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _)).trans
    (List.sublist_append_right _ _)

/-- **A table's rows fit memory**: its `n` rows of `size` bytes lie in its chunks, apart blocks of
`CHUNK` rows each, so `size · n ≤ 2^64`. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Held.rows_le {d : DataMem} (H : Held c s d) {j n : Nat}
    (hj : j < 6) {a : BitVec 64} (hn : RowsAt d a (tableHdr s.rh j) n) :
    rowBytes.getD j 0 * n ≤ 2 ^ 64 := by
  have hl : s.rh.length = 6 := H.rows.1
  have hj' : j < s.rh.length := by omega
  have hh : tableHdr s.rh j = s.rh[j] := by simp [tableHdr, List.getD_eq_getElem?_getD, hj']
  have hz : j < (s.rh.zip rowBytes).length := by simp [hl, rowBytes]; omega
  have e : s.rh.zip rowBytes = (s.rh.zip rowBytes).take j ++ (s.rh.zip rowBytes)[j] ::
      (s.rh.zip rowBytes).drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hz, List.take_append_drop]
  have hs : ((s.rh[j]).chunks.flatMap (·.block (rowBytes.getD j 0))).Sublist
      (rowSetBlocks s.rh) := by
    rw [rowSetBlocks_eq, e, List.flatMap_append, List.flatMap_cons, zip_get hl hj]
    exact ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _)).trans
      (List.sublist_append_right _ _)
  have hs' := hs.trans (rowSet_sublist c s)
  have hsum := sum_le_of_disjoint (fun r hr ↦ H.disj.1 r (hs'.subset hr)) (H.disj.2.sublist hs')
  rw [hh] at hn
  obtain ⟨-, -, hlen, hch⟩ := hn
  rw [chunks_sum fun ch hch' ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hch'
    exact (hch i hi).1] at hsum
  have hn : n ≤ chunkRows * (s.rh[j]).chunks.length := by
    rw [hlen]; unfold chunkRows; omega
  calc rowBytes.getD j 0 * n ≤ rowBytes.getD j 0 * (chunkRows * (s.rh[j]).chunks.length) :=
        Nat.mul_le_mul_left _ hn
    _ = _ := by ring
    _ ≤ 2 ^ 64 := hsum

/-! ## The loop's state does not read the pc -/

/-- `Held` does not read the pc. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Held.withPc {d : DataMem} (h : Held c s d) (n : Nat) :
    Held c { s with r := { s.r with pc := n } } d :=
  { h with }

/-- `On` does not read the pc. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.withPc (h : On c s L m) (n : Nat) :
    On c { s with r := { s.r with pc := n } } L m := by
  obtain ⟨hrsp, hal, hdf, hrt, hc, ht, hh, hs⟩ := h
  exact ⟨hrsp, hal, hdf, hrt, hc, ht, hh.withPc n, hs⟩

/-- A step does not read the run. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Step.withR {s s' : LS} {eb : List Region}
    {m m' : MachineData} (h : Step c s s' eb m m') (r : ProverAsm.Model.Execute.Run) :
    Step c s { s' with r := r } eb m m' :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩

/-- **A byte a push writes is off a slot** below the `RowSet` (`o + 8 + n ≤ 1496`) or above it. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Held.rowW_not_slot {d : DataMem} (H : Held c s d)
    {o n : Nat} (hle : o + 8 + n ≤ frameBytes) (hn : 0 < n) (hout : o + 8 + n ≤ 1496 ∨ 1688 ≤ o + 8)
    {p : BitVec 64} (hp : RowW c s p) : ¬ InRange (c.slot o) n p := by
  have hnwF : NoWrap (c.R - 8#64) frameBytes :=
    H.disj.1 c.frameReg (List.mem_append_left _ List.mem_cons_self)
  intro hps
  have hsr := slot_range hnwF hle hn hps
  rcases hp with hp | ⟨b, hb, hpb⟩
  · have := rows_frame (c := c) hnwF hp
    omega
  · have hpF : InRange c.frameReg.1 c.frameReg.2 p := by
      have hnw' := hnwF
      unfold NoWrap at hnw'
      show InRange (c.R - 8#64) frameBytes p
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw']
      have : frameBytes = 2696 := rfl
      omega
    exact H.frame_not_block hpF ⟨b, LS.mem_blocks.2.2.2.1 hb, hpb⟩

/-- Table `j`'s rows, from `Held`. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.rowsAt (h : On c s L m) {j : Nat} (hj : j < 6) :
    ∃ n, RowsAt m.dmem (c.rows + BitVec.ofNat 64 (32 * j)) (tableHdr s.rh j) n := by
  obtain ⟨hl, hall⟩ := h.held.rows
  have hj' : j < s.rh.length := by omega
  obtain ⟨n, hn⟩ := hall j hj'
  have hh : tableHdr s.rh j = s.rh[j] := by simp [tableHdr, List.getD_eq_getElem?_getD, hj']
  exact ⟨n, by rw [hh]; exact hn⟩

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

/-! ## An op handler's push -/

omit [Host] in
/-- Table `j`'s 32 bytes, a frame slot. -/
theorem rows_slot (c : Ctx) (j : Nat) :
    c.rows + BitVec.ofNat 64 (32 * j) = c.slot (1488 + 32 * j) := by
  simp only [Ctx.rows, Ctx.slot, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **An op handler at its push**, entered at `m0` in `s0`: the loop at `s` (`On`), a step from
`m0`, the fixed locals kept; the pc's `u32` at `20(%rsp)` and the step count at `1232(%rsp)`; the
run, the Keccak states, the steps, the rows and the hints the entry's. -/
structure PushRun (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (s : LS) (m : MachineData) :
    Prop where
  on : On c s L m
  step : Step c s0 s [] m0 m
  keeps : KeepsSlots c m0 m
  pc : WordAt m.dmem (c.slot 20) 4 s0.r.pc
  steps : WordAt m.dmem (c.slot 1232) 8 s0.r.steps
  same : s.r = s0.r ∧ s.ks = s0.ks ∧ s.es = s0.es ∧ s.rh = s0.rh ∧ s.hk = s0.hk

/-- **Past an op handler's push**, at the back edge `5720`: the fixed locals kept since the entry;
the loop at `s'` with the `Mem` `x`, a step from the entry, the run's pc one more, the step `e`
appended; EDI the pc, the step count's slot. -/
def PushPost (c : Ctx) (k : Nat) (s0 : LS) (L : Nat) (m0 : MachineData)
    (e : ProverAsm.Model.Trace.Emit) (x : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 5720) ∧ KeepsSlots c m0 st.data ∧
    ∃ s' : LS, On c s' L st.data ∧ Step c s0 s' [] m0 st.data ∧ s'.mem = x ∧
      s'.r = { s0.r with pc := s0.r.pc + 1 } ∧ s'.ks = s0.ks ∧ s'.es = s0.es ++ [e] ∧
      reg st.data .rdi = BitVec.ofNat 64 s0.r.pc ∧ WordAt st.data.dmem (c.slot 1232) 8 s0.r.steps

end

end ProverX64V3Clmul.Execute.WalkMem.E3
