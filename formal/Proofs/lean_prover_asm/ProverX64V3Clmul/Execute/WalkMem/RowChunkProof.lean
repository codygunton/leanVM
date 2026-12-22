module

public import ProverX64V3Clmul.Execute.WalkMem.RowSwap

/-!
# `Rows::push` into a new chunk (x86-64): the proof

`newChunkPushOk : NewChunkPushOk rt S` (`RowChunk.lean`): the loop's state after the push into a
new chunk. The calls' returns, from the loop's state `On c s L m`:

- `On.malloc_ret`: after the handler's spills and `malloc`'s return (`Allocated`, a block handed
  out): the run's `Frame` from `m` (writes in the spills and the callees' stack, nothing given),
  the locals kept, the chunk live, mapped, apart from the loop's regions and the callees' stack.
- `On.grow_ret`: after more spills and `grow_one`'s return (`GrowOnePostFor`): the run's `Frame`
  from `m` (the table's bytes written too, the old chunks' `Vec`'s block given), the locals kept,
  the new block live, mapped, apart from the callees' stack, the old block or fresh, holding the
  old block's bytes.
- `On.newChunk_finish`: the push's writes after the calls; the loop's state by `On.of_rowBlocks`
  (`RowSwap.lean`), the rows pushed by `RowPushed.of_newChunk` (`RowPush.lean`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec (GrowOnePreFor GrowOnePostFor GrownPost RawVecAt)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt not_isNone_of_isSome isNone_of_kept)
open ProverX64V3Clmul.Hints (inRange_off0)
open ProverX64V3Clmul.Execute.SegWalk (mapped_byte)
open ProverX64V3Clmul.Runtime (inRange_iff)

public section

/-! ## Frames -/

/-- **Writes off the runtime's bytes and its GOT slots** are a runtime frame with nothing given. -/
theorem frame_of_safe [Kraken.Labels] {rt : Runtime} {σ : RtState} {W : BitVec 64 → Prop}
    {m m' : MachineData} (hinv : rt.Inv σ m.dmem) (hla : LiveApart σ m.dmem)
    (hgs : GotSlots σ m.dmem) (hk : Kept m.dmem m'.dmem) (hs : SameOutside m.dmem m'.dmem W)
    (hW : ∀ p, W p → ¬ σ.own p)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) :
    KeccakGkr.Frame rt σ σ W (fun _ ↦ False) m m' :=
  ⟨hk, rt.inv_frame σ _ _ hinv fun p hp ↦ hs p fun h ↦ hW p h hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, fun p hp ↦ hs p fun h ↦ hp (.inr (.inl h)),
    fun _ hp ↦ .inl hp, ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs hs hg⟩

/-- **A gift the runtime does not keep is a write**: a byte given (`G`) is given still (`G'`), or
written (`W'`) and not the runtime's after. -/
theorem frame_gift_writes [Kraken.Labels] {rt : Runtime} {σ σ' : RtState}
    {W G W' G' : BitVec 64 → Prop} {m m' : MachineData} (h : KeccakGkr.Frame rt σ σ' W G m m')
    (hG : ∀ p, G p → G' p ∨ (W' p ∧ ¬ σ'.own p)) :
    KeccakGkr.Frame rt σ σ' (fun p ↦ W p ∨ W' p) G' m m' := by
  obtain ⟨hk, hinv, hla, hs, ho, hgs⟩ := h
  refine ⟨hk, hinv, hla, fun p hp ↦ hs p fun h ↦ hp ?_, fun p hp ↦ ?_, hgs⟩
  · rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl (.inl h))
    · rcases hG p h with h | h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inl (.inr h.1))
    · exact .inr (.inr (.inr h))
  · rcases ho p hp with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · rcases hG p h with h | h
      · exact .inr (.inr h)
      · exact absurd hp h.2

/-! ## Lists of blocks -/

/-- **Erasing a block from a list of apart blocks** removes it, the block not empty. -/
theorem mem_erase_apart {l : List (BitVec 64 × Nat)} {a b : BitVec 64 × Nat}
    (hl : l.Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2) (ha : 0 < a.2) :
    b ∈ l.erase a ↔ b ∈ l ∧ b ≠ a := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.pairwise_cons] at hl
    by_cases hx : x = a
    · subst hx
      rw [List.erase_cons_head]
      constructor
      · intro hb
        refine ⟨List.mem_cons_of_mem _ hb, fun hbx ↦ ?_⟩
        subst hbx
        have := hl.1 b hb
        unfold Apart at this
        omega
      · rintro ⟨hb, hne⟩
        rcases List.mem_cons.1 hb with h | h
        · exact absurd h hne
        · exact h
    · have e : (x :: t).erase a = x :: t.erase a := by simp [hx]
      rw [e, List.mem_cons, List.mem_cons, ih hl.2]
      constructor
      · rintro (rfl | ⟨hb, hne⟩)
        · exact ⟨.inl rfl, hx⟩
        · exact ⟨.inr hb, hne⟩
      · rintro ⟨rfl | hb, hne⟩
        · exact .inl rfl
        · exact .inr ⟨hb, hne⟩

/-- Erasing a `Vec`'s block (none or one, not empty) from a list of apart blocks. -/
theorem mem_foldl_erase_block {l : List (BitVec 64 × Nat)} {h : VecHdr} {size : Nat} (hs : 0 < size)
    (hl : l.Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2) {b : BitVec 64 × Nat} :
    b ∈ (h.block size).foldl List.erase l ↔ b ∈ l ∧ b ∉ h.block size := by
  unfold VecHdr.block
  split_ifs with h0
  · simp
  · have hpos : 0 < size * h.cap.toNat := Nat.mul_pos hs (by
      have : h.cap.toNat ≠ 0 := fun e ↦ h0 (BitVec.eq_of_toNat_eq (by simpa using e))
      omega)
    simp only [List.foldl_cons, List.foldl_nil, List.mem_singleton]
    exact mem_erase_apart hl hpos

/-- A `Vec`'s block, its capacity not zero. -/
theorem VecHdr.block_of_ne {h : VecHdr} {size : Nat} (h0 : h.cap ≠ 0) :
    h.block size = [(h.ptr, size * h.cap.toNat)] := by
  unfold VecHdr.block; simp only [h0, ↓reduceIte]

/-! ## Memory -/

/-- **A word read at another address** where the bytes are the same. -/
theorem WordAt.of_shift {d d' : DataMem} {a b : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (hag : ∀ i < n, d'.get? (b + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    WordAt d' b n v := by
  refine ⟨fun i hi ↦ by rw [hag i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [hag i (List.mem_range.mp hi)]

/-- **A `Vec` header read at another address** where its 24 bytes are the same. -/
theorem VecHdrAt.of_shift {d d' : DataMem} {a b : BitVec 64} {v : VecHdr} {len : Nat}
    (h : VecHdrAt d a v len)
    (hag : ∀ i < 24, d'.get? (b + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    VecHdrAt d' b v len := by
  obtain ⟨h0, h8, h16, hl⟩ := h
  have sh : ∀ o, o + 8 ≤ 24 → ∀ i < 8, d'.get? (b + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho i hi ↦ by
    rw [add_ofNat_ofNat, add_ofNat_ofNat]; exact hag _ (by omega)
  exact ⟨WordAt.of_shift h0 fun i hi ↦ hag i (by omega), WordAt.of_shift h8 (sh 8 (by decide)),
    WordAt.of_shift h16 (sh 16 (by decide)), hl⟩

/-! ## The `RowSet`'s blocks, one table changed -/

/-- `rowSetBlocks` with the table `j` in the middle. -/
theorem rowSetBlocks_mid {A B : List RowsHdr} {y : RowsHdr} {j : Nat} (hA : A.length = j)
    (hj : j < 6) :
    rowSetBlocks (A ++ y :: B) = (A.zip (rowBytes.take j)).flatMap (fun p ↦ p.1.blocks p.2) ++
      y.blocks (rowBytes.getD j 0) ++
        (B.zip (rowBytes.drop (j + 1))).flatMap (fun p ↦ p.1.blocks p.2) := by
  have hr : rowBytes = rowBytes.take j ++ rowBytes.getD j 0 :: rowBytes.drop (j + 1) := by
    interval_cases j <;> rfl
  rw [rowSetBlocks_eq]
  conv_lhs => rw [hr]
  rw [List.zip_append (by simp [hA, rowBytes]; omega), List.zip_cons_cons, List.flatMap_append,
    List.flatMap_cons, List.append_assoc]

/-- **The loop's blocks, table `j`'s changed to `x`'s**: the old ones are table `j`'s and `K`, the
new ones `x`'s and the same `K`. -/
theorem LS.blocks_table (s : LS) {j : Nat} (hl : s.rh.length = 6) (hj : j < 6) (x : RowsHdr)
    (s' : LS) (hs' : s'.hm = s.hm ∧ s'.mem = s.mem ∧ s'.hs = s.hs ∧ s'.hc = s.hc ∧ s'.hk = s.hk)
    (hrh : s'.rh = s.rh.set j x) :
    ∃ K : List Region, s.blocks.Perm ((tableHdr s.rh j).blocks (rowBytes.getD j 0) ++ K) ∧
      s'.blocks.Perm (x.blocks (rowBytes.getD j 0) ++ K) := by
  have hj' : j < s.rh.length := by omega
  have hT : tableHdr s.rh j = s.rh[j] := by simp [tableHdr, List.getD_eq_getElem?_getD, hj']
  have e1 : s.rh = s.rh.take j ++ s.rh[j] :: s.rh.drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hj', List.take_append_drop]
  have e2 : s.rh.set j x = s.rh.take j ++ x :: s.rh.drop (j + 1) := by
    rw [List.set_eq_take_append_cons_drop]; simp only [hj', ↓reduceIte]
  have hA : (s.rh.take j).length = j := by simp; omega
  obtain ⟨hm, hme, hhs, hhc, hhk⟩ := hs'
  refine ⟨s.hm.blocks s.mem ++ s.hs.block 40 ++ s.hc.block 4 ++
      ((s.rh.take j).zip (rowBytes.take j)).flatMap (fun p ↦ p.1.blocks p.2) ++
      ((s.rh.drop (j + 1)).zip (rowBytes.drop (j + 1))).flatMap (fun p ↦ p.1.blocks p.2) ++
      s.hk.block lanesBytes, ?_, ?_⟩
  · rw [LS.blocks, e1, rowSetBlocks_mid hA hj, ← e1, hT]
    exact List.perm_iff_count.2 fun a ↦ by simp only [List.count_append]; omega
  · rw [LS.blocks, hrh, e2, rowSetBlocks_mid hA hj, hm, hme, hhs, hhc, hhk]
    exact List.perm_iff_count.2 fun a ↦ by simp only [List.count_append]; omega

section
variable [Host] {c : Ctx} {s : LS}

/-! ## Addresses of the loop's frame -/

omit [Host] in
/-- Table `j`'s 32 bytes are the `RowSet`'s. -/
theorem tableAddr_rows {j : Nat} (hj : j < 6) {p : BitVec 64} (hp : InRange (tableAddr c j) 32 p) :
    InRange c.rows 192 p :=
  Hints.inRange_sub (o := 32 * j) (by omega) hp

omit [Host] in
/-- The callees' scratch stack from a call at `R - 8` is the loop's callees' stack. -/
theorem scratch_callee {m : MachineData} (hrsp : rspOf m = c.R - 8#64) {p : BitVec 64} :
    scratchRet m c.S p ↔ InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p := by
  have e8 : c.R - 8#64 - BitVec.ofNat 64 c.S = c.R - BitVec.ofNat 64 (c.S + 8) := by
    rw [BitVec.ofNat_add]; abel
  unfold scratchRet; rw [hrsp, e8]

omit [Host] in
/-- The same for the scratch below RSP alone. -/
theorem scratch_callee' {m : MachineData} (hrsp : rspOf m = c.R - 8#64) {p : BitVec 64}
    (hp : scratch m c.S p) : InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p := by
  have e8 : c.R - 8#64 - BitVec.ofNat 64 c.S = c.R - BitVec.ofNat 64 (c.S + 8) := by
    rw [BitVec.ofNat_add]; abel
  unfold scratch at hp; rw [hrsp, e8] at hp
  exact inRange_mono (by omega) hp

/-- **A spill is a frame byte off what `Held` reads**: data memory, not the runtime's, in no
block, off the `RowSet`. -/
theorem On.spill_facts {L : Nat} {m : MachineData} (h : On c s L m) {p : BitVec 64}
    (hp : OpScratch c s p) :
    (m.dmem.get? p).isSome ∧ ¬ s.σ.own p ∧ ¬ InRegions s.blocks p ∧ ¬ InRange c.rows 192 p :=
  let hm := h.held.frame_mapped hp.1
  ⟨hm.1, hm.2, h.held.frame_not_block hp.1, fun hr ↦ hp.2.1 (.inr (.inr (.inl hr)))⟩


/-- **The `RowSet`'s bytes and its blocks are apart** (`RowPushed.of_inChunk`'s and
`RowPushed.of_newChunk`'s `hdisj`). -/
theorem On.rows_disjoint {L : Nat} {m : MachineData} (h : On c s L m) :
    Disjoint ((c.rows, 192) :: rowSetBlocks s.rh) := by
  have H := h.held
  obtain ⟨hS, hR⟩ := h.stackN
  have hnwF := h.frame_noWrap
  unfold NoWrap at hnwF
  have hN2 : (c.R - 8#64).toNat = c.R.toNat - 8 := toNat_sub_of_le (S := 8) (by omega)
  have hrN : c.rows.toNat = c.R.toNat + 1488 := by
    show (c.slot 1488).toNat = _
    unfold Ctx.slot; exact toNat_add_of_lt (a := c.R) (i := 1488) (by omega)
  have hsub : (rowSetBlocks s.rh).Sublist s.blocks := by
    unfold LS.blocks
    exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
  have hd := H.disj
  rw [regions_cons] at hd
  obtain ⟨hnw, hpw⟩ := hd
  obtain ⟨hF, hpw⟩ := List.pairwise_cons.1 hpw
  have hfb : frameBytes = 2696 := rfl
  have hwf : walkFrame = 2688 := rfl
  refine ⟨fun r hr ↦ ?_, List.pairwise_cons.2 ⟨fun b hb ↦ ?_,
    hpw.sublist (hsub.trans (List.sublist_append_right _ _))⟩⟩
  · rcases List.mem_cons.1 hr with rfl | hr
    · unfold NoWrap; dsimp only; rw [hrN]; omega
    · exact hnw r (List.mem_cons_of_mem _ (List.mem_append_right _ (hsub.subset hr)))
  · have hap := hF b (List.mem_append_right _ (hsub.subset hb))
    unfold Apart at hap ⊢
    simp only [Ctx.frameReg] at hap
    rw [hN2] at hap
    dsimp only
    rw [hrN]
    omega

omit [Host] in
/-- **A `Vec`'s block**: none, or one of its capacity's elements, the capacity not zero. -/
theorem VecHdr.mem_block {h : VecHdr} {size : Nat} {b : Region} :
    b ∈ h.block size ↔ h.cap ≠ 0 ∧ b = (h.ptr, size * h.cap.toNat) := by
  unfold VecHdr.block
  by_cases h0 : h.cap = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, List.mem_singleton]; exact ⟨fun hb ↦ ⟨h0, hb⟩, fun hb ↦ hb.2⟩

omit [Host] in
/-- A `Vec`'s block, as a list, is pairwise anything. -/
theorem VecHdr.block_pairwise {h : VecHdr} {size : Nat} {R : Region → Region → Prop} :
    (h.block size).Pairwise R := by
  unfold VecHdr.block
  split_ifs <;> simp

/-- **The writes of a push into a new chunk**, of the loop's from `m`: the callees' stack, the
handler's spills, table `j`'s 32 bytes, the new blocks `N`. -/
def NewChunkW (c : Ctx) (s : LS) (j : Nat) (N : List Region) (p : BitVec 64) : Prop :=
  InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p ∨ OpScratch c s p ∨
    InRange (tableAddr c j) 32 p ∨ InRegions N p

/-- **The push into a new chunk, after the calls** (see the module's docstring): the run to `m5`
(the calls' returns) a runtime frame from `m` with the writes `NewChunkW` and the chunks' old
`Vec`'s block `Ob` given; the runtime's live blocks `s`'s but `Ob`, and the chunks' `Vec`'s `o'`
and the chunk at `cp`; `o'`'s block `Ob` or fresh, apart from the chunk and the callees' stack,
holding `Ob`'s old chunk headers; the chunk fresh, apart from the callees' stack; and the push's
writes from `m5` to `m'` as `NewChunkPushOk` has them. -/
theorem On.newChunk_finish {L : Nat} {m m5 m' : MachineData} (h : On c s L m) {j n : Nat}
    {e : ProverAsm.Model.Trace.Emit} {cs : List Nat} {br : Nat} (hj : j < 6)
    (htab : tableOf e.ins = j) (hcs : cs.length = countsOf e.ins)
    (hrows : RowsAt m.dmem (tableAddr c j) (tableHdr s.rh j) n) (hmod : n % chunkRows = 0)
    {σ2 : RtState} {o' : VecHdr} {cp : BitVec 64}
    (hF5 : KeccakGkr.Frame c.rt s.σ σ2
      (NewChunkW c s j (o'.block 24 ++ [(cp, rowBytes.getD j 0 * chunkRows)]))
      (InRegions ((tableHdr s.rh j).outer.block 24)) m m5)
    (hlive : ∀ b, b ∈ σ2.live ↔ (b ∈ s.σ.live ∧ b ∉ (tableHdr s.rh j).outer.block 24) ∨
      b ∈ o'.block 24 ∨ b = (cp, rowBytes.getD j 0 * chunkRows))
    (hNd : ∀ b ∈ o'.block 24, Apart b.1 b.2 cp (rowBytes.getD j 0 * chunkRows))
    (hO'fresh : o'.block 24 = (tableHdr s.rh j).outer.block 24 ∨ ∀ b ∈ o'.block 24, ∀ i < b.2,
      s.σ.own (b.1 + BitVec.ofNat 64 i) ∨ (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨
        InRegions ((tableHdr s.rh j).outer.block 24) (b.1 + BitVec.ofNat 64 i))
    (hO'S : ∀ b ∈ o'.block 24, Apart b.1 b.2 (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8))
    (hO'bytes : ∀ i < 24 * (tableHdr s.rh j).chunks.length,
      m5.dmem.get? (o'.ptr + BitVec.ofNat 64 i) =
        m.dmem.get? ((tableHdr s.rh j).outer.ptr + BitVec.ofNat 64 i))
    (hcfresh : ∀ i < rowBytes.getD j 0 * chunkRows,
      s.σ.own (cp + BitVec.ofNat 64 i) ∨ (m.dmem.get? (cp + BitVec.ofNat 64 i)).isNone)
    (hcS : Apart cp (rowBytes.getD j 0 * chunkRows) (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8))
    (hrsp' : rspOf m' = c.R) (hdf' : m'.df = false) (hk' : Kept m5.dmem m'.dmem)
    (hout' : VecHdrAt m'.dmem (tableAddr c j) o' ((tableHdr s.rh j).chunks.length + 1))
    (hhdr : VecHdrAt m'.dmem (o'.ptr + BitVec.ofNat 64 (24 * (tableHdr s.rh j).chunks.length))
      ⟨BitVec.ofNat 64 chunkRows, cp⟩ 1)
    (hcnt : WordAt m'.dmem (tableAddr c j + 24#64) 8 (n + 1))
    (hfs : ∀ f ∈ rowFields e cs br, WordAt m'.dmem (cp + BitVec.ofNat 64 f.1) f.2.1 f.2.2)
    (hdiff : ∀ p, m'.dmem.get? p ≠ m5.dmem.get? p → OpScratch c s p ∨
      InRange (tableAddr c j) 32 p ∨
      InRange (o'.ptr + BitVec.ofNat 64 (24 * (tableHdr s.rh j).chunks.length)) 24 p ∨
      InRange cp (rowBytes.getD j 0 * chunkRows) p) :
    On c (s.withChunk σ2 e j o' cp) L m' ∧ Step c s (s.withChunk σ2 e j o' cp) [] m m' ∧
      KeepsLocals c false m m' := by
  have H := h.held
  have hsz : 16 ≤ rowBytes.getD j 0 := by interval_cases j <;> decide
  have hl : s.rh.length = 6 := H.rows.1
  have hj' : j < s.rh.length := by omega
  have hT : tableHdr s.rh j = s.rh[j] := by simp [tableHdr, List.getD_eq_getElem?_getD, hj']
  have hObR : ∀ b ∈ ((tableHdr s.rh j).outer.block 24), b ∈ rowSetBlocks s.rh := fun b hb ↦
    mem_rowSetBlocks hl hj (by rw [← hT]; exact List.mem_append_left _ hb)
  have hObB : ∀ {b}, b ∈ ((tableHdr s.rh j).outer.block 24) → b ∈ s.blocks := fun hb ↦ LS.mem_blocks.2.2.2.1 (hObR _ hb)
  obtain ⟨hk5, -, hla5, -, hown5, hgs5⟩ := id hF5
  -- **Fresh bytes**: the runtime's, unmapped or `((tableHdr s.rh j).outer.block 24)`'s at `m`; no byte of the loop's frame or of
  -- the blocks but `((tableHdr s.rh j).outer.block 24)` is.
  have freshN : ∀ q, InRegions (o'.block 24 ++ [(cp, rowBytes.getD j 0 * chunkRows)]) q → s.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions ((tableHdr s.rh j).outer.block 24) q := by
    rintro q ⟨b, hb, hqb⟩
    obtain ⟨i, hi, rfl⟩ := inRange_byte hqb
    rcases List.mem_append.1 hb with hb | hb
    · rcases hO'fresh with he | hf
      · rw [he] at hb; exact .inr (.inr ⟨b, hb, inRange_off0 hi⟩)
      · exact hf b hb i hi
    · rw [List.mem_singleton.1 hb] at hi ⊢
      exact (hcfresh i hi).elim .inl (fun h ↦ .inr (.inl h))
  have frameNF : ∀ q, InRange (c.R - 8#64) frameBytes q →
      ¬ (s.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions ((tableHdr s.rh j).outer.block 24) q) := by
    intro q hq hf
    obtain ⟨hm, ho⟩ := H.frame_mapped hq
    rcases hf with hf | hf | ⟨b, hb, hqb⟩
    · exact ho hf
    · exact not_isNone_of_isSome hm hf
    · exact H.frame_not_block hq ⟨b, hObB hb, hqb⟩
  have blockNF : ∀ q, InRegions s.blocks q → ¬ InRegions ((tableHdr s.rh j).outer.block 24) q →
      ¬ (s.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions ((tableHdr s.rh j).outer.block 24) q) := by
    rintro q ⟨b, hb, hqb⟩ hnO hf
    rcases hf with hf | hf | hf
    · exact H.notOwned q ⟨b, List.mem_append_right _ hb, hqb⟩ hf
    · exact not_isNone_of_isSome (mapped_byte (H.live b hb).2.1 hqb) hf
    · exact hnO hf
  have rowsF : ∀ {q}, InRange c.rows 192 q → InRange (c.R - 8#64) frameBytes q :=
    fun hq ↦ (rows_frame (c := c) h.frame_noWrap hq).1
  have tabF : ∀ {q}, InRange (tableAddr c j) 32 q → InRange (c.R - 8#64) frameBytes q :=
    fun hq ↦ rowsF (tableAddr_rows hj hq)
  -- `o'`'s block: its capacity holds the new chunk, its block live, mapped, not wrapping.
  have hcap : (tableHdr s.rh j).chunks.length + 1 ≤ o'.cap.toNat := hout'.2.2.2
  have hcap0 : o'.cap ≠ 0 := fun h0 ↦ by rw [h0] at hcap; simp at hcap
  have hOB : o'.block 24 = [(o'.ptr, 24 * o'.cap.toNat)] := VecHdr.block_of_ne hcap0
  have hOlive : (o'.ptr, 24 * o'.cap.toNat) ∈ σ2.live := (hlive _).2 (.inr (.inl (by
    rw [hOB]; exact List.mem_singleton_self _)))
  have hClive : (cp, rowBytes.getD j 0 * chunkRows) ∈ σ2.live := (hlive _).2 (.inr (.inr rfl))
  have hOm : Mapped m5.dmem o'.ptr (24 * o'.cap.toNat) := (hla5.2.2 _ hOlive).1
  have hOnw : NoWrap o'.ptr (24 * o'.cap.toNat) := (hla5.2.2 _ hOlive).2.1
  have hCm : Mapped m5.dmem cp (rowBytes.getD j 0 * chunkRows) := (hla5.2.2 _ hClive).1
  have hCnw : NoWrap cp (rowBytes.getD j 0 * chunkRows) := (hla5.2.2 _ hClive).2.1
  have hOC : Apart o'.ptr (24 * o'.cap.toNat) cp (rowBytes.getD j 0 * chunkRows) :=
    hNd _ (by rw [hOB]; exact List.mem_singleton_self _)
  have hHin : ∀ {q}, InRange (o'.ptr + BitVec.ofNat 64 (24 * (tableHdr s.rh j).chunks.length)) 24 q →
      InRange o'.ptr (24 * o'.cap.toNat) q := fun hq ↦ Hints.inRange_sub (by omega) hq
  have hON : ∀ {q}, InRange o'.ptr (24 * o'.cap.toNat) q → InRegions (o'.block 24 ++ [(cp, rowBytes.getD j 0 * chunkRows)]) q := fun hq ↦
    ⟨_, List.mem_append_left _ (by rw [hOB]; exact List.mem_singleton_self _), hq⟩
  have hCN : ∀ {q}, InRange cp (rowBytes.getD j 0 * chunkRows) q → InRegions (o'.block 24 ++ [(cp, rowBytes.getD j 0 * chunkRows)]) q := fun hq ↦
    ⟨(cp, rowBytes.getD j 0 * chunkRows), List.mem_append_right _ (List.mem_singleton_self _), hq⟩
  have liveNO : ∀ b ∈ σ2.live, ∀ {q}, InRange b.1 b.2 q → ¬ σ2.own q := fun b hb q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_byte hq
    exact hla5.1 b hb i hi
  -- **The push's writes** from `m5`: a runtime frame with nothing given.
  have frameNO : ∀ q, InRange (c.R - 8#64) frameBytes q → ¬ σ2.own q := fun q hq ho ↦
    frameNF q hq (hown5 q ho)
  have hF6 : KeccakGkr.Frame c.rt σ2 σ2 (fun p ↦ m'.dmem.get? p ≠ m5.dmem.get? p)
      (fun _ ↦ False) m5 m' := by
    refine frame_of_safe hF5.2.1 hla5 hgs5 hk' (fun p hp ↦ not_not.1 hp) (fun p hp ↦ ?_)
      (fun l hl i hi hp ↦ ?_)
    · rcases hdiff p hp with h1 | h1 | h1 | h1
      · exact frameNO p h1.1
      · exact frameNO p (tabF h1)
      · exact liveNO _ hOlive (hHin h1)
      · exact liveNO _ hClive h1
    · have hgF := H.got c.frameReg (List.mem_append_left _ List.mem_cons_self) l hl i hi
      rcases hdiff _ hp with h1 | h1 | h1 | h1
      · exact hgF h1.1
      · exact hgF (tabF h1)
      · exact hgs5.2.1 _ hOlive l hl i hi (hHin h1)
      · exact hgs5.2.1 _ hClive l hl i hi h1
  have hF : KeccakGkr.Frame c.rt s.σ σ2 (NewChunkW c s j (o'.block 24 ++ [(cp, rowBytes.getD j 0 * chunkRows)])) (InRegions ((tableHdr s.rh j).outer.block 24)) m m' :=
    (hF5.trans hF6).mono (fun p hp ↦ hp.elim id fun hp ↦ by
        rcases hdiff p hp with h1 | h1 | h1 | h1
        · exact .inr (.inl h1)
        · exact .inr (.inr (.inl h1))
        · exact .inr (.inr (.inr (hON (hHin h1))))
        · exact .inr (.inr (.inr (hCN h1))))
      fun p hp ↦ hp.elim id False.elim
  -- **The rows pushed.**
  have hgetC : (⟨BitVec.ofNat 64 chunkRows, cp⟩ : VecHdr).block (rowBytes.getD j 0) =
      [(cp, rowBytes.getD j 0 * chunkRows)] := by
    rw [VecHdr.block_of_ne (h := ⟨BitVec.ofNat 64 chunkRows, cp⟩)
      (show BitVec.ofNat 64 chunkRows ≠ 0 by decide)]
    rfl
  have hrp : RowsPushed m.dmem m'.dmem c.rows s.rh (s.rh.set j ((tableHdr s.rh j).withChunk o' cp)) e := by
    refine ⟨cs, br, hcs, ?_⟩
    rw [htab]
    have hlenN : (tableHdr s.rh j).chunks.length = n / chunkRows := by rw [hrows.2.2.1]; unfold chunkRows at *; omega
    -- An old chunk header's byte, at `o'` in `m'`, is `((tableHdr s.rh j).outer.block 24)`'s at `m`.
    have hold : ∀ i (hi : i < (tableHdr s.rh j).chunks.length), VecHdrAt m'.dmem (o'.ptr + BitVec.ofNat 64 (24 * i))
        (tableHdr s.rh j).chunks[i] chunkRows := by
      intro i hi
      have hm := (hrows.2.2.2 i hi).2
      have e : min chunkRows (n - chunkRows * i) = chunkRows := by
        rw [hlenN] at hi; unfold chunkRows at *; omega
      rw [e] at hm
      refine VecHdrAt.of_shift hm fun k hk ↦ ?_
      rw [add_ofNat_ofNat, add_ofNat_ofNat, ← hO'bytes _ (by omega)]
      have hq : InRange o'.ptr (24 * o'.cap.toNat) (o'.ptr + BitVec.ofNat 64 (24 * i + k)) :=
        inRange_off0 (by omega)
      by_contra hne
      have hfr := freshN _ (hON hq)
      rcases hdiff _ hne with h1 | h1 | h1 | h1
      · exact frameNF _ h1.1 hfr
      · exact frameNF _ (tabF h1) hfr
      · unfold NoWrap at hOnw
        rw [inRange_off_iff hOnw (by omega)] at h1
        rw [inRange_nw_iff hOnw] at hq
        have : (o'.ptr + BitVec.ofNat 64 (24 * i + k)).toNat = o'.ptr.toNat + (24 * i + k) :=
          toNat_add_of_lt (by omega)
        omega
      · exact not_inRange_of_apart hOC hOnw hCnw hq h1
    -- A byte of the `RowSet` or its blocks.
    have rsNF : ∀ q, InRange c.rows 192 q ∨ InRegions (rowSetBlocks s.rh) q → ¬ InRegions ((tableHdr s.rh j).outer.block 24) q →
        ¬ (s.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions ((tableHdr s.rh j).outer.block 24) q) := by
      rintro q (hq | ⟨b, hb, hqb⟩) hnO
      · exact frameNF q (rowsF hq)
      · exact blockNF q ⟨b, LS.mem_blocks.2.2.2.1 hb, hqb⟩ hnO
    refine RowPushed.of_newChunk H.rows hj hrows hmod h.rows_disjoint hout' hcnt hold hhdr hfs
      (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun q hq h1 h2 h3 h4 ↦ ?_)
    · by_cases hqO : InRegions ((tableHdr s.rh j).outer.block 24) q
      · exact .inl hqO
      · have hfr := freshN q ⟨_, List.mem_append_left _ hq.choose_spec.1, hq.choose_spec.2⟩
        exact .inr ⟨fun hr ↦ rsNF q (.inl hr) hqO hfr, fun hr ↦ rsNF q (.inr hr) hqO hfr⟩
    · have hfr := freshN q (hCN hq)
      have hqO : ¬ InRegions ((tableHdr s.rh j).outer.block 24) q := fun ⟨b, hb, hqb⟩ ↦ by
        have := hObB hb
        obtain ⟨i, hi, rfl⟩ := inRange_byte hq
        rcases hcfresh i hi with h' | h'
        · exact H.notOwned _ ⟨b, List.mem_append_right _ (hObB hb), hqb⟩ h'
        · exact not_isNone_of_isSome (mapped_byte (H.live b (hObB hb)).2.1 hqb) h'
      exact ⟨fun hr ↦ rsNF q (.inl hr) hqO hfr, fun hr ↦ rsNF q (.inr hr) hqO hfr⟩
    · -- Kept: none of the run's writes, not the runtime's, not given.
      have hmq : (m.dmem.get? q).isSome ∧ ¬ s.σ.own q := by
        rcases hq with hq | ⟨b, hb, hqb⟩
        · exact H.frame_mapped (rowsF hq)
        · have hbB := LS.mem_blocks.2.2.2.1 hb
          exact ⟨mapped_byte (H.live b hbB).2.1 hqb,
            H.notOwned q ⟨b, List.mem_append_right _ hbB, hqb⟩⟩
      refine hF.get_eq hmq.2 (fun hw ↦ ?_) h2 hmq.1
      rcases hw with hw | hw | hw | ⟨b, hb, hqb⟩
      · rcases hq with hq | ⟨b, hb, hqb⟩
        · exact h.slot_not_stack (o := 1488) (n := 192) (by decide) hq hw
        · have hbB := LS.mem_blocks.2.2.2.1 hb
          exact not_inRange_of_apart (H.stack.1 b (List.mem_append_left _ hbB))
            (H.disj.1 b (List.mem_append_right _ hbB)) h.stack_noWrap.1 hqb hw
      · rcases hq with hq | ⟨b, hb, hqb⟩
        · exact hw.2.1 (.inr (.inr (.inl hq)))
        · exact hw.2.1 (.inr (.inr (.inr (.inr (.inr (.inr (.inl
            ⟨b, LS.mem_blocks.2.2.2.1 hb, hqb⟩)))))))
      · exact h1 hw
      · rcases List.mem_append.1 hb with hb | hb
        · exact h3 ⟨b, hb, hqb⟩
        · rw [List.mem_singleton.1 hb] at hqb; exact h4 hqb
  -- **The blocks.**
  obtain ⟨K, hB, hB'⟩ := LS.blocks_table s hl hj ((tableHdr s.rh j).withChunk o' cp)
    (s.withChunk σ2 e j o' cp) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
  have hB1 : s.blocks.Perm ((tableHdr s.rh j).outer.block 24 ++
      ((tableHdr s.rh j).chunks.flatMap (·.block (rowBytes.getD j 0)) ++ K)) := by
    refine hB.trans (List.perm_iff_count.2 fun a ↦ ?_)
    simp only [RowsHdr.blocks, List.count_append]; omega
  have hB2 : (s.withChunk σ2 e j o' cp).blocks.Perm
      ((o'.block 24 ++ [(cp, rowBytes.getD j 0 * chunkRows)]) ++ ((tableHdr s.rh j).chunks.flatMap (·.block (rowBytes.getD j 0)) ++ K)) := by
    refine hB'.trans (List.perm_iff_count.2 fun a ↦ ?_)
    simp only [RowsHdr.blocks, RowsHdr.withChunk, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, hgetC, List.count_append]
    omega
  refine h.of_rowBlocks hF (fun p hp ↦ ?_) hrsp' hdf' hrp hB1 hB2 hObR
    (fun b ↦ ?_) (fun b hb ↦ ?_) (fun b hb ↦ ?_) ?_ (fun b hb ↦ ?_)
  · rcases hp with hp | hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inl (tableAddr_rows hj hp)))
    · exact .inr (.inr (.inr hp))
  · rw [hlive b, List.mem_append, List.mem_singleton]
  · rcases List.mem_append.1 hb with hb | hb
    · rcases hO'fresh with he | hf
      · rw [he] at hb; exact .inl hb
      · exact .inr (hf b hb)
    · rw [List.mem_singleton.1 hb]
      exact .inr fun i hi ↦ (hcfresh i hi).elim .inl (fun h ↦ .inr (.inl h))
  · rcases List.mem_append.1 hb with hb | hb
    · rw [hOB, List.mem_singleton] at hb; subst hb
      exact ⟨fun i hi ↦ hk' _ (hOm i hi), hOnw, by omega⟩
    · rw [List.mem_singleton.1 hb]
      exact ⟨fun i hi ↦ hk' _ (hCm i hi), hCnw, Nat.mul_pos (by omega) (by decide)⟩
  · rw [hOB]
    exact List.pairwise_append.2 ⟨List.pairwise_singleton _ _, List.pairwise_singleton _ _,
      fun a ha b hb ↦ by rw [List.mem_singleton.1 ha, List.mem_singleton.1 hb]; exact hOC⟩
  · rcases List.mem_append.1 hb with hb | hb
    · exact hO'S b hb
    · rw [List.mem_singleton.1 hb]; exact hcS

end

end

end ProverX64V3Clmul.Execute.WalkMem
