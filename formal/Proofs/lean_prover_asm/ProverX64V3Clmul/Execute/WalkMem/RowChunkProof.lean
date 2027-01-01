module

public import ProverX64V3Clmul.Execute.WalkMem.RowSwap
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Rows::push` into a new chunk (x86-64): the proof

`newChunkPushOk : NewChunkPushOk rt S` (`RowChunk.lean`): the loop's state after the push into a
new chunk. The run from the loop's state `On c s L m` is a runtime frame (`KeccakGkr.Frame`) from
`m`, stage by stage (`frame_cat`):

- the handler's spills (`On.spill_frame`): nothing given, the runtime's state unchanged;
- `malloc`'s return (`Allocated`): the callees' stack written, the chunk handed out, fresh (the
  runtime's or unmapped bytes), apart from the callees' stack and from the loop's blocks;
- `grow_one`'s return (`GrowOnePostFor`), if the chunks' `Vec` was full: the table's first 16
  bytes written (`frame_gift_writes`), the old block `Ob` given, the new one `Ob` or fresh;
- `On.newChunk_finish`: the push's writes after the calls; the loop's state by `On.of_rowBlocks`
  (`RowSwap.lean`), the rows pushed by `RowPushed.of_newChunk` (`RowPush.lean`).

`grow_one`'s precondition at its call is `rtPre_call` (the runtime's precondition 8 bytes below
the loop's RSP) and the table's header, kept by the spills and `malloc`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverAsm.Model.Trace (esCnt esBc cntBump readCountsN rowCounts countsOf rowCounts_one
  rowCounts_three esCnt_append esBc_append)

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
  ⟨fun p _ ↦ hk p, rt.inv_frame σ _ _ hinv fun p hp ↦ hs p fun h ↦ hW p h hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, fun p hp ↦ hs p fun h ↦ hp (.inr (.inl h)),
    fun _ hp ↦ .inl hp, ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs hs hg, rfl, rfl⟩

/-- **A gift the runtime does not keep is a write**: a byte given (`G`) is given still (`G'`), or
written (`W'`), not the runtime's after and still mapped. -/
theorem frame_gift_writes [Kraken.Labels] {rt : Runtime} {σ σ' : RtState}
    {W G W' G' : BitVec 64 → Prop} {m m' : MachineData} (h : KeccakGkr.Frame rt σ σ' W G m m')
    (hk : KeptOff (fun p ↦ σ.own p ∨ G' p) m.dmem m'.dmem) (hG : ∀ p, G p → G' p ∨ (W' p ∧ ¬ σ'.own p)) :
    KeccakGkr.Frame rt σ σ' (fun p ↦ W p ∨ W' p) G' m m' := by
  obtain ⟨-, hinv, hla, hs, ho, hgs⟩ := h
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
    {e : ProverAsm.Model.Trace.Emit} (hj : j < 6) (htab : tableOf e.ins = j)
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
    (hal : o'.ptr.toNat % 8 = 0 ∧ cp.toNat % 8 = 0)
    (hrsp' : rspOf m' = c.R) (hdf' : m'.df = false) (hk' : Kept m5.dmem m'.dmem)
    (hout' : VecHdrAt m'.dmem (tableAddr c j) o' ((tableHdr s.rh j).chunks.length + 1))
    (hhdr : VecHdrAt m'.dmem (o'.ptr + BitVec.ofNat 64 (24 * (tableHdr s.rh j).chunks.length))
      ⟨BitVec.ofNat 64 chunkRows, cp⟩ 1)
    (hcnt : WordAt m'.dmem (tableAddr c j + 24#64) 8 (n + 1))
    (hfs : ∀ f ∈ rowFields e (rowCounts e (esCnt s.es)) (esBc s.es e.pc.toNat),
      WordAt m'.dmem (cp + BitVec.ofNat 64 f.1) f.2.1 f.2.2)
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
  obtain ⟨-, -, hla5, -, hown5, hgs5, -⟩ := id hF5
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
  have hrp : RowsPushed m.dmem m'.dmem c.rows s.rh (s.rh.set j ((tableHdr s.rh j).withChunk o' cp))
      (esCnt s.es) (esBc s.es) e := by
    unfold RowsPushed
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
    (H.rowsForm.withChunk ⟨(hla5.2.2 _ hOlive).2.2.1, hal.1⟩ ⟨(hla5.2.2 _ hClive).2.2.1, hal.2⟩)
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


/-! ## The calls -/

/-- The calls' writes before the push's: the callees' stack and the handler's spills. -/
def CallW (c : Ctx) (s : LS) (p : BitVec 64) : Prop :=
  InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p ∨ OpScratch c s p

omit [Host] in
/-- **The runtime's precondition at a call** (RSP 8 below `m0`'s), after a run from `m0`, with `S`
of `m0`'s `T` bytes of stack, the gifts off `m0`'s stack. -/
theorem rtPre_call [Kraken.Labels] {rt : Runtime} {σ σ' : RtState} {W G : BitVec 64 → Prop}
    {m0 m : MachineData} {T S : Nat} (h : RtPre rt T σ m0) (hf : KeccakGkr.Frame rt σ σ' W G m0 m)
    (hr : rspOf m = rspOf m0 - 8#64) (hS : S + 8 ≤ T) (hG : ∀ p, G p → ¬ scratchRet m0 T p) :
    RtPre rt S σ' m := by
  obtain ⟨⟨hT, htop, hmap⟩, -, -, hsc, -, hgo⟩ := h
  obtain ⟨hk, hinv, hla, -, ho, hgs, -⟩ := hf
  have hr8 : (rspOf m).toNat = (rspOf m0).toNat - 8 := by
    rw [hr]; exact toNat_sub_of_le (S := 8) (by omega)
  have hin : ∀ p, scratchRet m S p → scratchRet m0 T p := fun p hp ↦ by
    rw [KeccakGkr.scratchRet_iff (by omega) (by omega)] at hp
    rw [KeccakGkr.scratchRet_iff hT htop]
    omega
  have hmap0 : ∀ p, scratchRet m0 T p → (m0.dmem.get? p).isSome = true := fun p hp ↦ by
    unfold scratchRet InRange at hp
    have := hmap _ hp
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  refine ⟨⟨by omega, by omega, fun i hi ↦
      have hs := hin _ (inRange_off0 hi)
      hk _ (fun h ↦ h.elim (hsc _ hs) fun h ↦ hG _ h hs) (hmap0 _ hs)⟩, hinv, hla,
    fun p hp ho' ↦ ?_, hgs, fun l hl i hi hp ↦ hgo l hl i hi (hin _ hp)⟩
  have hp0 := hin p hp
  rcases ho p ho' with h | h | h
  · exact hsc p hp0 h
  · exact not_isNone_of_isSome (hmap0 p hp0) h
  · exact hG p h hp0

omit [Host] in
/-- Two runs in turn, with the same writes and gifts. -/
theorem frame_cat [Kraken.Labels] {rt : Runtime} {σ σ1 σ2 : RtState} {W G : BitVec 64 → Prop}
    {m m1 m2 : MachineData} (h1 : KeccakGkr.Frame rt σ σ1 W G m m1)
    (h2 : KeccakGkr.Frame rt σ1 σ2 W G m1 m2) : KeccakGkr.Frame rt σ σ2 W G m m2 :=
  (h1.trans h2).mono (fun _ hp ↦ hp.elim id id) (fun _ hp ↦ hp.elim id id)

omit [Host] in
/-- **Two `Vec` headers read from the same words are one.** -/
theorem vecHdr_eq_of_words {d : DataMem} {a : BitVec 64} {o o' : VecHdr}
    (hc : WordAt d a 8 o.cap.toNat) (hp : WordAt d (a + 8#64) 8 o.ptr.toNat)
    (hc' : WordAt d a 8 o'.cap.toNat) (hp' : WordAt d (a + 8#64) 8 o'.ptr.toNat) : o' = o := by
  have e1 := wordAt_unique hc' hc
  have e2 := wordAt_unique hp' hp
  cases o; cases o'
  simp only [VecHdr.mk.injEq]
  exact ⟨BitVec.eq_of_toNat_eq e1, BitVec.eq_of_toNat_eq e2⟩

omit [Host] in
/-- The two words of a `Vec` header where memory agrees on its first 16 bytes. -/
theorem words_of_agree {d d' : DataMem} {a : BitVec 64} {o : VecHdr}
    (hc : WordAt d a 8 o.cap.toNat) (hp : WordAt d (a + 8#64) 8 o.ptr.toNat)
    (hag : ∀ i < 16, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    WordAt d' a 8 o.cap.toNat ∧ WordAt d' (a + 8#64) 8 o.ptr.toNat :=
  ⟨hc.of_agree fun i hi ↦ hag i (by omega), hp.of_agree fun i hi ↦ by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_ofNat]
    exact hag _ (by omega)⟩

/-- **A handler's spills after a run from the loop's state**: a runtime frame with nothing given,
for the run's runtime state, its gifts among the loop's blocks. -/
theorem On.spill_frame {L : Nat} {m mA mB : MachineData} (h : On c s L m) {σ : RtState}
    {W G : BitVec 64 → Prop} (hF : KeccakGkr.Frame c.rt s.σ σ W G m mA)
    (hG : ∀ p, G p → InRegions s.blocks p) (hsl : SpillLeaf c s mA mB) :
    ∃ W', KeccakGkr.Frame c.rt σ σ W' (fun _ ↦ False) mA mB ∧ ∀ p, W' p → OpScratch c s p := by
  obtain ⟨hk, W', hs, hW⟩ := hsl
  obtain ⟨-, hinv, hla, -, ho, hgs, -⟩ := hF
  refine ⟨W', frame_of_safe hinv hla hgs hk hs (fun p hp hown ↦ ?_) (fun l hl i hi hp ↦ ?_), hW⟩
  · obtain ⟨hm, hno, hnb, -⟩ := h.spill_facts (hW p hp)
    rcases ho p hown with h' | h' | h'
    · exact hno h'
    · exact not_isNone_of_isSome hm h'
    · exact hnb (hG p h')
  · exact h.held.got c.frameReg (List.mem_append_left _ List.mem_cons_self) l hl i hi (hW _ hp).1

/-- Table `j`'s address as a number: `R + 1488 + 32 j`. -/
theorem On.tableAddr_toNat {L : Nat} {m : MachineData} (h : On c s L m) {j : Nat} (hj : j < 6) :
    (tableAddr c j).toNat = c.R.toNat + (1488 + 32 * j) := by
  obtain ⟨-, hR⟩ := h.stackN
  show (c.slot 1488 + BitVec.ofNat 64 (32 * j)).toNat = _
  unfold Ctx.slot
  rw [add_ofNat_ofNat]
  exact toNat_add_of_lt (a := c.R) (i := 1488 + 32 * j) (by omega)

/-- **A frame byte at `R` or above**: a frame byte off the callees' stack. -/
theorem On.above_R {L : Nat} {m : MachineData} (h : On c s L m) {p : BitVec 64}
    (hp : InRange c.R walkFrame p) :
    InRange (c.R - 8#64) frameBytes p ∧ ¬ InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p := by
  obtain ⟨hS, hR⟩ := h.stackN
  obtain ⟨-, hN1⟩ := h.stack_noWrap
  have hN2 : (c.R - 8#64).toNat = c.R.toNat - 8 := toNat_sub_of_le (S := 8) (by omega)
  have hfb : frameBytes = 2696 := rfl
  have hwf : walkFrame = 2688 := rfl
  have hRR : c.R.toNat = c.R.toNat := rfl
  rw [KeccakGkr.inRange_num (n := walkFrame) hRR (by omega)] at hp
  rw [KeccakGkr.inRange_num (n := frameBytes) hN2 (by omega),
    KeccakGkr.inRange_num (n := c.S + 8) hN1 (by omega)]
  omega

/-- **`malloc`'s return, null or not** (for a walk past it): after the handler's spills (`m1`, the
call) and `malloc`'s return `m2`: mapped memory kept, the frame above `R` as at the call. -/
theorem On.malloc_frame {L : Nat} {m m1 m2 : MachineData} (h : On c s L m) (hsl : SpillLeaf c s m m1)
    (hce : CallEntry c m1) {σ1 : RtState} (hpost : RtPost c.rt c.S s.σ σ1 (fun _ ↦ False) m1 m2) :
    KeptOff s.σ.own m.dmem m2.dmem ∧ (∀ p, InRange c.R walkFrame p → m2.dmem.get? p = m1.dmem.get? p) := by
  have H := h.held
  obtain ⟨W1, F1, -⟩ := h.spill_frame
    (KeccakGkr.Frame.refl (W := fun _ ↦ False) (G := fun _ ↦ False) h.rt) (fun _ h ↦ h.elim) hsl
  have F2 := KeccakGkr.Frame.of_post hpost
  refine ⟨fun p ho hp ↦ F2.kept_at (F1.kept_at hp ho id) ho id, fun p hp ↦ ?_⟩
  obtain ⟨hf, hnS⟩ := h.above_R hp
  obtain ⟨hm, ho⟩ := H.frame_mapped hf
  exact F2.get_eq ho (fun hw ↦ hnS (scratch_callee' hce.1 hw)) id (F1.kept_at hm ho id)

/-- **`malloc`'s return, from the loop's state** (for a walk past it): after the handler's spills
(`m1`, the call) and `malloc`'s return `m2` with a block `cp ≠ 0` of `n` bytes: mapped memory
kept, the frame above `R` as at the call, the block mapped, not wrapping, apart from the loop's
regions and from the callees' stack. -/
theorem On.malloc_ret {L : Nat} {m m1 m2 : MachineData} (h : On c s L m) (hsl : SpillLeaf c s m m1)
    (hce : CallEntry c m1) {σ1 : RtState} {n : Nat} {al : BitVec 64 → Prop}
    (hal : Allocated c.rt c.S s.σ σ1 m1 m2 (reg m2 .rax) n al Host.refuses) (hrax : reg m2 .rax ≠ 0)
    (hn : 0 < n) :
    KeptOff s.σ.own m.dmem m2.dmem ∧
      (∀ p, InRange c.R walkFrame p → m2.dmem.get? p = m1.dmem.get? p) ∧
      Mapped m2.dmem (reg m2 .rax) n ∧ NoWrap (reg m2 .rax) n ∧
      (∀ r ∈ s.regions c, Apart (reg m2 .rax) n r.1 r.2) ∧
      Apart (reg m2 .rax) n (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) := by
  have H := h.held
  obtain ⟨hpost, hal'⟩ := hal
  obtain ⟨-, hhand, -, -⟩ := hal'.1.resolve_left fun h0 ↦ hrax h0.1
  obtain ⟨W1, F1, hW1⟩ := h.spill_frame
    (KeccakGkr.Frame.refl (W := fun _ ↦ False) (G := fun _ ↦ False) h.rt) (fun _ h ↦ h.elim) hsl
  obtain ⟨hnwS, -⟩ := h.stack_noWrap
  obtain ⟨hk, hfr⟩ := h.malloc_frame hsl hce hpost
  refine ⟨hk, hfr, hhand.1, hhand.2.1, fun r hr ↦ ?_,
    (Hints.apart_of_notIn (by omega) hn hnwS
      fun i hi hin ↦ (hhand.2.2 i hi).2.2 ((scratch_callee hce.1).2 hin)).symm⟩
  · -- A region's bytes are mapped at the call and not the runtime's: the block's were not.
    have hrpos : 0 < r.2 := by
      rcases List.mem_append.1 hr with hr | hr
      · exact c.fixedRegs_pos r hr
      · exact H.pos r hr
    have hrm : Mapped m.dmem r.1 r.2 := by
      rcases List.mem_append.1 hr with hr | hr
      · exact H.mapped r hr
      · exact (H.live r hr).2.1
    refine apart_of_fresh (d := m1.dmem) (G := fun _ ↦ False) (fun i hi ↦ (hhand.2.2 i hi).1) hn
      ⟨H.disj.1 r hr, hrpos, fun q hq ↦
        have ho := H.notOwned q ⟨r, hr, hq⟩
        ⟨F1.kept_at (mapped_byte hrm hq) ho id, ho, id⟩⟩

/-- **`grow_one`'s return, from the loop's state** (for a walk past it): after `malloc`'s return
`m2`, the handler's spills (`m3`, the call, RDI table `j`'s address) and `grow_one`'s return `m5`
(`GrowOnePostFor`): the frame above `R` as at the call but the table's first 16 bytes; the table's
`RawVecInner` the grown one `o'`, of capacity `max (2 cap) 4`, its block mapped and not wrapping. -/
theorem On.grow_ret {L : Nat} {m m1 m2 m3 m5 : MachineData} (h : On c s L m)
    (hsl1 : SpillLeaf c s m m1) {σ1 : RtState} {n : Nat} {al : BitVec 64 → Prop}
    (hal : Allocated c.rt c.S s.σ σ1 m1 m2 (reg m2 .rax) n al Host.refuses) (hrax : reg m2 .rax ≠ 0)
    (hn : 0 < n) (hsl3 : SpillLeaf c s m2 m3)
    (hce3 : CallEntry c m3) {j : Nat} (hrdi3 : reg m3 .rdi = tableAddr c j)
    (hpost : GrowOnePostFor 24 8 c.rt c.S σ1 (tableHdr s.rh j).outer m3 m5) :
    (∀ p, InRange c.R walkFrame p → ¬ InRange (tableAddr c j) 16 p →
      m5.dmem.get? p = m3.dmem.get? p) ∧
    (∀ r ∈ c.fixedRegs, Mapped m5.dmem r.1 r.2) ∧ Mapped m5.dmem (reg m2 .rax) n ∧
    ∃ o' : VecHdr, RawVecAt m5.dmem (tableAddr c j) o' ∧
      o'.cap.toNat = max (2 * (tableHdr s.rh j).outer.cap.toNat) 4 ∧
      Mapped m5.dmem o'.ptr (24 * o'.cap.toNat) ∧ NoWrap o'.ptr (24 * o'.cap.toNat) ∧
      (∀ r ∈ c.fixedRegs, Apart o'.ptr (24 * o'.cap.toNat) r.1 r.2) ∧
      Apart o'.ptr (24 * o'.cap.toNat) (reg m2 .rax) n := by
  have H := h.held
  obtain ⟨W1, F1, hW1⟩ := h.spill_frame
    (KeccakGkr.Frame.refl (W := fun _ ↦ False) (G := fun _ ↦ False) h.rt) (fun _ h ↦ h.elim) hsl1
  have F2 := KeccakGkr.Frame.of_post hal.1
  obtain ⟨W3, F3, hW3⟩ := h.spill_frame (F1.trans F2)
    (fun _ h ↦ by rcases h with h | h <;> exact h.elim) hsl3
  obtain ⟨σ2, o', hrt2, hraw, hcap, -, -, hbl, -, hlive2, hmoved, -, -, -⟩ := hpost
  -- Table `j`'s chunks' `Vec`'s block is one of the loop's.
  have hObB : ∀ {b}, b ∈ (tableHdr s.rh j).outer.block 24 → b ∈ s.blocks := fun {b} hb ↦ by
    have hj6 : j < s.rh.length := by
      by_contra hj
      have : tableHdr s.rh j = ⟨⟨0, 8⟩, []⟩ := by
        simp [tableHdr, List.getD_eq_getElem?_getD, show s.rh.length ≤ j by omega]
      rw [this] at hb; simp [VecHdr.block] at hb
    have hT : tableHdr s.rh j = s.rh[j] := by simp [tableHdr, List.getD_eq_getElem?_getD, hj6]
    exact LS.mem_blocks.2.2.2.1 (mem_rowSetBlocks H.rows.1 (by rw [H.rows.1] at hj6; exact hj6)
      (by rw [← hT]; exact List.mem_append_left _ hb))
  have hc0 : o'.cap ≠ 0 := fun h0 ↦ by rw [h0] at hcap; simp at hcap; omega
  have hOB : o'.block 24 = [(o'.ptr, 24 * o'.cap.toNat)] := VecHdr.block_of_ne hc0
  have hOin : (o'.ptr, 24 * o'.cap.toNat) ∈ o'.block 24 := by rw [hOB]; exact List.mem_singleton_self _
  -- A byte mapped and not the runtime's stays so up to `grow_one`'s call.
  have hk3 : ∀ p, (m.dmem.get? p).isSome → ¬ s.σ.own p → (m3.dmem.get? p).isSome ∧ ¬ σ1.own p := fun p hm ho ↦ by
    have hm1 := F1.kept_at hm ho id
    have ho1 : ¬ σ1.own p := fun ho1 ↦ by
      rcases hal.1.2.2.2.2.1 p ho1 with h' | h' | h'
      · exact ho h'
      · exact not_isNone_of_isSome hm1 h'
      · exact h'
    exact ⟨F3.kept_at (F2.kept_at hm1 ho id) ho1 id, ho1⟩
  obtain ⟨-, hhand, -, hlive1⟩ := hal.2.1.resolve_left fun h0 ↦ hrax h0.1
  have hla1 : LiveApart σ1 m2.dmem := hal.1.2.2.1
  have hpw1 : ((reg m2 .rax, n) :: s.σ.live).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := by
    have := hla1.2.1; unfold LiveDisjoint at this; rwa [hlive1] at this
  have hCnOb : ((reg m2 .rax, n) : Region) ∉ (tableHdr s.rh j).outer.block 24 := fun hb ↦ by
    have := (List.pairwise_cons.1 hpw1).1 _ (H.live _ (hObB hb)).1
    unfold Apart at this; dsimp only at this; omega
  have hCin : ((reg m2 .rax, n) : Region) ∈ ((tableHdr s.rh j).outer.block 24).foldl List.erase σ1.live :=
    (mem_foldl_erase_block (by decide) hla1.2.1).2 ⟨by rw [hlive1]; exact List.mem_cons_self, hCnOb⟩
  refine ⟨fun p hp hnt ↦ ?_, fun r hr i hi ↦ ?_,
    (hrt2.2.2.1.2.2 _ (by rw [hlive2]; exact List.mem_append_right _ hCin)).1,
    o', by rw [← hrdi3]; exact hraw, hcap, ?_, ?_, fun r hr ↦ ?_, ?_⟩
  · obtain ⟨hf, hnS⟩ := h.above_R hp
    obtain ⟨hm, ho⟩ := H.frame_mapped hf
    refine (KeccakGkr.Frame.of_postRel hrt2 fun _ ↦ .inr).get_eq (hk3 p hm ho).2
      (fun hw ↦ hnS (scratch_callee' hce3.1 hw)) (fun hg ↦ ?_) (hk3 p hm ho).1
    · rcases hg with hg | ⟨b, hb, hpb⟩
      · rw [hrdi3] at hg; exact hnt hg
      · have hbB : b ∈ s.blocks := LS.mem_blocks.2.2.2.1 (mem_rowSetBlocks H.rows.1
          (show j < 6 by
            by_contra hj
            have : tableHdr s.rh j = ⟨⟨0, 8⟩, []⟩ := by
              simp [tableHdr, List.getD_eq_getElem?_getD, H.rows.1, show 6 ≤ j by omega]
            rw [this] at hb; simp [VecHdr.block] at hb)
          (by
            have hj6 : j < s.rh.length := by
              by_contra hj
              have : tableHdr s.rh j = ⟨⟨0, 8⟩, []⟩ := by
                simp [tableHdr, List.getD_eq_getElem?_getD, show s.rh.length ≤ j by omega]
              rw [this] at hb; simp [VecHdr.block] at hb
            have hT : tableHdr s.rh j = s.rh[j] := by
              simp [tableHdr, List.getD_eq_getElem?_getD, hj6]
            rw [← hT]; exact List.mem_append_left _ hb))
        exact H.frame_not_block hf ⟨b, hbB, hpb⟩
  · have hin : InRange r.1 r.2 (r.1 + BitVec.ofNat 64 i) := Hints.inRange_off0 hi
    have hq := hk3 _ (H.mapped r hr i hi) (H.notOwned _ ⟨r, List.mem_append_left _ hr, hin⟩)
    exact hrt2.1.2 _ (fun h ↦ h.elim hq.2 fun ⟨b, hb, hqb⟩ ↦
      H.fixed_not_block hr hin ⟨b, hObB hb, hqb⟩) hq.1
  · exact (hbl _ hOin).2.1
  · exact (hbl _ hOin).2.2
  · -- The new block is the old one, apart from the fixed regions, or fresh.
    have hrR : r ∈ s.regions c := List.mem_append_left _ hr
    rcases hmoved with he | hd
    · rw [he] at hOin
      exact ((List.pairwise_append.1 H.disj.2).2.2 r hr _ (hObB hOin)).symm
    · refine apart_of_fresh (d := m3.dmem) (σ := σ1) (fun i hi ↦ ((hd _ hOin).2.2 i hi).1)
        (by omega) ⟨H.disj.1 r hrR, c.fixedRegs_pos r hr, fun q hq ↦ ?_⟩
      have hm := mapped_byte (H.mapped r hr) hq
      have hq3 := hk3 q hm (H.notOwned q ⟨r, hrR, hq⟩)
      refine ⟨hq3.1, hq3.2, fun hob ↦ ?_⟩
      · obtain ⟨b, hb, hqb⟩ := hob
        exact H.fixed_not_block hr hq ⟨b, hObB hb, hqb⟩
  · -- The new block and the chunk are both live after `grow_one`.
    have hpw2 := hrt2.2.2.1.2.1
    unfold LiveDisjoint at hpw2
    rw [hlive2] at hpw2
    exact pairwise_of_sublist hpw2 (sublist_pair_append hOin hCin)

/-- **`Rows::push` into a new chunk keeps the loop's state** (`NewChunkPushOk`), for every runtime
and callees' stack. -/
theorem newChunkPushOk (rt : Runtime) (S : Nat) : NewChunkPushOk rt S := by
  intro c s L m m1 j n e hrt hS h hj htab hrows hmod hsl1 hce1 hrdi1
  subst hrt hS
  have H := h.held
  obtain ⟨hS8, hRtop⟩ := h.stackN
  obtain ⟨hnwS, hN1⟩ := h.stack_noWrap
  have hTN := h.tableAddr_toNat hj
  have hfb : frameBytes = 2696 := rfl
  have hl : s.rh.length = 6 := H.rows.1
  have hj' : j < s.rh.length := by omega
  have hT : tableHdr s.rh j = s.rh[j] := by simp [tableHdr, List.getD_eq_getElem?_getD, hj']
  have hObB : ∀ {b}, b ∈ (tableHdr s.rh j).outer.block 24 → b ∈ s.blocks := fun hb ↦
    LS.mem_blocks.2.2.2.1 (mem_rowSetBlocks hl hj (by rw [← hT]; exact List.mem_append_left _ hb))
  have hsz : 16 ≤ rowBytes.getD j 0 := by interval_cases j <;> decide
  -- Table `j`'s bytes: frame bytes `Held` reads, off the callees' stack.
  have tabF : ∀ {q}, InRange (tableAddr c j) 32 q → InRange (c.R - 8#64) frameBytes q :=
    fun hq ↦ (rows_frame (c := c) h.frame_noWrap (tableAddr_rows hj hq)).1
  have tabNW : ∀ {q}, InRange (tableAddr c j) 32 q → ¬ CallW c s q := fun hq hw ↦ by
    rcases hw with hw | hw
    · exact h.slot_not_stack (o := 1488) (n := 192) (by decide) (tableAddr_rows hj hq) hw
    · exact hw.2.1 (.inr (.inr (.inl (tableAddr_rows hj hq))))
  -- A byte of `Ob`'s: a block's, off the calls' writes.
  have obFacts : ∀ {q}, InRegions ((tableHdr s.rh j).outer.block 24) q →
      (m.dmem.get? q).isSome ∧ ¬ s.σ.own q ∧ ¬ CallW c s q := by
    rintro q ⟨b, hb, hqb⟩
    have hbB := hObB hb
    refine ⟨mapped_byte (H.live b hbB).2.1 hqb,
      H.notOwned q ⟨b, List.mem_append_right _ hbB, hqb⟩, fun hw ↦ ?_⟩
    rcases hw with hw | hw
    · exact not_inRange_of_apart (H.stack.1 b (List.mem_append_left _ hbB))
        (H.disj.1 b (List.mem_append_right _ hbB)) hnwS hqb hw
    · exact H.frame_not_block hw.1 ⟨b, hbB, hqb⟩
  -- **`malloc`'s call.**
  obtain ⟨W1, F1, hW1⟩ := h.spill_frame
    (KeccakGkr.Frame.refl (W := fun _ ↦ False) (G := fun _ ↦ False) h.rt) (fun _ h ↦ h.elim) hsl1
  have F1' : KeccakGkr.Frame c.rt s.σ s.σ (CallW c s) (fun _ ↦ False) m m1 :=
    F1.mono (fun p hp ↦ .inr (hW1 p hp)) fun _ h ↦ h
  refine ⟨⟨rtPre_call h.rt F1' (by rw [hce1.1, h.rsp]) (le_refl _) (fun _ h ↦ h.elim), hce1.2⟩, ?_⟩
  intro σ1 m2 hal hrax hrsp2 hdf2
  obtain ⟨hpost1, hal'⟩ := hal
  obtain ⟨-, hhand, hca, hlive1⟩ := hal'.1.resolve_left fun h0 ↦ hrax h0.1
  have hca8 : (reg m2 .rax).toNat % 8 = 0 := hca 3 (by decide)
    (show 8 ≤ _ from le_trans (by decide) (Nat.mul_le_mul hsz (show 1 ≤ chunkRows by decide)))
  have F2 : KeccakGkr.Frame c.rt s.σ σ1 (CallW c s) (fun _ ↦ False) m1 m2 :=
    (KeccakGkr.Frame.of_post hpost1).mono (fun p hp ↦ .inl (scratch_callee' hce1.1 hp)) fun _ h ↦ h
  have F12 := frame_cat F1' F2
  have hla1 : LiveApart σ1 m2.dmem := hpost1.2.2.1
  -- The chunk: fresh, apart from the callees' stack and from `Ob`.
  have hcfresh : ∀ i < rowBytes.getD j 0 * chunkRows, s.σ.own (reg m2 .rax + BitVec.ofNat 64 i) ∨
      (m.dmem.get? (reg m2 .rax + BitVec.ofNat 64 i)).isNone := fun i hi ↦ by
    rcases (hhand.2.2 i hi).1 with h' | h' | h'
    · exact .inl h'
    · exact (F1.none_at h').imp_left fun h ↦ h.resolve_right id
    · exact h'.elim
  have hcS : Apart (reg m2 .rax) (rowBytes.getD j 0 * chunkRows)
      (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) :=
    (Hints.apart_of_notIn (by omega) (Nat.mul_pos (by omega) (by decide)) hnwS
      fun i hi hin ↦ (hhand.2.2 i hi).2.2 ((scratch_callee hce1.1).2 hin)).symm
  have hpw1 : ((reg m2 .rax, rowBytes.getD j 0 * chunkRows) :: s.σ.live).Pairwise
      fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := by
    have := hla1.2.1; unfold LiveDisjoint at this; rwa [hlive1] at this
  have hCOb : ∀ b ∈ (tableHdr s.rh j).outer.block 24,
      Apart (reg m2 .rax) (rowBytes.getD j 0 * chunkRows) b.1 b.2 := fun b hb ↦
    (List.pairwise_cons.1 hpw1).1 b (H.live b (hObB hb)).1
  have hCnOb : ((reg m2 .rax, rowBytes.getD j 0 * chunkRows) : Region) ∉
      (tableHdr s.rh j).outer.block 24 := fun hb ↦ by
    have := hCOb _ hb
    unfold Apart at this
    dsimp only at this
    have : 0 < rowBytes.getD j 0 * chunkRows := Nat.mul_pos (by omega) (by decide)
    omega
  have hObLive : ∀ b ∈ (tableHdr s.rh j).outer.block 24, b ∈ s.σ.live := fun b hb ↦
    (H.live b (hObB hb)).1
  -- `Ob`'s bytes up to its capacity, kept by the calls before `grow_one`.
  have obByte : ∀ i < 24 * (tableHdr s.rh j).outer.cap.toNat,
      InRegions ((tableHdr s.rh j).outer.block 24)
        ((tableHdr s.rh j).outer.ptr + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hc0 : (tableHdr s.rh j).outer.cap ≠ 0 := fun h0 ↦ by simp [h0] at hi
    rw [VecHdr.block_of_ne hc0]
    exact ⟨_, List.mem_singleton_self _, inRange_off0 hi⟩
  have hlenCap : (tableHdr s.rh j).chunks.length ≤ (tableHdr s.rh j).outer.cap.toNat :=
    hrows.1.2.2.2
  refine ⟨fun m3 hsl3 hce3 hrdi3 hfull ↦ ?_, fun m5 m' hm5 hrsp' hdf' hk' o' hout' h16 hhdr hcnt hfs
    hdiff ↦ ?_⟩
  · -- **`grow_one`'s precondition.**
    obtain ⟨W3, F3, hW3⟩ := h.spill_frame F12 (fun _ h ↦ h.elim) hsl3
    have F123 := frame_cat F12 (F3.mono (fun p hp ↦ .inr (hW3 p hp)) fun _ h ↦ h)
    have tabKeep : ∀ q, InRange (tableAddr c j) 32 q → m3.dmem.get? q = m.dmem.get? q :=
      fun q hq ↦ F123.get_eq (H.frame_mapped (tabF hq)).2 (tabNW hq) id (H.frame_mapped (tabF hq)).1
    have e8 : rspOf m3 - BitVec.ofNat 64 c.S = c.R - BitVec.ofNat 64 (c.S + 8) := by
      rw [hce3.1, BitVec.ofNat_add]; abel
    refine ⟨.of_push h.align hce3.1 hce3.2, rtPre_call h.rt F123 (by rw [hce3.1, h.rsp]) (le_refl _) (fun _ h ↦ h.elim),
      ?_, ?_, fun b hb ↦ ?_, ?_, fun q hq hown ↦ ?_, fun l hl i hi hq ↦ ?_⟩
    · rw [hrdi3]
      exact words_of_agree hrows.1.1 hrows.1.2.1 fun i hi ↦ tabKeep _ (inRange_off0 (by omega))
    · by_cases hc0 : (tableHdr s.rh j).outer.cap = 0
      · simp [hc0]
      · have hb : ((tableHdr s.rh j).outer.ptr, 24 * (tableHdr s.rh j).outer.cap.toNat) ∈
            (tableHdr s.rh j).outer.block 24 := by
          rw [VecHdr.block_of_ne hc0]; exact List.mem_singleton_self _
        exact (h.rt.2.2.1.2.2 _ (hObLive _ hb)).2.2.2.1
    · refine ⟨by rw [hlive1]; exact List.mem_cons_of_mem _ (hObLive b hb),
        fun i hi ↦ let f := obFacts ⟨b, hb, inRange_off0 hi⟩; F123.kept_at f.1 f.2.1 id, (H.live b (hObB hb)).2.2⟩
    · rw [hrdi3]
      unfold stackRegion
      rw [e8]
      have hFd := H.disj
      rw [regions_cons] at hFd
      have hFb := (List.pairwise_cons.1 hFd.2).1
      refine ⟨fun r hr ↦ ?_, List.pairwise_cons.2 ⟨fun r hr ↦ ?_,
        List.pairwise_cons.2 ⟨fun r hr ↦ ?_, VecHdr.block_pairwise⟩⟩⟩
      · rcases List.mem_cons.1 hr with rfl | hr
        · unfold NoWrap; dsimp only; rw [hTN]; omega
        rcases List.mem_cons.1 hr with rfl | hr
        · exact hnwS
        · exact H.disj.1 r (List.mem_append_right _ (hObB hr))
      · rcases List.mem_cons.1 hr with rfl | hr
        · unfold Apart; dsimp only; rw [hTN, hN1]; omega
        · have hap := hFb r (List.mem_append_right _ (hObB hr))
          unfold Apart at hap ⊢
          simp only [Ctx.frameReg] at hap
          rw [toNat_sub_of_le (S := 8) (by omega)] at hap
          dsimp only
          rw [hTN]
          have : walkFrame = 2688 := rfl
          omega
      · exact (H.stack.1 r (List.mem_append_left _ (hObB hr))).symm
    · obtain ⟨r, hr, hq⟩ := hq
      rw [List.mem_singleton.1 hr, hrdi3] at hq
      have hq32 := inRange_mono (show 16 ≤ 32 by decide) hq
      rcases F123.2.2.2.2.1 q hown with h' | h' | h'
      · exact (H.frame_mapped (tabF hq32)).2 h'
      · exact not_isNone_of_isSome (H.frame_mapped (tabF hq32)).1 h'
      · exact h'
    · rw [hrdi3] at hq
      exact H.got c.frameReg (List.mem_append_left _ List.mem_cons_self) l hl i hi
        (tabF (inRange_mono (show 16 ≤ 32 by decide) hq))
  · -- **The push's end**, after `malloc` alone or `grow_one` too.
    rcases hm5 with rfl | ⟨m3, hsl3, hce3, hrdi3, hfull, hpost, hrsp5⟩
    · -- `malloc` alone: the chunks' `Vec` as it was.
      have tabKeep : ∀ q, InRange (tableAddr c j) 32 q → m5.dmem.get? q = m.dmem.get? q :=
        fun q hq ↦ F12.get_eq (H.frame_mapped (tabF hq)).2 (tabNW hq) id (H.frame_mapped (tabF hq)).1
      have hw := words_of_agree hrows.1.1 hrows.1.2.1 (d' := m'.dmem) fun i hi ↦
        (h16 i hi).trans (tabKeep _ (inRange_off0 (by omega)))
      have ho' : o' = (tableHdr s.rh j).outer := vecHdr_eq_of_words hw.1 hw.2 hout'.1 hout'.2.1
      subst ho'
      refine ⟨σ1, h.newChunk_finish hj htab hrows hmod
        (F12.mono (fun p hp ↦ hp.elim .inl fun hp ↦ .inr (.inl hp)) fun _ h ↦ h.elim)
        (fun b ↦ ?_) (fun b hb ↦ (hCOb b hb).symm) (.inl rfl)
        (fun b hb ↦ H.stack.1 b (List.mem_append_left _ (hObB hb))) (fun i hi ↦ ?_) hcfresh hcS
        ⟨(H.rowsForm _ (hT ▸ List.getElem_mem hj')).1.2, hca8⟩ hrsp' hdf' hk' hout' hhdr hcnt hfs hdiff⟩
      · rw [hlive1, List.mem_cons]
        constructor
        · rintro (rfl | hb)
          · exact .inr (.inr rfl)
          · by_cases hbO : b ∈ (tableHdr s.rh j).outer.block 24
            · exact .inr (.inl hbO)
            · exact .inl ⟨hb, hbO⟩
        · rintro (⟨hb, -⟩ | hb | rfl)
          · exact .inr hb
          · exact .inr (hObLive b hb)
          · exact .inl rfl
      · obtain ⟨hm, ho, hw⟩ := obFacts (obByte i (by omega))
        exact F12.get_eq ho hw id hm
    · -- `grow_one`: the chunks' `Vec` grown.
      obtain ⟨W3, F3, hW3⟩ := h.spill_frame F12 (fun _ h ↦ h.elim) hsl3
      have F123 := frame_cat F12 (F3.mono (fun p hp ↦ .inr (hW3 p hp)) fun _ h ↦ h)
      obtain ⟨σ2, h', hrt2, hraw5, -, -, hoa, -, hbytes, hlive2, hmoved, hno2, hdisj2, -⟩ := hpost
      have F4 := frame_gift_writes (KeccakGkr.Frame.of_postRel hrt2 fun _ ↦ .inr)
        (G' := InRegions ((tableHdr s.rh j).outer.block 24)) (W' := InRange (tableAddr c j) 32) hrt2.1.2
        fun p hp ↦ hp.elim (fun hq ↦ .inr ⟨inRange_mono (show 16 ≤ 32 by decide) (hrdi3 ▸ hq),
          hno2 p ⟨_, List.mem_singleton_self _, hq⟩⟩) .inl
      have hF5 := frame_cat
        (F123.mono (W' := NewChunkW c s j (h'.block 24 ++
            [(reg m2 .rax, rowBytes.getD j 0 * chunkRows)]))
          (fun p hp ↦ hp.elim .inl fun hp ↦ .inr (.inl hp)) fun _ h ↦ h.elim)
        (F4.mono (fun p hp ↦ hp.elim (fun hp ↦ .inl (scratch_callee' hce3.1 hp))
          fun hp ↦ .inr (.inr (.inl hp))) fun _ h ↦ h)
      have hw := words_of_agree hraw5.1 hraw5.2 (d' := m'.dmem) fun i hi ↦ by
        rw [hrdi3]; exact h16 i hi
      rw [hrdi3] at hw
      have ho' : o' = h' := vecHdr_eq_of_words hw.1 hw.2 hout'.1 hout'.2.1
      subst ho'
      have hla2 : LiveApart σ2 m5.dmem := hrt2.2.2.1
      have hmemE : ∀ b, b ∈ σ2.live ↔ b ∈ o'.block 24 ∨
          ((b = (reg m2 .rax, rowBytes.getD j 0 * chunkRows) ∨ b ∈ s.σ.live) ∧
            b ∉ (tableHdr s.rh j).outer.block 24) := fun b ↦ by
        rw [hlive2, List.mem_append, mem_foldl_erase_block (by decide) hla1.2.1, hlive1,
          List.mem_cons]
      refine ⟨σ2, h.newChunk_finish hj htab hrows hmod hF5 (fun b ↦ ?_) (fun b hb ↦ ?_) ?_
        (fun b hb ↦ ?_) (fun i hi ↦ ?_) hcfresh hcS ⟨hoa, hca8⟩ hrsp' hdf' hk' hout' hhdr hcnt hfs hdiff⟩
      · rw [hmemE]
        constructor
        · rintro (hb | ⟨rfl | hb, hbO⟩)
          · exact .inr (.inl hb)
          · exact .inr (.inr rfl)
          · exact .inl ⟨hb, hbO⟩
        · rintro (⟨hb, hbO⟩ | hb | rfl)
          · exact .inr ⟨.inr hb, hbO⟩
          · exact .inl hb
          · exact .inr ⟨.inl rfl, hCnOb⟩
      · have hpw2 := hla2.2.1
        unfold LiveDisjoint at hpw2
        rw [hlive2] at hpw2
        exact pairwise_of_sublist hpw2 (sublist_pair_append hb
          ((mem_foldl_erase_block (by decide) hla1.2.1).2
            ⟨by rw [hlive1]; exact List.mem_cons_self, hCnOb⟩))
      · rcases hmoved with he | hd
        · exact .inl he
        · refine .inr fun b hb i hi ↦ ?_
          rcases ((hd b hb).2.2 i hi).1 with h' | h' | h'
          · rcases F12.2.2.2.2.1 _ h' with h'' | h'' | h''
            · exact .inl h''
            · exact .inr (.inl h'')
            · exact h''.elim
          · exact (F123.none_at h').elim (fun h ↦ .inl (h.resolve_right id)) fun h ↦ .inr (.inl h)
          · exact .inr (.inr h')
      · have hst := (List.pairwise_cons.1 (List.pairwise_cons.1 hdisj2.2).2).1 b hb
        unfold stackRegion at hst
        have e8 : rspOf m3 - BitVec.ofNat 64 c.S = c.R - BitVec.ofNat 64 (c.S + 8) := by
          rw [hce3.1, BitVec.ofNat_add]; abel
        rw [e8] at hst
        exact hst.symm
      · have hi' : i < 24 * (tableHdr s.rh j).outer.cap.toNat := by omega
        have hlenB : i < (bytesOf m3.dmem (tableHdr s.rh j).outer.ptr
            (24 * (tableHdr s.rh j).outer.cap.toNat)).length := by simpa [bytesOf] using hi'
        rw [hbytes i hlenB]
        obtain ⟨hm, ho, hw⟩ := obFacts (obByte i hi')
        have hk3 := F123.get_eq ho hw id hm
        simp only [bytesOf, List.getElem_map, List.getElem_range]
        rw [hk3]
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hm
        rw [hv]
        rfl

end

end

#guard_axioms newChunkPushOk

end ProverX64V3Clmul.Execute.WalkMem
