module

public import ProverX64V3Clmul.Pool.FinishCall.WitnessTwo.Places

/-!
# The witness of `finish`'s two passes: `L567`

`finPre`: what `first_pass` and `append_call_of_passes` take at `finish`'s first block holds of the witness, the pool of two threads ready
(`entry`). `pcs`: so does the bound on the rows' pcs, `SrcPcs`.

The runtime's state (`rtAt`), the scratches (`tlsScratch`) and the pool's words (`poolAt`, `idle`) are shown at each stage.
-/

namespace ProverX64V3Clmul.Pool.FinishCall.WitnessTwo

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (Tbl InLive Parts)

@[expose] public section

attribute [local instance] witLabels

variable {L s : Nat}

/-! ## The runtime's state, at each stage -/

/-- Two blocks of the witness are apart. -/
theorem disjoint (hL : 0 < L ∧ L ≤ 65) : LiveDisjoint (sig L s) := by
  have hi : itemOff.Pairwise fun x y ↦ x.1 + x.2 ≤ y.1 := by decide
  show (blocks L s).Pairwise _
  unfold blocks
  refine List.pairwise_append.2 ⟨?_, List.pairwise_append.2 ⟨?_, List.pairwise_flatMap.2 ⟨fun j hj ↦ ?_, ?_⟩, fun b hb b' hb' ↦ ?_⟩, fun b hb b' hb' ↦ ?_⟩
  · unfold heap
    split
    · exact List.pairwise_singleton _ _
    · split
      · refine List.pairwise_cons.2 ⟨fun b hb ↦ ?_, List.pairwise_singleton _ _⟩
        rw [List.mem_singleton.1 hb]
        unfold Apart
        simp only [BitVec.toNat_ofNat]
        omega
      · exact List.Pairwise.nil
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Apart, BitVec.toNat_ofNat]
    exact ⟨by omega, by omega, by omega, fun _ h ↦ h.elim, List.Pairwise.nil⟩
  · have hj := List.mem_range.1 hj
    refine List.pairwise_map.2 (hi.imp_of_mem fun {x y} hx hy h ↦ ?_)
    unfold Apart
    rw [itemB_toNat (by omega) hx, itemB_toNat (by omega) hy]
    exact .inl (by show _ + x.2 ≤ _; omega)
  · refine (List.pairwise_lt_range (n := L)).imp_of_mem fun {j j'} hj hj' h b hb b' hb' ↦ ?_
    have hj := List.mem_range.1 hj
    have hj' := List.mem_range.1 hj'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb'
    unfold Apart
    rw [itemB_toNat (by omega) hx, itemB_toNat (by omega) hy]
    have := item_bound hx
    exact .inl (by show _ + x.2 ≤ _; omega)
  · obtain ⟨j, hj, hb'⟩ := List.mem_flatMap.1 hb'
    have hj := List.mem_range.1 hj
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb'
    unfold Apart
    rw [itemB_toNat (by omega) hx]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> (simp only [BitVec.toNat_ofNat]; omega)
  · have h1 := heap_bound hL hb
    have h2 : b' ∈ blocks L 0 := List.mem_append_right _ hb'
    have h3 := block_bound hL h2
    unfold Apart
    rcases h3.2 with ⟨-, -, h⟩ | h | h
    · have := h _ (Nat.le_refl _) (by omega)
      unfold Taken at this
      omega
    · omega
    · omega

theorem liveApart (hL : 0 < L ∧ L ≤ 65) : LiveApart (sig L s) (mem L s) := by
  refine ⟨fun b hb i hi ho ↦ ?_, disjoint hL, fun b hb ↦ ?_⟩
  · have hb' := (block_bound hL hb).2
    have e : (b.1 + BitVec.ofNat 64 i).toNat = b.1.toNat + i := by bv_omega
    have ho := own_iff ho
    rw [e] at ho
    rcases hb' with ⟨h1, h2, h3⟩ | h | h
    · have := h3 (b.1.toNat + i) (by omega) (by omega)
      rcases ho with ho | ho
      · omega
      · exact ho.2.2 this
    · omega
    · omega
  · have hb' := block_bound hL hb
    have h : 0x12000 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x59000 := by omega
    refine ⟨fun i hi ↦ ?_, by unfold NoWrap; omega, fun e ↦ ?_, by omega, hb'.1, by omega⟩
    · have e : (b.1 + BitVec.ofNat 64 i).toNat = b.1.toNat + i := by bv_omega
      exact mapped (by omega) (by omega)
    · rw [e] at h
      simp at h

theorem gotSlots (hL : 0 < L ∧ L ≤ 65) : GotSlots (sig L s) (mem L s) := by
  refine ⟨fun l hl ↦ ?_, fun b hb ↦ ?_, gotPairwise_of (base := 0x10D00) fun l hl ↦ gotAddr_toNat hl⟩
  · have e := gotAddr_toNat hl
    have hj := (got_labels l hl).2
    refine ⟨?_, by unfold NoWrap; omega, fun i hi ho ↦ ?_⟩
    · rw [l_syms l (List.mem_append_left _ hl)]
      exact wzero (lo := 0x10D00) (N := 104) (by omega) (by omega) (by decide +kernel)
    · have := gotAddr_add hl hi
      have := own_iff ho
      omega
  · have := (block_bound hL hb).2
    exact gotApart (by omega) (by omega)

theorem inv : rt.Inv (sig L s) (mem L s) := by
  refine ⟨rfl, rfl, fun i h0 hn ↦ ?_⟩
  obtain rfl : i = 1 := Classical.byContradiction fun h1 ↦ hn (by
    show tls i = 0
    unfold tls; rw [ite_eq_right (by omega), ite_eq_right h1]; rfl)
  have e : (sig L s).tls 1 + 0x90#64 = 0x10490#64 := rfl
  have et : (sig L s).thr 1 = 0x12400#64 := rfl
  unfold ThreadRec
  rw [e, et]
  exact ⟨fun q hq ↦ .inl (rg (a := 0x10490#64) (n := 8) hq (by decide)), 0x12410, by w_at, fun _ ↦ by decide, fun h ↦ absurd h (by decide)⟩

theorem rtAt (hL : 0 < L ∧ L ≤ 65) : RtAt rt (sig L s) (mem L s) := ⟨inv, liveApart hL, gotSlots hL⟩

/-- Worker `1`'s lines at a stage, by case. -/
theorem line1_cases : ((s = 1 ∧ line1 s = (0x58400#64, 1)) ∨ (s = 2 ∧ line1 s = (0x58440#64, 2))) ∨ line1 s = (0#64, 0) := by
  unfold line1
  by_cases h1 : s = 1
  · exact .inl (.inl ⟨h1, ite_eq_left h1⟩)
  · by_cases h2 : s = 2
    · exact .inl (.inr ⟨h2, by rw [ite_eq_right h1, ite_eq_left h2]⟩)
    · exact .inr (by rw [ite_eq_right h1, ite_eq_right h2])

/-- **The workers' scratches at each stage.** -/
theorem tlsScratch (hL : 0 < L ∧ L ≤ 65) : TlsScratch (sig L s) 2 tls 0 (lns s) (mem L s) := by
  intro i hi
  refine ⟨?_, fun h ↦ ?_, fun j hj hij p hp hp' ↦ ?_, fun p hp ↦ ⟨fun ho ↦ ?_, fun hl ↦ ?_⟩, rfl, fun p hp ↦ ⟨?_, fun ho ↦ ?_, fun j hj hc ↦ ?_⟩,
    fun p hp b hb hin ↦ ?_⟩
  · have hm : ∀ {a : BitVec 64}, 0x10300 ≤ a.toNat ∧ a.toNat ≤ 0x10400 → Mapped (mem L s) a scratchCellBytes := fun {a} ha i hi ↦ by
      simp only [scratchCellBytes] at hi
      have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by bv_omega
      exact mapped (by omega) (by omega)
    rcases two hi with rfl | rfl
    · show ScratchAt (mem L s) 0x10300#64 (0#64, 0)
      exact ⟨by w_at, by w_at, by w_at, ⟨0, by w_at, le_rfl⟩, ⟨0, by w_at, .inl rfl⟩, rfl, by unfold NoWrap; decide, fun i hi ↦ absurd hi (by simp),
        hm (by decide), by unfold NoWrap; decide⟩
    · show ScratchAt (mem L s) 0x10400#64 (line1 s)
      have hc : (line1 s).2 ≤ 2 ∧ (line1 s).1.toNat % lineBytes = 0 ∧ (line1 s).1.toNat + 128 ≤ 0x60000 ∧ (0 < (line1 s).2 → 0x10000 ≤ (line1 s).1.toNat) := by
        rcases line1_cases (s := s) with (⟨-, h⟩ | ⟨-, h⟩) | h <;> rw [h] <;> decide
      refine ⟨by w_at, word8 (by decide) (by omega) rfl, word8 (by decide) (by omega) rfl, ⟨0, by w_at, Nat.zero_le _⟩, ⟨0, by w_at, .inl rfl⟩, hc.2.1,
        by unfold NoWrap lineBytes; omega, fun i hi ↦ ?_, hm (by decide), by unfold NoWrap; decide⟩
      unfold lineBytes at hi
      have := hc.2.2.2 (by omega)
      have e : ((line1 s).1 + BitVec.ofNat 64 i).toNat = (line1 s).1.toNat + i := by bv_omega
      exact mapped (by omega) (by omega)
  · unfold lns at h ⊢
    by_cases h1 : i = 1
    · rw [ite_eq_left h1] at h ⊢
      refine mem_blocks.2 (.inl ?_)
      rcases line1_cases (s := s) with (⟨rfl, e⟩ | ⟨rfl, e⟩) | e
      · exact List.mem_singleton_self _
      · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
      · rw [e] at h; exact absurd h (Nat.lt_irrefl 0)
    · rw [ite_eq_right h1] at h
      exact absurd h (Nat.lt_irrefl 0)
  · have h1 := hp.imp (cell_iff hi) line_iff
    have h2 := hp'.imp (cell_iff hj) line_iff
    omega
  · have := cell_iff hi hp; have := own_iff ho; omega
  · have := cell_iff hi hp; have := line_iff hl; omega
  · have := word_iff hi hp; exact mapped (by omega) (by omega)
  · have := word_iff hi hp; have := own_iff ho; omega
  · have := word_iff hi hp; have := cell_iff hj hc; omega
  · have := live_iff hL ⟨b, hb, hin⟩
    rcases hp with hp | hp
    · have := cell_iff hi hp; omega
    · have := word_iff hi hp; omega

/-! ## The pool -/

theorem noPanic : NoPanic (mem L s) := by unfold NoPanic; rw [a_panic]; w_at

theorem poolAt : PoolAt 0x12000#64 0x12300#64 2 (mem L s) := by
  unfold PoolAt
  rw [a_pool]
  exact ⟨by w_at, by w_at, fun i hi ↦ mapped (by unfold poolBytes at hi; bv_omega) (by unfold poolBytes at hi; bv_omega),
    by unfold NoWrap; decide, by w_at, by w_at, by w_at, by w_at, by w_at,
    fun i hi ↦ mapped (by unfold workerBytes at hi; bv_omega) (by unfold workerBytes at hi; bv_omega), by unfold NoWrap; decide,
    fun q hq ↦ by have := pool_iff hq; exact mapped (by omega) (by omega), noPanic⟩

theorem topology : TopologyAt 2 (mem L s) := by
  unfold TopologyAt
  rw [a_topo]
  exact ⟨2, 0, by w_at, by w_at, by w_at, rfl, by decide⟩

theorem disp_iff {q : BitVec 64} (h : DispatchStatics 0x10340#64 q) :
    (0x10600 ≤ q.toNat ∧ q.toNat < 0x10648) ∨ (0x10340 ≤ q.toNat ∧ q.toNat < 0x10348) := by
  rcases h with h | h | h
  · exact .inl (statics_iff (.inl h))
  · exact .inl (statics_iff (.inr (.inl h)))
  · exact .inr (rg (a := 0x10340#64) (n := 8) h (by decide))

theorem panic_iff {q : BitVec 64} (h : InRange (addrOf globalPanicCountLabel) 8 q) : 0x10600 ≤ q.toNat ∧ q.toNat < 0x10648 :=
  statics_iff (.inr (.inr h))

theorem no_pool {q : BitVec 64} (h : ¬ ((0x12000 ≤ q.toNat ∧ q.toNat < 0x12280) ∨ (0x12300 ≤ q.toNat ∧ q.toNat < 0x12330) ∨
    (0x12428 ≤ q.toNat ∧ q.toNat < 0x1242C))) : ¬ PoolMem 0x12000#64 0x12300#64 2 (mem L s) q := fun hp ↦ h (pool_iff hp)

theorem parker1 : parkerOf (mem L s) 0x12300#64 1 = 0x12428#64 := by
  show threadOf (mem L s) 0x12300#64 1 + BitVec.ofNat 64 threadParker = _
  rw [hand1]; rfl

theorem poolPre : PoolPre 0x12000#64 0x12300#64 2 (F L).it 0x10340#64 (sig L 0) (mem L 0) where
  align := by decide
  closed := ⟨2 ^ 63, le_rfl, by w_at⟩
  pool := poolAt
  workers := by unfold Apart; decide
  statics q hq := by
    have := pool_iff hq
    exact ⟨fun h ↦ by have := disp_iff h; omega, fun h ↦ by have := panic_iff h; omega⟩
  itApart := no_pool (by rw [it_eq]; decide)
  cellApart i hi := no_pool (by bv_omega)
  own q hq ho := by
    have := pool_iff hq
    have ho := own_iff ho
    omega
  got l hl i hi := no_pool (by have := gotAddr_add hl hi; omega)
  parker i hi ho := by
    rcases two hi with rfl | rfl
    · exact absurd (ho.2.symm.trans once0.2) (by decide)
    · rw [parker1]
      refine ⟨by unfold NoWrap; decide, fun j hj ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
      · have := rg (a := 0x12000#64) (n := 640) h (by decide)
        simp only [BitVec.toNat_ofNat] at this
        bv_omega
      · have := rg (a := 0x12300#64) (n := 48) h (by decide)
        simp only [BitVec.toNat_ofNat] at this
        bv_omega
  parkAligned i h0 hi _ := by
    obtain rfl : i = 1 := by omega
    rw [parker1]; decide

theorem poolLive : PoolLive (sig L 0) 0x12000#64 0x12300#64 2 (mem L 0) := by
  have hr : ((0x12400#64, threadBytes) : BitVec 64 × Nat) ∈ (sig L 0).live ∧
      ((0x12400#64, threadBytes) : BitVec 64 × Nat) ≠ (0x12300#64, workerBytes * 2) :=
    ⟨mem_blocks.2 (.inr (.inr (.inr (.inl rfl)))), by decide⟩
  refine ⟨mem_blocks.2 (.inr (.inl rfl)), mem_blocks.2 (.inr (.inr (.inl rfl))), fun i hi ho ↦ ?_, fun i h0 hi ↦ ⟨hr.1, hr.2, fun _ ↦ ?_, ?_⟩⟩
  · rcases two hi with rfl | rfl
    · exact absurd (ho.2.symm.trans once0.2) (by decide)
    · rw [hand1]; exact hr
  · obtain rfl : i = 1 := by omega
    exact hand1
  · obtain rfl : i = 1 := by omega
    show (thr 1).toNat % 8 = 0
    decide

theorem cellsGot : ProverAsm.Runtime.CellsGot 2 tls 0 := fun i hi ↦ by
  refine ⟨?_, fun p hp ↦ gotApart1 (by have := word_iff hi hp; omega)⟩
  rcases two hi with rfl | rfl
  · exact gotApart (a := 0x10300#64) (n := 40) (by decide) (by decide)
  · exact gotApart (a := 0x10400#64) (n := 40) (by decide) (by decide)

theorem lateOff : LateOff (sig L 0) 0x12000#64 0x12300#64 2 tls 0x10340#64 := fun _ q hq ↦ by
  have := late_iff (s := sig L 0) rfl hq
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := rg (a := 0x12000#64) (n := 640) h (by decide); simp only [BitVec.toNat_ofNat] at this; omega
  · have := rg (a := 0x12300#64) (n := 48) h (by decide); simp only [BitVec.toNat_ofNat] at this; omega
  · have := disp_iff h; omega
  · have := panic_iff h; omega

theorem image : ThreadImage (mem L s) := by
  unfold ThreadImage
  rw [a_startVt, a_handleVt, a_startCall, a_handleCl]
  refine ⟨fun l hl ↦ ?_, by w_at, by w_at, fun l hl ↦ ?_⟩
  · have hb := a_tgot l hl
    rw [l_syms l (List.mem_append_right _ hl)]
    exact wzero (lo := 0x10D80) (N := 48) (by omega) (by omega) (by decide +kernel)
  · have hb := a_idx l hl
    generalize addrOf l = a at hb
    have ea : (a + 8#64).toNat = a.toNat + 8 := by bv_omega
    exact wzero (lo := 0x10780) (N := 0x30) (by omega) (by omega) (by decide +kernel)

theorem startReady : StartReady (sig L 0) 2 tls (mem L 0) := fun _ ↦ by
  refine ⟨fun q hq ↦ ?_, ⟨fun q hq w hw h ↦ ?_, fun w h0 hw ↦ ?_⟩, image⟩
  · rcases hq with hq | hq
    · have := start_iff (s := sig L 0) rfl hq; exact mapped (by omega) (by omega)
    · have := ro_iff hq; exact mapped (by omega) (by omega)
  · have := start_iff (s := sig L 0) rfl hq
    have := wid_iff hw h
    omega
  · obtain rfl : w = 1 := by omega
    rw [a_wid]; unfold NoWrap; decide

theorem cellEq : (0x10340#64 : BitVec 64) = tls 0 + addrOf workerIdDtpoffLabel := by rw [a_wid]; rfl

theorem ready (hL : 0 < L ∧ L ≤ 65) : ProverAsm.Statement.Commit.X64.PoolReady (sig L 0) 2 0x12000#64 0x12300#64 0x10340#64 (F L).sc (mem L 0) := by
  refine ⟨⟨topology, fun _ ↦ poolPre, by w_at, tlsScratch hL, cellEq, by unfold NoWrap; decide, fun _ ↦ poolLive,
    fun i hi ↦ ?_, noPanic⟩, cellsGot, lateOff, fun _ ↦ ⟨fun h ↦ ?_, fun i h0 hi ↦ ?_, fun q hq ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩,
    fun i h0 hi _ ↦ ?_⟩
  · rw [a_pool]
    unfold poolStaticBytes at hi
    exact mapped (by bv_omega) (by bv_omega)
  · have h : LateMem (sig L 0) 2 tls (F L).it := h
    rw [it_eq] at h
    have := late_iff (s := sig L 0) rfl h
    simp only [BitVec.toNat_ofNat] at this
    omega
  · obtain rfl : i = 1 := by omega
    show tls 1 ≠ 0
    decide
  · have := ro_iff hq; have := pool_iff h; omega
  · have := ro_iff hq; have := late_iff (s := sig L 0) rfl h; omega
  · -- worker `1`, started, holds its number
    obtain rfl : i = 1 := by omega
    show WordAt (mem L 0) (tls 1 + addrOf workerIdDtpoffLabel) 8 1
    rw [a_wid]
    w_at

/-- The pool's words between two dispatches, at each stage. -/
theorem idle : PoolIdle 0x12000#64 0x12300#64 2 (mem L s) :=
  ⟨by w_at, by w_at, by w_at, ⟨2 ^ 63, le_rfl, by w_at⟩, by w_at, by w_at⟩

/-! ## The regions of `run` -/

theorem scr_iff {q : BitVec 64} (h : scratchRet (m0 L) 3016 q) : 0x1FDC0 ≤ q.toNat ∧ q.toNat < 0x20990 :=
  have h' : InRange (0x20988#64 - BitVec.ofNat 64 3016) (3016 + 8) q := h
  rg (a := 0x1FDC0#64) (n := 3024) h' (by decide)

/-- The scratches' regions. -/
theorem regions_iff {q : BitVec 64} (h : ProverAsm.Statement.Commit.X64.InRegions ((F L).sc.regions 2) q) :
    (0x10300 ≤ q.toNat ∧ q.toNat < 0x10328) ∨ (0x10400 ≤ q.toNat ∧ q.toNat < 0x10428) := by
  obtain ⟨r, hr, hin⟩ := h
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
  have hi := List.mem_range.1 hi
  rcases List.mem_cons.1 hr with rfl | hr
  · have := cell_iff hi hin; omega
  · rw [List.mem_singleton.1 hr] at hin
    exact absurd hin (no_line (i := i))

/-- The regions that `finish` writes or gives back. -/
theorem rs_iff (hL : 0 < L ∧ L ≤ 65) {q : BitVec 64} (h : ProverAsm.Statement.Commit.X64.InRegions (F L).rs0 q) :
    (0x10F00 ≤ q.toNat ∧ q.toNat < 0x10F18) ∨ q.toNat = 0x10348 ∨ (0x10F40 ≤ q.toNat ∧ q.toNat < 0x11000) ∨ (0x30000 ≤ q.toNat ∧ q.toNat < 0x50400) := by
  obtain ⟨r, hr, hin⟩ := h
  rcases List.mem_cons.1 hr with rfl | hr
  · exact .inl (sv_iff (L := L) hin)
  rcases List.mem_cons.1 hr with rfl | hr
  · exact .inr (.inl (it_iff hin))
  rcases List.mem_cons.1 hr with rfl | hr
  · have := rg (a := 0x10F40#64) (n := 192) hin (by decide)
    simp only [BitVec.toNat_ofNat] at this
    omega
  · have hr' : r ∈ (A L).Bs := hr
    have := bs_iff hL hr' hin
    omega

/-- What the pool's code uses. -/
theorem pool_bytes {q : BitVec 64} (h : DispatchReads 0x12000#64 0x12300#64 2 0x10340#64 (mem L s) q ∨ WorkerMem (sig L 0) 0x12300#64 2 tls (mem L s) q) :
    (0x10340 ≤ q.toNat ∧ q.toNat < 0x10348) ∨ (0x10440 ≤ q.toNat ∧ q.toNat < 0x10488) ∨ (0x10600 ≤ q.toNat ∧ q.toNat < 0x10690) ∨
      (0x12000 ≤ q.toNat ∧ q.toNat < 0x12430) := by
  rcases h with (h | h) | ⟨i, hi, ⟨-, h0, ho, h⟩ | h⟩ | ⟨-, h⟩
  · have := pool_iff h; omega
  · rcases h with h | h | h | h
    · have := statics_iff (.inl h); omega
    · have := statics_iff (.inr (.inl h)); omega
    · have := rg (a := 0x10340#64) (n := 8) h (by decide); simp only [BitVec.toNat_ofNat] at this; omega
    · have := panic_iff h; omega
  · obtain rfl : i = 1 := by omega
    rw [hand1] at h
    have := rg (a := 0x12400#64) (n := 48) h (by decide)
    simp only [BitVec.toNat_ofNat] at this
    omega
  · have := wid_iff hi h; omega
  · have := start_iff (s := sig L 0) rfl h; omega

theorem rtPre (hL : 0 < L ∧ L ≤ 65) : RtPre rt 3016 (sig L 0) (m0 L) := by
  refine ⟨⟨by show 3016 ≤ (0x20988#64).toNat; decide, by show (0x20988#64).toNat + 8 ≤ _; decide, fun i hi ↦ ?_⟩, inv, liveApart hL, fun q hq ho ↦ ?_, gotSlots hL, fun l hl i hi h ↦ ?_⟩
  · have e : rspOf (m0 L) = 0x20988#64 := rfl
    rw [e]
    exact mapped (by bv_omega) (by bv_omega)
  · have := scr_iff hq
    have ho := own_iff ho
    omega
  · have := scr_iff h
    have := gotAddr_add hl hi
    omega

/-- **What a function that dispatches asks at its entry holds** of the witness, for each table's vtable. -/
theorem entry (hL : 0 < L ∧ L ≤ 65) (tb : Tbl) : EntryOk rt 3016 (sig L 0) 2 0x12000#64 0x12300#64 0x10340#64 (F L).sc (F L).rs0 tb.vt (m0 L) where
  rt := rtPre hL
  ready := ready hL
  shared := by
    refine ⟨fun q hq h ↦ ?_, by rw [a_topo]; unfold NoWrap; decide, by rw [a_pool]; unfold NoWrap; decide, fun q hq ↦ ?_,
      fun _ q hq ↦ ?_, startReady⟩
    · have := pool_iff hq
      rcases h with h | h | h | h
      · have := statics_iff (.inl h); omega
      · have := statics_iff (.inr (.inl h)); omega
      · have := rg (a := 0x10340#64) (n := 8) h (by decide); simp only [BitVec.toNat_ofNat] at this; omega
      · have := panic_iff h; omega
    · have := pool_bytes hq
      refine ⟨fun h ↦ by have := scr_iff h; omega, fun h ↦ by have := own_iff h; omega, gotApart1 (by omega), ?_⟩
      rintro ⟨r, hr, hin⟩
      rcases List.mem_append.1 hr with hr | hr
      · have := regions_iff ⟨r, hr, hin⟩; omega
      · have := rs_iff hL ⟨r, hr, hin⟩; omega
    · have := ro_iff hq
      exact ⟨fun h ↦ by have := scr_iff h; omega, fun h ↦ by have := own_iff h; omega, gotApart1 (by omega),
        fun h ↦ by have := regions_iff h; omega, fun r hr hin ↦ by have := rs_iff hL ⟨r, hr, hin⟩; omega⟩
  scr q hq h := by have := regions_iff hq; have := scr_iff h; omega
  given q hq := by
    have := rs_iff hL hq
    exact ⟨fun h ↦ by have := scr_iff h; omega, gotApart1 (by omega)⟩
  ro _ q hq h := by have := ro_iff hq; have := rs_iff hL h; omega
  vt q hq := by
    have := vt_iff tb hq
    refine ⟨mapped (by omega) (by omega), fun h ↦ by have := own_iff h; omega, fun h ↦ by have := scr_iff h; omega, ?_⟩
    rintro ⟨r, hr, hin⟩
    rcases List.mem_append.1 hr with hr | hr
    · have := regions_iff ⟨r, hr, hin⟩; omega
    · have := rs_iff hL ⟨r, hr, hin⟩; omega

/-! ## The parts of `FinPre` -/

theorem finStack (hL : 0 < L ∧ L ≤ 65) : (F L).FinStack where
  frame := ⟨by show 568 + 8 ≤ (0x20000#64).toNat; decide, by show (0x20000#64).toNat + 2448 ≤ _; decide⟩
  align := by show (0x20000#64).toNat % 16 = 0; decide
  sr := Nat.zero_le _
  sm := Nat.zero_le _
  sa := Nat.zero_le _
  sap := by show 336 + 232 ≤ 568; decide
  sw := Nat.zero_le _
  sd := by show 208 + drainFrame ≤ 336; decide
  L55 := by show L < _; omega
  low q hq := by
    have := stk_iff hq
    show InRange (0x20988#64 - BitVec.ofNat 64 3016) (3016 + 8) q
    rw [show 0x20988#64 - BitVec.ofNat 64 3016 = 0x1FDC0#64 by decide]
    exact (ProverX64V3Clmul.Runtime.inRange_iff (by decide)).2 (by simp only [BitVec.toNat_ofNat]; omega)
  noLive q hq h := by have := stk_iff hq; have := live_iff hL h; omega
  wL := by show WordAt (mem L 0) _ 8 L; exact wordFrame (by decide) rfl (by omega)
  wBase := by show WordAt (mem L 0) _ 8 0x30000; exact wordFrame (by decide) rfl (by decide)
  wEnd := by
    have e : (outA (F L).base (F L).L).toNat = 0x30000 + 584 * L := by
      show (0x30000#64 + BitVec.ofNat 64 (584 * L)).toNat = _
      bv_omega
    rw [e]
    exact wordFrame (by decide) rfl (by omega)
  wSv := by show WordAt (mem L 0) _ 8 0x10F00; exact wordFrame (by decide) rfl (by decide)
  wMask := wordFrame (by decide) rfl (by decide)
  wRows := by show WordAt (mem L 0) _ 8 0x10F40; exact wordFrame (by decide) rfl (by decide)

theorem finPool (hL : 0 < L ∧ L ≤ 65) : (F L).FinPool rt where
  entry := entry hL
  pub :=
    { topo := topology
      inTask := by rw [it_eq]; exact word (by decide) (by rw [show val L 0 ((0x10348#64 : BitVec 64).toNat / 8 * 8) = 0 from rfl, Nat.zero_div, Nat.zero_mod])
      cellW := by show WordAt (mem L 0) 0x10340#64 8 0; w_at
      w0 := by show 0 < 2; decide
      topoNw := by rw [a_topo]; unfold NoWrap; decide
      poolNw := by rw [a_pool]; unfold NoWrap; decide
      panicNw := by rw [a_panic]; unfold NoWrap; decide
      itStatics := fun h ↦ by have := statics_iff h; rw [it_eq] at this; simp only [BitVec.toNat_ofNat] at this; omega
      itCell := by rw [it_eq]; show ¬ InRange 0x10340#64 8 0x10348#64; unfold InRange; decide
      itOwn := fun h ↦ by have h := own_iff h; rw [it_eq] at h; simp only [BitVec.toNat_ofNat] at h; omega
      itGot := by rw [it_eq]; exact gotApart1 (by decide) }
  tlt := by show 2 < _; decide
  itM := by rw [it_eq]; exact mapped (by decide) (by decide)
  itOff := by
    rw [it_eq]
    exact offRt (by decide) (by decide) (by decide)
  roPass _ q hq h := by
    have := ro_iff hq
    exact not_pass (by omega) (pass_iff hL h)

/-- The address of a word of output `j`. -/
theorem out_toNat (hL : 0 < L ∧ L ≤ 65) {j : Nat} (hj : j < L) (o : Nat) (ho : o < 584) :
    (outA 0x30000#64 j + BitVec.ofNat 64 o).toNat = 0x30000 + 584 * j + o := by
  show (0x30000#64 + BitVec.ofNat 64 (584 * j) + BitVec.ofNat 64 o).toNat = _
  bv_omega

/-- The address of a word that output `j` points to. -/
theorem it_toNat (hL : 0 < L ∧ L ≤ 65) {j : Nat} (hj : j < L) (o : Nat) (ho : o < 1024) :
    (BitVec.ofNat 64 (0x40000 + 1024 * j + o)).toNat = 0x40000 + 1024 * j + o := by
  rw [BitVec.toNat_ofNat]; omega

theorem finSteps (hL : 0 < L ∧ L ≤ 65) : (F L).FinSteps where
  hdr := ⟨by show WordAt (mem L 0) 0x10F00#64 8 0; w_at, by show WordAt (mem L 0) (0x10F00#64 + 8#64) 8 0; w_at,
    by show WordAt (mem L 0) (0x10F00#64 + 16#64) 8 0; w_at, Nat.zero_le _⟩
  cap63 := by show 200 * 0 < _; decide
  bytes i hi := absurd hi (Nat.not_lt_zero _)
  B0len := rfl
  blen := Nat.zero_le _
  blk b hb := by rw [show (F L).h0.block 200 = [] from rfl] at hb; cases hb
  svNw := by show NoWrap 0x10F00#64 24; unfold NoWrap; decide
  outNw := by show 0x30000 + 584 * L < _; omega
  outLn j hj := by
    show WordAt (mem L 0) _ 8 (BitVec.ofNat 64 (0x40000 + 1024 * j + 0x200)).toNat
    have hj : j < L := hj
    rw [it_toNat hL hj _ (by decide)]
    exact out8 568 (by omega) (out_toNat hL hj _ (by decide)) (by decide) (by omega) rfl
  outNl j hj := by
    have hj : j < L := hj
    exact out8 576 (by omega) (out_toNat hL hj _ (by decide)) (by decide) (by show 1 < _; decide) rfl
  lnNw j hj := by
    have hj : j < L := hj
    show NoWrap (BitVec.ofNat 64 (0x40000 + 1024 * j + 0x200)) (200 * 1)
    unfold NoWrap
    rw [it_toNat hL hj _ (by decide)]
    omega
  lanes j hj q hq := by
    have hj : j < L := hj
    have := irg (j := j) (o := 0x200) (n := 200) (by omega) (by decide) hq
    exact ⟨firm (by unfold FirmAt; omega), fun hp ↦ not_pass (by omega) (pass_iff hL hp)⟩
  svOff q hq := by
    have := sv_iff hq
    exact ⟨still (.inr this), fun hp ↦ not_pass (by omega) (pass_iff hL hp), no_steps⟩
  stepsOff q hq := absurd hq no_steps

/-- The place of table `tb`'s `Rows` in output `j`. -/
theorem outRow (hL : 0 < L ∧ L ≤ 65) (tb : Tbl) {j k : Nat} (hj : j < L) (hk : k ≤ 24) :
    (outA (F L).base j + 48#64 + BitVec.ofNat 64 (tb.H + k)).toNat = 0x30000 + 584 * j + (48 + 32 * tb.idx + k) := by
  have := tb.idx_le
  show (0x30000#64 + BitVec.ofNat 64 (584 * j) + BitVec.ofNat 64 48 + BitVec.ofNat 64 (32 * tb.idx + k)).toNat = _
  bv_omega

theorem sum_const {c : Nat} {f : Nat → Nat} (h : ∀ i, f i ≤ c) : ∀ n, ((List.range n).map f).sum ≤ c * n
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, Nat.mul_succ]
    have := sum_const h n
    have := h n
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

theorem nc_le (tb : Tbl) (j : Nat) : (A L).nc tb j ≤ 1 := by
  show (if tb = .xor then 1 else 0) ≤ 1
  split <;> decide

theorem finRows (hL : 0 < L ∧ L ≤ 65) : (F L).FinRows where
  sfNw := by show NoWrap 0x10F40#64 192; unfold NoWrap; decide
  vec tb := by
    show RawVecAt (mem L 0) (0x10F40#64 + BitVec.ofNat 64 tb.H) ⟨0#64, 0#64⟩
    unfold RawVecAt; cases tb <;> exact ⟨by w_at, by w_at⟩
  clen tb := by show WordAt (mem L 0) (0x10F40#64 + BitVec.ofNat 64 tb.H + 16#64) 8 0; cases tb <;> w_at
  len tb := by show WordAt (mem L 0) (0x10F40#64 + BitVec.ofNat 64 (tb.H + 24)) 8 0; cases tb <;> w_at
  c0cap _ := le_rfl
  cap63 _ := by show 24 * 0 < 2 ^ 63; decide
  c0le _ := Nat.zero_le _
  ptrs _ c hc := absurd hc (Nat.not_lt_zero _)
  op j hj := by
    have hj : j < L := hj
    show WordAt (mem L 0) _ 8 (BitVec.ofNat 64 (0x40000 + 1024 * j + 0)).toNat
    rw [it_toNat hL hj _ (by decide)]
    exact out8 32 (by omega) (out_toNat hL hj _ (by decide)) (by decide) (by omega) rfl
  ol j hj := by
    have hj : j < L := hj
    exact out8 40 (by omega) (out_toNat hL hj _ (by decide)) (by decide) (by show 1 < _; decide) rfl
  cp tb j hj := by
    have hj : j < L := hj
    have e := outRow hL tb hj (k := 8) (by decide)
    have ht := it_toNat hL hj 0x40 (by decide)
    cases tb
    · show WordAt (mem L 0) _ 8 (BitVec.ofNat 64 (0x40000 + 1024 * j + 0x40)).toNat
      rw [ht]
      exact out8 _ (by omega) e (by decide) (by omega) rfl
    all_goals exact out8 _ (by omega) e (by decide) (by show 0 < _; decide) rfl
  nc tb j hj := by
    have hj : j < L := hj
    have e := outRow hL tb hj (k := 16) (by decide)
    cases tb
    · exact out8 _ (by omega) e (by decide) (by show 1 < _; decide) rfl
    all_goals exact out8 _ (by omega) e (by decide) (by show 0 < _; decide) rfl
  cl tb j hj c hc := by
    obtain ⟨rfl, rfl⟩ := nc_iff hc
    have hj : j < L := hj
    show WordAt (mem L 0) (((A L).Q 0x30000#64 L 0 .xor).vec j 0 + BitVec.ofNat 64 16) 8 1
    rw [vec_eq, ioff]
    exact item8 0x50 (by omega) (it_toNat hL hj _ (by decide)) (by decide) (by decide) rfl
  srcW tb j hj c hc := by
    obtain ⟨rfl, rfl⟩ := nc_iff hc
    have hj : j < L := hj
    show WordAt (mem L 0) (((A L).Q 0x30000#64 L 0 .xor).vec j 0 + BitVec.ofNat 64 8) 8 (BitVec.ofNat 64 (0x40000 + 1024 * j + 0x80)).toNat
    rw [vec_eq, ioff, it_toNat hL hj _ (by decide)]
    exact item8 0x48 (by omega) (it_toNat hL hj _ (by decide)) (by decide) (by omega) rfl
  tasks tb := by
    have : ((A L).Q 0x30000#64 L 0 tb).chunksBefore L ≤ 1 * L := sum_const (f := (A L).nc tb) (fun i ↦ nc_le tb i) L
    show 32 * ((A L).Q 0x30000#64 L 0 tb).chunksBefore L < _
    omega
  rowsLt tb := by
    have : ((A L).Q 0x30000#64 L 0 tb).rowsBefore L 0 ≤ 1 * L + 0 := Nat.add_le_add (sum_const (fun i ↦ by
      have h1 : ((A L).Q 0x30000#64 L 0 tb).partRows i ≤ 1 * (A L).nc tb i := sum_const (fun _ ↦ Nat.le_refl 1) _
      have := nc_le (L := L) tb i
      omega) L) (Nat.le_refl 0)
    show 0 + ((A L).Q 0x30000#64 L 0 tb).rowsBefore L 0 < _
    omega

/-- A block of `RowSet::append`'s of output `j`. -/
theorem bs_item {j : Nat} (hj : j < L) {x : Nat × Nat} (hx : x ∈ itemOff.take 3) : (BitVec.ofNat 64 (0x40000 + 1024 * j + x.1), x.2) ∈ (A L).Bs :=
  mem_bs.2 (.inr ⟨j, hj, x, hx, rfl⟩)

theorem finBlks (hL : 0 < L ∧ L ≤ 65) : (F L).FinBlks where
  live b hb := bs_live (s := 0) hb
  steps b _ h := by rw [show (F L).h0.block 200 = [] from rfl] at h; cases h
  lines b hb i _ h := by
    have h1 := (block_bound hL (bs_live (s := 0) hb)).1
    have h2 : b.2 = 0 := by
      rw [h]
      show 64 * (lns 0 i).2 = 0
      unfold lns
      split <;> rfl
    omega
  sfApart _ _ _ b hb := by cases hb
  chunkNe _ c hc := absurd hc (Nat.not_lt_zero _)
  chunkInj _ c _ hc := absurd hc (Nat.not_lt_zero _)
  bsOther b _ h := by cases h
  rsNw tb j hj := by
    have hj : j < L := hj
    have := tb.idx_le
    unfold NoWrap
    rw [outRow hL tb hj (by decide)]
    omega
  vecNw tb j hj := by
    have hj : j < L := hj
    have ht := it_toNat hL hj 0x40 (by decide)
    unfold NoWrap
    cases tb
    · show (BitVec.ofNat 64 (0x40000 + 1024 * j + 0x40)).toNat + (24 * 1 + 8) ≤ _
      rw [ht]
      omega
    all_goals exact (show 0 + (24 * 0 + 8) ≤ 2 ^ 64 by decide)
  rsB tb j hj := by
    have hj : j < L := hj
    have := tb.idx_le
    refine ⟨(0x30000#64, 584 * L), mem_bs.2 (.inl rfl), ?_⟩
    unfold InBlock
    rw [outRow hL tb hj (by decide)]
    simp only [BitVec.toNat_ofNat]
    omega
  vecB tb j hj c hc := by
    obtain ⟨rfl, rfl⟩ := nc_iff hc
    have hj : j < L := hj
    refine ⟨_, bs_item hj (x := (0x40, 24)) (by decide), ?_⟩
    show InBlock _ (((A L).Q 0x30000#64 L 0 .xor).vec j 0 + BitVec.ofNat 64 8) 16
    rw [vec_eq, ioff]
    unfold InBlock
    rw [it_toNat hL hj _ (by decide), it_toNat hL hj _ (by decide)]
    omega
  srcB tb j hj c hc := by
    obtain ⟨rfl, rfl⟩ := nc_iff hc
    exact ⟨_, bs_item hj (x := (0x80, 24)) (by decide), Nat.le_refl _, Nat.le_refl _⟩
  offsB tb j hj c hc := ⟨_, bs_item hj (x := (0, 4)) (by decide), Nat.le_refl _, Nat.le_refl _⟩

theorem rows_at {q : BitVec 64} (h : InRange (F L).rows 192 q) : 0x10F40 ≤ q.toNat ∧ q.toNat < 0x11000 :=
  rg (a := 0x10F40#64) (n := 192) h (by decide)

theorem finBytes (hL : 0 < L ∧ L ≤ 65) : (F L).FinBytes where
  reads q hq := by
    have := reads_iff hL hq
    have h1 : FirmAt q.toNat ∧ ¬ PassAt L q.toNat := by
      unfold FirmAt
      rcases this with h | h | h | h | h | ⟨j, hj, h⟩
      all_goals exact ⟨by omega, not_pass (by omega)⟩
    exact ⟨firm h1.1, fun hp ↦ h1.2 (pass_iff hL hp)⟩
  srcs q hq := firm (by have := src_iff hL hq; unfold FirmAt; omega)
  pcKeep tb j hj c hc i hi b hb hp := by
    obtain ⟨rfl, rfl⟩ := nc_iff hc
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    have hj : j < L := hj
    have hp := pass_iff hL hp
    have e : (BitVec.ofNat 64 (0x40000 + 1024 * j + 0x80) + BitVec.ofNat 64 0 + BitVec.ofNat 64 0 + BitVec.ofNat 64 b).toNat =
        0x40000 + 1024 * j + 0x80 + b := by bv_omega
    replace hp : PassAt L (BitVec.ofNat 64 (0x40000 + 1024 * j + 0x80) + BitVec.ofNat 64 0 + BitVec.ofNat 64 0 + BitVec.ofNat 64 b).toNat := hp
    rw [e] at hp
    exact not_pass (by omega) hp
  noLive q hq h := by
    have := live_iff hL h
    rcases hq with hq | ⟨tb, hq⟩ | hq | hq | hq | hq
    · have := rows_at hq; omega
    · have := vt_iff tb hq; omega
    · have := statics_iff hq; omega
    · have := it_iff hq; omega
    · have := rg (a := 0x10340#64) (n := 8) hq (by decide); simp only [BitVec.toNat_ofNat] at this; omega
    · have := tlsld_iff hq; omega
  hdrApart q hq := by
    have := rows_at hq
    refine ⟨fun ⟨tb, h⟩ ↦ by have := vt_iff tb h; omega, fun h ↦ by have := statics_iff h; omega, fun h ↦ ?_,
      fun h ↦ by have := tlsld_iff h; omega⟩
    have := rg (a := 0x10340#64) (n := 8) h (by decide)
    simp only [BitVec.toNat_ofNat] at this
    omega
  vt tb := by rw [a_tbl, l_tbl]; cases tb <;> w_at
  vtNw tb := by rw [a_tbl]; unfold NoWrap; cases tb <;> decide
  xtlsNw := by rw [a_tlsld]; unfold NoWrap; decide
  xtlsOff := by rw [a_tlsld]; w_at

/-- **What holds at `L567`** holds of the witness. -/
theorem finPre (hL : 0 < L ∧ L ≤ 65) : (F L).FinPre rt := ⟨finStack hL, finPool hL, finSteps hL, finRows hL, finBlks hL, finBytes hL⟩

/-- **Each row's pc is below its output's offsets' count**, in the witness: the pc is `0`, the count `1`. -/
theorem pcs (hL : 0 < L ∧ L ≤ 65) : (F L).SrcPcs := fun tb j hj c hc i hi ↦ by
  obtain ⟨rfl, rfl⟩ := nc_iff hc
  obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
  have hj : j < L := hj
  refine ⟨0, Nat.one_pos, ?_⟩
  show WordAt (mem L 0) (BitVec.ofNat 64 (0x40000 + 1024 * j + 0x80) + BitVec.ofNat 64 0 + BitVec.ofNat 64 0) 4 0
  rw [ioff, ioff]
  exact itemN 0x80 0 (by omega) (it_toNat hL hj _ (by decide)) (by decide) (by decide)
    (by rw [show itemVal L 0 j 0x80 = 0 from rfl, Nat.zero_div, Nat.zero_mod])

end

end ProverX64V3Clmul.Pool.FinishCall.WitnessTwo
