module

public import ProverX64V3Clmul.Pool.FinishCall.WitnessTwo.Places

/-!
# The witness of `RowSet::append`'s call after both passes: `L567`

`finPre`: what `append_call_of_passes` takes at `finish`'s first block holds of the witness, the pool of two threads ready
(`entry`). `pcs`: so does the bound on the rows' pcs, `SrcPcs`.

The runtime's state, the scratches and the pool's words are shown of any memory that agrees with `mem` where they lie
(`Like`), for `L608`'s and `L731`'s memories.
-/

namespace ProverX64V3Clmul.Pool.FinishCall.WitnessTwo

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (Tbl InLive Parts)

@[expose] public section

attribute [local instance] witLabels

/-! ## The runtime's state, in `mem` and in later memories -/

/-- A memory that agrees with `mem` but for the passes' words, the runtime's heap and the frame, and has all of its bytes;
the runtime at `s`, whose blocks are no thread's. -/
structure Like (s : RtState) (d : DataMem) : Prop where
  low : ∀ q : BitVec 64, 0x10000 ≤ q.toNat ∧ q.toNat < 0x13000 → ¬ PassAt q.toNat → d.get? q = mem.get? q
  map : ∀ q : BitVec 64, (0x10000 ≤ q.toNat ∧ q.toNat < 0x14000) → (d.get? q).isSome
  tlsEq : s.tls = tls
  thrEq : s.thr = thr
  cur : ∀ q : BitVec 64, 0x10490 ≤ q.toNat ∧ q.toNat < 0x10498 → s.own q
  own : ∀ q : BitVec 64, s.own q → (0x10490 ≤ q.toNat ∧ q.toNat < 0x10498) ∨ (0x13000 ≤ q.toNat ∧ q.toNat < 0x13100)
  live : ∀ b ∈ s.live, 0x11000 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x14000 ∧ 0 < b.2
  apart : LiveDisjoint s
  free : ∀ b ∈ s.live, ∀ q : BitVec 64, InRange b.1 b.2 q → ¬ s.own q

variable {s : RtState} {d : DataMem}

/-- A word of `mem` at a literal address, in a memory like it. -/
theorem Like.word (h : Like s d) {a : BitVec 64} {n v : Nat} (hw : WordAt mem a n v)
    (ha : 0x10000 ≤ a.toNat ∧ a.toNat + n ≤ 0x13000) (hp : ∀ i < n, ¬ PassAt (a.toNat + i)) : WordAt d a n v :=
  hw.of_agree fun i hi ↦ by
    have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by bv_omega
    exact h.low _ (by omega) (by rw [e]; exact hp i hi)

/-- A run of literal addresses off the passes' words. -/
local macro "off_pass" : tactic => `(tactic| (intro i hi; unfold PassAt; simp only [BitVec.toNat_ofNat]; omega))

theorem Like.live_iff (h : Like s d) {q : BitVec 64} (hq : InLive s q) : 0x11000 ≤ q.toNat ∧ q.toNat < 0x14000 := by
  obtain ⟨b, hb, hin⟩ := hq
  have := h.live b hb
  have := rg hin (by omega)
  omega

theorem Like.liveApart (h : Like s d) : LiveApart s d := by
  refine ⟨fun b hb i hi ↦ h.free b hb _ ?_, h.apart, fun b hb ↦ ?_⟩
  · exact inRange_add (by have := h.live b hb; omega) hi
  · have hb' := h.live b hb
    refine ⟨fun i hi ↦ h.map _ ?_, by unfold NoWrap; omega, fun e ↦ ?_, by omega, by omega, by omega⟩
    · have : (b.1 + BitVec.ofNat 64 i).toNat = b.1.toNat + i := by bv_omega
      omega
    · rw [e] at hb'
      simp at hb'

theorem got_mem {l : Label} (hl : l ∈ runtimeSyms) : WordAt mem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat := by
  have e := gotAddr_toNat hl
  have hj := (got_labels l hl).2
  rw [l_syms l (List.mem_append_left _ hl)]
  refine word (by omega) (by omega) (by decide) fun i hi ↦ ?_
  rw [e, show 0x10D00 + 8 * runtimeSyms.idxOf l - 0x10000 + i = 0xD00 + (8 * runtimeSyms.idxOf l + i) by omega]
  have hlt : 8 * runtimeSyms.idxOf l + i < 104 := by omega
  generalize 8 * runtimeSyms.idxOf l + i = k at hlt
  have : ∀ k < 104, lowByte (0xD00 + k) = 0 := by decide +kernel
  rw [this k hlt]
  simp

theorem Like.gotSlots (h : Like s d) : GotSlots s d := by
  refine ⟨fun l hl ↦ ?_, fun b hb ↦ ?_, gotPairwise_of (base := 0x10D00) fun l hl ↦ gotAddr_toNat hl⟩
  · have e := gotAddr_toNat hl
    have hj := (got_labels l hl).2
    refine ⟨h.word (got_mem hl) (by omega) fun i hi hp ↦ ?_, by unfold NoWrap; omega, fun i hi ho ↦ ?_⟩
    · unfold PassAt at hp; omega
    · have := gotAddr_add hl hi
      have := h.own _ ho
      omega
  · have := h.live b hb
    exact gotApart (by omega) (by omega)

theorem Like.inv (h : Like s d) : rt.Inv s d := by
  refine ⟨h.tlsEq, h.thrEq, fun i h0 hn ↦ ?_⟩
  obtain rfl : i = 1 := Classical.byContradiction fun h1 ↦ hn (by
    rw [h.tlsEq]; unfold tls; rw [ite_eq_right (by omega), ite_eq_right h1]; rfl)
  have e : s.tls 1 + 0x90#64 = 0x10490#64 := by rw [h.tlsEq]; rfl
  have et : s.thr 1 = 0x12400#64 := by rw [h.thrEq]; rfl
  unfold ThreadRec
  rw [e, et]
  refine ⟨fun q hq ↦ h.cur q (rg (a := 0x10490#64) (n := 8) hq (by decide)), 0x12410, ?_, fun _ ↦ by decide,
    fun h ↦ absurd h (by decide)⟩
  exact h.word (by w_at) (by decide) (by off_pass)

theorem Like.rtAt (h : Like s d) : RtAt rt s d := ⟨h.inv, h.liveApart, h.gotSlots⟩

theorem Like.tlsScratch (h : Like s d) : TlsScratch s 2 tls 0 lines d := by
  intro i hi
  have scr : ∀ {i}, i < 2 → ∀ {p}, InScratch (scratchCell (tls i) 0) (lines i) p → _ := fun hi _ h ↦
    cell_iff hi (h.resolve_right no_line)
  refine ⟨?_, fun h ↦ absurd h (Nat.lt_irrefl 0), fun j hj hij p hp hp' ↦ ?_, fun p hp ↦ ⟨fun ho ↦ ?_, no_line⟩,
    congrFun h.tlsEq i, fun p hp ↦ ⟨h.map p ?_, fun ho ↦ ?_, fun j hj hc ↦ ?_⟩, fun p hp b hb hin ↦ ?_⟩
  · have w : ∀ {a : BitVec 64} {n v : Nat}, 0x10300 ≤ a.toNat ∧ a.toNat + n ≤ 0x10500 → WordAt mem a n v → WordAt d a n v :=
      fun ha hw ↦ h.word hw (by omega) fun i hi hp ↦ by unfold PassAt at hp; omega
    rcases two hi with rfl | rfl
    · show ScratchAt d 0x10300#64 (0#64, 0)
      exact ⟨w (by decide) (by w_at), w (by decide) (by w_at), w (by decide) (by w_at), ⟨0, w (by decide) (by w_at), le_rfl⟩,
        ⟨0, w (by decide) (by w_at), .inl rfl⟩, rfl, by unfold NoWrap; decide, fun i hi ↦ absurd hi (by simp),
        fun i hi ↦ h.map _ (by simp only [scratchCellBytes] at hi; bv_omega), by unfold NoWrap; decide⟩
    · show ScratchAt d 0x10400#64 (0#64, 0)
      exact ⟨w (by decide) (by w_at), w (by decide) (by w_at), w (by decide) (by w_at), ⟨0, w (by decide) (by w_at), le_rfl⟩,
        ⟨0, w (by decide) (by w_at), .inl rfl⟩, rfl, by unfold NoWrap; decide, fun i hi ↦ absurd hi (by simp),
        fun i hi ↦ h.map _ (by simp only [scratchCellBytes] at hi; bv_omega), by unfold NoWrap; decide⟩
  · have := scr hi hp; have := scr hj hp'; omega
  · have := cell_iff hi hp; have := h.own p ho; omega
  · have := word_iff hi hp; omega
  · have := word_iff hi hp; have := h.own p ho; omega
  · have := word_iff hi hp; have := cell_iff hj hc; omega
  · have := h.live_iff ⟨b, hb, hin⟩
    rcases hp with hp | hp
    · have := cell_iff hi hp; omega
    · have := word_iff hi hp; omega

/-- `L567`'s memory. -/
theorem like : Like σ mem where
  low _ _ _ := rfl
  map q hq := m_low hq.1 hq.2
  tlsEq := rfl
  thrEq := rfl
  cur _ h := .inl h
  own _ h := h
  live := by decide
  apart := by unfold LiveDisjoint σ blocks Apart; decide
  free b hb q hq ho := by
    have := live_iff ⟨b, hb, hq⟩
    have ho : _ ∨ _ := ho
    omega

/-! ## The pool -/

theorem noPanic : NoPanic mem := by unfold NoPanic; rw [a_panic]; w_at

theorem poolAt : PoolAt 0x12000#64 0x12300#64 2 mem := by
  unfold PoolAt
  rw [a_pool]
  exact ⟨by w_at, by w_at, fun i hi ↦ m_low (by unfold poolBytes at hi; bv_omega) (by unfold poolBytes at hi; bv_omega),
    by unfold NoWrap; decide, by w_at, by w_at, by w_at, by w_at, by w_at,
    fun i hi ↦ m_low (by unfold workerBytes at hi; bv_omega) (by unfold workerBytes at hi; bv_omega), by unfold NoWrap; decide,
    fun q hq ↦ by have := pool_iff hq; exact m_low (by omega) (by omega), noPanic⟩

theorem topology : TopologyAt 2 mem := by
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
    (0x12428 ≤ q.toNat ∧ q.toNat < 0x1242C))) : ¬ PoolMem 0x12000#64 0x12300#64 2 mem q := fun hp ↦ h (pool_iff hp)

theorem parker1 : parkerOf mem 0x12300#64 1 = 0x12428#64 := by
  show threadOf mem 0x12300#64 1 + BitVec.ofNat 64 threadParker = _
  rw [hand1]; rfl

theorem poolPre : PoolPre 0x12000#64 0x12300#64 2 F.it 0x10340#64 σ mem where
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
    have ho : _ ∨ _ := ho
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

theorem poolLive : PoolLive σ 0x12000#64 0x12300#64 2 mem := by
  have hr : ((0x12400#64, threadBytes) : BitVec 64 × Nat) ∈ σ.live ∧
      ((0x12400#64, threadBytes) : BitVec 64 × Nat) ≠ (0x12300#64, workerBytes * 2) := by decide
  refine ⟨by decide, by decide, fun i hi ho ↦ ?_, fun i h0 hi ↦ ⟨hr.1, hr.2, fun _ ↦ ?_⟩⟩
  · rcases two hi with rfl | rfl
    · exact absurd (ho.2.symm.trans once0.2) (by decide)
    · rw [hand1]; exact hr
  · obtain rfl : i = 1 := by omega
    exact hand1

theorem cellsGot : ProverAsm.Runtime.CellsGot 2 tls 0 := fun i hi ↦ by
  refine ⟨?_, fun p hp ↦ gotApart1 (by have := word_iff hi hp; omega)⟩
  rcases two hi with rfl | rfl
  · exact gotApart (a := 0x10300#64) (n := 40) (by decide) (by decide)
  · exact gotApart (a := 0x10400#64) (n := 40) (by decide) (by decide)

theorem lateOff : LateOff σ 0x12000#64 0x12300#64 2 tls 0x10340#64 := fun _ q hq ↦ by
  have := late_iff rfl hq
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := rg (a := 0x12000#64) (n := 640) h (by decide); simp only [BitVec.toNat_ofNat] at this; omega
  · have := rg (a := 0x12300#64) (n := 48) h (by decide); simp only [BitVec.toNat_ofNat] at this; omega
  · have := disp_iff h; omega
  · have := panic_iff h; omega

theorem image : ThreadImage mem := by
  unfold ThreadImage
  rw [a_startVt, a_handleVt, a_startCall, a_handleCl]
  refine ⟨fun l hl ↦ ?_, by w_at, by w_at, fun l hl ↦ ?_⟩
  · have hb := a_tgot l hl
    rw [l_syms l (List.mem_append_right _ hl)]
    refine word (by omega) (by omega) (by decide) fun i hi ↦ ?_
    obtain ⟨k, hk, e⟩ : ∃ k < 48, (gotAddr l).toNat - 0x10000 + i = 0xD80 + k := ⟨(gotAddr l).toNat - 0x10D80 + i, by omega, by omega⟩
    have : ∀ k < 48, lowByte (0xD80 + k) = 0 := by decide +kernel
    rw [e, this k hk]
    simp
  · have hb := a_idx l hl
    generalize addrOf l = a at hb
    have ea : (a + 8#64).toNat = a.toNat + 8 := by bv_omega
    refine word (by omega) (by omega) (by decide) fun i hi ↦ ?_
    obtain ⟨k, hk, e⟩ : ∃ k < 0x30, (a + 8#64).toNat - 0x10000 + i = 0x780 + k := ⟨a.toNat + 8 - 0x10780 + i, by omega, by omega⟩
    have : ∀ k < 0x30, lowByte (0x780 + k) = 0 := by decide +kernel
    rw [e, this k hk]
    simp

theorem startReady : StartReady σ 2 tls mem := fun _ ↦ by
  refine ⟨fun q hq ↦ ?_, ⟨fun q hq w hw h ↦ ?_, fun w h0 hw ↦ ?_⟩, image⟩
  · rcases hq with hq | hq
    · have := start_iff rfl hq; exact m_low (by omega) (by omega)
    · have := ro_iff hq; exact m_low (by omega) (by omega)
  · have := start_iff rfl hq
    have := wid_iff hw h
    omega
  · obtain rfl : w = 1 := by omega
    rw [a_wid]; unfold NoWrap; decide

theorem cellEq : (0x10340#64 : BitVec 64) = tls 0 + addrOf workerIdDtpoffLabel := by rw [a_wid]; rfl

theorem ready : ProverAsm.Statement.Commit.X64.PoolReady σ 2 0x12000#64 0x12300#64 0x10340#64 F.sc mem := by
  refine ⟨⟨topology, fun _ ↦ poolPre, by w_at, like.tlsScratch, cellEq, by unfold NoWrap; decide, fun _ ↦ poolLive,
    fun i hi ↦ ?_, noPanic⟩, cellsGot, lateOff, fun _ ↦ ⟨fun h ↦ ?_, fun i h0 hi ↦ ?_, fun q hq ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩⟩
  · rw [a_pool]
    unfold poolStaticBytes at hi
    exact m_low (by bv_omega) (by bv_omega)
  · have h : LateMem σ 2 tls F.it := h
    rw [it_eq] at h
    have := late_iff rfl h
    simp only [BitVec.toNat_ofNat] at this
    omega
  · obtain rfl : i = 1 := by omega
    show tls 1 ≠ 0
    decide
  · have := ro_iff hq; have := pool_iff h; omega
  · have := ro_iff hq; have := late_iff rfl h; omega

/-! ## The regions of `run` -/

theorem scr_iff {q : BitVec 64} (h : scratchRet m0 2816 q) : 0x1FE88 ≤ q.toNat ∧ q.toNat < 0x20990 :=
  rg (a := 0x1FE88#64) (n := 2824) h (by decide)

/-- The scratches' regions. -/
theorem regions_iff {q : BitVec 64} (h : ProverAsm.Statement.Commit.X64.InRegions (F.sc.regions 2) q) :
    (0x10300 ≤ q.toNat ∧ q.toNat < 0x10328) ∨ (0x10400 ≤ q.toNat ∧ q.toNat < 0x10428) := by
  obtain ⟨r, hr, hin⟩ := h
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
  have hi := List.mem_range.1 hi
  rcases List.mem_cons.1 hr with rfl | hr
  · have := cell_iff hi hin; omega
  · rw [List.mem_singleton.1 hr] at hin
    exact absurd hin (no_line (i := i))

/-- The regions that `finish` writes or gives back. -/
theorem rs_iff {q : BitVec 64} (h : ProverAsm.Statement.Commit.X64.InRegions F.rs0 q) :
    (0x10F00 ≤ q.toNat ∧ q.toNat < 0x10F18) ∨ q.toNat = 0x10348 ∨ (0x10F40 ≤ q.toNat ∧ q.toNat < 0x11758) := by
  obtain ⟨r, hr, hin⟩ := h
  rcases List.mem_cons.1 hr with rfl | hr
  · exact .inl (sv_iff hin)
  rcases List.mem_cons.1 hr with rfl | hr
  · exact .inr (.inl (it_iff hin))
  rcases List.mem_cons.1 hr with rfl | hr
  · have := rg (a := 0x10F40#64) (n := 192) hin (by decide)
    simp only [BitVec.toNat_ofNat] at this
    omega
  · have hr' : r ∈ A.Bs := hr
    have := bs_iff hr' hin
    omega

/-- What the pool's code uses. -/
theorem pool_bytes {q : BitVec 64} (h : DispatchReads 0x12000#64 0x12300#64 2 0x10340#64 mem q ∨ WorkerMem σ 0x12300#64 2 tls mem q) :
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
  · have := start_iff rfl h; omega

theorem rtPre : RtPre rt 2816 σ m0 := by
  refine ⟨⟨by decide, by decide, fun i hi ↦ ?_⟩, like.inv, like.liveApart, fun q hq ho ↦ ?_, like.gotSlots, fun l hl i hi h ↦ ?_⟩
  · have e : rspOf m0 = 0x20988#64 := rfl
    rw [e]
    exact m_stk (by bv_omega) (by bv_omega)
  · have := scr_iff hq
    have ho : _ ∨ _ := ho
    omega
  · have := scr_iff h
    have := gotAddr_add hl hi
    omega

/-- **What a function that dispatches asks at its entry holds** of the witness, for each table's vtable. -/
theorem entry (tb : Tbl) : EntryOk rt 2816 σ 2 0x12000#64 0x12300#64 0x10340#64 F.sc F.rs0 tb.vt m0 where
  rt := rtPre
  ready := ready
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
      refine ⟨fun h ↦ by have := scr_iff h; omega, fun h ↦ by have h : _ ∨ _ := h; omega, gotApart1 (by omega), ?_⟩
      rintro ⟨r, hr, hin⟩
      rcases List.mem_append.1 hr with hr | hr
      · have := regions_iff ⟨r, hr, hin⟩; omega
      · have := rs_iff ⟨r, hr, hin⟩; omega
    · have := ro_iff hq
      exact ⟨fun h ↦ by have := scr_iff h; omega, fun h ↦ by have h : _ ∨ _ := h; omega, gotApart1 (by omega),
        fun h ↦ by have := regions_iff h; omega, fun r hr hin ↦ by have := rs_iff ⟨r, hr, hin⟩; omega⟩
  scr q hq h := by have := regions_iff hq; have := scr_iff h; omega
  given q hq := by
    have := rs_iff hq
    exact ⟨fun h ↦ by have := scr_iff h; omega, gotApart1 (by omega)⟩
  ro _ q hq h := by have := ro_iff hq; have := rs_iff h; omega
  vt q hq := by
    have := vt_iff tb hq
    refine ⟨m_low (by omega) (by omega), fun h ↦ by have h : _ ∨ _ := h; omega, fun h ↦ by have := scr_iff h; omega, ?_⟩
    rintro ⟨r, hr, hin⟩
    rcases List.mem_append.1 hr with hr | hr
    · have := regions_iff ⟨r, hr, hin⟩; omega
    · have := rs_iff ⟨r, hr, hin⟩; omega

/-! ## The parts of `FinPre` -/

theorem finStack : F.FinStack where
  frame := ⟨by decide, by decide⟩
  align := by decide
  sr := by decide
  sm := by decide
  sa := by decide
  sap := by decide
  sw := by decide
  sd := by decide
  L55 := by decide
  low q hq := by
    have := stk_iff hq
    exact (ProverX64V3Clmul.Runtime.inRange_iff (a := 0x1FE88#64) (n := 2824) (by decide)).2 (by
      simp only [BitVec.toNat_ofNat]; omega)
  noLive q hq h := by have := stk_iff hq; have := live_iff h; omega
  wL := wordFrame (by decide) (by decide) (by decide) (by decide)
  wBase := wordFrame (by decide) (by decide) (by decide) (by decide)
  wEnd := wordFrame (by decide) (by decide) (by decide) (by decide)
  wSv := wordFrame (by decide) (by decide) (by decide) (by decide)
  wMask := wordFrame (by decide) (by decide) (by decide) (by decide)
  wRows := wordFrame (by decide) (by decide) (by decide) (by decide)

theorem finPool : F.FinPool rt where
  entry := entry
  pub :=
    { topo := topology
      inTask := by rw [it_eq]; w_at
      cellW := by w_at
      w0 := by decide
      topoNw := by rw [a_topo]; unfold NoWrap; decide
      poolNw := by rw [a_pool]; unfold NoWrap; decide
      panicNw := by rw [a_panic]; unfold NoWrap; decide
      itStatics := fun h ↦ by have := statics_iff h; rw [it_eq] at this; simp only [BitVec.toNat_ofNat] at this; omega
      itCell := by rw [it_eq]; unfold InRange; decide
      itOwn := fun h ↦ by have h : _ ∨ _ := h; rw [it_eq] at h; simp only [BitVec.toNat_ofNat] at h; omega
      itGot := by rw [it_eq]; exact gotApart1 (by decide) }
  tlt := by decide
  itM := by rw [it_eq]; exact m_low (by decide) (by decide)
  itOff := by
    rw [it_eq]
    exact offRt (fun h ↦ by have h : _ ∨ _ := h; simp only [BitVec.toNat_ofNat] at h; omega) (by decide) (by decide)
  roPass _ q hq h := by
    have := ro_iff hq
    have := pass_iff h
    unfold PassAt at this
    omega

theorem finSteps : F.FinSteps where
  hdr := ⟨by w_at, by w_at, by w_at, by decide⟩
  cap63 := by decide
  bytes i hi := absurd hi (Nat.not_lt_zero _)
  B0len := rfl
  blen := by decide
  blk b hb := by rw [show F.h0.block 200 = [] from rfl] at hb; cases hb
  svNw := by unfold NoWrap; decide
  outNw := by decide
  outLn j hj := by rcases two hj with rfl | rfl <;> w_at
  outNl j hj := by rcases two hj with rfl | rfl <;> w_at
  lnNw j hj := by unfold NoWrap; rcases two hj with rfl | rfl <;> decide
  lanes j hj q hq := by
    have h : 0x13800 ≤ q.toNat ∧ q.toNat < 0x14000 := by
      rcases two hj with rfl | rfl
      · have := rg (a := 0x13800#64) (n := 200) hq (by decide); simp only [BitVec.toNat_ofNat] at this; omega
      · have := rg (a := 0x13900#64) (n := 200) hq (by decide); simp only [BitVec.toNat_ofNat] at this; omega
    exact ⟨firm (by unfold FirmAt; omega), fun hp ↦ by have := pass_iff hp; unfold PassAt at this; omega⟩
  svOff q hq := by
    have := sv_iff hq
    exact ⟨still (.inr this), fun hp ↦ by have := pass_iff hp; unfold PassAt at this; omega, no_steps⟩
  stepsOff q hq := absurd hq no_steps

/-- The place of table `tb`'s `Rows` in output `j`. -/
theorem outRow (tb : Tbl) (j k : Nat) :
    outA F.base j + 48#64 + BitVec.ofNat 64 (tb.H + k) = BitVec.ofNat 64 (0x11030 + 584 * j + (32 * tb.idx + k)) := by
  show BitVec.ofNat 64 0x11000 + BitVec.ofNat 64 (584 * j) + BitVec.ofNat 64 48 + BitVec.ofNat 64 (32 * tb.idx + k) = _
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  congr 1
  omega

theorem finRows : F.FinRows where
  sfNw := by unfold NoWrap; decide
  vec tb := by unfold RawVecAt; cases tb <;> exact ⟨by w_at, by w_at⟩
  clen tb := by cases tb <;> w_at
  len tb := by cases tb <;> w_at
  c0cap _ := le_rfl
  cap63 _ := by show 24 * 0 < 2 ^ 63; decide
  c0le _ := Nat.zero_le _
  ptrs _ c hc := absurd hc (Nat.not_lt_zero _)
  op j hj := by rcases two hj with rfl | rfl <;> w_at
  ol j hj := by rcases two hj with rfl | rfl <;> w_at
  cp tb j hj := by rcases two hj with rfl | rfl <;> cases tb <;> w_at
  nc tb j hj := by rcases two hj with rfl | rfl <;> cases tb <;> w_at
  cl tb j hj c hc := by
    obtain ⟨rfl, rfl⟩ := nc_iff hc
    show WordAt mem ((A.Q 0x11000#64 2 0 .xor).vec j 0 + 16#64) 8 1
    rw [vec_eq]
    rcases two hj with rfl | rfl <;> w_at
  srcW tb j hj c hc := by
    obtain ⟨rfl, rfl⟩ := nc_iff hc
    show WordAt mem ((A.Q 0x11000#64 2 0 .xor).vec j 0 + 8#64) 8 (BitVec.ofNat 64 (0x11700 + 0x40 * j)).toNat
    rw [vec_eq]
    rcases two hj with rfl | rfl <;> w_at
  tasks tb := by cases tb <;> decide
  rowsLt tb := by cases tb <;> decide

theorem finBlks : F.FinBlks where
  live b hb := by
    have hb : b ∈ A.Bs := hb
    revert b
    decide
  steps b _ h := by rw [show F.h0.block 200 = [] from rfl] at h; cases h
  lines b hb i _ := by
    have hb : b ∈ A.Bs := hb
    have : ∀ b ∈ A.Bs, b ≠ lineBlock (0#64, 0) := by decide
    exact this b hb
  sfApart _ _ _ b hb := by cases hb
  chunkNe _ c hc := absurd hc (Nat.not_lt_zero _)
  chunkInj _ c _ hc := absurd hc (Nat.not_lt_zero _)
  bsOther b _ h := by cases h
  rsNw tb j hj := by
    have := tb.idx_le
    rw [outRow]
    unfold NoWrap
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have : j < 2 := hj; omega)]
    have : j < 2 := hj
    omega
  vecNw tb j hj := by
    unfold NoWrap
    rcases two hj with rfl | rfl <;> cases tb <;> decide
  rsB tb j hj := by
    have := tb.idx_le
    refine ⟨(0x11000#64, 1168), by decide, ?_⟩
    rw [outRow]
    unfold InBlock
    have : j < 2 := hj
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  vecB tb j hj c hc := by
    obtain ⟨rfl, rfl⟩ := nc_iff hc
    refine ⟨(BitVec.ofNat 64 (0x11600 + 0x40 * j), 24), ?_, ?_⟩
    · rcases two hj with rfl | rfl <;> decide
    · show InBlock _ ((A.Q 0x11000#64 2 0 .xor).vec j 0 + 8#64) 16
      rw [vec_eq]
      unfold InBlock
      rcases two hj with rfl | rfl <;> decide
  srcB tb j hj c hc := by
    obtain ⟨rfl, rfl⟩ := nc_iff hc
    refine ⟨(BitVec.ofNat 64 (0x11700 + 0x40 * j), 24), ?_, ?_⟩
    · rcases two hj with rfl | rfl <;> decide
    · unfold InBlock
      rcases two hj with rfl | rfl <;> decide
  offsB tb j hj c hc := by
    refine ⟨(BitVec.ofNat 64 (0x11500 + 0x40 * j), 4), ?_, ?_⟩
    · rcases two hj with rfl | rfl <;> decide
    · unfold InBlock
      rcases two hj with rfl | rfl <;> decide

theorem rows_at {q : BitVec 64} (h : InRange F.rows 192 q) : 0x10F40 ≤ q.toNat ∧ q.toNat < 0x11000 :=
  rg (a := 0x10F40#64) (n := 192) h (by decide)

theorem finBytes : F.FinBytes where
  reads q hq := by
    have := reads_iff hq
    exact ⟨firm (by unfold FirmAt; omega), fun hp ↦ by have := pass_iff hp; unfold PassAt at this; omega⟩
  srcs q hq := firm (by have := src_iff hq; unfold FirmAt; omega)
  pcKeep tb j hj c hc i hi b hb hp := by
    obtain ⟨rfl, rfl⟩ := nc_iff hc
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    have := pass_iff hp
    have e : (BitVec.ofNat 64 (0x11700 + 0x40 * j) + BitVec.ofNat 64 0 + BitVec.ofNat 64 0 + BitVec.ofNat 64 b).toNat =
        0x11700 + 0x40 * j + b := by
      have : j < 2 := hj
      bv_omega
    replace this : PassAt (BitVec.ofNat 64 (0x11700 + 0x40 * j) + BitVec.ofNat 64 0 + BitVec.ofNat 64 0 +
      BitVec.ofNat 64 b).toNat := this
    rw [e] at this
    unfold PassAt at this
    have : j < 2 := hj
    omega
  noLive q hq h := by
    have := live_iff h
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
theorem finPre : F.FinPre rt := ⟨finStack, finPool, finSteps, finRows, finBlks, finBytes⟩

/-- **Each row's pc is below its output's offsets' count**, in the witness: the pc is `0`, the count `1`. -/
theorem pcs : F.SrcPcs := fun tb j hj c hc i hi ↦ by
  obtain ⟨rfl, rfl⟩ := nc_iff hc
  obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
  refine ⟨0, Nat.one_pos, ?_⟩
  rcases two hj with rfl | rfl <;> w_at

end

end ProverX64V3Clmul.Pool.FinishCall.WitnessTwo
