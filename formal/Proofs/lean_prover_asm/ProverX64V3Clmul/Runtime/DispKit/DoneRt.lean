module

public import ProverX64V3Clmul.Runtime.DispKit.Join
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.Placed

/-!
# A dispatch the kit runs is a call that dispatches

The kit takes an inline dispatch from its head to its end (`AtDoneK`): memory since the head changed only
where the dispatch writes (`DispW`), in the output's bytes `Bf` and where the runtime could change it, and the
publication, the call (`RtStep`) and the join one after the other (`DispEff`). `atDone_dispatchRt` makes it the
statement's call that dispatches (`DispatchRt`, no block freed) from the head's data to the end's, given the
head's facts (`HeadInv`), the pool ready there (`PoolReady`), and that the bytes the pool reads are off the
dispatch's stack, the bytes a dispatch reads (`DispatchReads`) off its output (which may hold the workers' `SCRATCH`
cells), the cells off `IN_TASK` and the pool's memory.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime (PubBytes Statics TopologyAt.of_agree RtAt.of_same)

set_option Elab.async false

@[expose] public section

/-- `LateOff` for a state with the same threads. -/
theorem lateOff_threads [Kraken.Labels] {σ σ' : RtState} (h : SameThreads σ σ') (p wp : BitVec 64) (T : Nat) (tbs : Nat → BitVec 64)
    (cell : BitVec 64) : LateOff σ' p wp T tbs cell = LateOff σ p wp T tbs cell := by
  unfold LateOff LateMem StartMem; rw [h.2]

section
variable {rt : Runtime} {p wp it cell : BitVec 64} {T : Nat} {tbs : Nat → BitVec 64} {σ σ' : RtState} {d d' : DataMem}

/-- A worker started at `d'` had started at `d` with the same record, or it is one that started since (`Woken`). -/
theorem started_of_woken (hw : Woken T wp σ.thr d d')
    (h0 : ∀ i < workerBytes, d'.get? (wp + BitVec.ofNat 64 i) = d.get? (wp + BitVec.ofNat 64 i)) {i : Nat} (hi : i < T)
    (h : WordAt d' (onceAddr wp i) 4 0) :
    (WordAt d (onceAddr wp i) 4 0 ∧ threadOf d' wp i = threadOf d wp i) ∨ (0 < i ∧ threadOf d' wp i = σ.thr i) := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · refine .inl ⟨h.of_agree fun j hj ↦ ?_, congrArg _ (wordOf_congr fun j hj ↦ ?_)⟩
    · unfold onceAddr
      rw [add_add_ofNat]
      exact (h0 _ (by unfold workerOnce workerBytes; omega)).symm
    · rw [add_add_ofNat]
      exact h0 _ (by unfold workerBytes; omega)
  · by_cases hd : WordAt d (onceAddr wp i) 4 0
    · exact .inl ⟨hd, ((hw i hpos hi).1 hd).2⟩
    · exact .inr ⟨hpos, (hw i hpos hi).2 hd h⟩

/-- **The pool's memory grows by the started workers' records only.** -/
theorem poolMem_grow (hw : Woken T wp σ.thr d d')
    (h0 : ∀ i < workerBytes, d'.get? (wp + BitVec.ofNat 64 i) = d.get? (wp + BitVec.ofNat 64 i)) {q : BitVec 64}
    (hq : PoolMem p wp T d' q) : PoolMem p wp T d q ∨ ∃ i, 0 < i ∧ i < T ∧ InRange (σ.thr i) threadBytes q := by
  obtain ⟨hT, hq | hq | ⟨i, hi, hon, hq⟩⟩ := hq
  · exact .inl ⟨hT, .inl hq⟩
  · exact .inl ⟨hT, .inr (.inl hq)⟩
  · rcases started_of_woken hw h0 hi hon with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · refine .inl ⟨hT, .inr (.inr ⟨i, hi, s1, ?_⟩)⟩
      show InRange (threadOf d wp i + BitVec.ofNat 64 threadParker) 4 q
      rw [← s2]; exact hq
    · exact .inr ⟨i, s1, hi, s2 ▸ prk_rec hq⟩

/-- **The pool's blocks after a dispatch**: `PoolLive`, as the pool's blocks stay live (`hlive`). -/
theorem poolLive_woken (L : PoolLive σ p wp T d) (hth : SameThreads σ σ')
    (hlive : ∀ b, (b = (p, poolBytes) ∨ b = (wp, workerBytes * T) ∨ b.2 = threadBytes) → b ∈ σ.live → b ∈ σ'.live)
    (hw : Woken T wp σ.thr d d')
    (h0 : ∀ i < workerBytes, d'.get? (wp + BitVec.ofNat 64 i) = d.get? (wp + BitVec.ofNat 64 i)) : PoolLive σ' p wp T d' := by
  refine ⟨hlive _ (.inl rfl) L.1, hlive _ (.inr (.inl rfl)) L.2.1, fun i hi h ↦ ?_, fun i hpos hi ↦ ?_⟩
  · rcases started_of_woken hw h0 hi h with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · rw [s2]; exact ⟨hlive _ (.inr (.inr rfl)) (L.2.2.1 i hi s1).1, (L.2.2.1 i hi s1).2⟩
    · rw [s2]; exact ⟨hlive _ (.inr (.inr rfl)) (L.2.2.2 i s1 hi).1, (L.2.2.2 i s1 hi).2.1⟩
  · rw [hth.2]
    refine ⟨hlive _ (.inr (.inr rfl)) (L.2.2.2 i hpos hi).1, (L.2.2.2 i hpos hi).2.1, fun h ↦ ?_⟩
    rcases started_of_woken hw h0 hi h with ⟨s1, s2⟩ | ⟨-, s2⟩
    · exact s2.trans ((L.2.2.2 i hpos hi).2.2 s1)
    · exact s2

/-- **The pool between two dispatches, with workers that started since**: `PoolPre`. -/
theorem poolPre_woken [Kraken.Labels] (hT : 2 ≤ T) (P : PoolPre p wp T it cell σ d) (O : LateOff σ p wp T tbs cell) (hit : ¬ LateMem σ T tbs it)
    (hrt : RtAt rt σ' d') (L : PoolLive σ' p wp T d') (hat : PoolAt p wp T d')
    (hc : ∃ v, entryClosed ≤ v ∧ WordAt d' (p + BitVec.ofNat 64 poolEntry) 8 v) (hw : Woken T wp σ.thr d d')
    (h0 : ∀ i < workerBytes, d'.get? (wp + BitVec.ofNat 64 i) = d.get? (wp + BitVec.ofNat 64 i)) :
    PoolPre p wp T it cell σ' d' := by
  have late : ∀ {q : BitVec 64}, (∃ i, 0 < i ∧ i < T ∧ InRange (σ.thr i) threadBytes q) → LateMem σ T tbs q :=
    fun ⟨i, h0, hi, hq⟩ ↦ .inl (.inl ⟨i, h0, hi, .inl hq⟩)
  have live : ∀ q, PoolMem p wp T d' q → ∃ b ∈ σ'.live, InRange b.1 b.2 q := by
    rintro q ⟨-, hq | hq | ⟨i, hi, hw, hq⟩⟩
    · exact ⟨_, L.1, hq⟩
    · exact ⟨_, L.2.1, hq⟩
    · exact ⟨_, (L.2.2.1 i hi hw).1, prk_rec hq⟩
  refine ⟨P.align, hc, hat, P.workers, fun q hq ↦ (poolMem_grow hw h0 hq).elim (P.statics q) fun h' ↦ (O hT q (late h')).2.2,
    fun hq ↦ (poolMem_grow hw h0 hq).elim P.itApart fun h' ↦ hit (late h'),
    fun i hi hq ↦ (poolMem_grow hw h0 hq).elim (P.cellApart i hi) fun h' ↦
      (O hT _ (late h')).2.2.1 (.inr (.inr (inRange_of_lt _ hi))), fun q hq ho ↦ ?_, fun l hl i hi hq ↦ ?_, fun i hi hw ↦ ?_⟩
  · obtain ⟨b, hb, h'⟩ := live q hq
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h'
    exact hrt.2.1.1 b hb j hj ho
  · obtain ⟨b, hb, h'⟩ := live _ hq
    exact hrt.2.2.2.1 b hb l hl i hi h'
  · obtain ⟨r1, r2⟩ := L.2.2.1 i hi hw
    have nw := (hrt.2.1.2.2 _ r1).2.1
    refine ⟨by unfold parkerOf; unfold threadOf at nw; unfold NoWrap threadParker threadBytes at *; bv_omega, fun j hj ↦ ?_⟩
    have hin : InRange (threadOf d' wp i) threadBytes (parkerOf d' wp i + BitVec.ofNat 64 j) := prk_rec (inRange_of_lt _ hj)
    refine ⟨apart_off (live_apart hrt.2.1.2.1 _ r1 _ L.1 fun e ↦ ?_) nw (hrt.2.1.2.2 _ L.1).2.1 hin,
      apart_off (live_apart hrt.2.1.2.1 _ r1 _ L.2.1 r2) nw (hrt.2.1.2.2 _ L.2.1).2.1 hin⟩
    simp [threadBytes, poolBytes] at e

end

section
variable [Host] {K : DispSite} {k : Nat} {c : DispCtx} {σc σ' : RtState}
  {lines lines' : Nat → BitVec 64 × Nat} {Bf : BitVec 64 → Prop}
  {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop}
  {d0 : MachineData} {st : MachineState}

/-- **A dispatch the kit runs is a call that dispatches**, from the head's data `d0` (the runtime at `σc`, the
scratches at `lines`) to the end's, the runtime left at `σ'` and the scratches at `lines'`. -/
theorem atDone_dispatchRt (hI : HeadInv K c σc lines d0)
    (h0 : PoolReady σc c.X.T c.X.p c.X.wp c.X.cell ⟨c.X.tbs, c.X.off, lines⟩ d0.dmem)
    (hA : AtDoneK K k c σc lines Bf Val d0 σ' lines' st)
    (hreads : ∀ q, PoolReads c.X.p c.X.wp c.X.T c.X.cell c.X.tbs c.X.off d0.dmem q → ¬ K.Stk c q)
    (hBf : ∀ q, DispatchReads c.X.p c.X.wp c.X.T c.X.cell d0.dmem q → ¬ Bf q)
    (hcell : ∀ i < c.X.T, ∀ q, InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes q →
      q ≠ c.X.it ∧ ¬ PoolMem c.X.p c.X.wp c.X.T d0.dmem q)
    (lineOff : ∀ i < c.X.T, ∀ q, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q →
      ¬ PoolMem c.X.p c.X.wp c.X.T d0.dmem q) :
    DispatchRt c.rt σc σ' c.X.p c.X.wp c.X.cell c.X.T ⟨c.X.tbs, c.X.off, lines⟩ [] lines' d0 st.data := by
  obtain ⟨hk, hs⟩ := hA.same
  obtain ⟨m, m', -, -, hE⟩ := hA.eff
  obtain ⟨hrt', htls', hln, hlive, hown, hnew, hth⟩ := hE.step
  have hf := hI.fr
  have hPP := h0.1.2.1
  -- what the runtime could change at the call is what it could at the head
  have rtm : ∀ q, RtMem σc c.X.T lines m.dmem q → RtMem σc c.X.T lines d0.dmem q := by
    rintro q (h1 | h1 | h1)
    · exact .inl h1
    · exact .inr (.inl (isNone_of_kept hE.k1 h1))
    · exact .inr (.inr h1)
  -- a byte the publication, the call and the join leave, off the output and what the runtime could change
  have keep : ∀ q, ¬ PubSet K c d0 q → ¬ Bf q → ¬ RtMem σc c.X.T lines d0.dmem q →
      st.data.dmem.get? q = d0.dmem.get? q := fun q h1 h2 h3 ↦ by
    rw [hE.s3 q h1, hE.s2 q ?_, hE.s1 q h1]
    rintro (h | h | ⟨h2', h⟩ | h | h)
    · exact h1 (.inr (.inl (by have := hf.f16; unfold InRange at h ⊢; omega)))
    · exact h1 (.inr (.inr (.inr h)))
    · exact h1 (.inr (.inr (.inl ⟨h2', h2', .inl h⟩)))
    · exact h2 h
    · exact h3 (rtm q h)
  -- a byte the publication or the join writes: none of the runtime's after the call, no GOT slot's
  have pubOff : ∀ q, PubSet K c d0 q → ¬ σ'.own q ∧ GotApart q 1 := fun q hq ↦ by
    have hsh : (q = c.X.it ∨ (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d0.dmem q)) →
        ¬ σc.own q ∧ GotApart q 1 ∧ (d0.dmem.get? q).isSome ∧
          ∀ i < c.X.T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q := fun h ↦ by
      have hfx : c.X.Fixed d0.dmem q := by
        rcases h with rfl | h
        · exact .inr (.inl (DispKit.inRange_self _))
        · exact .inl h
      exact ⟨(hI.own q (DispPool.shared_of_fixed hfx)).1, hI.got h,
        hI.mapped q (DispPool.shared_of_fixed hfx), fun i hi hl ↦ hI.linesApart i hi q hl hfx⟩
    have hst : K.Stk c q → ¬ σc.own q ∧ GotApart q 1 ∧ (d0.dmem.get? q).isSome ∧
        ∀ i < c.X.T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q := fun h ↦
      ⟨hI.stkOwn q h, fun l hl i hi hin ↦ by
        obtain ⟨j, hj, he⟩ := eq_add_of_inRange hin
        obtain rfl : j = 0 := by omega
        rw [BitVec.add_zero] at he
        exact hI.stkGot l hl i hi (he ▸ h),
        hI.stkMapped q h, fun i hi hl ↦ hI.stackX q h (.inl (.inr (.inr ⟨i, hi, hl⟩)))⟩
    obtain ⟨ho, hg, hm, hl⟩ : ¬ σc.own q ∧ GotApart q 1 ∧ (d0.dmem.get? q).isSome ∧
        ∀ i < c.X.T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q := by
      rcases hq with h | h | h | h
      · exact hsh (.inl h)
      · exact hst (hf.frame_stk h)
      · exact hsh (.inr h)
      · exact hst (hf.out_stack h).1
    refine ⟨fun h' ↦ ?_, hg⟩
    rcases hown q h' with h1 | h1 | ⟨i, hi, h1⟩
    · exact ho h1
    · exact not_isNone_of_isSome hm (isNone_of_kept hE.k1 h1)
    · exact hl i hi h1
  -- a fixed shared byte: none of the runtime's, data memory, off the lines
  have fixOff : ∀ q, c.X.Fixed d0.dmem q → ¬ RtMem σc c.X.T lines d0.dmem q := by
    rintro q hq (h | h | ⟨i, hi, hl⟩)
    · exact (hI.own q (DispPool.shared_of_fixed hq)).1 h
    · exact not_isNone_of_isSome (hI.mapped q (DispPool.shared_of_fixed hq)) h
    · exact hI.linesApart i hi q hl hq
  -- the statics and `WORKER_ID`: kept
  have statKeep : ∀ q, Statics q ∨ InRange c.X.cell 8 q → st.data.dmem.get? q = d0.dmem.get? q := fun q hq ↦ by
    have hdr : DispatchReads c.X.p c.X.wp c.X.T c.X.cell d0.dmem q := by
      rcases hq with (h | h | h) | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inr h)))
      · exact .inr (.inr (.inr (.inl h)))
    have hpr : PoolReads c.X.p c.X.wp c.X.T c.X.cell c.X.tbs c.X.off d0.dmem q := .inl hdr
    have hfx : c.X.Fixed d0.dmem q := .inr (.inr (hq.elim .inl fun h ↦ .inr (.inr h)))
    refine keep q ?_ (hBf q hdr) (fixOff q hfx)
    rintro (rfl | h | ⟨h2, h⟩ | h)
    · rcases hq with h | h
      · exact hI.pub.itStatics h
      · exact hI.pub.itCell h
    · exact hreads _ hpr (hf.frame_stk h)
    · have := (hI.pool h2).statics q h
      rcases hq with (h' | h' | h') | h'
      · exact this.1 (.inl (by unfold InRange topoBytes at *; omega))
      · exact this.1 (.inr (.inl (by unfold InRange poolStaticBytes at *; omega)))
      · exact this.2 h'
      · exact this.1 (.inr (.inr h'))
    · exact hreads _ hpr (hf.out_stack h).1
  -- no worker started: the array is the head's
  have ha : 2 ≤ c.X.T → ∀ i < c.X.T, ∀ a < workerBytes, st.data.dmem.get? (c.X.wp + BitVec.ofNat 64 (workerBytes * i + a)) =
      d0.dmem.get? (c.X.wp + BitVec.ofNat 64 (workerBytes * i + a)) := fun h2 i hi a ha ↦ hE.arr h2 _ (by
    have h3 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
    have h4 := (ProverX64V3Clmul.Runtime.PoolAt.array (hI.pool h2).pool).2
    unfold NoWrap at h4
    rw [Nat.mul_succ] at h3
    refine ProverX64V3Clmul.Runtime.inRange_add ?_ (by omega)
    unfold workerBytes at *
    omega)
  have hW : 2 ≤ c.X.T → Woken c.X.T c.X.wp σc.thr d0.dmem st.data.dmem ∧
      ∀ i < workerBytes, st.data.dmem.get? (c.X.wp + BitVec.ofNat 64 i) = d0.dmem.get? (c.X.wp + BitVec.ofNat 64 i) := fun h2 ↦ by
    refine ⟨fun i _ hi ↦ ?_, fun i hi ↦ by simpa using ha h2 0 (by omega) i hi⟩
    have eo : ∀ j < 4, st.data.dmem.get? (onceAddr c.X.wp i + BitVec.ofNat 64 j) = d0.dmem.get? (onceAddr c.X.wp i + BitVec.ofNat 64 j) :=
      fun j hj ↦ by
        unfold onceAddr
        rw [add_add_ofNat, Nat.add_assoc]
        exact ha h2 i hi _ (by unfold workerOnce workerBytes; omega)
    refine ⟨fun hw ↦ ⟨hw.of_agree eo, ?_⟩, fun h1 h2 ↦ absurd (h2.of_agree fun j hj ↦ (eo j hj).symm) h1⟩
    unfold threadOf
    refine congrArg _ (wordOf_congr fun j hj ↦ ?_)
    rw [add_add_ofNat]
    exact ha h2 i hi j (by unfold workerBytes; omega)
  -- the pool's blocks are no scratch's lines, so they stay live
  have hlv : ∀ b, 2 ≤ c.X.T → (b = (c.X.p, poolBytes) ∨ b = (c.X.wp, workerBytes * c.X.T) ∨ b.2 = threadBytes) → b ∈ σc.live →
      b ∈ σ'.live := fun b h2 hb hl ↦ hlive b hl fun i hi he ↦ by
    have first : ∀ {n : Nat}, 0 < n → ∀ a : BitVec 64, InRange a n a := fun hn a ↦ by unfold InRange; simpa using hn
    rcases hb with rfl | rfl | hb
    · exact lineOff i hi c.X.p (he ▸ first (show 0 < poolBytes by decide) _) ⟨h2, .inl (first (show 0 < poolBytes by decide) _)⟩
    · have hpos : 0 < workerBytes * c.X.T := Nat.mul_pos (by decide) (by omega)
      exact lineOff i hi c.X.wp (he ▸ first hpos _) ⟨h2, .inr (.inl (first hpos _))⟩
    · have h1 := (congrArg Prod.snd he).symm.trans hb
      simp only [lineBlock, lineBytes, threadBytes] at h1
      omega
  have L' : 2 ≤ c.X.T → PoolLive σ' c.X.p c.X.wp c.X.T st.data.dmem := fun h2 ↦
    poolLive_woken (h0.1.2.2.2.2.2.2.1 h2) hth (fun b ↦ hlv b h2) (hW h2).1 (hW h2).2
  -- a `SCRATCH` cell's byte: none the publication or the join writes
  have cellPub : ∀ i < c.X.T, ∀ j < scratchCellBytes,
      ¬ PubSet K c d0 (scratchCell (c.X.tbs i) c.X.off + BitVec.ofNat 64 j) := fun i hi j hj hq ↦ by
    have hin := inRange_of_lt (scratchCell (c.X.tbs i) c.X.off) hj
    have hpr : PoolReads c.X.p c.X.wp c.X.T c.X.cell c.X.tbs c.X.off d0.dmem
        (scratchCell (c.X.tbs i) c.X.off + BitVec.ofNat 64 j) := .inr ⟨i, hi, hin⟩
    rcases hq with h | h | ⟨-, h⟩ | h
    · exact (hcell i hi _ hin).1 h
    · exact hreads _ hpr (hf.frame_stk h)
    · exact (hcell i hi _ hin).2 h
    · exact hreads _ hpr (hf.out_stack h).1
  have hw0 := h0.1.2.2.1
  have hrtE : RtAt c.rt σ' st.data.dmem := RtAt.of_same hrt' hE.k3 hE.s3 (fun q hq ↦ (pubOff q hq).1)
    (fun l hl i hi hq ↦ (pubOff _ hq).2 l hl i hi (DispKit.inRange_self _))
  refine ⟨hrtE,
    fun b hb hns _ ↦ hlive b hb fun i hi he ↦ hns (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, he.symm⟩),
    ⟨⟨TopologyAt.of_agree h0.1.1 fun i hi ↦ statKeep _ (.inl (.inl (inRange_of_lt _ hi))),
      fun h2 ↦ poolPre_woken h2 (hPP h2) h0.2.2.1 (h0.2.2.2 h2).1 hrtE (L' h2) (hE.pool h2).1 (hE.pool h2).2 (hW h2).1 (hW h2).2,
      hw0.of_agree fun i hi ↦ statKeep _ (.inr (inRange_of_lt _ hi)),
      fun i hi ↦ ⟨(htls' i hi).1.of_sameOutside hE.k3 hE.s3 fun j hj _ ↦ cellPub i hi j hj,
        (htls' i hi).2.1, (htls' i hi).2.2.1, (htls' i hi).2.2.2.1, (htls' i hi).2.2.2.2.1,
        fun q hq ↦ ⟨hE.k3 q ((htls' i hi).2.2.2.2.2.1 q hq).1, ((htls' i hi).2.2.2.2.2.1 q hq).2⟩,
        (htls' i hi).2.2.2.2.2.2⟩,
      h0.1.2.2.2.2.1, h0.1.2.2.2.2.2.1,
      L',
      fun i hi ↦ by
        rw [statKeep _ (.inl (.inr (.inl (inRange_of_lt _ hi))))]; exact h0.1.2.2.2.2.2.2.2.1 i hi,
      WordAt.of_agree h0.1.2.2.2.2.2.2.2.2 fun i hi ↦ statKeep _ (.inl (.inr (.inr (inRange_of_lt _ hi))))⟩,
      h0.2.1, by rw [lateOff_threads hth]; exact h0.2.2.1, fun h2 ↦ ?_⟩,
    fun q hq ↦ poolMem_grow (hW hq.1).1 (hW hq.1).2 hq, fun i hi q hq ↦ .inl (rtm q (hln i hi q hq)),
    fun b hb hnb q hq ↦ .inl (rtm q (hnew b hb hnb q hq)), fun q hq ↦ ?_, hth⟩
  · obtain ⟨r1, r2, r3⟩ := h0.2.2.2 h2
    have el : ∀ q, LateMem σ' c.X.T c.X.tbs q → LateMem σc c.X.T c.X.tbs q := fun _ h ↦ ProverAsm.Runtime.lateMem_threads hth h
    refine ⟨fun h ↦ r1 (el _ h), fun i hpos hi ↦ by rw [congrFun hth.1 i]; exact r2 i hpos hi, fun q hq ↦ ⟨fun h ↦ ?_, fun h ↦ (r3 q hq).2 (el q h)⟩⟩
    exact (poolMem_grow (hW h2).1 (hW h2).2 h).elim (r3 q hq).1 fun ⟨i, hpos, hi, h⟩ ↦ (r3 q hq).2 (.inl (.inl ⟨i, hpos, hi, .inl h⟩))
  rcases hown q hq with h | h | ⟨i, hi, hl⟩
  · exact .inl h
  · exact .inr (.inl (isNone_of_kept hE.k1 h))
  · exact .inr (.inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩), hl⟩)

end

end

end ProverX64V3Clmul.DispKit
