module

public import ProverX64V3Clmul.Pool.FinishCall.CntInline
public import ProverX64V3Clmul.Pool.FinishCall.CntDrain
public import ProverX64V3Clmul.Pool.FinishCall.Steps

/-!
# The runtime across `finish` in `segments::run` (x86-64)

`RtReach`: from the runtime at `σ`, the workers' scratches holding `lines` and memory `d`, to `σ'`,
`lines'` and `d'`: mapped memory kept; what the runtime owns, the scratches' lines and the blocks
newly live all in the memory the runtime could change at the start (`RtMem`); the nonempty live
blocks but the old lines still live. It holds across a dispatch (`RtReach.of_rtStep`, from
`RtStep`), across the count pass's allocation (`RtReach.of_alloc`) and across the caller's writes
(`RtReach.of_kept`), and composes (`RtReach.trans`). A byte off the runtime's state at the start
stays off it (`RtReach.offRt`).

`CntSite.reach`: the count pass's precondition carried across such a stretch, the bytes it reads
kept and the pool between two dispatches again.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime

@[expose] public section

/-- **The runtime across a stretch of `finish`**, from `σ`, `lines`, `d` to `σ'`, `lines'`, `d'`. -/
structure RtReach (T : Nat) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (d : DataMem)
    (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (d' : DataMem) : Prop where
  kept : Kept d d'
  own : ∀ q, σ'.own q → RtMem σ T lines d q
  newLines : ∀ i < T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q → RtMem σ T lines d q
  newLive : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → RtMem σ T lines d q
  keep : ∀ b ∈ σ.live, 0 < b.2 → (∀ i < T, b ≠ lineBlock (lines i)) → b ∈ σ'.live

end

public section

variable {T : Nat} {σ σ' σ'' : RtState} {lines lines' lines'' : Nat → BitVec 64 × Nat}
  {d d' d'' : DataMem}

theorem isNone_of_kept {d d' : DataMem} (hk : Kept d d') {q : BitVec 64} (h : (d'.get? q).isNone) :
    (d.get? q).isNone := by
  cases e : d.get? q with
  | none => rfl
  | some _ =>
    have := hk q (by rw [e]; rfl)
    rw [Option.isNone_iff_eq_none] at h
    rw [h] at this
    exact absurd this (by simp)

/-- **Only memory changes**: the runtime and the scratches as they were. -/
theorem RtReach.of_kept (hk : Kept d d') : RtReach T σ lines d σ lines d' :=
  ⟨hk, fun _ h ↦ .inl h, fun i hi _ h ↦ .inr (.inr ⟨i, hi, h⟩), fun _ hb hn ↦ absurd hb hn,
    fun _ hb _ _ ↦ hb⟩

/-- What the runtime may change at a later point it could change at the start. -/
theorem RtReach.rtMem (h : RtReach T σ lines d σ' lines' d') {q : BitVec 64}
    (hq : RtMem σ' T lines' d' q) : RtMem σ T lines d q := by
  rcases hq with ho | hu | ⟨i, hi, hl⟩
  · exact h.own q ho
  · exact .inr (.inl (isNone_of_kept h.kept hu))
  · exact h.newLines i hi q hl

theorem inRange_first {b : BitVec 64 × Nat} (h : 0 < b.2) : InRange b.1 b.2 b.1 := by
  show (b.1 - b.1).toNat < b.2
  simpa [BitVec.sub_self] using h

/-- **Two stretches compose**, the live blocks at the start apart and mapped, the scratches' lines
live. -/
theorem RtReach.trans (h1 : RtReach T σ lines d σ' lines' d') (h2 : RtReach T σ' lines' d' σ'' lines'' d'')
    (hla : LiveApart σ d) (hl : ∀ i < T, 0 < (lines i).2 → lineBlock (lines i) ∈ σ.live) :
    RtReach T σ lines d σ'' lines'' d'' where
  kept q hq := h2.kept q (h1.kept q hq)
  own q hq := h1.rtMem (h2.own q hq)
  newLines i hi q hq := h1.rtMem (h2.newLines i hi q hq)
  newLive b hb hn q hq := by
    by_cases hb' : b ∈ σ'.live
    · exact h1.newLive b hb' hn q hq
    · exact h1.rtMem (h2.newLive b hb hb' q hq)
  keep b hb hpos hnl := by
    refine h2.keep b (h1.keep b hb hpos hnl) hpos fun i hi e ↦ ?_
    -- `b`'s first byte in a new line: the runtime could change it at the start, yet `b` was live.
    have hin := inRange_first hpos
    have hr : RtMem σ T lines d b.1 := h1.newLines i hi b.1 (by rw [← e]; exact hin)
    have hbm := hla.2.2 b hb
    rcases hr with ho | hu | ⟨j, hj, hlj⟩
    · exact hla.1 b hb 0 hpos (by rwa [BitVec.add_zero])
    · have := hbm.1 0 hpos
      rw [BitVec.add_zero, Option.isNone_iff_eq_none.mp hu] at this
      exact absurd this (by simp)
    · have hpj : 0 < (lines j).2 := by
        rcases Nat.eq_zero_or_pos (lines j).2 with h0 | h0
        · simp [InRange, lineBlock, h0] at hlj
        · exact h0
      have hlv := hl j hj hpj
      have hjm := hla.2.2 _ hlv
      rcases pairwise_mem' hla.2.1 hb hlv (hnl j hj) with hap | hap
      · exact not_inRange_of_apart hap hbm.2.1 hjm.2.1 hlj hin
      · exact not_inRange_of_apart hap hjm.2.1 hbm.2.1 hin hlj

/-- **A dispatch's runtime step** (`RtStep`) with mapped memory kept. -/
theorem RtReach.of_rtStep [Kraken.Labels] {rt : Runtime} {tbs : Nat → BitVec 64} {off : Nat}
    {m m' : MachineData} (h : RtStep rt T tbs off σ lines σ' lines' m m') (hk : Kept m.dmem m'.dmem) :
    RtReach T σ lines m.dmem σ' lines' m'.dmem :=
  ⟨hk, h.2.2.2.2.1, h.2.2.1, h.2.2.2.2.2, fun b hb _ hnl ↦ h.2.2.2.1 b hb hnl⟩

/-- **The count pass's allocation**, then mapped memory kept. -/
theorem RtReach.of_alloc [Kraken.Labels] {rt : Runtime} {Sa : Nat} {R it b : BitVec 64} {L : Nat} {d1 : DataMem}
    (ha : AllocOut rt Sa R it σ σ' b L d d1) (hk : Kept d d') : RtReach T σ lines d σ' lines d' where
  kept := hk
  own q hq := (ha.own q hq).elim .inl fun h ↦ .inr (.inl h)
  newLines i hi q hq := .inr (.inr ⟨i, hi, hq⟩)
  newLive x hx hn q hq := by
    rcases ha.liveNew x hx with h | rfl
    · exact absurd h hn
    rcases ha.blk with hL | ⟨-, -, hbb⟩
    · simp only [hL, Nat.mul_zero] at hq; unfold InRange at hq; omega
    · have := (hbb _ hq).1
      rw [addr_of_sub'] at this
      exact this.elim .inl fun h ↦ .inr (.inl h)
  keep x hx _ _ := ha.live x hx

/-- **A byte off the runtime's state** at the start, mapped then, stays off it. -/
theorem RtReach.offRt [Kraken.Labels] {tbs : Nat → BitVec 64} {off : Nat}
    (h : RtReach T σ lines d σ' lines' d') {q : BitVec 64} (ho : OffRt σ T tbs off lines q)
    (hm : (d.get? q).isSome) : OffRt σ' T tbs off lines' q := by
  have hn : ¬ RtMem σ T lines d q := by
    rintro (h1 | h1 | ⟨i, hi, h1⟩)
    · exact ho.1 h1
    · rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm; exact absurd hm (by simp)
    · exact ho.2.2 i hi (.inr h1)
  refine ⟨fun h' ↦ hn (h.own q h'), ho.2.1, fun i hi hs ↦ ?_⟩
  rcases hs with hs | hs
  · exact ho.2.2 i hi (.inl hs)
  · exact hn (h.newLines i hi q hs)

/-! ## The pool between two dispatches again -/

/-- **The pool's facts** at a memory where the pool is between two dispatches and the workers'
array as before, for a runtime that does not own the pool's memory. -/
theorem PoolPre.of_pool {p wp : BitVec 64} {it cell : BitVec 64} {σ σ' : RtState} {d d' : DataMem}
    [Kraken.Labels] (h : PoolPre p wp T it cell σ d) (hpa : PoolAt p wp T d')
    (harr : ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q)
    (hown : ∀ q, PoolMem p wp T d q → ¬ σ'.own q) : PoolPre p wp T it cell σ' d' := by
  have hpm : ∀ q, PoolMem p wp T d' q ↔ PoolMem p wp T d q := poolMem_congr harr
  exact ⟨hpa, h.workers, fun q hq ↦ h.statics q ((hpm q).mp hq), fun hq ↦ h.itApart ((hpm it).mp hq),
    fun i hi hq ↦ h.cellApart i hi ((hpm _).mp hq), fun q hq ↦ hown q ((hpm q).mp hq),
    fun l hl i hi hq ↦ h.got l hl i hi ((hpm _).mp hq), fun i hi ho ↦ by
      rw [parkerOf_congr hi harr]
      exact h.parker i hi (once_congr hi (fun q hq ↦ (harr q hq).symm) ho)⟩

/-! ## The count pass's precondition carried -/

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- A byte of `[a, a + n)` is `a` plus its offset. -/
theorem eq_add_of_inRange {a q : BitVec 64} {n : Nat} (h : InRange a n q) :
    ∃ i < n, q = a + BitVec.ofNat 64 i := ⟨(q - a).toNat, h, (addr_of_sub' a q).symm⟩

omit [Kraken.Labels] in
theorem rs40 (rs : BitVec 64) (i : Nat) : rs + 40#64 + BitVec.ofNat 64 i = rs + 32#64 + BitVec.ofNat 64 (8 + i) := by
  rw [ProverAsm.Runtime.add_ofNat_add_ofNat, ProverAsm.Runtime.add_ofNat_add_ofNat,
    show 40 + i = 32 + (8 + i) by omega]

/-- **The count pass's precondition across a stretch of `finish`**: the runtime reached (`RtReach`)
and in memory with the scratches; memory changed only at bytes `W` other than the outputs, the run's
state's two words, the statics, `WORKER_ID` and the count pass's vtable slot; the frame's words
`finOs` kept; `WORKER_ID`, the vtable slot and the statics off the runtime's state and mapped; the
pool between two dispatches again with its workers' array as before. -/
theorem CntSite.reach {rt : Runtime} {S Sw Sd Sa : Nat} {R it cell base rs tot : BitVec 64}
    {seg : Nat → BitVec 64} {L P w0 : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    (h : CntSite rt S Sw Sd Sa R it cell base rs tot seg L P T w0 σ tbs off lines d)
    (hr : RtReach T σ lines d σ' lines' d') (hrt : RtAt rt σ' d')
    (htls : TlsScratch σ' T tbs off lines' d') {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hWo : ∀ q, InRange base (584 * L) q ∨ InRange (rs + 32#64) 16 q ∨ Statics q ∨ InRange cell 8 q ∨
      InRange cntVtSlot 8 q → ¬ W q)
    (hfw : FWords finOs R d d')
    (hcell : ∀ i < 8, OffRt σ T tbs off lines (cell + BitVec.ofNat 64 i))
    (hvt : ∀ i < 8, OffRt σ T tbs off lines (cntVtSlot + BitVec.ofNat 64 i))
    (hstatM : ∀ q, Statics q → (d.get? q).isSome)
    (hpool : 2 ≤ T → ∀ p wp, PPool cntVt S R it cell p wp T σ d → PoolAt p wp T d' ∧
      ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q) :
    CntSite rt S Sw Sd Sa R it cell base rs tot seg L P T w0 σ' tbs off lines' d' := by
  have hit1 : InRange it 1 it := by unfold InRange; simp
  have hitm : (d.get? it).isSome := by have := h.itm 0 (by decide); rwa [BitVec.add_zero] at this
  have hagS : ∀ q, Statics q → d'.get? q = d.get? q := fun q hq ↦ hs q (hWo q (.inr (.inr (.inl hq))))
  have hrsM : ∀ q, InRange (rs + 32#64) 16 q → (d.get? q).isSome := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    by_cases h8 : i < 8
    · exact h.rsTot.1 i h8
    · have := h.rsP.1 (i - 8) (by omega)
      rwa [rs40, show 8 + (i - 8) = i by omega] at this
  have hfarM : ∀ q, stk R S q ∨ InRange it 1 q ∨ CntFar base rs tot seg L P q → (d.get? q).isSome := by
    rintro q (hq | hq | hq | hq | ⟨j, hj, hq⟩)
    · exact (h.lowOk q hq).1
    · rw [eq_of_inRange_one hq]; exact hitm
    · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
      exact h.outs i hi
    · exact hrsM q hq
    · obtain ⟨q', -, hq', -, hpq⟩ := hq
      have := h.cntM j hj q' (by omega) _ hpq
      rwa [addr_of_sub'] at this
  exact {
    frame := h.frame, align := h.align, sw := h.sw, sd := h.sd, sa := h.sa
    lowOk := fun q hq ↦ ⟨hr.kept q (h.lowOk q hq).1,
      (hr.offRt (h.rtOff q (.inl hq)) (h.lowOk q hq).1).1⟩
    got := h.got, rt := hrt
    topo := TopologyAt.of_agree h.topo fun i hi ↦ hagS _ (.inl (inRange_add (by decide) hi))
    topoNw := h.topoNw, poolNw := h.poolNw, panicNw := h.panicNw, tlt := h.tlt
    cellW := h.cellW.of_agree fun i hi ↦ hs _ (hWo _ (.inr (.inr (.inr (.inl (inRange_add (by decide) hi))))))
    w0 := h.w0
    itm := fun i hi ↦ hr.kept _ (h.itm i hi)
    itNw := h.itNw, itStatics := h.itStatics, itCell := h.itCell
    itOwn := (hr.offRt (h.rtOff it (.inr (.inl hit1))) hitm).1
    itGot := h.itGot, statLow := h.statLow, cellLow := h.cellLow
    cellOwn := fun i hi ↦ (hr.offRt (hcell i hi) (h.cellW.1 i hi)).1
    itLow := h.itLow
    vt := h.vt.of_agree fun i hi ↦ hs _ (hWo _ (.inr (.inr (.inr (.inr (inRange_add (by decide) hi))))))
    vtNw := h.vtNw
    vtOff := fun i hi ↦ ⟨(h.vtOff i hi).1, (h.vtOff i hi).2.1, (hr.offRt (hvt i hi) (h.vt.1 i hi)).1⟩
    wL := hfw.word (by decide) h.wL, wBase := hfw.word (by decide) h.wBase
    wEnd := hfw.word (by decide) h.wEnd, wIt := hfw.word (by decide) h.wIt
    wRs := hfw.word (by decide) h.wRs
    rsTot := h.rsTot.of_agree fun i hi ↦ hs _ (hWo _ (.inr (.inl (inRange_add (by decide) (by omega)))))
    rsP := h.rsP.of_agree fun i hi ↦ by
      rw [rs40]
      exact hs _ (hWo _ (.inr (.inl (inRange_add (by decide) (by omega)))))
    rsNw := h.rsNw
    outs := fun i hi ↦ hr.kept _ (h.outs i hi)
    outNw := h.outNw, o64 := h.o64
    segW := fun k hk ↦ (h.segW k hk).of_agree fun i hi ↦ by
      rw [outW, ProverAsm.Runtime.add_ofNat_add_ofNat]
      exact hs _ (hWo _ (.inl (inRange_add h.o64 (by omega))))
    cnt := h.cnt
    cntM := fun j hj q hq i hi ↦ hr.kept _ (h.cntM j hj q hq i hi)
    cntNw := h.cntNw, totNw := h.totNw, far := h.far, frameCnt := h.frameCnt, farCnt := h.farCnt
    tls := htls
    rtOff := fun q hq ↦ hr.offRt (h.rtOff q hq) (hfarM q hq)
    statOff := fun q hq ↦ hr.offRt (h.statOff q hq) (hstatM q hq)
    statCnt := h.statCnt
    pool := fun hT ↦ by
      obtain ⟨p, wp, hpp, hoff, hfar⟩ := h.pool hT
      obtain ⟨hpa, harr⟩ := hpool hT p wp hpp
      have hiff : ∀ q, PoolMem p wp T d' q ↔ PoolMem p wp T d q := poolMem_congr harr
      have hM : ∀ q, PoolMem p wp T d q → (d.get? q).isSome := fun q hq ↦ PoolAt.memMapped hpp.pre.pool hq
      exact ⟨p, wp, ⟨PoolPre.of_pool hpp.pre hpa harr fun q hq ↦ (hr.offRt (hoff q hq) (hM q hq)).1,
          fun q hq ↦ hpp.lowPool q ((hiff q).mp hq), fun i hi hq ↦ hpp.vtPool i hi ((hiff _).mp hq)⟩,
        fun q hq ↦ hr.offRt (hoff q ((hiff q).mp hq)) (hM q ((hiff q).mp hq)),
        fun q hq hq' ↦ hfar q hq ((hiff q).mp hq')⟩ }

end

end

end ProverX64V3Clmul.Pool.FinishCall
