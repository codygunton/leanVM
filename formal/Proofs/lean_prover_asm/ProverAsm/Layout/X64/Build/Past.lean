module

public import ProverAsm.Layout.X64.Build.Along
public import ProverAsm.Runtime.PoolCarry
public import ProverX64V3Clmul.Runtime.EntryLater
public import ProverAsm.Runtime.DispatchRt
public import ProverX64V3Clmul.Runtime.Join

/-!
# The pool along the fragment, before and after its dispatches

- `pool_byte`, `ro_byte`, `cell_byte`: the bytes of the pool, of its threads and of the workers' cells are none that
  the fragment writes.
- `Along.fixedAt`: so they are as at the start along the code before the first dispatch; `Along.tls`, `Along.idle`,
  `Along.since`: the
  scratches, the pool and its threads there.
- `Past`: the runtime and the pool at a later point, from the start: what `BuildPost` says of them, with the
  workers'
  lines the start's.
- `Along.past`: `Along` gives it, so a segment that ends without a dispatch and one that ends with one have the same
  end.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement (vtableRegions tlsIndexRegions)
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)

@[expose] public section

/-- **`DispatchRt`, for a pool that is ready or not set up** (`PoolAtStart`). -/
def DispatchRtAt [Kraken.Labels] (cold : Option Nat) (rt : Runtime) (σ σ' : RtState) (pool wp cell : BitVec 64)
    (T : Nat)
    (sc : Scratches) (freed : List (BitVec 64 × Nat)) (lines' : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  RtAt rt σ' m'.dmem ∧ (∀ b ∈ σ.live, b ∉ sc.blocks T → b ∉ freed → b ∈ σ'.live) ∧
    PoolAtStart cold σ' T pool wp cell { sc with lines := lines' } m'.dmem ∧
    (∀ q, PoolMem pool wp T m'.dmem q → PoolMem pool wp T m.dmem q ∨ ∃ i, 0 < i ∧ i < T ∧ InRange (σ.thr i) threadBytes
    q) ∧
    (∀ i < T, ∀ p, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p →
      RtMem σ T sc.lines m.dmem p ∨ InRegions freed p) ∧
    (∀ b ∈ σ'.live, b ∉ σ.live → ∀ p, InRange b.1 b.2 p → RtMem σ T sc.lines m.dmem p ∨ InRegions freed p) ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions (freed ++ sc.blocks T) p) ∧ SameThreads σ σ'

/-- **The runtime and the pool at a later point `d`**, with the runtime at `σ`, from the start `m0`; `IN_TASK` at
`it`. -/
structure PastAt [Kraken.Labels] (cold : Option Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (a : BuildArgs)
    (it : BitVec 64) (m0 : MachineData) (σ : RtState) (d : MachineData) : Prop where
  rt : DispatchRtAt cold rt σ0 σ pool wp cell T sc a.taken sc.lines m0 d
  live : ∀ b ∈ σ0.live, b ∈ σ.live
  own : ∀ q, σ.own q → σ0.own q ∨ Unm m0 q
  hole : HoleKept m0 d
  kept : KeptOff (LooseA σ0 T sc a m0) m0.dmem d.dmem
  since : 2 ≤ T → CallSince T pool wp a.taken σ0 sc.lines m0.dmem σ sc.lines d.dmem
  same : SameOutside m0.dmem d.dmem fun q ↦ DispatchMem S σ0 pool wp T sc m0 q ∨ Fragment.InFrag m0 2888 q ∨
      InRange it 1 q

/-- **`PastAt` for a pool that is ready.** -/
abbrev Past [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (a : BuildArgs)
    (it : BitVec 64) (m0 : MachineData) (σ : RtState) (d : MachineData) : Prop :=
  PastAt none rt S σ0 T pool wp cell sc a it m0 σ d

end

public section

section
variable [Kraken.Labels] {rt rt₀ : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs}
  {m0 d : MachineData}

/-- **A byte of the pool, of its statics or of its threads** is none of the runtime's, of the stack, the frame,
`IN_TASK`, the scratches and
the blocks that the fragment frees. -/
theorem pool_byte (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (hq : PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q) :
    ¬ σ0.own q ∧ ¬ scratchRet m0 S q ∧ ¬ Fragment.InFrag m0 2888 q ∧ ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∧
        GotApart q 1 ∧
      ¬ InRegions (sc.regions T) q ∧ ¬ InRegions a.taken q := by
  obtain ⟨h1, h2, h3, h4⟩ := h.frame.sharedApart.2.2.2.1 q hq
  refine ⟨h2, h1, fun hf ↦ h4 ⟨_, List.mem_append_right _ List.mem_cons_self, hf⟩, fun hf ↦ h4 ⟨_,
      List.mem_append_right _
    (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _
      List.mem_cons_self)))))), hf⟩, h3, fun ⟨r, hr, hin⟩ ↦ h4 ⟨r, List.mem_append_left _ hr, hin⟩, fun ⟨b, hb, hin⟩ ↦
    h4 ⟨b, List.mem_append_right _ (List.mem_cons_of_mem _ (by
        simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (.inl (.inr hb))))))), hin⟩⟩

/-- **A byte of a vtable, of the `tls_index`, of a table or of a constant** is none of the runtime's, of the stack,
the frame, `IN_TASK` and
the pool. -/
theorem back_byte (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {r : BitVec 64 × Nat}
    (hr : r ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod) {q : BitVec 64}
        (hq : InRange r.1 r.2 q) :
    (¬ σ0.own q ∧ ¬ scratchRet m0 S q ∧ ¬ Fragment.InFrag m0 2888 q ∧ ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) ∧
      ¬ PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := by
  obtain ⟨h1, h2, -⟩ := region_off h (List.mem_append_right _ hr) hq
  rw [entry_scratch h] at h1
  have hs1 := h.rtPre.1.1
  have hs2 := h.rtPre.1.2.1
  refine ⟨⟨h2, fun hs ↦ h1 ?_, fun hs ↦ h1 ?_, fun hi ↦ ?_⟩, back_free h hr hq⟩
  · unfold scratchRet at hs
    rw [inRange_iff (by rw [Fragment.sub_toNat hs1]; omega), Fragment.sub_toNat hs1] at hs
    omega
  · rw [h.frame.inFrag_iff] at hs
    omega
  · have hx : (tb + addrOf inTaskDtpoffLabel, 1) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel,
        1)] ++ a.taken ++
        traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    exact Fragment.not_apart (h.entry (List.mem_append_left _ hx)).1.1 (h.entry
        (List.mem_append_right _ hr)).1.1 hi hq (h.front_apart hx hr)

/-- **A read-only byte of the pool's threads** is none of the runtime's, of the stack, the frame and `IN_TASK`; it is
data memory. -/
theorem ro_byte (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hT : 2 ≤ T) {q : BitVec 64}
    (hq : ThreadRo q) :
    ¬ σ0.own q ∧ ¬ scratchRet m0 S q ∧ ¬ Fragment.InFrag m0 2888 q ∧ ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∧
      (m0.dmem.get? q).isSome := by
  obtain ⟨h1, h2, -, -, h5⟩ := h.frame.sharedApart.2.2.2.2.1 hT q hq
  refine ⟨h2, h1, fun hf ↦ ?_, fun hf ↦ ?_, (h.frame.sharedApart.2.2.2.2.2 hT).1 q (.inr hq)⟩
  · have := congrArg Prod.snd (List.mem_singleton.1 (h5 _ List.mem_cons_self hf))
    exact absurd this (by show ¬ 2888 + 8 = 16; decide)
  · have := congrArg Prod.snd (List.mem_singleton.1 (h5 _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))))) hf))
    exact absurd this (by show ¬ 1 = 16; decide)

/-- **A byte of a worker's `SCRATCH` cell** likewise. -/
theorem cell_byte (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {i : Nat} (hi : i < T)
    {q : BitVec 64}
    (hq : InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) :
    ¬ σ0.own q ∧ ¬ scratchRet m0 S q ∧ ¬ Fragment.InFrag m0 2888 q ∧ ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∧
      (m0.dmem.get? q).isSome := by
  have hr : InRegions (sc.regions T) q := ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hq⟩
  obtain ⟨t1, -, -, t4, -⟩ := h.2.2.2.2.1.tls i hi
  exact ⟨(t4 q hq).1, fun hs ↦ h.frame.stackScratch hs hr, fun hf ↦ (h.frame.byte hf).2 hr,
    fun hf ↦ h.scratchPre q hr ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ List.mem_cons_self))), hf⟩,
    BarFix.mapped t1.2.2.2.2.2.2.2.2.1 hq⟩

theorem Along.fixedAt (hr : Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) m0 σ d) {q : BitVec 64}
    (hq : ¬ σ0.own q ∧ ¬ scratchRet m0 S q ∧ ¬ Fragment.InFrag m0 2888 q ∧ ¬ InRange
        (tb + addrOf inTaskDtpoffLabel) 1 q)
    (hs : (m0.dmem.get? q).isSome) : d.dmem.get? q = m0.dmem.get? q := hr.fixed q hs hq.1 hq.2.1 hq.2.2.1 hq.2.2.2

/-- The pool's bytes are data memory at the start. -/
theorem pool_mapped (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hT : 2 ≤ T) {q : BitVec 64}
    (hq : PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q) : (m0.dmem.get? q).isSome := by
  obtain rfl := h.2.2.2.2.1.two hT
  have E := BuildPreAt.entryOk h (v := (gPowersVtableLabel, gPowersTrampoline)) List.mem_cons_self
  have ed := entryM_dmem m0
  generalize entryM m0 = mE at E ed
  rw [← ed] at hq ⊢
  exact E.poolBytes_mapped hT hq

theorem Along.poolAt (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hT : 2 ≤ T)
    (hr : Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) m0 σ d) {q : BitVec 64}
        (hq : PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q) :
    d.dmem.get? q = m0.dmem.get? q :=
  have hb := pool_byte h hq
  hr.fixedAt ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩ (pool_mapped h hT hq)

omit [Kraken.Labels] in
/-- A `SCRATCH` cell in a memory with the same cell and the line mapped. -/
theorem scratchAt_of {d d' : DataMem} {c : BitVec 64} {l : BitVec 64 × Nat} (h : ScratchAt d c l)
    (hs : ∀ q, InRange c scratchCellBytes q → d'.get? q = d.get? q) (hl : Mapped d' l.1 (lineBytes * l.2)) :
        ScratchAt d' c l := by
  obtain ⟨h1, h2, h3, ⟨n, h4, h4'⟩, ⟨s, h5, h5'⟩, h6, h7, -, h9, h10⟩ := h
  have w : ∀ {o n v : Nat}, o + n ≤ scratchCellBytes → WordAt d (c + BitVec.ofNat 64 o) n v → WordAt d'
      (c + BitVec.ofNat 64 o) n v :=
    fun ho hw ↦ hw.of_agree fun i hi ↦ hs _ (by rw [add_ofNat_add]; exact inR c (by omega))
  refine ⟨?_, w (o := 8) (by decide) h2, w (o := 16) (by decide) h3, ⟨n, w (o := 24) (by decide) h4, h4'⟩, ⟨s, w
      (o := 32) (by decide) h5, h5'⟩,
    h6, h7, hl, fun i hi ↦ ?_, h10⟩
  · have := w (o := 0) (n := 8) (v := 0) (by decide) (by rw [BitVec.add_zero]; exact h1)
    rwa [BitVec.add_zero] at this
  · rw [hs _ (inR c hi)]
    exact h9 i hi

/-- **The workers' scratches along the fragment.** -/
theorem Along.tls (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hr : Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) m0 σ d) : TlsScratch σ T sc.tbs sc.off sc.lines d.dmem :=
        fun i hi ↦ by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := h.2.2.2.2.1.tls i hi
  have cb := fun {q} hq ↦ cell_byte h hi (q := q) hq
  have no : ∀ {q}, ¬ σ0.own q → (m0.dmem.get? q).isSome → ¬ σ.own q := fun h1 h2 ho ↦
      (hr.own _ ho).elim h1 fun hu ↦ unm_none hu h2
  refine ⟨scratchAt_of t1 (fun q hq ↦ hr.fixedAt ⟨(cb hq).1, (cb hq).2.1, (cb hq).2.2.1, (cb hq).2.2.2.1⟩
      (cb hq).2.2.2.2) fun j hj ↦ ?_,
    fun h0 ↦ hr.live _ (t2 h0), t3, fun q hq ↦ ⟨no (cb hq).1 (cb hq).2.2.2.2, (t4 q hq).2⟩,
        (congrFun hr.threads.1 i).trans t5,
    fun q hq ↦ ?_, fun q hq b hb hin ↦ ?_⟩
  · have h0 : 0 < (sc.lines i).2 := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hj; exact absurd hj (Nat.not_lt_zero _)
    exact (hr.rt.2.1.2.2 _ (hr.live _ (t2 h0))).1 j hj
  · obtain ⟨u1, u2, u3⟩ := t6 q hq
    exact ⟨hr.kept q u2 u1, no u2 u1, u3⟩
  · have hm : (m0.dmem.get? q).isSome ∧ ¬ σ0.own q := hq.elim (fun hq ↦ ⟨(cb hq).2.2.2.2, (cb hq).1⟩) fun hq ↦
        ⟨(t6 q hq).1, (t6 q hq).2.1⟩
    by_cases h0 : b ∈ σ0.live
    · exact t7 q hq b h0 hin
    · exact (hr.new b hb h0 q hin).elim hm.2 fun hu ↦ unm_none hu hm.1

/-- **`CallSince` along the fragment.** -/
theorem Along.since (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hT : 2 ≤ T)
    (hr : Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) m0 σ d) :
    CallSince T pool wp a.taken σ0 sc.lines m0.dmem σ sc.lines d.dmem := by
  obtain rfl := h.2.2.2.2.1.two hT
  refine .of_agree (fun q hn hm ↦ hr.kept q (fun ho ↦ hn (.inl (.inl ho))) hm) (fun q hq ↦ loose_own (T := T)
      (sc := sc) (a := a) (hr.own q hq))
    (fun w hw q hq ↦ .inl (.inr (.inr ⟨w, hw, hq⟩))) hr.threads
        (h.2.2.2.2.1.1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.2.1 (fun q hq ↦
      hr.poolAt h hT (.inl (.inl ⟨hT, ?_⟩))) fun q ⟨i, _, hi, hin⟩ ↦ by
    -- a worker's `WORKER_ID` is a byte the pool's threads use (`WorkerMem`)
    rw [((h.2.2.2.2.1).tls i hi).2.2.2.2.1] at hin
    exact hr.poolAt h hT (.inr (.inl ⟨i, hi, .inr hin⟩))
  rcases hq with hq | hq
  · exact .inl (BarFix.sub hq (show poolWorkers + 8 ≤ poolBytes by decide) (by decide))
  · exact .inr (.inl hq)

/-- **The pool between two dispatches along the fragment.** -/
theorem Along.idle (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hT : 2 ≤ T)
    (hr : Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) m0 σ d) : PoolIdle pool wp T d.dmem := by
  obtain rfl := h.2.2.2.2.1.two hT
  obtain ⟨i1, i2, i3, ⟨v, hv, i4⟩, i5, i6⟩ := PoolIdle.of_pre (h.2.2.2.2.1.1.2.1 hT)
  have w : ∀ {o n v : Nat}, o + n ≤ poolBytes → WordAt m0.dmem (pool + BitVec.ofNat 64 o) n v → WordAt d.dmem
      (pool + BitVec.ofNat 64 o) n v :=
    fun ho hw ↦ hw.of_agree fun i hi ↦ hr.poolAt h hT (.inl (.inl ⟨hT, .inl
        (by rw [add_ofNat_add]; exact inR pool (by omega))⟩))
  exact ⟨w (by decide) i1, w (by decide) i2, w (by decide) i3, ⟨v, hv, w (by decide) i4⟩, w (by decide) i5, w
      (by decide) i6⟩

/-- **`Along` gives `Past`.** -/
theorem Along.past (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hr : Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) m0 σ d) :
    PastAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ d := by
  have L := fun hT ↦ hr.since h hT
  have hready : PoolAtStart cold σ T pool wp cell sc d.dmem := by
    have htls := hr.tls h
    have hidle := fun hT ↦ hr.idle h hT
    have hst : ∀ q, InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨
        InRange cell 8 q ∨
        InRange (addrOf globalPanicCountLabel) 8 q → (m0.dmem.get? q).isSome → d.dmem.get? q = m0.dmem.get? q :=
            fun q hq hm ↦
      have hb := pool_byte h (.inl (.inr hq))
      hr.fixedAt ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩ hm
    cases cold with
    | some n => exact noPool_same h.2.2.2.2.1 htls hst
    | none =>
    have E := BuildPreAt.entryOk h (v := (gPowersVtableLabel, gPowersTrampoline)) List.mem_cons_self
    have ed := entryM_dmem m0
    generalize entryM m0 = mE at E ed
    exact poolReady_of_since (lines := sc.lines) E (fun hT ↦ by rw [ed]; exact L hT) hr.threads
        (fun b hb _ _ ↦ hr.live b hb) htls hidle
      fun q hq hm ↦ by rw [ed] at hm ⊢; exact hst q hq hm
  refine ⟨⟨hr.rt, fun b hb _ _ ↦ hr.live b hb, hready, fun q hq ↦ poolMem_thr (m := m0) hq.1 (L hq.1) hq,
    fun i hi q hq ↦ .inl (.inr (.inr ⟨i, hi, hq⟩)), fun b hb hb0 q hq ↦ .inl ((hr.new b hb hb0 q hq).imp_right .inl),
    fun q hq ↦ (hr.own q hq).imp_right .inl, hr.threads⟩, hr.live, hr.own, hr.hole, fun q hn hm ↦ hr.kept q
        (fun ho ↦ hn (.inl (.inl ho))) hm, L, fun q hq ↦ ?_⟩
  have hm : (m0.dmem.get? q).isSome := by
    cases hc : m0.dmem.get? q with
    | some _ => rfl
    | none => exact absurd (.inl (.inr (.inr (.inl (by rw [hc]; rfl))))) hq
  refine hr.fixed q hm (fun ho ↦ hq (.inl (.inr (.inl ho)))) (fun hs ↦ ?_) (fun hf ↦ hq (.inr (.inl hf))) fun hi ↦ hq
      (.inr (.inr hi))
  have h1 := h.rtPre.1.1
  have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  by_cases hlt : q.toNat < (rspOf m0).toNat
  · refine hq (.inl (.inl ?_))
    unfold scratchRet at hs
    unfold scratch
    rw [inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1] at hs ⊢
    omega
  · refine hq (.inr (.inl (h.frame.inFrag_iff.2 ?_)))
    unfold scratchRet at hs
    rw [inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1] at hs
    omega

end

end

end ProverAsm.Layout.X64.Build
