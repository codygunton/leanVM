module

public import ProverX64V3Clmul.Execute.ExecOnce.LaterCalls
public import ProverAsm.Runtime.Late
public import ProverAsm.Contract.Prove.ReadyShared
import ProverX64V3Clmul.Execute.ExecOnce.KeptStep
import ProverAsm.Contract.Prove.ReadyVocab
import ProverAsm.Heavy

/-!
# The pool's threads between two calls of Prove (x86-64)

A worker can start late, or go to sleep, after Prove's return (`Late`). `CallerKeeps` does not allow such writes.

- **`KeptState.late`**, `KeptState.late_names` (with the pool's names): what the pool's threads write in this way keeps `KeptState`, with the same kept memory and the same bytes of `TABLE`;
- `Between`: steps of the caller and of the pool's threads, in any order. **`KeptState.laterCalls_between`**: after them a later call is legal on the conditions of `LaterCalls`.

**Not said**: that the threads of a process do only what `Late` allows. `Between` leaves out:
- the real bytes while a thread is inside a call of the C library: `m'` is the memory of the linearized view (LibraryView, `TCB-runtime.md`);
- a late start whose pthread key is refused: the process aborts;
- what a worker writes after the next call's entry: `drain`'s contract has it;
- what `CallerKeeps` leaves out: a thread of the caller that changes this copy of std's statics, a signal handler that enters the prover, a call from another thread.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks)
open ProverX64V3Clmul.Hints (GPowHdr TableMem tableLabel tableBytes)

@[expose] public section

/-- **The pool's threads between two calls**: `Late` (it also holds when nothing happens), for two threads or more and the names that the pool has in the kept state with the memory `M`. -/
def LateStep [Kraken.Labels] (rt : Runtime) (tb : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (σ : RtState) (d : DataMem) (σ' : RtState) (d' : DataMem) : Prop :=
  ∃ T pool wp sc, 2 ≤ T ∧ PoolNames σ tb (tb + addrOf workerIdDtpoffLabel) off M d T pool wp sc ∧ Late rt T wp sc.tbs σ d σ' d'

/-- **What happens between two calls**: steps of the caller (`CallerKeeps`, for the blocks of `TABLE` that the state there has) and of the pool's threads, in any order. -/
inductive Between [Host] (rt : Runtime) (tb : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (σ : RtState) (m : MachineData) : RtState → MachineData → Prop
  | refl : Between rt tb off M σ m σ m
  | late {σ1 σ2 : RtState} {m1 m2 : MachineData} (h : Between rt tb off M σ m σ1 m1) (s : LateStep rt tb off M σ1 m1.dmem σ2 m2.dmem) : Between rt tb off M σ m σ2 m2
  | caller {σ1 σ2 : RtState} {m1 m2 : MachineData} (h : Between rt tb off M σ m σ1 m1) (s : ∀ t, KeptState σ1 tb off M t m1 → CallerKeeps rt σ1 tb M t m1 σ2 m2) : Between rt tb off M σ m σ2 m2

end

public section

private theorem ready_not_start : ∀ l ∈ readyStatics, l ∉ startStatics := by decide +kernel
private theorem table_not_start : (tableLabel, tableBytes) ∉ startStatics := by decide +kernel

section
variable [Kraken.Labels] {rt : Runtime} {σ σ' : RtState} {M H : BitVec 64 → Prop} {tb cell pool wp : BitVec 64} {off T : Nat} {sc : Scratches} {d d' : DataMem} {tbs : Nat → BitVec 64}

/-- Mapped bytes that the runtime does not own and that no such thread writes. -/
private theorem late_quiet (hl : Late rt T wp tbs σ d σ' d') (h : ∀ q, H q → (d.get? q).isSome ∧ ¬ σ.own q ∧ ¬ LateFree σ wp T tbs q) : Quiet σ σ' d d' H where
  threads := hl.threads
  live := hl.rt.2.1
  same q hq := let ⟨a, b, c⟩ := h q hq; hl.eq a b c
  own q hq ho := let ⟨a, b, _⟩ := h q hq; (hl.own q ho).elim b fun n ↦ isNone_not_some n a
  keep b hb _ := by rw [hl.live]; exact hb
  new b hb := by rw [hl.live] at hb; exact .inl hb

private theorem late_ctx (h2 : 2 ≤ T) (hr : RtAt rt σ d) (hR : PoolReady σ T pool wp cell sc d) (hoff : ∀ q, DispatchReads pool wp T cell d q → ¬ σ.own q)
    (hl : Late rt T wp sc.tbs σ d σ' d') : LateCtx rt T pool wp cell (sc.tbs 0 + addrOf inTaskDtpoffLabel) sc.tbs σ σ' d d' :=
  ⟨h2, hr, hR.1.2.1 h2, hR.1.2.2.2.2.2.2.1 h2, hR.2.2.1 h2, hoff, hl⟩

/-- **What such a thread writes** is in the kept memory, and no byte that a call reads and no dispatch writes; or it is in one of `startStatics`. -/
private theorem late_kind (h2 : 2 ≤ T) (N : PoolNames σ tb cell off M d T pool wp sc) (C : LateCtx rt T pool wp cell (sc.tbs 0 + addrOf inTaskDtpoffLabel) sc.tbs σ σ' d d') {q : BitVec 64}
    (hq : LateFree σ wp T sc.tbs q) : (M q ∧ ¬ Still tb d q) ∨ StartStatic q := by
  obtain ⟨-, -, -, -, hc⟩ := N
  rcases hq with hq | ⟨i, -, hi, hq⟩
  · exact (lateMem_iff.mp hq).imp_left fun hq ↦ hc q (.inr (.inr (.inr ⟨h2, hq⟩)))
  · exact .inl (hc q (.inl ⟨h2, .inr (.inl (C.arrIn hi hq))⟩))

/-- **The pool keeps its names.** -/
private theorem names_late (h2 : 2 ≤ T) (hr : RtAt rt σ d) (N : PoolNames σ tb cell off M d T pool wp sc) (hoff : ∀ q, DispatchReads pool wp T cell d q → ¬ σ.own q)
    (hst : ∀ q, StartStatic q → ¬ M q) (hg : gPowBlocks d' = gPowBlocks d) (hl : Late rt T wp sc.tbs σ d σ' d') : PoolNames σ' tb cell off M d' T pool wp sc := by
  obtain ⟨e1, e2, hR, hP, hc⟩ := N
  have C := late_ctx h2 hr hR hoff hl
  have hT := hR.1.2.2.2.1
  have cells : ∀ q, LateFree σ wp T sc.tbs q → ∀ i < T, ¬ InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q := by
    intro q hq i hi hx
    have lv := (hT i hi).2.2.2.2.2.2 q (.inl hx)
    have word : ∀ j < T, ¬ ThreadWord sc.tbs j q := fun j hj hw ↦ ((hT j hj).2.2.2.2.2.1 q hw).2.2 i hi hx
    rcases hq with ((⟨j, j0, hj, hq | hq⟩ | hq) | ⟨j, j0, hj, hq⟩) | ⟨j, j0, hj, hq⟩
    · exact lv _ (C.L.2.2.2 j j0 hj).1 hq
    · exact word j hj (.inr ⟨j0, hq⟩)
    · exact hst q hq (hc q (.inr (.inl (cell_regions hi hx)))).1
    · exact word j hj (.inl hq)
    · exact lv _ C.L.2.1 (C.arrIn hj hq)
  have inRec : ∀ {i : Nat} {q : BitVec 64}, InRange (threadOf d' wp i + BitVec.ofNat 64 threadParker) 4 q → InRange (threadOf d' wp i) threadBytes q :=
    fun hq ↦ by unfold InRange threadParker threadBytes at *; bv_omega
  -- the pool's memory grows by the records of workers that started late
  have grow : ∀ q, PoolMem pool wp T d' q → PoolMem pool wp T d q ∨ ∃ i, 0 < i ∧ i < T ∧ InRange (σ.thr i) threadBytes q := by
    rintro q ⟨-, hq | hq | ⟨i, hi, hw, hq⟩⟩
    · exact .inl ⟨h2, .inl hq⟩
    · exact .inl ⟨h2, .inr (.inl hq)⟩
    · replace hq : InRange (threadOf d' wp i + BitVec.ofNat 64 threadParker) 4 q := hq
      rcases C.st i hi hw with ⟨s1, s2⟩ | ⟨s1, s2⟩
      · rw [s2] at hq
        exact .inl ⟨h2, .inr (.inr ⟨i, hi, s1, hq⟩)⟩
      · exact .inr ⟨i, s1, hi, s2 ▸ inRec hq⟩
  refine ⟨e1, e2, PoolReady.late h2 hr hR hoff cells hl, fun _ ↦ ?_, fun q hq ↦ ?_⟩
  · have P := hP h2
    refine ⟨?_, fun i hi q hq ↦ ?_, P.cells, P.words⟩
    · have := P.start
      unfold StartApart StartMem at this ⊢
      rwa [hl.threads.2]
    · obtain ⟨a, b⟩ := P.lines i hi q hq
      exact ⟨fun hx ↦ (grow q hx).elim a fun ⟨j, j0, hj, hx⟩ ↦ b j j0 hj hx, by rw [hl.threads.2]; exact b⟩
  · have s : M q ∧ ¬ Still tb d q := by
      rcases hq with hq | hq | hq | ⟨-, hq⟩
      · exact (grow q hq).elim (fun h ↦ hc q (.inl h)) fun ⟨j, j0, hj, hx⟩ ↦ hc q (.inr (.inr (.inr ⟨h2, .inl ⟨j, j0, hj, .inl hx⟩⟩)))
      · exact hc q (.inr (.inl hq))
      · exact hc q (.inr (.inr (.inl hq)))
      · refine hc q (.inr (.inr (.inr ⟨h2, ?_⟩)))
        unfold LateOwn at hq ⊢
        rwa [hl.threads.2] at hq
    unfold Still at s ⊢
    rwa [hg]

end

section
variable [Host] {rt : Runtime} {σ σ' : RtState} {M : BitVec 64 → Prop} {tb : BitVec 64} {off : Nat} {t : Option GPowHdr} {m m' : MachineData}
  {T : Nat} {pool wp : BitVec 64} {sc : Scratches}

/-- **A late step of the pool's threads keeps `KeptState`, and the pool its names**: the threads, the pool, the workers' array and the scratches. `hlk`, `hx`: the linked file, as `LegalCall`
(`image.link`) and `ExecOnlyAt` (`off`) of the call before have it. -/
theorem KeptState.late_names (h : KeptState σ tb off M t m) (hr : RtAt rt σ m.dmem) (hlk : LinkOk proveImageAll)
    (hx : ∀ r ∈ execOnly.readOnly, ∀ w ∈ proveImage.writable ++ proveImage.cells tb, ∀ q, InRange r.1 r.2 q → ¬ InRange w.1 w.2 q)
    (h2 : 2 ≤ T) (N : PoolNames σ tb (tb + addrOf workerIdDtpoffLabel) off M m.dmem T pool wp sc) (hl : Late rt T wp sc.tbs σ m.dmem σ' m'.dmem) :
    ∃ t', KeptState σ' tb off M t' m' ∧ RtAt rt σ' m'.dmem ∧ (∀ q, TableMem t' q ↔ TableMem t q) ∧
      PoolNames σ' tb (tb + addrOf workerIdDtpoffLabel) off M m'.dmem T pool wp sc := by
  have R := h.ready
  obtain ⟨e1, -, hR, -, hc⟩ := id N
  have start_w : ∀ {q}, StartStatic q → InRegions proveImageAll.writable q := fun ⟨l, hl, hq⟩ ↦ ⟨_, List.mem_map.mpr ⟨l, ready_listed.2.1 l hl, rfl⟩, hq⟩
  have hst : ∀ q, StartStatic q → ¬ M q := fun q hq hM ↦ (h.safe q hM).2.2 (let ⟨r, hr, hx⟩ := start_w hq; ⟨r, List.mem_append_right _ hr, hx⟩)
  have img : ∀ {q}, InRegions ((proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb) q → (m.dmem.get? q).isSome ∧ ¬ σ.own q := fun ⟨r, hr, hq⟩ ↦
    ⟨BarFix.mapped (h.image r hr).1 hq, ((h.image r hr).2 _ hq).1⟩
  have memM : ∀ {q}, M q → (m.dmem.get? q).isSome ∧ ¬ σ.own q := fun hq ↦ ⟨h.map _ hq, (h.safe _ hq).1⟩
  have stat : ∀ {q}, StatByte tb q → (m.dmem.get? q).isSome ∧ ¬ σ.own q := fun hq ↦ img (let ⟨r, hm, hx⟩ := stat_image hq
    ⟨r, by simp only [List.mem_append] at hm ⊢; tauto, hx⟩)
  have noOwn : ∀ {q}, (m.dmem.get? q).isSome ∧ ¬ σ.own q → ¬ σ'.own q := fun ⟨a, b⟩ ho ↦ (hl.own _ ho).elim b fun n ↦ isNone_not_some n a
  -- two statics of the image are apart
  have apartS : ∀ {l : Kraken.Label × Nat}, l ∈ proveImageAll.statics → l ∉ startStatics → ∀ q, InRange (addrOf l.1) l.2 q → ¬ StartStatic q := by
    rintro l hl' hn q hq ⟨s, hs, hx⟩
    have w : ∀ {a : Kraken.Label × Nat}, a ∈ proveImageAll.statics → NoWrap (addrOf a.1) a.2 := fun ha ↦ hlk.noWrap (addrOf _, _) (List.mem_append_right _ (List.mem_map.mpr ⟨_, ha, rfl⟩))
    exact ProverAsm.Runtime.apart_off (hlk.apart l hl' s (ready_listed.2.1 s hs) fun e ↦ hn (e ▸ hs)) (w hl') (w (ready_listed.2.1 s hs)) hq hx
  have hoff : ∀ q, DispatchReads pool wp T (tb + addrOf workerIdDtpoffLabel) m.dmem q → ¬ σ.own q := by
    rintro q (hq | hq | hq | hq | hq)
    · exact (memM (hc q (.inl hq)).1).2
    · exact (stat (stat_ready (l := (topologyLabel, 24)) (by decide +kernel) (Nat.lt_of_lt_of_le hq (by decide)))).2
    · exact (stat (stat_ready (l := (poolLabel, 16)) (by decide +kernel) (Nat.lt_of_lt_of_le hq (by decide)))).2
    · exact (memM (R.thread q (.inr (.inl hq)))).2
    · exact (stat (stat_ready (l := (globalPanicCountLabel, 8)) (by decide +kernel) hq)).2
  have C := late_ctx h2 hr hR hoff hl
  have kind : ∀ {q}, LateFree σ wp T sc.tbs q → (M q ∧ ¬ Still tb m.dmem q) ∨ StartStatic q := late_kind h2 N C
  -- the words whose values the ready state names
  have qR : Quiet σ σ' m.dmem m'.dmem fun q ↦ (∃ l ∈ readyStatics, InRange (addrOf l.1) l.2 q) ∨ InRegions (gPowBlocks m.dmem) q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q := late_quiet hl (by
    rintro q (⟨l, hl', hq⟩ | hq | hq)
    · obtain ⟨a, b⟩ := stat (stat_ready hl' hq)
      exact ⟨a, b, fun hf ↦ (kind hf).elim (fun hf ↦ hf.2 (.inr (.inl ⟨l, hl', hq⟩))) (apartS (ready_listed.1 l hl') (ready_not_start l hl') q hq)⟩
    · obtain ⟨a, b⟩ := memM (R.tablesMem q hq)
      exact ⟨a, b, fun hf ↦ (kind hf).elim (fun hf ↦ hf.2 (.inl hq)) fun hs ↦ hst q hs (R.tablesMem q hq)⟩
    · obtain ⟨a, b⟩ := memM (R.thread q (.inr (.inr (.inl hq))))
      have e : q = sc.tbs 0 + addrOf inTaskDtpoffLabel := by
        rw [e1]
        unfold InRange at hq
        bv_omega
      refine ⟨a, b, ?_⟩
      rintro (hf | ⟨i, -, hi, hf⟩)
      · exact (hR.2.2.2.1 h2).1 (by rw [← e]; exact hf)
      · exact C.P.itApart (by rw [← e]; exact ⟨h2, .inr (.inl (C.arrIn hi hf))⟩))
  have hs : ∀ {l : Kraken.Label × Nat}, l ∈ readyStatics → ∀ p, InRange (addrOf l.1) l.2 p →
      (∃ l ∈ readyStatics, InRange (addrOf l.1) l.2 p) ∨ InRegions (gPowBlocks m.dmem) p ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 p := fun hl p hp ↦ .inl ⟨_, hl, hp⟩
  have htop := hs (l := (topologyLabel, 24)) (by decide +kernel)
  have hgp := hs (l := (gPowTablesLabel, 56)) (by decide +kernel)
  have hdev := hs (l := (hrkDevice, 8)) (by decide +kernel)
  have hg : gPowBlocks m'.dmem = gPowBlocks m.dmem := gPowBlocks_same fun i hi ↦ qR.same _ (hgp _ (inRange_offset hi))
  have N' := names_late h2 hr N hoff hst hg hl
  have ready : ReadyState σ' tb (tb + addrOf workerIdDtpoffLabel) off M m'.dmem := {
    topology := by
      rcases R.topology with h | ⟨T, hT, h⟩
      · exact .inl (qR.wordAt (N := 24) h (by decide) htop)
      · exact .inr ⟨T, hT, ProverX64V3Clmul.Runtime.TopologyAt.of_agree h fun i hi ↦ qR.same _ (htop _ (inRange_offset (Nat.lt_of_lt_of_le hi (by decide))))⟩
    pool := .inr ⟨T, pool, wp, sc, N'⟩
    starts := ⟨fun l hl' i hi ↦ hl.mapped (R.starts.mapped l hl' i hi) (R.starts.off _ ⟨l, hl', inRange_offset hi⟩).1, R.starts.noWrap, fun p hp ↦
      ⟨noOwn (stat (.inr (.inl hp))), by rw [hl.live]; exact (R.starts.off p hp).2⟩⟩
    tables := gPowTables_step R.tables qR hgp fun p hp ↦ .inr (.inl hp)
    tablesMem := fun p hp ↦ R.tablesMem p (by rwa [hg] at hp)
    panic := qR.word R.panic (hs (l := (globalPanicCountLabel, 8)) (by decide +kernel))
    env := qR.word R.env fun p hp ↦ hs (l := (envLockLabel, 12)) (by decide +kernel) p (Nat.lt_of_lt_of_le hp (by decide))
    random := by
      obtain ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩, h3⟩ := R.random
      have hdev := fun (p : BitVec 64) (hp : InRange (addrOf hrkDevice) 4 p) ↦ hdev p (Nat.lt_of_lt_of_le hp (by decide))
      exact ⟨⟨a, ha, qR.word h1 (hs (l := (hrkAvail, 1)) (by decide +kernel))⟩, ⟨b, hb, qR.word h2 (hs (l := (hrkInsecure, 1)) (by decide +kernel))⟩,
        h3.imp (fun h ↦ qR.word h hdev) fun h ↦ qR.word h hdev⟩
    inTask := qR.word R.inTask fun p hp ↦ .inr (.inr hp)
    thread := R.thread }
  -- the bytes that no thread writes: the image's fixed ones and the executor's
  have fix : ∀ r ∈ proveImageAll.fixed, ∀ q, InRange r.1 r.2 q → m'.dmem.get? q = m.dmem.get? q := fun r hr' q hq ↦ by
    obtain ⟨a, b⟩ := img ⟨r, List.mem_append_left _ (List.mem_append_left _ hr'), hq⟩
    refine hl.eq a b fun hf ↦ (kind hf).elim (fun hf ↦ (h.safe q hf.1).2.2 ⟨r, List.mem_append_left _ hr', hq⟩) fun hs ↦ ?_
    obtain ⟨w, hw, hx⟩ := start_w hs
    exact hlk.off r hr' w hw q hq hx
  have fixE : ∀ r ∈ execOnly.fixed, ∀ q, InRange r.1 r.2 q → m'.dmem.get? q = m.dmem.get? q := fun r hr' q hq ↦ by
    have hr0 : r ∈ execOnly.readOnly := by
      have h0 : execOnly.loaderWords = [] := rfl
      unfold Image.fixed at hr'
      rwa [h0, List.append_nil] at hr'
    have src : ¬ SrcByte σ m q := fun hs ↦ h.objects.2 q hs ⟨r, hr0, hq⟩
    refine hl.eq (by by_contra hn; exact src (.inr (.inl (isNone_of hn)))) (fun ho ↦ src (.inl ho)) fun hf ↦ (kind hf).elim (fun hf ↦ h.objects.1 q hf.1 ⟨r, hr0, hq⟩) ?_
    rintro ⟨l, hl', hx'⟩
    exact hx r hr0 _ (List.mem_append_left _ (List.mem_map.2 ⟨l, proveAll_sameRest.statics l (ready_listed.2.1 l hl'), rfl⟩)) q hq hx'
  -- `TABLE`
  have tab : ∀ p, TableMem t p → (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧ GotApart p 1 := fun p hp ↦ by
    rcases hp with hp | ⟨g, rfl, c, hc, hp⟩
    · obtain ⟨h1, -, h3, h4, -⟩ := id h.table
      refine ⟨BarFix.mapped h1 hp, h3 p ⟨_, List.mem_singleton_self _, hp⟩, fun l hl i hi hin ↦ h4 l hl i hi ?_⟩
      rwa [← BarFix.one hin] at hp
    · obtain ⟨-, -, -, -, -, hT⟩ := id h.table
      have hl := (hT.2.2.1 c hc).1
      obtain ⟨i, hi, rfl⟩ := range_offset hp
      refine ⟨(hr.2.1.2.2 c hl).1 i hi, hr.2.1.1 c hl i hi, fun l hl' j hj hin ↦ hr.2.2.2.1 c hl l hl' j hj ?_⟩
      rwa [← BarFix.one hin] at hp
  obtain ⟨t', ht, he, -⟩ := table_of_quiet h.table tab (late_quiet hl fun q hq ↦ ⟨(tab q hq).1, (tab q hq).2.1, fun hf ↦ (kind hf).elim (fun hf ↦ h.tableApart q hf.1 hq) fun hs ↦ by
    rcases hq with hq | ⟨g, rfl, c, hc, hq⟩
    · exact apartS ready_listed.2.2.2.2.1 table_not_start q hq hs
    · obtain ⟨-, -, -, -, -, hT⟩ := id h.table
      exact (R.starts.off q hs).2 c (hT.2.2.1 c hc).1 hq⟩)
  exact ⟨t', {
    ready := ready
    safe := fun p hp ↦ ⟨noOwn (memM hp), (h.safe p hp).2⟩
    map := fun p hp ↦ hl.mapped (memM hp).1 (memM hp).2
    image := fun r hr' ↦ ⟨fun i hi ↦ hl.mapped (img ⟨r, hr', inRange_offset hi⟩).1 (img ⟨r, hr', inRange_offset hi⟩).2, fun q hq ↦ ⟨noOwn (img ⟨r, hr', hq⟩), by rw [hl.live]; exact ((h.image r hr').2 q hq).2⟩⟩
    hole := fun p hp ↦ hl.hole p hp (h.hole p hp)
    file := h.file.of_same fix
    loader := h.loader.of_same fix
    execFile := h.execFile.of_same fixE
    table := ht
    tableApart := fun p hp hq ↦ h.tableApart p hp ((he p).1 hq)
    keys := h.keys
    objects := ⟨h.objects.1, fun q hq ↦ h.objects.2 q (by
      rcases hq with hq | hq | ⟨c, hc, hin⟩
      · exact (hl.own q hq).imp_right .inl
      · by_contra hn
        exact isNone_not_some hq (hl.mapped (by by_contra hm; exact hn (.inr (.inl (isNone_of hm)))) fun ho ↦ hn (.inl ho))
      · exact .inr (.inr ⟨c, by rwa [hl.live] at hc, hin⟩))⟩ }, hl.rt, he, N'⟩

/-- **A late step of the pool's threads keeps `KeptState`** (`KeptState.late_names`, the names not given). -/
theorem KeptState.late (h : KeptState σ tb off M t m) (hr : RtAt rt σ m.dmem) (hlk : LinkOk proveImageAll)
    (hx : ∀ r ∈ execOnly.readOnly, ∀ w ∈ proveImage.writable ++ proveImage.cells tb, ∀ q, InRange r.1 r.2 q → ¬ InRange w.1 w.2 q)
    (s : LateStep rt tb off M σ m.dmem σ' m'.dmem) : ∃ t', KeptState σ' tb off M t' m' ∧ RtAt rt σ' m'.dmem ∧ ∀ q, TableMem t' q ↔ TableMem t q := by
  obtain ⟨T, pool, wp, sc, h2, N, hl⟩ := s
  obtain ⟨t', K, r, he, -⟩ := h.late_names hr hlk hx h2 N hl
  exact ⟨t', K, r, he⟩

/-- **The steps between two calls keep `KeptState`.** -/
theorem KeptState.between (h : KeptState σ tb off M t m) (hr : RtAt rt σ m.dmem) (hlk : LinkOk proveImageAll)
    (hx : ∀ r ∈ execOnly.readOnly, ∀ w ∈ proveImage.writable ++ proveImage.cells tb, ∀ q, InRange r.1 r.2 q → ¬ InRange w.1 w.2 q)
    (B : Between rt tb off M σ m σ' m') : ∃ t', KeptState σ' tb off M t' m' ∧ RtAt rt σ' m'.dmem := by
  induction B with
  | refl => exact ⟨t, h, hr⟩
  | late _ s ih =>
    obtain ⟨t1, h1, r1⟩ := ih
    obtain ⟨t2, h2, r2, -⟩ := h1.late r1 hlk hx s
    exact ⟨t2, h2, r2⟩
  | caller _ s ih =>
    obtain ⟨t1, h1, r1⟩ := ih
    obtain ⟨t2, h2, -⟩ := h1.keep r1.2.1 r1.2.2 (s t1 h1)
    exact ⟨t2, h2, (s t1 h1).rt⟩

/-- **After them a later call is legal, on the conditions of `LaterCalls`.** `I`, `hxo`: the premises of the call that returned, for the linked file's facts only. -/
theorem KeptState.laterCalls_between {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M0 : BitVec 64 → Prop} {t0 : Option GPowHdr} (h : KeptState σ tb off M t m) (hr : RtAt b.rt σ m.dmem)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M0 t0) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (B : Between b.rt tb off M σ m σ' m') : ∃ t', KeptState σ' tb off M t' m' ∧ LaterCalls b tb off σ' M t' m' := by
  obtain ⟨t', h', r'⟩ := h.between hr I.image.link hxo.off B
  exact ⟨t', h', h'.laterCalls I hxo r'.2.1 r'.2.2⟩

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.KeptState.late_names
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.KeptState.late
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.KeptState.between
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.KeptState.laterCalls_between
