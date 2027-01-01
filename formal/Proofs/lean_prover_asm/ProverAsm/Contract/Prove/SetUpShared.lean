module

public import ProverAsm.Contract.Prove.ColdPool
public import ProverAsm.Runtime.BarNet
import ProverAsm.Heavy

/-!
# The pool that a setup made, for the function that called it

A function that finds no pool calls `POOL`'s setup in the middle of its code. `SetUp` relates the states at the call and
at its return. Here is what the function needs of the pool to dispatch on it:

- `SetUp.clear`: a byte that was data memory before the setup, off the dispatcher's own scratch and number, is none of
the pool's.
- `SetUp.reset`: `SetUp` between the two states with other bytes in `IN_TASK`, which the setup does not touch.
- `SetUp.shared`: what a dispatch and the pool's threads use is off the function's stack (`SharedApart`).
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64

@[expose] public section

/-- **A byte that no setup can have given to the pool**: data memory at the call, none of the runtime's, off the
dispatcher's `SCRATCH`, its line and its `WORKER_ID`, and off the statics that a thread's start writes. -/
structure Clear [Kraken.Labels] (σ : RtState) (tb : BitVec 64) (off : Nat) (line : BitVec 64 × Nat) (m : MachineData)
    (q : BitVec 64) :
    Prop where
  mapped : (m.dmem.get? q).isSome
  own : ¬ σ.own q
  cell : ¬ InRange (scratchCell tb off) scratchCellBytes q
  word : ¬ InRange (tb + addrOf workerIdDtpoffLabel) 8 q
  line : ¬ InRange (lineBlock line).1 (lineBlock line).2 q
  starts : ∀ l ∈ startStatics, ¬ InRange (addrOf l.1) l.2 q

end

public section

private theorem objs_in : Obj.static (topologyLabel, 24) ∈ setupObjs ∧ Obj.static (poolLabel, 16) ∈ setupObjs ∧
    Obj.static (globalPanicCountLabel, 8) ∈ setupObjs ∧ Obj.cell (workerIdDtpoffLabel, 8) ∈ setupObjs ∧
    Obj.cell (inTaskDtpoffLabel, 1) ∈ setupObjs ∧ Obj.cell (scratchDtpoffLabel, scratchCellBytes) ∈ setupObjs :=
        by decide +kernel

private theorem starts_in : ∀ l ∈ startStatics, Obj.static l ∈ setupObjs := by decide +kernel

private theorem cold_in : ∀ o ∈ coldObjs, o ∈ setupObjs ∧ o ≠ .cell (inTaskDtpoffLabel, 1) := by decide +kernel

private theorem thread_words : (∀ l ∈ threadSyms, l ∈ setupImage.got) ∧ (∀ l ∈ threadTlsIndexes, l ∈ setupImage.tls) ∧
    (startVtableLabel, 32) ∈ setupImage.reads ∧ (handleVtableLabel, 40) ∈ setupImage.reads ∧
    (startVtableLabel, 24, startCallLabel) ∈ setupImage.slots ∧ (handleVtableLabel, 32, handleClosureLabel) ∈
    setupImage.slots := by
  decide +kernel

section
variable [Kraken.Labels] {I : Image} {rt : Runtime} {S T off : Nat} {σ σ' : RtState} {tb p wp : BitVec 64}
    {line : BitVec 64 × Nat}
  {m m' m1 m2 : MachineData} {q : BitVec 64}

/-- **The pool has none of the bytes that the program held.** -/
theorem SetUp.clear (su : SetUp I rt S σ σ' tb off line T p wp m m') (hT : 2 ≤ T) (c : Clear σ tb off line m q) :
    ¬ BarFix.PoolNet σ' T p wp (tb + addrOf workerIdDtpoffLabel) σ'.tls m'.dmem q ∧
      ¬ InRegions ((setUpScratches σ' off line).regions T) q ∧ ¬ σ'.own q := by
  have key : ¬ (PoolMem p wp T m'.dmem q ∨ InRegions ((setUpScratches σ' off line).regions T) q ∨
      (∃ i < T, ThreadWord σ'.tls i q) ∨
      2 ≤ T ∧ LateOwn σ' T σ'.tls q) := fun hq ↦ by
    rcases su.src q hq with (hx | hx) | hx | ⟨hx, -⟩
    · exact c.cell hx
    · exact c.word hx
    · exact c.line hx
    · exact not_taken c.mapped c.own hx
  refine ⟨?_, fun h ↦ key (.inr (.inl h)), fun h ↦ not_taken c.mapped c.own (su.kept.own q h)⟩
  rintro (h | h | ⟨i, hi, ⟨-, h0, ho, h⟩ | h⟩ | ⟨-, h⟩)
  · exact key (.inl h)
  · exact c.word h
  · rw [((su.ready.1.2.2.2.2.2.2.1 hT).2.2.2 i h0 hi).2.2.1 ho] at h
    exact key (.inr (.inr (.inr ⟨hT, .inl ⟨i, h0, hi, .inl h⟩⟩)))
  · exact key (.inr (.inr (.inl ⟨i, hi, .inl h⟩)))
  · rcases h with ⟨i, h0, hi, h | h⟩ | ⟨l, hl, h⟩
    · exact key (.inr (.inr (.inr ⟨hT, .inl ⟨i, h0, hi, .inl h⟩⟩)))
    · exact key (.inr (.inr (.inr ⟨hT, .inl ⟨i, h0, hi, .inr h⟩⟩)))
    · exact c.starts l hl h

section
variable (h : ColdAt I rt σ tb off line m) (hl : ImageLink I tb) (hI : setupImage.Sub I)
include h hl hI

/-- A byte of an object of the image, off the dispatcher's own cells and what a start writes. -/
theorem ColdAt.clear_obj {o : Obj} (ho : o.In I) (h1 : o ≠ .cell (scratchDtpoffLabel, scratchCellBytes))
    (h2 : o ≠ .cell (workerIdDtpoffLabel, 8)) (h3 : ∀ l ∈ startStatics, o ≠ .static l) (hq : InRange (o.at tb).1
    (o.at tb).2 q) :
    Clear σ tb off line m q := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := objs_in
  have hi := h.image _ (Obj.region (tb := tb) ho)
  refine ⟨BarFix.mapped hi.1 hq, (hi.2 q hq).1, fun hx ↦ ?_, fun hx ↦ obj_disjoint hl ho (setupObj_in hI a4) h2 hq hx,
      fun hx ↦ ?_,
    fun l hl' hx ↦ obj_disjoint hl ho (setupObj_in hI (starts_in l hl')) (h3 l hl') hq hx⟩
  · rw [scratchCell_obj h.loader.scratch] at hx
    exact obj_disjoint hl ho (setupObj_in hI a6) h1 hq hx
  · have h0 : 0 < line.2 := Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at hx
    exact (hi.2 q hq).2 _ ((h.scratch 0 Nat.one_pos).2.1 h0) hx

/-- A byte that the image fixes. -/
theorem ColdAt.clear_fixed {r : BitVec 64 × Nat} (hr : r ∈ I.fixed) (hq : InRange r.1 r.2 q) :
    Clear σ tb off line m q := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := objs_in
  have hi := h.image _ (fixed_region (tb := tb) hr)
  refine ⟨BarFix.mapped hi.1 hq, (hi.2 q hq).1, fun hx ↦ ?_, fun hx ↦ obj_fixed hl (setupObj_in hI a4) hr hq hx,
      fun hx ↦ ?_,
    fun l hl' hx ↦ obj_fixed hl (setupObj_in hI (starts_in l hl')) hr hq hx⟩
  · rw [scratchCell_obj h.loader.scratch] at hx
    exact obj_fixed hl (setupObj_in hI a6) hr hq hx
  · have h0 : 0 < line.2 := Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at hx
    exact (hi.2 q hq).2 _ ((h.scratch 0 Nat.one_pos).2.1 h0) hx

/-- `IN_TASK`. -/
theorem ColdAt.clear_inTask : Clear σ tb off line m (tb + addrOf inTaskDtpoffLabel) := by
  refine h.clear_obj hl hI (setupObj_in hI objs_in.2.2.2.2.1) (by decide +kernel) (by decide +kernel) (by
      intro _ _; nofun) ?_
  show (tb + addrOf inTaskDtpoffLabel - (tb + addrOf inTaskDtpoffLabel)).toNat < 1
  rw [BitVec.sub_self]
  decide

/-- **`SetUp` between two states that differ from its own in `IN_TASK` only.** -/
theorem SetUp.reset (su : SetUp I rt S σ σ' tb off line T p wp m m') (hT : 2 ≤ T)
    (h1 : ∀ q, q ≠ tb + addrOf inTaskDtpoffLabel → m1.dmem.get? q = m.dmem.get? q)
    (h2 : ∀ q, q ≠ tb + addrOf inTaskDtpoffLabel → m2.dmem.get? q = m'.dmem.get? q)
    (hm : (m1.dmem.get? (tb + addrOf inTaskDtpoffLabel)).isSome)
    (he : m2.dmem.get? (tb + addrOf inTaskDtpoffLabel) = m1.dmem.get? (tb + addrOf inTaskDtpoffLabel))
    (hsp : rspOf m1 = rspOf m)
    (hsv : ∀ r, calleeSaved r = true → m2.regs.get64 r = m1.regs.get64 r) : SetUp I rt S σ σ' tb off line T p wp m1
    m2 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := objs_in
  have c := h.clear_inTask hl hI
  obtain ⟨n1, n2, n3⟩ := su.clear hT c
  have hin : InRange ((Obj.at tb (.cell (inTaskDtpoffLabel, 1))).1) 1 (tb + addrOf inTaskDtpoffLabel) := by
    show (tb + addrOf inTaskDtpoffLabel - (tb + addrOf inTaskDtpoffLabel)).toNat < 1
    rw [BitVec.sub_self]
    decide
  have ne : ∀ {o : Obj}, o ∈ setupObjs → o ≠ .cell (inTaskDtpoffLabel, 1) → ∀ {q}, InRange (o.at tb).1 (o.at tb).2 q →
      q ≠ tb + addrOf inTaskDtpoffLabel := fun {o} ho hn {q} hq e ↦
    obj_disjoint hl (setupObj_in hI ho) (setupObj_in hI a5) hn hq (e ▸ hin)
  have nf : ∀ r ∈ I.fixed, ∀ q, InRange r.1 r.2 q → m2.dmem.get? q = m'.dmem.get? q := fun r hr q hq ↦
    h2 q fun e ↦ obj_fixed hl (setupObj_in hI a5) hr hq (e ▸ hin)
  have hk : Kept m'.dmem m2.dmem := fun q hq ↦ by
    by_cases e : q = tb + addrOf inTaskDtpoffLabel
    · rw [e, he]; exact hm
    · rw [h2 q e]; exact hq
  have hla : LiveApart σ' m2.dmem := ⟨su.run.2.1.1, su.run.2.1.2.1, fun b hb ↦
    ⟨fun i hi ↦ hk _ ((su.run.2.1.2.2 b hb).1 i hi), (su.run.2.1.2.2 b hb).2⟩⟩
  have hpm : ∀ q, PoolMem p wp T m2.dmem q ↔ PoolMem p wp T m'.dmem q := ProverX64V3Clmul.Runtime.poolMem_congr_of fun _
      q hq ↦ h2 q fun e ↦
    n1 (.inl ⟨hT, .inr (.inl (e ▸ hq))⟩)
  have hn1 : ∀ q, (m.dmem.get? q).isNone → (m1.dmem.get? q).isNone := fun q hq ↦ by
    rw [h1 q fun e ↦ not_none_of_some c.mapped (e ▸ hq)]; exact hq
  have hn2 : ∀ q, (m1.dmem.get? q).isNone → (m.dmem.get? q).isNone := fun q hq ↦ by
    rwa [h1 q fun e ↦ not_none_of_some hm (e ▸ hq)] at hq
  have hn3 : ∀ q, q ≠ tb + addrOf inTaskDtpoffLabel → (m'.dmem.get? q).isNone → (m2.dmem.get? q).isNone := fun q e hq ↦
      by
    rw [h2 q e]; exact hq
  obtain ⟨v1, v2, -, -, -⟩ := cold_values (tb := tb) (d := m'.dmem) (d' := m2.dmem) fun o ho q hq ↦
    h2 q (ne (cold_in o ho).1 (cold_in o ho).2 hq)
  have esc : ∀ q, scratchRet m1 S q ↔ scratchRet m S q := fun q ↦ by unfold scratchRet; rw [hsp]
  exact {
    ready := PoolReady.of_agree su.ready ⟨rfl, rfl⟩ hla (fun q _ hq ↦ hk q hq) (fun q hq _ ↦ h2 q fun e ↦ by
      rcases hq with (hq | hq | hq | hq | hq) | ⟨i, hi, hq⟩
      · exact n1 (.inl (e ▸ hq))
      · exact ne a1 (by decide +kernel) (Nat.lt_of_lt_of_le hq (show topoBytes ≤ 24 by decide)) e
      · exact ne a2 (by decide +kernel) (Nat.lt_of_lt_of_le hq (show poolStaticBytes ≤ 16 by decide)) e
      · exact ne a4 (by decide +kernel) hq e
      · exact ne a3 (by decide +kernel) hq e
      · exact n2 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, e ▸ hq⟩)
      (fun _ hb ↦ hb) (fun _ hb ↦ hb) (fun _ ho ↦ .inl ho) fun q ⟨i, h0, hi, hx⟩ ↦ h2 q fun e ↦
        (su.ready.2.2.2.1 hT).1 (by
          show LateMem σ' T σ'.tls (σ'.tls 0 + addrOf inTaskDtpoffLabel)
          rw [su.main, ← e]
          exact .inr ⟨i, h0, hi, hx⟩)
    places := su.places.of_mem ⟨rfl, rfl⟩ fun q ↦ (hpm q).mp
    src := fun q hq ↦ (su.src q (hq.imp_left (hpm q).mp)).imp_right fun hx ↦ hx.imp_right fun hx ↦
        ⟨hx.1.imp_right (hn1 q), hx.2⟩
    main := su.main
    run := ⟨rt.inv_frame σ' _ _ su.run.1 fun q hq ↦ h2 q fun e ↦ n3 (e ▸ hq), hla,
      ProverAsm.Runtime.LibcWitness.GotSlots.frame su.run.2.2 fun l hl' i hi ↦ h2 _ fun e ↦ by
        have := (hl.got (Obj.region (tb := tb) (setupObj_in hI a5))) l hl' i hi
        exact this (e ▸ hin)⟩
    file := su.file.of_same nf
    loader := su.loader.of_same nf
    image := fun r hr ↦ ⟨fun i hi ↦ hk _ ((su.image r hr).1 i hi), (su.image r hr).2⟩
    hole := fun q hq ↦ by
      have hx := su.hole q hq
      refine hn3 q (fun e ↦ not_none_of_some ?_ (e ▸ hx)) hx
      exact BarFix.mapped (su.image _ (Obj.region (setupObj_in hI a5))).1 hin
    std := v1 su.std
    random := v2 su.random
    saved := hsv
    kept := {
      same := fun q hx ho hs' hn ↦ by
        by_cases e : q = tb + addrOf inTaskDtpoffLabel
        · rw [e, he]
        · rw [h2 q e, h1 q e]
          rw [h1 q e] at hx
          exact su.kept.same q hx ho (fun hx ↦ hs' ((esc q).2 hx)) hn
      kept := fun q hx ho ↦ by
        by_cases e : q = tb + addrOf inTaskDtpoffLabel
        · rw [e, he]; exact hm
        · rw [h2 q e]
          rw [h1 q e] at hx
          exact su.kept.kept q hx ho
      own := fun q hq ↦ (su.kept.own q hq).imp_right (hn1 q)
      new := fun b hb hb' q hq ↦ (su.kept.new b hb hb' q hq).imp_right (hn1 q)
      live := su.kept.live
      hole := fun q hq hx ↦ by
        have hy := su.kept.hole q hq (hn2 q hx)
        exact hn3 q (fun e ↦ not_none_of_some hm (e ▸ hx)) hy } }

omit h in
/-- **What a dispatch and the pool's threads use**: data memory, none of the runtime's, off the GOT slots. -/
theorem SetUp.pool_byte (su : SetUp I rt S σ σ' tb off line T p wp m m') (hT : 2 ≤ T)
    (hq : PoolBytes σ' T p wp (tb + addrOf workerIdDtpoffLabel) σ'.tls m'.dmem q) :
    (m'.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ GotApart q 1 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := objs_in
  have R := su.ready
  have obj : ∀ {o : Obj}, o ∈ setupObjs → InRange (o.at tb).1 (o.at tb).2 q → (m'.dmem.get? q).isSome ∧ ¬ σ'.own q ∧
      GotApart q 1 :=
    fun ho hq ↦ by
      have hr := Obj.region (tb := tb) (setupObj_in hI ho)
      exact ⟨BarFix.mapped (su.image _ hr).1 hq, ((su.image _ hr).2 q hq).1, (hl.got hr).at_byte hq⟩
  have live : ∀ {b}, b ∈ σ'.live → InRange b.1 b.2 q → (m'.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ GotApart q 1 :=
      fun {b} hb hq ↦ by
    have ho := su.run.2.1.1 b hb _ hq
    rw [BarFix.at_off] at ho
    exact ⟨BarFix.mapped (su.run.2.1.2.2 b hb).1 hq, ho, (su.run.2.2.2.1 b hb).at_byte hq⟩
  have word : ∀ i < T, ThreadWord σ'.tls i q → (m'.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ GotApart q 1 := fun i hi hq ↦ by
    obtain ⟨-, -, -, -, -, hw, -⟩ := R.1.2.2.2.1 i hi
    exact ⟨(hw q hq).1, (hw q hq).2.1, (R.2.1 i hi).2 q hq⟩
  rcases hq with (hq | hq | hq | hq | hq) | (⟨i, hi, ⟨-, h0, ho, hq⟩ | hq⟩ | ⟨-, hq⟩)
  · have P := R.1.2.1 hT
    exact ⟨P.pool.2.2.2.2.2.2.2.2.2.2.2.1 q hq, P.own q hq, fun l hl' i hi hx ↦ P.got l hl' i hi (BarFix.one hx ▸ hq)⟩
  · exact obj a1 (Nat.lt_of_lt_of_le hq (show topoBytes ≤ 24 by decide))
  · exact obj a2 (Nat.lt_of_lt_of_le hq (show poolStaticBytes ≤ 16 by decide))
  · exact obj a4 hq
  · exact obj a3 hq
  · exact live ((R.1.2.2.2.2.2.2.1 hT).2.2.1 i hi ho).1 hq
  · exact word i hi (.inl hq)
  · rcases hq with ⟨i, h0, hi, hq | ⟨l, hl', hq⟩⟩ | ⟨l, hl', hq⟩
    · exact live ((R.1.2.2.2.2.2.2.1 hT).2.2.2 i h0 hi).1 hq
    · exact word i hi (.inr ⟨h0, l, hl', hq⟩)
    · exact obj (starts_in l hl') hq

omit h hl in
/-- The words that only the threads' code reads are fixed by the image. -/
theorem threadRo_image (hq : ThreadRo q) : ∃ r ∈ I.fixed, InRange r.1 r.2 q := by
  obtain ⟨t1, t2, t3, t4, -, -⟩ := thread_words
  rcases hq with (⟨l, hl', hq⟩ | hq | hq) | ⟨l, hl', hq⟩
  · exact ⟨_, got_fixed (hI.got (t1 l hl')), hq⟩
  · exact ⟨_, reads_fixed (hI.reads t3), hq⟩
  · exact ⟨_, reads_fixed (hI.reads t4), hq⟩
  · exact ⟨_, tls_fixed (hI.tls (t2 l hl')), hq⟩

/-- **The pool that the setup made, for a function with `S0` bytes of stack** entered at `m0`: at the memory after the
setup, what a dispatch
and the pool's threads use is off the function's stack, the runtime's memory and the workers' scratches, and the threads
can start.
`hsc`: the setup's placement; `hst`: the function's stack was data memory at the call, off the runtime, the image and
the scratch's line. -/
theorem SetUp.shared {m0 : MachineData} {S0 : Nat} (su : SetUp I rt S σ σ' tb off line T p wp m m') (hT : 2 ≤ T)
    (hsc : ∀ q, PoolBytes σ' T p wp (tb + addrOf workerIdDtpoffLabel) σ'.tls m'.dmem q →
      ¬ InRegions ((setUpScratches σ' off line).regions T) q)
    (hst : ∀ q, scratchRet m0 S0 q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InRegions (imageRegions I tb) q ∧
      ¬ InRange (lineBlock line).1 (lineBlock line).2 q) (hd : m0.dmem = m'.dmem) :
    SharedApart σ' S0 p wp T (tb + addrOf workerIdDtpoffLabel) (setUpScratches σ' off line) [] m0 [] := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := objs_in
  obtain ⟨t1, t2, -, -, t5, t6⟩ := thread_words
  have R := su.ready
  have P := R.1.2.1 hT
  have img : ∀ {o : Obj}, o ∈ setupObjs → ∀ {q}, InRange (o.at tb).1 (o.at tb).2 q → InRegions (imageRegions I tb) q :=
      fun ho _ hq ↦
    ⟨_, Obj.region (setupObj_in hI ho), hq⟩
  have stk : ∀ {q}, scratchRet m0 S0 q → Clear σ tb off line m q := fun hq ↦ by
    obtain ⟨b1, b2, b3, b4⟩ := hst _ hq
    exact ⟨b1, b2, fun hx ↦ b3 (img a6 (by rwa [scratchCell_obj h.loader.scratch] at hx)), fun hx ↦ b3 (img a4 hx), b4,
      fun l hl' hx ↦ b3 (img (starts_in l hl') hx)⟩
  have ro : ∀ {q}, ThreadRo q → ¬ scratchRet m0 S0 q ∧ ¬ σ'.own q ∧ GotApart q 1 ∧
      ¬ InRegions ((setUpScratches σ' off line).regions T) q ∧ (m'.dmem.get? q).isSome := fun {q} hq ↦ by
    obtain ⟨r, hr, hin⟩ := threadRo_image hI hq
    obtain ⟨-, b2, b3⟩ := su.clear hT (h.clear_fixed hl hI hr hin)
    exact ⟨fun hx ↦ (hst q hx).2.2.1 ⟨r, fixed_region hr, hin⟩, b3, (hl.got (fixed_region hr)).at_byte hin, b2,
      BarFix.mapped (su.image _ (fixed_region hr)).1 hin⟩
  unfold SharedApart
  rw [hd]
  refine ⟨fun q hq ↦ ?_, ?_, ?_, fun q hq ↦ ?_, fun _ q hq ↦ ?_, fun _ ↦ ⟨fun q hq ↦ ?_, su.places.start, ?_⟩⟩
  · obtain ⟨c1, c2⟩ := P.statics q hq
    rintro (hx | hx | hx | hx)
    · exact c1 (.inl hx)
    · exact c1 (.inr (.inl hx))
    · exact c1 (.inr (.inr hx))
    · exact c2 hx
  · have := hl.noWrap (Obj.region (tb := tb) (setupObj_in hI a1))
    exact Nat.le_trans (Nat.add_le_add_left (show topoBytes ≤ 24 by decide) _) this
  · have := hl.noWrap (Obj.region (tb := tb) (setupObj_in hI a2))
    exact Nat.le_trans (Nat.add_le_add_left (show poolStaticBytes ≤ 16 by decide) _) this
  · obtain ⟨-, b2, b3⟩ := su.pool_byte hl hI hT hq
    refine ⟨fun hx ↦ ?_, b2, b3, by rw [List.append_nil]; exact hsc q hq⟩
    obtain ⟨n1, -, -⟩ := su.clear hT (stk hx)
    have hi := (hst q hx).2.2.1
    rcases hq with (hq | hq | hq | hq | hq) | hq
    · exact n1 (.inl hq)
    · exact hi (img a1 (Nat.lt_of_lt_of_le hq (show topoBytes ≤ 24 by decide)))
    · exact hi (img a2 (Nat.lt_of_lt_of_le hq (show poolStaticBytes ≤ 16 by decide)))
    · exact hi (img a4 hq)
    · exact hi (img a3 hq)
    · exact n1 (.inr (.inr hq))
  · obtain ⟨b1, b2, b3, b4, -⟩ := ro hq
    exact ⟨b1, b2, b3, b4, fun r hr ↦ absurd hr List.not_mem_nil⟩
  · rcases hq with hq | hq
    · exact (su.pool_byte hl hI hT (.inr (.inr ⟨hT, hq⟩))).1
    · exact (ro hq).2.2.2.2
  · exact ⟨fun l hl' ↦ su.loader.got l (hI.got (t1 l hl')), slot_at su.file hI t5, slot_at su.file hI t6,
      fun l hl' ↦ su.loader.tls l (hI.tls (t2 l hl'))⟩

end

end

end

#guard_axioms SetUp.clear
#guard_axioms SetUp.reset
#guard_axioms SetUp.shared

end ProverAsm.Contract.Prove.EntryImage
