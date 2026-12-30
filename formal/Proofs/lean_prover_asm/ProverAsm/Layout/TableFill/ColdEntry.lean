module

public import ProverAsm.Layout.TableFill.Now
public import ProverAsm.Layout.TableFill.Job
public import ProverAsm.Contract.Prove.SetUpShared
import ProverAsm.Heavy

/-!
# `Table::fill` in a process with no pool: the entry again, after `POOL`'s setup

A fill that finds no pool calls its setup at the test of `POOL`. After the setup the fill goes on as in a process with a
pool. Its proof compares with the entry, so here is an entry that has the pool:

- `ColdFill c n`: what the fill needs besides `Entry c`, with no pool set up and `n` threads detected;
- `Now.cold`: the process still has no pool at the test;
- `Call.warm`: the call with the pool that the setup made, in the memory after the setup, `IN_TASK` clear;
- `Entry.warm`: its precondition. No run starts in that state; `Entry` speaks of memory and registers only.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- The objects that `POOL`'s setup writes: `POOL` and std's statics of a spawn. -/
def poolObjs : List Obj := .static (poolLabel, 16) :: spawnObjs

/-- **What a fill needs in a process with no pool**, `n` threads detected, besides `Entry`: the process as the setup
takes it, the image off the fill's stack and off what it writes, and what the setup writes off what the fill reads. -/
structure ColdFill [Kraken.Labels] (c : Call) (n : Nat) : Prop where
  cold : c.cold = some n
  lt : n < 2 ^ 64
  tb : c.sc.tbs 0 = c.tb
  link : ImageLink proveImage c.tb
  start : ColdAt proveImage c.rt c.σ c.tb c.sc.off (c.sc.lines 0) c.m0
  stack : ∀ q, scratchRet c.m0 c.S q → ¬ InRegions (imageRegions proveImage c.tb) q
  writes : ∀ q, InRegions (c.a.regions ++ [(off c.ctx 96, 8)]) q → ¬ InRegions (imageRegions proveImage c.tb) q
  reads : ∀ q, c.Src q → ∀ o ∈ poolObjs, ¬ InRange (o.at c.tb).1 (o.at c.tb).2 q

/-- **The call with the pool that the setup made**: `n` threads, the pool at `p` and `wp`, the runtime at `σ'`, in the
memory of `m`. -/
def Call.warm (c : Call) (n : Nat) (σ' : RtState) (p wp : BitVec 64) (m : MachineData) : Call :=
  { c with σ := σ', T := n, pool := p, wp := wp, sc := setUpScratches σ' c.sc.off (c.sc.lines 0), m0 :=
      { c.m0 with dmem := m.dmem }, cold := none }

end

public section

private theorem obj_lists : (∀ o ∈ poolObjs, o ∈ setupObjs ∧ o ≠ .cell (inTaskDtpoffLabel, 1)) ∧
    (∀ l ∈ startStatics, Obj.static l ∈ poolObjs) ∧ Obj.cell (inTaskDtpoffLabel, 1) ∈ setupObjs ∧
    Obj.cell (scratchDtpoffLabel, scratchCellBytes) ∈ setupObjs ∧ Obj.cell (workerIdDtpoffLabel, 8) ∈ setupObjs ∧
    Obj.static (topologyLabel, 24) ∈ setupObjs ∧ Obj.static (poolLabel, 16) ∈ setupObjs ∧
    Obj.static (globalPanicCountLabel, 8) ∈ setupObjs ∧ ∀ o ∈ coldObjs, o ∈ setupObjs ∧
        o ≠ .cell (inTaskDtpoffLabel, 1) := by
  decide +kernel

theorem self_byte (a : BitVec 64) : InRange a 1 a := by
  unfold InRange
  rw [BitVec.sub_self]
  decide

section
variable [Kraken.Labels] {c : Call} {n : Nat} {σ1 : RtState} {l1 : Nat → BitVec 64 × Nat} {q : BitVec 64} (he : Entry c)
    (C : ColdFill c n)
include he C

theorem ColdFill.one : c.T = 1 := by
  have h := he.ready
  rw [C.cold] at h
  exact h.1

theorem ColdFill.cellAt : c.cell = c.tb + addrOf workerIdDtpoffLabel := by rw [he.ready.cellEq, C.tb]

omit he in
/-- An object of the setups other than `IN_TASK`, and what the image fixes, has none of the bytes that the fill writes.
-/
theorem ColdFill.off_ws (hq : InRegions c.ws q) :
    (∀ o ∈ setupObjs, o ≠ .cell (inTaskDtpoffLabel, 1) → ¬ InRange (o.at c.tb).1 (o.at c.tb).2 q) ∧
      ∀ r ∈ proveImage.fixed, ¬ InRange r.1 r.2 q := by
  obtain ⟨r, hr, hin⟩ := hq
  have key : InRegions (c.a.regions ++ [(off c.ctx 96, 8)]) q ∨ InRange c.it 1 q := by
    rcases List.mem_append.1 hr with hr | hr
    · exact .inl ⟨r, List.mem_append_left _ hr, hin⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact .inl ⟨_, List.mem_append_right _ List.mem_cons_self, hin⟩
      · exact .inr hin
  rcases key with h | h
  · have hn := C.writes q h
    exact ⟨fun o ho _ hx ↦ hn ⟨_, Obj.region (setupObj_in setup_sub_prove ho), hx⟩, fun r hr hx ↦
        hn ⟨r, fixed_region hr, hx⟩⟩
  · have hi := setupObj_in setup_sub_prove obj_lists.2.2.1
    exact ⟨fun o ho hn hx ↦ obj_disjoint C.link hi (setupObj_in setup_sub_prove ho) (Ne.symm hn) h hx,
      fun r hr hx ↦ obj_fixed C.link hi hr hx h⟩

/-- **The process has no pool yet** at a later point of the fill. -/
theorem Now.cold {m : MachineData} (N : Now c σ1 l1 m.dmem) : ColdAt proveImage c.rt σ1 c.tb c.sc.off (c.sc.lines 0)
    m := by
  have hT := C.one he
  obtain ⟨-, -, -, -, -, -, -, -, hcold⟩ := obj_lists
  have hS := C.start
  -- the image's bytes, but `IN_TASK`'s, are as at the entry
  have nrt : ∀ {q}, InRegions (imageRegions proveImage c.tb) q → ¬ RtMem c.σ c.T c.sc.lines c.m0.dmem q := by
    rintro q ⟨r, hr, hq⟩ (hx | hx | ⟨i, hi, hx⟩)
    · exact ((hS.image r hr).2 q hq).1 hx
    · exact not_none (BarFix.mapped (hS.image r hr).1 hq) hx
    · obtain rfl : i = 0 := by omega
      have h0 : 0 < (c.sc.lines 0).2 := Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at hx
      exact ((hS.image r hr).2 q hq).2 _ ((hS.scratch 0 Nat.one_pos).2.1 h0) hx
  have same : ∀ {q}, InRegions (imageRegions proveImage c.tb) q → q ≠ c.it → m.dmem.get? q = c.m0.dmem.get? q :=
      fun {q} hq hne ↦ N.out q <| by
    rintro (hx | ⟨h2, -⟩ | hx | ⟨r, hr, hx⟩)
    · exact C.stack q (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)) hq
    · omega
    · exact nrt hq hx
    · rcases List.mem_append.1 hr with hr | hr
      · exact C.writes q ⟨r, List.mem_append_left _ hr, hx⟩ hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact C.writes q ⟨_, List.mem_append_right _ List.mem_cons_self, hx⟩ hq
        · exact hne (BarFix.one hx)
  have hit := setupObj_in setup_sub_prove obj_lists.2.2.1
  have hfix : ∀ r ∈ proveImage.fixed, ∀ q, InRange r.1 r.2 q → m.dmem.get? q = c.m0.dmem.get? q := fun r hr q hq ↦
    same ⟨r, fixed_region hr, hq⟩ fun e ↦ obj_fixed C.link hit hr hq (e ▸ self_byte _)
  obtain ⟨v1, v2, v3, v4, v5⟩ := cold_values (tb := c.tb) (d := c.m0.dmem) (d' := m.dmem) fun o ho q hq ↦
    same ⟨_, Obj.region (setupObj_in setup_sub_prove (hcold o ho).1), hq⟩ fun e ↦
      obj_disjoint C.link (setupObj_in setup_sub_prove (hcold o ho).1) hit (hcold o ho).2 hq (e ▸ self_byte _)
  have htls := N.ready.tls
  rw [hT] at htls
  have htls := tlsScratch_one.1 htls
  have e1 : c.sc.tbs 0 = c.tb := C.tb
  have e2 : l1 0 = c.sc.lines 0 := N.lines 0 (by omega)
  dsimp only at htls
  rw [e1, e2] at htls
  exact {
    run := N.rt
    once := v3 hS.once
    std := v1 hS.std
    worker := v5 hS.worker
    threads := fun i hi ↦ (congrFun N.threads.1 i).trans (hS.threads i hi)
    scratch := htls
    panic := v4 hS.panic
    random := v2 hS.random
    file := hS.file.of_same hfix
    loader := hS.loader.of_same hfix
    image := fun r hr ↦ ⟨fun i hi ↦ N.kept _ (nrt ⟨r, hr, ProverAsm.Runtime.inRange_add hi⟩) ((hS.image r hr).1 i hi),
      fun q hq ↦ ⟨fun ho ↦ nrt ⟨r, hr, hq⟩ (N.own q ho), fun b hb ↦ ((hS.image r hr).2 q hq).2 b ((N.live b).1 hb)⟩⟩
    hole := fun q hq ↦ N.hole q hq (hS.hole q hq) }

/-- **A byte that the caller gave to the fill** is one that no setup gives to the pool. -/
theorem ColdFill.clear {m1 : MachineData} (N : Now c σ1 c.sc.lines m1.dmem) (h : c.Usable q)
    (ho : ∀ o ∈ poolObjs, ¬ InRange (o.at c.tb).1 (o.at c.tb).2 q) : Clear σ1 c.tb c.sc.off (c.sc.lines 0) m1 q := by
  have hT := C.one he
  have h0 := h.off.2.2 0 (by omega)
  rw [C.tb] at h0
  exact ⟨N.mapped h, (N.off h).1, fun hx ↦ h0 (.inl hx), fun hx ↦ h.pool (.inr (.inl (by rw [C.cellAt he]; exact hx))),
      fun hx ↦ h0 (.inr hx),
    fun l hl ↦ ho _ (obj_lists.2.1 l hl)⟩

omit he in
/-- A byte that the fill writes is off what the setup writes. -/
theorem ColdFill.ws_objs (hq : InRegions c.ws q) : ∀ o ∈ poolObjs, ¬ InRange (o.at c.tb).1 (o.at c.tb).2 q := fun o ho ↦
  (C.off_ws hq).1 o (obj_lists.1 o ho).1 (obj_lists.1 o ho).2

/-- The fill's stack is off what the setup writes, and is given to no pool. -/
theorem ColdFill.clear_stack {m1 : MachineData} (N : Now c σ1 c.sc.lines m1.dmem) (hq : scratchRet c.m0 c.S q) :
    Clear σ1 c.tb c.sc.off (c.sc.lines 0) m1 q ∧ ∀ o ∈ poolObjs, ¬ InRange (o.at c.tb).1 (o.at c.tb).2 q := by
  obtain ⟨o1, o2, -, o4, o5, -⟩ := obj_lists
  have hT := C.one he
  obtain ⟨a1, a2⟩ := N.stack he hq
  have hi := C.stack q hq
  have img : ∀ {o : Obj}, o ∈ setupObjs → InRange (o.at c.tb).1 (o.at c.tb).2 q → False :=
    fun ho hq ↦ hi ⟨_, Obj.region (setupObj_in setup_sub_prove ho), hq⟩
  have hx0 : ∀ o ∈ poolObjs, ¬ InRange (o.at c.tb).1 (o.at c.tb).2 q := fun o ho ↦ img (o1 o ho).1
  exact ⟨⟨a1, a2.1, fun hx ↦ img o4 (by rwa [scratchCell_obj C.start.loader.scratch] at hx), img o5, fun hx ↦
      a2.2.2 0 (by omega) (.inr hx),
    fun l hl ↦ hx0 _ (o2 l hl)⟩, hx0⟩

variable {m1 m2 : MachineData} {σ' : RtState} {p wp : BitVec 64} {Si : Nat} (N : Now c σ1 c.sc.lines m1.dmem)
  (hsub : ∀ q, scratchRet m1 Si q → scratchRet c.m0 c.S q)
  (su : SetUp proveImage c.rt Si σ1 σ' c.tb c.sc.off (c.sc.lines 0) n p wp m1 m2) (hn : 2 ≤ n)
include N hsub su hn

/-- **A byte that the caller gave to the fill** is none of the pool's, and it is as at the entry if the fill does not
write it. -/
theorem ColdFill.use (h : c.Usable q) (ho : ∀ o ∈ poolObjs, ¬ InRange (o.at c.tb).1 (o.at c.tb).2 q) :
    (c.warm n σ' p wp m2).Usable q ∧ (¬ InRegions c.ws q → m2.dmem.get? q = c.m0.dmem.get? q) := by
  have hc := C.clear he N h ho
  obtain ⟨n1, n2, n3⟩ := su.clear hn hc
  rw [← C.cellAt he] at n1
  have hs : ¬ scratchRet m1 Si q := fun hx ↦ h.stack (hsub q hx)
  refine ⟨⟨su.kept.kept q hc.mapped hc.own, n1, ⟨n3, h.off.2.1, fun i hi hx ↦ n2 ?_⟩, h.stack⟩, fun hw ↦
    (su.kept.same q hc.mapped hc.own hs ho).trans (N.same h hw)⟩
  exact hx.elim (fun hx ↦ ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hx⟩)
    fun hx ↦ ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hx⟩

/-- **The fill's precondition with the pool that the setup made.** `hsc`: the setup's placement. -/
theorem Entry.warm (h0 : WordAt m2.dmem c.it 1 0)
    (hsc : ∀ q, PoolBytes σ' n p wp (c.tb + addrOf workerIdDtpoffLabel) σ'.tls m2.dmem q →
      ¬ InRegions ((setUpScratches σ' c.sc.off (c.sc.lines 0)).regions n) q) : Entry (c.warm n σ' p wp m2) := by
  have hT := C.one he
  have hcold := N.cold he C
  have ecell := C.cellAt he
  obtain ⟨-, -, -, -, -, o6, o7, o8, -⟩ := obj_lists
  have src : ∀ q, c.Src q → (c.warm n σ' p wp m2).Usable q ∧ m2.dmem.get? q = c.m0.dmem.get? q := fun q hq ↦ by
    obtain ⟨a1, a2⟩ := he.src q hq
    obtain ⟨b1, b2⟩ := C.use he N hsub su hn a1 (C.reads q hq)
    exact ⟨b1, b2 a2⟩
  have rd : ∀ q, c.a.reads q → m2.dmem.get? q = c.m0.dmem.get? q := fun q hq ↦ (src q (.inl hq)).2
  have h56 : ∀ q, InRange (addrOf gPowTablesLabel) 56 q → m2.dmem.get? q = c.m0.dmem.get? q := fun q hq ↦
      (src q (.inr (.inr (.inl hq)))).2
  have hbl : ∀ q, InRegions (gPowBlocks c.m0.dmem) q → m2.dmem.get? q = c.m0.dmem.get? q := fun q hq ↦
      (src q (.inr (.inr (.inr (.inl hq))))).2
  have egb : gPowBlocks m2.dmem = gPowBlocks c.m0.dmem := gPowBlocks_agree h56
  have esrc : ∀ q, (c.warm n σ' p wp m2).Src q → c.Src q := fun q hq ↦ by
    rcases hq with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl (by rw [← egb]; exact h))))
    · exact .inr (.inr (.inr (.inr h)))
  -- the stack
  have stk : ∀ q, scratchRet c.m0 c.S q → (m1.dmem.get? q).isSome ∧ ¬ σ1.own q ∧
      ¬ InRegions (imageRegions proveImage c.tb) q ∧
      ¬ InRange (lineBlock (c.sc.lines 0)).1 (lineBlock (c.sc.lines 0)).2 q := fun q hq ↦ by
    obtain ⟨a1, a2⟩ := N.stack he hq
    exact ⟨a1, a2.1, C.stack q hq, fun hx ↦ a2.2.2 0 (by omega) (.inr hx)⟩
  have sclr : ∀ q, scratchRet c.m0 c.S q → Clear σ1 c.tb c.sc.off (c.sc.lines 0) m1 q := fun q hq ↦
      (C.clear_stack he N hq).1
  have hmap : ∀ q, scratchRet c.m0 c.S q → (m2.dmem.get? q).isSome := fun q hq ↦
      su.kept.kept q (stk q hq).1 (stk q hq).2.1
  have hready : PoolAtStart none σ' n p wp c.cell (setUpScratches σ' c.sc.off (c.sc.lines 0)) m2.dmem :=
      by rw [ecell]; exact su.ready
  have hshared := su.shared (m0 := (c.warm n σ' p wp m2).m0) (S0 := c.S) hcold C.link setup_sub_prove hn hsc stk rfl
  rw [← ecell] at hshared
  obtain ⟨ht', hrc', hv'⟩ := rodata_agree (d := c.m0.dmem) (d' := m2.dmem) (fun p hp ↦ (src p (.inr (.inl hp))).2)
      he.tables he.rc he.gInitVt
  obtain ⟨hstk, -, -, -, -, hgos⟩ := he.rtPre
  have hself : SelfAt m2.dmem (reg c.m0 .rdi) c.kind := by
    have h := he.self
    have hr := he.selfReads
    revert h hr
    cases c.kind with
    | arith x =>
      intro h hr
      refine bytesAt_agree h fun i hi ↦ ?_
      obtain rfl : i = 0 := by simpa using hi
      rw [BitVec.add_zero]
      exact rd _ (hr x rfl)
    | set | deref | jump | keccak => exact fun _ _ ↦ trivial
  obtain ⟨t1, t2, t3⟩ := N.tables he
  have ctxB : ∀ {o v : Nat}, o + 8 ≤ 96 → UsizeAt m2.dmem (off c.ctx o) v → UsizeAt c.m0.dmem (off c.ctx o) v :=
      fun {o v} ho hw ↦
    usizeAt_agree hw fun i hi ↦ by
      rw [show off c.ctx o + BitVec.ofNat 64 i = off c.ctx (o + i) from by rw [off, off, add_ofNat_add]]
      exact (rd _ (he.ctxReads _ (by omega))).symm
  exact {
    df := he.df
    align := he.align
    rtPre := ⟨⟨hstk.1, hstk.2.1, fun i hi ↦ hmap _ (ProverAsm.Runtime.inRange_add hi)⟩, su.run.1, su.run.2.1,
      fun q hq ↦ (su.clear hn (sclr q hq)).2.2, su.run.2.2, hgos⟩
    ready := hready
    shared := hshared
    scr := fun q hq hs ↦ (su.clear hn (sclr q hs)).2.1 hq
    panicNw := he.panicNw
    tlsNw := he.tlsNw
    tlsWord := he.tlsWord.of_agree fun i hi ↦ (src _ (.inr (.inr (.inr (.inr (.inr (by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add]
      exact ProverAsm.Runtime.inRange_add (by omega)))))))).2
    inTask := h0
    self := hself
    rcx := he.rcx
    winLen := he.winLen
    winsH := he.winsH
    rowsLe := he.rowsLe
    keccakIn := he.keccakIn
    ctxAt := he.det _ rd
    winAt := fun i hi ↦ by
      have hi' : i < c.n := by rw [← he.winLen]; exact hi
      have key : ∀ {o v : Nat}, o + 8 ≤ 16 * c.n → UsizeAt c.m0.dmem (off c.wsl o) v → UsizeAt m2.dmem (off c.wsl o)
          v := fun {o v} ho hw ↦
        usizeAt_agree hw fun j hj ↦ by
          rw [show off c.wsl o + BitVec.ofNat 64 j = off c.wsl (o + j) from by rw [off, off, add_ofNat_add]]
          exact rd _ (he.wslReads _ (by omega))
      exact ⟨key (by omega) (he.winAt i hi).1, key (by omega) (he.winAt i hi).2⟩
    ctxNw := he.ctxNw
    wslNw := he.wslNw
    det := fun d hd ↦ he.det d fun q hq ↦ (hd q hq).trans (rd q hq)
    ctxReads := he.ctxReads
    wslReads := he.wslReads
    selfReads := he.selfReads
    rowsReads := fun ta hta ↦ he.rowsReads ta (ctxB (by decide) hta)
    padReads := fun pp hpp ↦ he.padReads pp (ctxB (by decide) hpp)
    vts := fun v hv ↦ ⟨(he.vts v hv).1.of_agree fun i hi ↦
      (src _ (.inr (.inr (.inr (.inr (.inl ⟨v, hv, ProverAsm.Runtime.inRange_add hi⟩)))))).2, (he.vts v hv).2⟩
    tables := ht'
    rc := hrc'
    gInitVt := hv'
    rodNw := he.rodNw
    gTables := ⟨fun i hi ho ↦ (src _ (.inr (.inr (.inl (ProverAsm.Runtime.inRange_add hi))))).1.off.1 ho, by
      refine gPowTablesMem_blocks (gPowTablesMem_agree he.gTables.2 fun p hp ↦ hp.elim (h56 p) (hbl p)) fun b hb ↦ ?_
      change b ∈ gPowBlocks m2.dmem at hb
      rw [egb] at hb
      exact su.kept.live b ((N.live b).2 (gPowBlocks_live he.gTables.2 b hb))⟩
    built := by
      have hb := he.built
      unfold TablesBuilt at hb ⊢
      refine (wordOf_congr fun i hi ↦ h56 _ ?_).trans hb
      rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, add_ofNat_add]
      exact ProverAsm.Runtime.inRange_add (by omega)
    readsGt := fun q hq ↦ by
      show _ ∧ ¬ InRegions (gPowBlocks m2.dmem) q
      rw [egb]; exact he.readsGt q hq
    gbRod := fun q hq ↦ he.gbRod q (by rw [← egb]; exact hq)
    src := fun q hq ↦ ⟨(src q (esrc q hq)).1, (he.src q (esrc q hq)).2⟩
    wsUse := fun q hq ↦ by
      obtain ⟨w1, w2⟩ := C.off_ws hq
      obtain ⟨b1, -⟩ := C.use he N hsub su hn (he.wsUse q hq).1 (C.ws_objs hq)
      refine ⟨b1, ?_, fun _ hr ↦ ?_⟩
      · rintro ((hx | hx | hx | hx | hx) | hx)
        · exact b1.pool (.inl hx)
        · exact w1 _ o6 (by decide +kernel) (Nat.lt_of_lt_of_le hx (show topoBytes ≤ 24 by decide))
        · exact w1 _ o7 (by decide +kernel) (Nat.lt_of_lt_of_le hx (show poolStaticBytes ≤ 16 by decide))
        · exact b1.pool (.inr (.inl hx))
        · exact w1 _ o8 (by decide +kernel) hx
        · exact b1.pool (.inr (.inr hx))
      · obtain ⟨r, hr, hin⟩ := threadRo_image setup_sub_prove hr
        exact w2 r hr hin
    wsNw := he.wsNw
    wsPw := he.wsPw }

end

#guard_axioms Now.cold
#guard_axioms Entry.warm

end

end ProverAsm.Layout.TableFill
