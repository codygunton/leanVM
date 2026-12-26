module

public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Field.Inv.Call

/-!
# `segments::run`'s precondition from the linked image and the caller's state

`SegRunPre` mixes three kinds of fact:

- what the linked image's read-only data holds (`SegRunImage`): the walk's jump tables and
  constants (`JtAt`, `WalkConsts`, `KECCAK`'s tables and `place_value`'s pools among them), the
  hints' lookups, `FROBENIUS` and `TABLE`'s closure's vtable, the strings `ExecError::new` reads,
  `segments::run`'s pools (`runRoData`) and its other read-only objects (`SegRunRoAt`), and the
  layout facts between labels (`ConstsOffTable`, the static group apart from the seeds' pool).
  These hold in any memory that agrees on their regions (`segRunImageRegions`) and keeps the
  mapped bytes (`SegRunImage.of_agree`), so a caller that takes them at its entry keeps them to
  the call;
- where those regions lie at the call (`SegRunPlaced`): data memory off the call's stack, none of
  them the runtime's, written by the run or a dispatch, or `TABLE`'s;
- the caller's state (`SegRunCaller`): the runtime, the registers, the objects, the plan, the
  pool, `TABLE`.

`SegRunPre.of_image` builds the precondition from the three. Its caller, `execute_once` at
`segments::run`'s call, owes `SegRunImage` (from the image's read-only data, carried from its
entry), `SegRunPlaced` and `SegRunCaller` (from its state at the call).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Mem Run Plan ExecError PlanWF WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (runBytes walkResBytes)

@[expose] public section

/-! ## The image's read-only data -/

/-- **The read-only data `segments::run` and its callees read**, as memory `d` holds it. -/
structure SegRunImage [Host] (d : DataMem) : Prop where
  jt : ∀ k, Placed ExecuteMem.code k → JtAt d k
  wconsts : WalkConsts d
  lookups : ∀ l ∈ lookupLabels, BytesAt d (addrOf l) Field.Inv.spillBytes ∧ (addrOf l).toNat % 16 = 0
  frob : Field.Inv.FrobeniusAt d (addrOf Field.Inv.frobLabel)
  vtable : VtableAt d
  constsOffTable : ConstsOffTable
  errBytes : ErrBytesAt d
  runRo : ∀ t ∈ runRoData, ProverAsm.Statement.TableDataAt d t
  segRo : SegRunRoAt d
  groupPool : Apart (addrOf SegRun.Args.emptyGroupLabel) 16 (addrOf SegRun.Args.seedsPoolLabel) 16
  /-- The segment workers' constant pools. Producer: the image's read-only data, with the other
  fields at `execute_once`'s entry (EtKeyStatics). -/
  segPools : SegWalk.SegPoolsAt d

/-- **The image's data stay** in memory that keeps the mapped bytes and agrees on their regions. -/
theorem SegRunImage.of_agree [Host] {d d' : DataMem} (h : SegRunImage d) (hk : Kept d d')
    (hag : ∀ p, InRegions segRunImageRegions p → d'.get? p = d.get? p) : SegRunImage d' := by
  have sub : ∀ {rs : List Region}, (∀ r ∈ rs, r ∈ segRunImageRegions) →
      ∀ p, InRegions rs p → d'.get? p = d.get? p :=
    by intro rs hs p hp; obtain ⟨r, hr, hq⟩ := hp; exact hag p ⟨r, hs r hr, hq⟩
  have ro := sub (rs := roData) fun r hr ↦ by
    unfold segRunImageRegions
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hr)))
  have cr := sub (rs := constRegs) fun r hr ↦ by
    unfold segRunImageRegions
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hr)))
  have er := sub (rs := errConstRegions) fun r hr ↦ by
    unfold segRunImageRegions
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))
  have rr := sub (rs := ProverAsm.Statement.tableRegions runRoData) fun r hr ↦ by
    unfold segRunImageRegions
    exact List.mem_append_left _ (List.mem_append_right _ hr)
  have sr := sub (rs := segRunRoRegions) fun r hr ↦ by
    unfold segRunImageRegions
    exact List.mem_append_right _ (List.mem_append_left _ hr)
  -- A word inside one of `segRunRoRegions`.
  have sw : ∀ {r : Region}, r ∈ segRunRoRegions → ∀ {o n v : Nat}, o + n ≤ r.2 →
      WordAt d (r.1 + BitVec.ofNat 64 o) n v → WordAt d' (r.1 + BitVec.ofNat 64 o) n v :=
    fun {_} hr {_ _ _} hon hw ↦ ProverX64V3Clmul.Hints.WordAt.of_agreeIn hw hon fun p hp ↦
      sr p ⟨_, hr, hp⟩
  -- Bytes at the start of one of `segRunRoRegions`.
  have sb : ∀ {r : Region}, r ∈ segRunRoRegions → ∀ {bs : List UInt8}, bs.length ≤ r.2 →
      BytesAt d r.1 bs → BytesAt d' r.1 bs :=
    fun {_} hr {_} hl hb ↦ ProverX64V3Clmul.Hints.BytesAt.of_agree hb fun _ hi ↦
      sr _ ⟨_, hr, ProverX64V3Clmul.Hints.inRange_off0 (by omega)⟩
  have hvt : (addrOf SegRun.segWorkerVt, vtableCall + 8) ∈ segRunRoRegions :=
    List.mem_append_left _ List.mem_cons_self
  have htb : (addrOf SegRun.Args.emptyTableLabel, 32) ∈ segRunRoRegions :=
    List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hlow : (addrOf SegRun.ownLowLabel, 4) ∈ segRunRoRegions :=
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hfix : ((Kraken.label! fixVt).toBitVec + BitVec.ofNat 64 vtableCall, 8) ∈ segRunRoRegions :=
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hcnt : ((Kraken.label! cntVt).toBitVec + BitVec.ofNat 64 vtableCall, 8) ∈ segRunRoRegions :=
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hjt : (addrOf fixupsJT, 24) ∈ segRunRoRegions :=
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have hsj : ∀ t < 2, (addrOf (SegRun.segJtLabel t), 4 * (SegRun.segJtTargets t).length) ∈
      segRunRoRegions := fun t ht ↦ by
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · exact segRunRoRegions_of_segJt List.mem_cons_self
    · exact segRunRoRegions_of_segJt (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨⟨v0, v8, v16, v24, v32, v40⟩, ⟨t0, tz⟩, hc, hl, ⟨f40, fnw, c40, cnw, jt, jtl⟩,
    ⟨av, tnw, toff⟩, sjt⟩ := h.segRo
  refine ⟨fun k hk' ↦ jtAt_of_agree (h.jt k hk') hk ro, walkConsts_of_agree h.wconsts ro,
    fun l hl' ↦ ⟨ProverX64V3Clmul.Hints.BytesAt.of_agree (h.lookups l hl').1 fun i hi ↦ cr _
      ⟨(addrOf l, 16), List.mem_append_left _ (List.mem_map_of_mem hl'),
        ProverX64V3Clmul.Hints.inRange_off0 (by simpa [Field.Inv.spillBytes] using hi)⟩,
      (h.lookups l hl').2⟩,
    fun j hj ↦ Field.Inv.tableAt_of_same h.frob hj fun i hi ↦ cr _
      ⟨(addrOf Field.Inv.frobLabel, 6144), List.mem_append_right _ List.mem_cons_self,
        ProverX64V3Clmul.Hints.inRange_off0 hi⟩,
    ⟨h.vtable.1.of_agree fun i hi ↦ cr _
      ⟨(addrOf vtableLabel + 32#64, 8), List.mem_append_right _
        (List.mem_cons_of_mem _ List.mem_cons_self), ProverX64V3Clmul.Hints.inRange_off0 hi⟩,
      h.vtable.2⟩,
    h.constsOffTable, errBytesAt_of_agree h.errBytes er,
    fun t ht ↦ ⟨ProverX64V3Clmul.Hints.BytesAt.of_agree (h.runRo t ht).1 fun i hi ↦ rr _
      ⟨_, List.mem_map_of_mem ht, ProverX64V3Clmul.Hints.inRange_off0 hi⟩, (h.runRo t ht).2⟩,
    ⟨⟨?_, sw hvt (o := 8) (by simp [vtableCall]) v8, sw hvt (o := 16) (by simp [vtableCall]) v16,
      sw hvt (o := 24) (by simp [vtableCall]) v24, sw hvt (o := 32) (by simp [vtableCall]) v32,
      sw hvt (o := vtableCall) (by simp) v40⟩,
      ⟨?_, fun i hi ↦ sw htb (o := 8 * (i + 1)) (by show 8 * (i + 1) + 8 ≤ 32; omega) (tz i hi)⟩,
      fun q hq ↦ ⟨sb (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hq))) ?_
        (hc q hq).1,
        (hc q hq).2⟩,
      sb hlow (by simp) hl,
      ⟨wordAt_of_agree0 f40 (le_refl 8) (fun p hp ↦ sr p ⟨_, hfix, hp⟩), fnw,
        wordAt_of_agree0 c40 (le_refl 8) (fun p hp ↦ sr p ⟨_, hcnt, hp⟩), cnw,
        fun i hi ↦ Exists.elim (jt i hi) fun v hv ↦
          ⟨v, sw hjt (o := 4 * i) (by show 4 * i + 4 ≤ 24; omega) hv.1, hv.2⟩, jtl⟩,
      ⟨fun v hv ↦ ⟨wordAt_of_agree0 (av v hv).1 (le_refl 8) fun p hp ↦
          sr p ⟨_, segRunRoRegions_of_append (mem_appendRoRegions_vt hv), hp⟩, (av v hv).2⟩,
      tnw, sw (segRunRoRegions_of_append mem_appendRoRegions_tls) (o := 8) (by simp) toff⟩,
      fun t ht j hj ↦ Exists.elim (sjt t ht j hj) fun v hv ↦
        ⟨v, sw (hsj t ht) (o := 4 * j)
          (by show 4 * j + 4 ≤ 4 * (SegRun.segJtTargets t).length; omega) hv.1, hv.2⟩⟩,
    h.groupPool, h.segPools.of_agree (sub fun r hr ↦ by
      unfold segRunImageRegions
      exact List.mem_append_right _ (List.mem_append_right _ hr))⟩
  · exact wordAt_of_agree0 v0 (by simp [vtableCall]) fun p hp ↦ sr p ⟨_, hvt, hp⟩
  · exact wordAt_of_agree0 t0 (by simp) fun p hp ↦ sr p ⟨_, htb, hp⟩
  · simp only [SegRun.Args.argsConsts, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp

/-! ## Where the data lie at the call -/

/-- **Where the image's regions lie at the call** from `m`, with `S` bytes of stack for the callees
below `segRunFrame`: the walk's read-only data data memory, off the stack, none of it the
runtime's, off `TABLE` (`OffTable`); the hints' constants and the strings off the stack
(`ConstArea`), the strings off `TABLE`, off what the run writes and the shared reads; the pools
(`runRoData`) and the other objects (`segRunRoRegions`) as `SegRunPre.runRo` and `SegRunPre.segRo`
place them. -/
structure SegRunPlaced [Host] (K : MemWalkKit) (E : DispatchEnv) (S : Nat) (σ : RtState)
    (bl : List Region) (tb : Option GPowHdr) (m : MachineData) : Prop where
  roTable : OffTable tb roData
  constsTable : OffTable tb constRegs
  ro : ∀ r ∈ roData, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧
    Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 (S + segRunFrame)) (S + segRunFrame + 8) ∧
    ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i)
  lookups : ∀ l ∈ lookupLabels, ConstArea σ m (S + segRunFrame) (addrOf l) 16
  frob : ConstArea σ m (S + segRunFrame) (addrOf Field.Inv.frobLabel) 6144
  vtable : VtableOffStack σ m (S + segRunFrame)
  errArea : ∀ r ∈ errConstRegions, ConstArea σ m (S + segRunFrame) r.1 r.2
  errTable : OffTable tb errConstRegions
  errApart : ∀ p, InRegions errConstRegions p → ¬ WalkW m bl p ∧ ¬ K.reads p
  runRoBuf : ∀ t ∈ runRoData,
    ProverAsm.Statement.BufAt m (S + segRunFrame) (Kraken.label! t.1).toBitVec t.2.length
  runRoOwn : NotOwned σ (ProverAsm.Statement.tableRegions runRoData)
  runRoApart : ∀ p, InRegions (ProverAsm.Statement.tableRegions runRoData) p → ¬ WalkW m bl p ∧
    ¬ TableMem tb p ∧ ¬ E.writes σ m p
  segRo : ∀ r ∈ segRunRoRegions, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ GotApart r.1 r.2 ∧
    ∀ i < r.2, ¬ scratchRet m (S + segRunFrame) (r.1 + BitVec.ofNat 64 i) ∧
      ¬ σ.own (r.1 + BitVec.ofNat 64 i) ∧ ¬ WalkW m bl (r.1 + BitVec.ofNat 64 i) ∧
      ¬ TableMem tb (r.1 + BitVec.ofNat 64 i) ∧ ¬ E.writes σ m (r.1 + BitVec.ofNat 64 i) ∧
      ∀ b ∈ σ.live, ¬ InRange b.1 b.2 (r.1 + BitVec.ofNat 64 i)
  /-- The segment workers' pools (`SegWalk.segPoolRegions`), for `SegRunPre.segPools` and
  `SegRunPre.wOk`'s last conjunct. -/
  pools : RoPlaced E S σ bl tb m SegWalk.segPoolRegions
  /-- The shared reads none of the read-only data, for `SegRunPre.roReads`. -/
  roReads : ∀ p, InRegions segRunImageRegions p → ¬ K.reads p
  /-- No dispatch writes them, for `SegRunPre.poolOff`. -/
  poolRo : ∀ p, InRegions segRunImageRegions p → ¬ E.writes σ m p
  /-- `__errno_location`'s GOT slot, for `HintsConsts`. -/
  errno : OnceErrnoSlot (S + segRunFrame) m ∧
    Apart (addrOf tableLabel) tableBytes (gotAddr "__errno_location") 8

/-! ## The caller's state -/

/-- **The caller's state at the call** from `m`: `SegRunPre`'s facts that are about no read-only
datum (each as `SegRunPre` states it). -/
structure SegRunCaller [Host] (K : MemWalkKit) (E : DispatchEnv) (rt : Runtime) (S : Nat)
    (σ : RtState) (plan : Plan) (prog : LeanIsaProgram) (threads : Nat) (x : WalkState GPow)
    (es : List ProverAsm.Model.Trace.Emit) (bl : List Region) (tb : Option GPowHdr)
    (m : MachineData) : Prop where
  rt : RtPre rt (S + segRunFrame) σ m
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  shared : ∃ ph, K.Shared m.dmem (reg m .rsi) plan prog ph ∧
    WordAt m.dmem (reg m .rdx + 728#64) 8 ph.program.toNat
  planWF : PlanWF plan
  ins : InsMatch plan prog
  readsOk : ∀ p, K.reads p → (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧
    ¬ scratchRet m (S + segRunFrame) p ∧ ¬ TableMem tb p
  /-- `SegRunPre.readsGot`. OPEN; producer: the composition that fixes the walk kit's shared reads
  (`execute_once` at `segments::run`'s call): a live block's bytes by `GotSlots`, the program's, the
  witness's and the plan's first words by where the caller holds them. `ExecuteOncePre` does not
  place the GOT slots relative to the program or the witness. -/
  readsGot : ∀ p, K.reads p → ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i
  counts : CountsOk x.1 x.2.1
  cnts : x.1.cnt = ProverAsm.Model.Trace.esCnt es ∧
    x.2.1.bytecodeCount = ProverAsm.Model.Trace.esBc es
  empty : EmptyGroupOk σ m.dmem (reg m .rdx) ([(reg m .rdi, walkResBytes), (reg m .rdx, memBytes),
    (reg m .rcx, runBytes), (reg m .r8, 24), (rspOf m - BitVec.ofNat 64 (S + segRunFrame),
      S + segRunFrame + 8)] ++ bl) ∧ ∀ ctrl : BitVec 64, WordAt m.dmem (reg m .rdx + 696#64) 8 ctrl.toNat →
    WordAt m.dmem (reg m .rdx + 704#64) 8 0 → OffTable tb [(ctrl, 16)]
  /-- `SegRunPre.emptyLive`. Producer: `emptyGroupOk_of_statics` (the group is one of the image's regions,
  apart from every live block), with `LinksStatic` of `execute_once`'s `Mem`. -/
  emptyLive : EmptyGroupOk σ m.dmem (reg m .rdx) σ.live
  /-- The objects. Their streams' names (`SegWalk.StreamNameIn`) are bytes of the program's hints'
  names, which `Plan::new` copied into the streams: producer `execute_once` past `Plan::new`, by
  `streamNameIn_of_part` (the names' bytes among `K.reads`). -/
  objs : ObjsAt K m.dmem (reg m .rdx) (reg m .rcx) (reg m .r8) x es bl
  live : BlocksLive σ m.dmem bl
  disj : Disjoint ([(reg m .rdi, walkResBytes), (reg m .rdx, memBytes), (reg m .rcx, runBytes),
    (reg m .r8, 24)] ++ bl)
  res : Mapped m.dmem (reg m .rdi) walkResBytes
  objsMapped : Mapped m.dmem (reg m .rdx) memBytes ∧ Mapped m.dmem (reg m .rcx) runBytes ∧
    Mapped m.dmem (reg m .r8) 24
  countsLen : WordAt m.dmem (reg m .rcx + 40#64) 8 plan.prog.size
  /-- The run has the plan's streams, so that the plan's marks and hints' stream numbers
  (`PlanWF.streams`) are in range. -/
  streamsLen : plan.streams.size ≤ x.2.1.streams.size
  /-- `SegRunPre.fpLt`. Producer: `execute_once` past its test `main_frame < MAX_CELLS` (the run starts at
  `fp = main_frame`), and `walk_fp`. -/
  fpLt : x.2.1.fp < ProverAsm.Model.Execute.maxCells
  pos : ∀ b ∈ bl, 0 < b.2
  table : DlogTableAt σ m.dmem tb ∧ TableOffStack m (S + segRunFrame) ∧
    TableBlocksOffStack tb m (S + segRunFrame)
  wOk : ∀ p, WalkW m bl p → ¬ σ.own p ∧ ¬ scratchRet m (S + segRunFrame) p ∧ ¬ K.reads p ∧
    (∀ b ∈ σ.live, b ∉ bl → ¬ InRange b.1 b.2 p) ∧ ¬ TableMem tb p ∧
    (∀ r ∈ roData, ¬ InRange r.1 r.2 p) ∧ (∀ l ∈ lookupLabels, ¬ InRange (addrOf l) 16 p) ∧
    ¬ InRange (addrOf Field.Inv.frobLabel) 6144 p ∧ ¬ InRange (addrOf vtableLabel + 32#64) 8 p
  wGot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ WalkW m bl (gotAddr l + BitVec.ofNat 64 i)
  noPrint : plan.NoPrint
  marks : ∀ pc l st, plan.lists pc = some l → l.mark = some st →
    ProverAsm.Model.Segments.mayBeLoop (ProverAsm.Model.Segments.streamLen x st) = true
  pool : E.Ok σ m threads
  poolReads : ∀ p, E.reads σ m p → ¬ WalkW m bl p ∧ ¬ scratchRet m (S + segRunFrame) p
  poolNeeds : ∀ b ∈ bl, ¬ E.needs σ m b
  /-- `SegRunPre.poolOff`'s second half. Producer: `execute_once`, whose precondition keeps `TABLE` off the dispatches'
  bytes and the plan and the shared reads in blocks or data none of the pool's. -/
  poolOff : ∀ p, E.writes σ m p → ¬ K.reads p ∧ ¬ InRange (reg m .rsi) 8 p ∧ ¬ TableMem tb p
  /-- `SegRunPre.vtVars`. Producer: the image's layout, read-only data off writable data. -/
  vtVars : ∀ i < 8, ¬ PoolVars σ (addrOf SegRun.segWorkerVt + BitVec.ofNat 64 (vtableCall + i))
  /-- `SegRunPre.tabReads`. Producer: `execute_once`, whose precondition keeps `TABLE` off the pool's bytes. -/
  tabReads : ∀ p, E.reads σ m p → ¬ TableMem tb p
  stackLive : StackOffLive σ (rspOf m - BitVec.ofNat 64 (S + segRunFrame)) (S + segRunFrame + 8)
  /-- `SegRunPre.planHead`: the plan's first word data memory, neither the runtime's nor the
  objects' blocks', off the call's stack. Producer: `segments::run`'s caller (`execute_once`). -/
  planHead : ∀ p, InRange (reg m .rsi) 8 p → ¬ σ.own p ∧ ¬ InRegions bl p ∧ (m.dmem.get? p).isSome ∧
    ¬ scratchRet m (S + segRunFrame) p

/-- **The producer of `segments::run`'s precondition**: the image's data in the call's memory
(`SegRunImage`), where they lie (`SegRunPlaced`) and the caller's state (`SegRunCaller`). -/
theorem SegRunPre.of_image [Host] {K E rt S σ plan prog threads x es bl tb m}
    (hI : SegRunImage m.dmem) (hP : SegRunPlaced K E S σ bl tb m)
    (hC : SegRunCaller K E rt S σ plan prog threads x es bl tb m) :
    SegRunPre K E rt S σ plan prog threads x es bl tb m where
  rt := hC.rt
  df := hC.df
  align := hC.align
  shared := hC.shared
  planWF := hC.planWF
  ins := hC.ins
  readsOk := hC.readsOk
  readsGot := hC.readsGot
  counts := hC.counts
  cnts := hC.cnts
  empty := hC.empty
  emptyLive := hC.emptyLive
  objs := hC.objs
  live := hC.live
  disj := hC.disj
  res := hC.res
  jt := hI.jt
  wconsts := hI.wconsts
  roTable := hP.roTable
  constsTable := hP.constsTable
  ro := hP.ro
  objsMapped := hC.objsMapped
  countsLen := hC.countsLen
  streamsLen := hC.streamsLen
  fpLt := hC.fpLt
  pos := hC.pos
  consts := ⟨⟨fun l hl ↦ ⟨(hI.lookups l hl).1, (hI.lookups l hl).2, hP.lookups l hl⟩, ⟨hI.frob, hP.errno⟩,
    hP.frob⟩, hI.vtable, hP.vtable, hI.constsOffTable⟩
  table := hC.table
  wOk p hw :=
    let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hC.wOk p hw
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, fun r hr hin ↦
      (hP.pools.byte ⟨r, hr, hin⟩).2.2.2.1 hw⟩
  wGot := hC.wGot
  errConsts := ⟨⟨hI.errBytes, hP.errArea⟩, hP.errTable, hP.errApart⟩
  roReads := hP.roReads
  noPrint := hC.noPrint
  marks := hC.marks
  pool := hC.pool
  poolReads := hC.poolReads
  poolNeeds := hC.poolNeeds
  poolOff := ⟨hP.poolRo, hC.poolOff⟩
  vtVars := hC.vtVars
  tabReads := hC.tabReads
  stackLive := hC.stackLive
  planHead := hC.planHead
  runRo := ⟨fun t ht ↦ ⟨hI.runRo t ht, hP.runRoBuf t ht⟩, hP.runRoOwn, hP.runRoApart⟩
  segRo := ⟨hI.segRo, hP.segRo, hI.groupPool⟩
  segPools := ⟨hI.segPools, hP.pools⟩

end

end ProverX64V3Clmul.Execute.ExecOnce
