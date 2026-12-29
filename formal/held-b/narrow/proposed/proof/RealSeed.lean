import ProverX64V3Clmul.Execute.Wave0.OnePass
import ProverX64V3Clmul.Execute.ExecOnce.OnceClosed
import ProverX64V3Clmul.Execute.Wave0.EventsKit
import ProverAsm.Model.End.WitnessName

/-!
# From the real entry of `execute_once` to `segments::run`, and through one pass with a dispatch (x86-64)

- `seed_in`: from an entry of `execute_once` in the published run's call of `cpu::prove` to the call of `segments::run`, which is a call with its own write set (`OwnCall`), at the seed;
- `real_seed`: the same with `once_closed`'s premises: the contracts, the placed code, the loaded image, the start of `cpu::prove`'s call;
- `real_pass`: with a first pass that dispatches, on to `finish`'s entry (3625).

`seed_in` has no case on the pool: `Plan::new` may have set it up on the way (E41). All other passes, and the return: `once_closed`.
-/

namespace Wave0.Execution

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (Input SliceAt AtAllocFailure OutputWritten)
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt InRegions)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (Plan Mem Run WalkState ExecError maxCells planNew walk)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs segMachine execDriver mergeAll reach prep Walk
  segmentCount parLo)
open ProverAsm.Model.Trace (Emit)
open LeanVM.Semantics (KeccakState)
open ProverX64V3Clmul
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.DispKit (ColdStop)
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top

open ProverAsm.Model.Segments (SizesBy)
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (ValidInput)
open ProverAsm.Model.End (HeapBlock shimRepr_name)
open ProverAsm.Model.End.Repr (shimRepr_laws)
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop)
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld)

/-- **The call of `segments::run` at the seed** of `program`'s run: its arguments are `execute_once`'s, its state is `seedOf`'s, and it is a call with its own write set. -/
structure SeededCall [Host] (rt : Runtime) (S ks : Nat) (tls cell : BitVec 64) (off Sd : Nat) (x : Input) (program : ProverAsm.Model.Shim.Program) (c : SegRun.Top.Ctx) : Prop where
  k : c.k = ks
  rt : c.rt = rt
  S : c.S = S
  tls : c.σ0.tls 0 = tls
  kit : c.K.Held = EventsAt
  kitS : ∀ q, c.KSreads q → c.K.reads q
  plan : c.plan = planOf program
  prog : c.prog = x.prog
  seed : c.x0 = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1
  emits : c.es0 = []
  header : NoWrap c.pl 48
  own : OwnCall c cell off Sd

/-- **At the interpreter's call**: with segments, the seeded call of `segments::run` (return address 1230); without, `walk::<Mem>`'s precondition for the whole run (1250). -/
def SeedReached [Host] (rt : Runtime) (S k ks ke : Nat) (tls cell : BitVec 64) (off Sd : Nat) (x : Input) (program : ProverAsm.Model.Shim.Program) (seg : Bool)
    (st : MachineState) : Prop :=
  if seg then retOf st.data = Host.addrOf (k + 1230) ∧ ∃ c, SeededCall rt S ks tls cell off Sd x program c ∧ st = ⟨c.m0, Host.addrOf c.k⟩
  else st.pc = Host.addrOf ke ∧ retOf st.data = Host.addrOf (k + 1250) ∧ ∃ (R : BitVec 64 → Prop) (σ : RtState) (bl : List Region) (tb : Option GPowHdr),
    WalkMem.WalkMemPre (fixedKit R rowsHeld) rt (S + 2448) σ (planOf program) x.prog
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) [] .never bl tb st.data

section
variable [Host] {rt : Runtime} {tb : BitVec 64} {off S0 S : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {ρ : Nat}
  {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData}

/-- **From an entry of `execute_once` to the interpreter's call**, whatever the pool. The premises are `ExecOnce.once_in`'s, but for the contracts of the two interpreters. -/
theorem seed_in {k ks ke St Sp Sd Sc : Nat} {seg : Bool} {Stp : MachineState → Prop} (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks)
    (hke : Placed ExecuteMem.code ke)
    (hs : PublishStart rt tb off S0 x program bl0 ρ σ0 H0 m0) (hl : OnceImage (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hmf : program.decoded.mainFrame < maxCells)
    (hStp : ∀ st, ProverX64V3Clmul.DispKit.ColdStop st → Stp st) (hst : StopsOk Stp)
    (roomT : St + 8 ≤ S + segRunFrame) (roomP : Sp + 8 ≤ S + segRunFrame) (topo : TopologyInitSpec rt St tb) (pool : PoolInitSpec rt Sp tb off)
    (roomD : Sd + drainFrame ≤ S + segRunFrame) (roomC : rt.budget + 656 ≤ Sd) (drain : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) off)
    (lone : LoneLib rt tb) (hbc : BcmpSpec rt.budget) (hcode : OnceCode) (hroom : rt.budget + onceCallRoom ≤ S + segRunFrame)
    (henv : EnvLookupSite rt (S + segRunFrame) off) (hkey : KeyConst (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0) (hdk : DfKept)
    (hSd : Sc + drainFrame + 232 ≤ S + WalkMem.walkFrame) {σ : RtState} {H : BitVec 64 → Prop} {bl : List HeapBlock} {m : MachineData}
    (h : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 shimRepr rt (S + segRunFrame + frameSize) σ H x program bl
      seg m) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ SeedReached rt S k ks ke tb (tb + addrOf workerIdDtpoffLabel) off Sc x program seg st)
      ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hI, hX⟩ := call_image hs hl h
  -- a live block has no byte of the call's stack and of the lanes' `Vec`
  have live : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m (S + segRunFrame + frameSize) q ∨ InRange (reg m .r9) 24 q) := fun b hb q hq hx ↦
    h.notSrc q hx (h.run.1.live b hb q hq)
  have hlive := stackOff_of_bytes h.rt fun q hq b hb hx ↦ live b hb q hx (.inl hq)
  have hvec : ∀ b ∈ σ.live, Apart b.1 b.2 (reg m .r9) 24 := fun b hb ↦ by
    obtain ⟨-, hn, -, -, hb0, -⟩ := h.rt.2.2.1.2.2 b hb
    exact Fragment.apart_of_disjoint hb0 (by decide) hn (h.objs (reg m .r9, 24) (by simp [onceWr])).2.1 fun q hq hs ↦ live b hb q hq (.inr hs)
  obtain ⟨s1, s2, s3, s4, s5⟩ := hl.site _ _ _ _ _ _ _ _ _ _ (h.preVocab hX) hI
  have hnm : (program.decoded.witness.map (·.1)).Nodup := by
    obtain ⟨-, -, hwit, -⟩ := hsp.context hv
    rw [hwit]
    exact hv.2.2.2.2
  -- the witness's columns are in the blocks that hold it
  obtain ⟨-, wbl, hw, hwb⟩ := (h.hist (whole_stable _)).inputs
  have hwl : ∀ b ∈ wbl, b ∈ (view σ (HeldMem σ H) fun _ ↦ False).live ∧ b ∉ onceBuf m := fun b hb ↦ by
    obtain ⟨q1, q2, q3⟩ := hwb b hb
    have h0 := (h.rt.2.2.1.2.2 b q1).2.2.2.2.1
    exact ⟨mem_view.mpr ⟨q1, q2⟩, fun hx ↦ (q3 0 h0).2 ⟨b, List.mem_append_right _ hx, inRange_offset h0⟩⟩
  have hws : ∀ V w, (∀ q, ¬ HeldMem σ H q → w.get? q = m.dmem.get? q) → WitSrc wbl w program.decoded.witness
      (witWe (onceCall V rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })) := fun V w keep ↦
    witSrc_in (c := onceCall V rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }) (fun b hb ↦ (h.rt.2.2.1.2.2 b (hwb b hb).1).2.2.2.2.2)
      fun d' hd' ↦ hw d' fun b hb i hi ↦ (hd' b hb i hi).trans (keep _ fun hx ↦ (hwb b hb).2.1 ⟨_, hx, inRange_offset hi⟩)
  refine (seed_run hpl h hsp hv hl.once hl.loop hl.seg shimRepr_laws hlive hvec hwl hws hmf hnm hStp hst
    ⟨s1, s2, s3, s4, s5, roomT, roomP, topo, pool, roomD, by omega, drain, lone, once_claim hcode roomC fun st h ↦ hStp st (.inl h)⟩ hX (fun q hq ↦ own_image hs.image.loader.scratch hq) hI
    (once_format hcode lone hroom) (once_errNew hcode lone hroom) (lone.tls.up (by omega)) (once_lib hcode lone hbc hdk hroom) hl.errno
    (fun w _ h2 ↦ envLookup_call henv (entry_of_shared h2 hsp hv hl.once shimRepr_laws shimRepr_name).1 h2 hs.image hl.fixed hkey)
    (fun q hq hf ↦ hl.fixed q hf (h.run.2 q (.inr ⟨(reg m .r9, 24), by simp [onceWr], hq⟩)))).mono fun st a ↦ a.imp_right fun ⟨w, T, r, t, Hq, _, _, _, _, h2, _, _, hc⟩ ↦ ?_
  cases seg with
  | false =>
    obtain ⟨d0, pb, bl1, -, -, -, ⟨hpc, hret⟩, -, hpre⟩ := hc
    exact ⟨hpc.trans (hke.label (j := 0) rfl), hret, _, _, _, _, hpre⟩
  | true =>
  obtain ⟨d0, pb, bl1, -, -, ⟨hk, hvk, g, P, st0, B0, F, rest, n1, n2, n3, hA, hm, hd, hrt, -⟩, ⟨hpc, hret⟩, hpre, hsh⟩ := hc
  have he := (entry_of_shared h2 hsp hv hl.once shimRepr_laws shimRepr_name).1
  have hnwp : NoWrap (reg st.data .rsi) 48 := by
    rw [hd.rsi]
    exact (he.ok.frame_clean.sub (show 600 + 48 ≤ frameSize + 8 by decide) (by decide)).1
  obtain ⟨c, ⟨e1, e2, e3, e4, -, e6, e7, -, e9, e10, -, -, e13, e14⟩, ht, hO⟩ := ownCall_of_share (k := ks) hsh hpre (fun q hq ↦ entryWr_heap h hq) hSd
  refine ⟨hret, c, ⟨e14, e3, e4, ht, by rw [e1]; exact Wave0.EventsKit.held_events, fun q hq ↦ by rw [e1]; rw [e2] at hq; exact hq, e6, e7, e9, e10, ?_, hO⟩, ?_⟩
  · show NoWrap (reg c.m0 .rsi) 48
    rw [e13]
    exact hnwp
  · rw [e13, e14, ← show Kraken.label! segRunLabel = Host.addrOf ks from hks.label (j := 0) rfl, ← hpc]

/-- **The seed at the real caller**: `seed_in` with `once_closed`'s premises. `Sc`: a claim's stack; `h1` is S3. -/
theorem real_seed {Stp : MachineState → Prop} {Sl Sw Sc k ks ke : Nat} {seg : Bool} (hpl : Placed ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks)
    (hke : Placed ExecuteMem.code ke) (hcode : OnceCode)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hmf : program.decoded.mainFrame < maxCells)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hStp : ∀ st, DispKit.ColdStop st → Stp st) (hst : StopsOk Stp) {σ : RtState} {H : BitVec 64 → Prop} {bl : List HeapBlock} {m : MachineData}
    (h : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 shimRepr (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H
      x program bl seg m) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ SeedReached (rt.withBudget Sl) S k ks ke tb (tb + addrOf workerIdDtpoffLabel) off (Sc + SegRun.workerFrame) x program
      seg st) ⟨m, Host.addrOf k⟩ := by
  have hR := hRC.withBudget
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e3 : segRunFrame = 5136 := rfl
  have e4 : drainFrame = 128 := rfl
  have e5 : (rt.withBudget Sl).budget = Sl := rfl
  have e6 : onceCallRoom = 1584 := rfl
  obtain ⟨-, -, -, -, -, hbc, -, -, -, -, -, -, -, -, -, -, topo, pool, -⟩ := id hR.1
  exact seed_in hpl hps hke hs loaded.image hsp hv hmf hStp hst (by omega) (by omega) topo pool (by omega) (by omega) (hR.2.1 (Sc + SegRun.workerFrame) (by omega) h2)
    (ProverX64V3Clmul.Execute.loneLib_of_contracts hRC hdk) hbc hcode (by omega) henv loaded.key hdk h3 h

/-- **The real caller, from `execute_once`'s entry through a first pass that dispatches, to `finish`'s entry (3625).** The way ends at a stop, or at the call `c` of `segments::run`; from there, for each
model of the first pass (the walk, the prediction, the segments' runs, the merge), at 3625 or at a stop. No case on the pool: retained, new from `Plan::new` (E41), or set up by this dispatch. -/
theorem real_pass {fns : List (Kraken.Label × List Directive)} {Stp : MachineState → Prop} {Sl Sw Sc k ks ke kw : Nat} (hpl : Placed ExecuteExecuteOnce.code k)
    (hps : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke) (hpw : Placed ExecuteRunClosure0.code kw) (hcode : OnceCode) (hpin : PinnedCalleePlacement fns workerCode) (hin : extraCode ⊆ fns.map Prod.snd)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hmf : program.decoded.mainFrame < maxCells)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (j1 : ∀ st, JoinStop st → Stp st) (j2 : ∀ st, DispKit.ColdStop st → Stp st) (hst : StopsOk Stp) {z : StackParts} (hz : PartsFit z (S + WalkMem.walkFrame))
    {σ : RtState} {H : BitVec 64 → Prop} {bl : List HeapBlock} {m : MachineData}
    (h : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 shimRepr (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H
      x program bl true m) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ c, SeededCall (rt.withBudget Sl) S ks tb (tb + addrOf workerIdDtpoffLabel) off (Sc + SegRun.workerFrame) x program c ∧
      st = ⟨c.m0, Host.addrOf c.k⟩ ∧ ∀ (t v s' w : WalkState GPow) (p : Prediction Arg) (n : Nat) (gs : List SegOut),
        Walk (execDriver c.plan).toInterp .first c.x0 (.ok (true, t)) → prep (execDriver c.plan) c.threads t (.ready p n v) →
        RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 ((execDriver c.plan).prepare v (reach p n)) (some (s', gs)) →
        mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s' gs = some w →
        Eventually (step1 Host.exe) (fun fin ↦ Stp fin ∨ FinishAt c c.x0 t ((execDriver c.plan).prepare v (reach p n)) p n gs z fin ∨
          ∃ σ1 pn, FinishAt (c.rebase σ1 pn) c.x0 t ((execDriver c.plan).prepare v (reach p n)) p n gs z fin) st) ⟨m, Host.addrOf k⟩ := by
  refine (real_seed (seg := true) hpl hps hke hcode hs loaded hsp hv hmf hRC hdk henv h1 h2 h3 j2 hst h).mono fun st a ↦ a.imp_right fun ⟨_, c, C, est⟩ ↦ ⟨c, C, est, ?_⟩
  intro t v s' w p n gs hw hpr hr hm
  have L : SegRun.Top.Serial.LoopBy c.x0 := by
    rw [C.seed]
    exact SegRun.Top.loopBy_seed
  have hal : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0 := by
    intro q hq
    simp only [runRoData, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact loaded.align (by decide +kernel)
  have htn : NoWrap (addrOf topologyLabel) 20 := by
    have h1 : NoWrap (addrOf topologyLabel) 24 := hs.image.link.noWrap (Obj.region (I := proveImage) (o := .static (topologyLabel, 24)) (by decide +kernel))
    unfold NoWrap at *
    omega
  rw [est]
  exact (first_pass hRC.withBudget (loaded.align (by decide +kernel)) loaded.tableAt hal htn hpin (.of_inventory hin hpin.2) hdk C.own C.rt C.tls (C.k ▸ hps) hpw C.header C.kitS
    (by rw [C.S]; exact ⟨by omega, h2, h3⟩) (by rw [C.S]; exact hz) L.sizes L.counts hw hpr hr hm).mono fun _ h ↦ h.imp_left fun h ↦ h.elim (j1 _) (j2 _)

end

end Wave0.Execution

#guard_axioms Wave0.Execution.seed_in
#guard_axioms Wave0.Execution.real_seed
#guard_axioms Wave0.Execution.real_pass
