module

public import ProverAsm.Contract.Prove.DispatchShared
public import ProverX64V3Clmul.Execute.ExecOnce.ImageOnce
public import ProverX64V3Clmul.Execute.ExecOnce.OnceEnd
import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MergePlaced
import ProverAsm.Heavy

/-!
# `execute_once` in `cpu::prove`'s run, to the interpreter's call (x86-64)

- `EndAt.mono`: `EndAt` for a smaller set of write sets;
- **`seed_closed`**: `seed_end` for a call of `execute_once` in the run of `cpu::prove`, from the premises of `once_closed_in`. At the call of `segments::run` its precondition
  holds with the pool's environment for the memory that the dispatches may write by the entry's state (`DispatchWr`), whatever the pool `P` that memory shows there.

The premises that `once_closed_in` does not have: `hel`, the witness's own blocks are live and hold no shared byte; `hcap`, the lanes' `Vec` has no buffer; `hTa`,
`isa::g_pow`'s `TABLES` are built. The stops are those of `once_closed_in` but for a segments' claim, which is past this call,
and a claim of the plan stops only at a failed allocation (`hca`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverAsm.Statement.TranscriptTier (Region VecHdrAt InRegions)
open ProverAsm.Model.Execute (Plan WalkState planNew maxCells)
open ProverAsm.Model.End (HeapBlock shimRepr_name elemsBlocks)
open ProverAsm.Model.End.Repr (shimRepr shimRepr_laws)
open ProverX64V3Clmul.DispKit (SetupStops)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

variable [Host] {rt : Runtime} {tb : BitVec 64} {off S0 S : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {ρ : Nat} {σ0 : RtState}
  {H0 : BitVec 64 → Prop} {m0 : MachineData}

/-- `EndAt` for a smaller set of write sets. -/
theorem EndAt.mono {c : Call} {plan : Plan} {pr : LeanVM.Semantics.LeanIsaProgram} {s : WalkState ProverAsm.Model.Hints.GPow} {W W' : BitVec 64 → Prop}
    {D : (BitVec 64 → Prop) → List Region → Prop} {T k ke ks : Nat} {seg : Bool} {r : RtState} {t : Option Hints.GPowHdr} {st : MachineState}
    (h : EndAt rt c plan pr s W D S T k ke ks seg r t st) (hW : ∀ q, W' q → W q) : EndAt rt c plan pr s W' D S T k ke ks seg r t st := by
  obtain ⟨h1, h2, pb, bl, h3, h4⟩ := h
  refine ⟨h1, h2, pb, bl, h3, ?_⟩
  cases seg with
  | true => exact ⟨h4.1, h4.2.1, fun V hV ↦ h4.2.2.1 V fun q hq ↦ hW q (hV q hq), h4.2.2.2⟩
  | false => exact h4

/-- **From a call of `execute_once` in the run of `cpu::prove` from `m0` to the interpreter's call**, or a stop. `hs`, `loaded`: the start of the run and the executor's image there;
`hRC`: the runtime's contracts at the C library's stack `Sl` and the workers' `Sw`; `h1` to `h3`: the stack, with `Sc` a claim's; `P`: the pool that memory shows at the call. -/
theorem seed_closed {Sl Sw Sc k ks ke : Nat} {seg : Bool} {Stp Cs : MachineState → Prop} (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks)
    (hke : Placed ExecuteMem.code ke) (hcode : OnceCode)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hmf : program.decoded.mainFrame < maxCells)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hcs : ∀ st, Cs st → Stp st) (hca : ∀ st, AllocAbort st → Cs st) (hst : StopsOk Cs) (hset : SetupStops Stp (rt.withBudget Sl) tb off)
    {σ : RtState} {H : BitVec 64 → Prop} {bl : List HeapBlock} {m : MachineData} {P : PoolSt}
    (h : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 shimRepr (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H
      x program bl seg m)
    (hel : ∀ b ∈ elemsBlocks m.dmem (reg m .rdx) 0 program.decoded.witness.length, b ∈ σ.live ∧ ¬ Meets H b) (hcap : VecHdrAt m.dmem (reg m .r9) ⟨0, 8⟩ 0)
    (hTa : ProverAsm.Runtime.WordAt m.dmem (addrOf gPowTablesLabel + 48#64) 4 0) (hP : P.At σ tb (tb + addrOf workerIdDtpoffLabel) off m.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ (T : Nat) (r : RtState) (t : Option Hints.GPowHdr),
      (GPowTablesAt r st.data.dmem ∧ ProverAsm.Runtime.WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧
        ∀ q, InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m.dmem) q → st.data.dmem.get? q = m.dmem.get? q) ∧
      EndAt (rt.withBudget Sl) (callOf (rt.withBudget Sl) (S + segRunFrame) σ program m) (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
        x.prog (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)
        (DispatchWr σ tb P m.dmem T)
        (fun R bl ↦ CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 (EntryWr tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 m.dmem σ H m (· ∈ onceBuf m)) S T r t st.data R bl ∧ TightAt R (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data)
        S T k ke ks seg r t st) ⟨m, Host.addrOf k⟩ := by
  have hR := hRC.withBudget
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e3 : segRunFrame = 5136 := rfl
  have e4 : drainFrame = 128 := rfl
  have e5 : (rt.withBudget Sl).budget = Sl := rfl
  have e6 : onceCallRoom = 1584 := rfl
  obtain ⟨-, -, -, -, -, hbc, -, -, -, -, -, -, -, -, -, -, topo, pool, -⟩ := id hR.1
  have drain := hR.2.1 (Sc + SegRun.workerFrame) (by omega) h2
  have lone := ProverX64V3Clmul.Execute.loneLib_of_contracts hRC hdk.bcmp
  have hl := loaded.image
  have hroom : (rt.withBudget Sl).budget + onceCallRoom ≤ S + segRunFrame := by omega
  have roomS : Sl ≤ Sl ∧ Sl + 8 ≤ S + segRunFrame := by omega
  have roomD : Sc + SegRun.workerFrame + drainFrame ≤ S + segRunFrame := by omega
  obtain ⟨hI, hX⟩ := call_image hs hl h
  -- `TABLES` are kept from this call on
  have h : ExecuteOncePre (onceVocab tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 m.dmem).whole (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 shimRepr
      (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H x program bl seg m := { h with shared := ⟨tabled_start h.shared.1.1, h.shared.2⟩ }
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
  refine (seed_end hpl hke hks h hsp hv hl.once hl.loop hl.seg shimRepr_laws hlive hvec hcap
    (fun b hb ↦ mem_view.2 ⟨(hel b hb).1, fun hm ↦ (hel b hb).2 ((heldMem_held h.rt.2.2.1 (hel b hb).1).1 hm)⟩) hmf hnm hTa hset hcs hst
    ⟨s1, s2, s3, s4, s5, roomS, roomS, topo, pool, ⟨hdk.withBudget.topology, hdk.withBudget.pool⟩, roomD, by omega, drain, lone, once_claim hcode (by omega) hca⟩ hX
    (fun q hq ↦ own_image hs.image.loader.scratch hq) hI (once_format hcode lone hroom) (once_errNew hcode lone hroom) (lone.tls.up (by omega))
    (once_lib hcode lone hdk.bcmp hroom) hl.errno
    (fun w _ h2 ↦ envLookup_call henv (entry_of_shared h2 hsp hv hl.once shimRepr_laws shimRepr_name).1 h2 hs.image hl.fixed loaded.key)
    (fun q hq hf ↦ hl.fixed q hf (h.run.2 q (.inr ⟨(reg m .r9, 24), by simp [onceWr], hq⟩)))).mono fun st a ↦ a.imp_right fun ⟨T, r, t, ht, he⟩ ↦
      ⟨T, r, t, ht, he.mono fun q hq ↦ h.held q (.inl (dispatchWr_shared hs.image.loader.scratch h.shared.1.1 hP hq))⟩

end

#guard_axioms EndAt.mono
#guard_axioms seed_closed

end ProverX64V3Clmul.Execute.ExecOnce
