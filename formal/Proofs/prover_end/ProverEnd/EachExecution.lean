module

public import ProverEnd.AnyCallRefusedOnLoaded
public import ProverX64V3Clmul.Execute.ExecOnce.EachCall
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks

/-!
# Where each execution of a call of Prove stands (x86-64)

**`prove_each_execution_on_loaded`**: a process loaded a file that passes two checks, and calls `leanvm_prover_prove` with any valid input and a rate below `2 ^ 32`. One modeled execution `e` of this call is given (`Trace e`: from a state that can step, the next state
is one of its next states). Then `e` has a place `n` with one of these:

- `CallStands.returned`, `CallStands.refused`: Prove has returned to its caller with an error that the statement allows, and a later call is legal if the caller does its part (`ErrorBack`, `EarlyBack`);
- `CallStands.commit`: the statement's executor halts, `e n` is at the commitment's entry (2658) with all that the commitment gets, and the states `e 0`, .., `e n` have all steps of the run in their order (`Met`, `CallBuilt`);
- `CallStands.stopped`, `CallStands.segment`: `e` is at a listed stop: a failed allocation, a stop inside a setup or in `layout_of`, or an entry where `segments::run` can stop. The call that such a stop is inside is one of a possible run;
- `StartRefusedAt`: the system refused random bytes: `e` made the request, had its return with the failure, and is at the stop, in this order;
- `StartEndlessAt`: after each place `e` makes one more request for random bytes whose result asks for the same call again. It does not say that these are requests of this call: it can hold for an execution that has returned from it and calls again on the same stack;
- `StartBlockedAt`: `e` made a request for random bytes, and no later place is a return of it.

`prove_each_execution_on_loaded_first`: for the first call of a process. `prove_each_execution_of_call`, `prove_each_execution`: from the call as one premise, and from its parts.

**Not said.** That a call returns a proof: nothing is said after 2658. That only one case holds, or that an execution exists. That no earlier state is at the same address: a callee's contract says where the call ends, and not which addresses it runs through. A stop inside a setup, in `layout_of` or inside `segments::run` names its call by a possible run of the machine to that state. `StartEndlessAt` does not say that the requests are of this call: it can hold for an execution that has returned from it and calls again on the same stack.

**Open.** No theorem gives these premises for a real process: the runtime's contracts (`RuntimeContracts`, with `drain` and the setups of `TOPOLOGY` and `POOL`), `DfKept`, `HrkCallsOn` (what holds where a request for random bytes returns), the loader's rule, the two bounds on the stacks, and the
caller's part. The two checks are not shown to pass for a linked file.
-/

namespace ProverEnd

open NativeRustcX64 NativeRustcX64.BinaryBridge LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.X64 ProverAsm.Statement.Commit.X64
open NativeRustc.ElfWitness (FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open NativeRustcX64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverAsm.Runtime.Hrk
open ProverX64V3Clmul.DispKit (Trace)
open ProverX64V3Clmul.Shim.StartK (StartRefusedAt StartEndlessAt StartBlockedAt)

-- a witness in the imports has a concrete `Host`; these theorems are for every host
set_option linter.concreteInstances false

public section

section
variable [Host] {e : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **Where each execution of a call of Prove stands**, for any valid input. -/
theorem prove_each_execution {V : Hrk.Seen} {eno : BitVec 64}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : DfKept) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    -- The random bytes: the contracts of the five functions that ask for them, in the place of a contract of `start`. They allow a refusal, and they say nothing of how often a result may ask for the same call again, nor of whether a request returns.
    (hL : HrkCallsOn e b.rt b.rt.budget eno V)
    -- The 16 bytes of the constant `.LCPI1124_0` at the entry. A checked and loaded file has them (`pathMask_of_loaded`, `pathMask_of_check`). `hT0`: `TABLES` is not at address 0.
    (hmask : PathMaskAt b.m0.dmem)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- `e` is one execution from Prove's entry.
    (ht : Trace e) (h0 : e 0 = ⟨b.m0, Host.addrOf b.k⟩) :
    ∃ n, CallStands Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x e n ∨ StartRefusedAt b V eno e n ∨ StartEndlessAt b eno e n ∨ StartBlockedAt b e n := by
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibrary_of_stacks hRC hdk hS hSw
  exact prove_call_stands (Block := Unit) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hrate ht h0 (startOnTrace_calls hl B hT0 ht hL I.image hmask) fun _ hx ↦ ⟨replayFactsOf hx, replayParts_of_execute hx _⟩

end

section
variable [Host] {e : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {V : Seen} {eno : BitVec 64}

/-- **The same for a call as one premise** (`CallOnFile`). -/
theorem prove_each_execution_of_call (W : RunPlaces b.k cd k ks ke) (F : CallOnFile b x R tb cell off M t) (hmask : PathMaskAt b.m0.dmem)
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : DfKept) (hge : GetenvDbgProfSpec b.rt b.rt.budget) (hL : HrkCallsOn e b.rt b.rt.budget eno V)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    (ht : Trace e) (h0 : e 0 = ⟨b.m0, Host.addrOf b.k⟩) :
    ∃ n, CallStands Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x e n ∨ StartRefusedAt b V eno e n ∨ StartEndlessAt b eno e n ∨ StartBlockedAt b e n := by
  obtain ⟨_, _, _, _, _, E⟩ := F.secs
  exact prove_each_execution (hl := F.list) (hm := F.more) (hp := W.prove) (hcd := W.execution) (hpl := W.once) (hks := W.segments) (hke := W.walk) (L := F.link) (E := E) (hlk := F.exec) (hxo := F.objects) (hT0 := F.tables)
    (hmask := hmask) (hRC := hRC) (hdk := hdk) (hge := hge) (hL := hL) (hS := hS) (hSw := hSw) (I := F.legal) (hMx := F.apart) (hv := hv) (hrate := hrate) (ht := ht) (h0 := h0)

end

/-- **Where each execution of a call of Prove stands, in a process that loaded a checked file.** -/
theorem prove_each_execution_on_loaded {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file. `hmask`: the value of the path's constant.
    (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) (hmask : pathMaskFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr}
      {V : Seen} {eno : BitVec 64} {e : Nat → MachineState}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      -- The process and the call. `hMx`: the memory of an earlier call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_C : CallRest b x R tb cell off M t)
      (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
      -- The library's contracts and the stacks. `hL`: the five functions that ask for random bytes. They may refuse, ask again for ever, or have no return.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : DfKept) (_hge : GetenvDbgProfSpec b.rt b.rt.budget) (_hL : HrkCallsOn e b.rt b.rt.budget eno V)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The input.
      (_hv : ProverAsm.Statement.ValidInput x) (_hrate : x.rho < 2 ^ 32)
      -- `e` is one execution from Prove's entry.
      (_ht : Trace e) (_h0 : e 0 = ⟨b.m0, Host.addrOf b.k⟩),
      ∃ n, CallStands Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x e n ∨ StartRefusedAt b V eno e n ∨ StartEndlessAt b eno e n ∨ StartBlockedAt b e n := by
  let : Host := mkX64HostExt spec lay X hX
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb cell off Sw M t V eno e hk hld P C hMx hRC hdk hge hL hS hSw hv hrate ht h0
  exact prove_each_execution_of_call (hk ▸ hW) (callOnFile_of_loaded hX hok hld P C hMx) (pathMask_of_file hX hmask hld) hRC hdk hge hL hS hSw hv hrate ht h0

/-- **The same for the first call of a process.** -/
theorem prove_each_execution_on_loaded_first {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file. `hmask`: the value of the path's constant.
    (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) (hmask : pathMaskFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb : BitVec 64} {off Sw : Nat}
      {V : Seen} {eno : BitVec 64} {e : Nat → MachineState}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      -- The process at its first call, and the call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_hF : FirstState proveImageAll tb b.m0.dmem)
      (_hP : ProcessStart b.σ₀ tb off b.m0.dmem) (_I : ProveInput b x R)
      -- The library's contracts and the stacks. `hL`: the five functions that ask for random bytes. They may refuse, ask again for ever, or have no return.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (_hdk : DfKept) (_hge : GetenvDbgProfSpec b.rt b.rt.budget) (_hL : HrkCallsOn e b.rt b.rt.budget eno V)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The input.
      (_hv : ProverAsm.Statement.ValidInput x) (_hrate : x.rho < 2 ^ 32)
      -- `e` is one execution from Prove's entry.
      (_ht : Trace e) (_h0 : e 0 = ⟨b.m0, Host.addrOf b.k⟩),
      ∃ n, CallStands Unit b tb off cd (b.rt.budget + 5896) k ks ke (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none x e n ∨ StartRefusedAt b V eno e n ∨ StartEndlessAt b eno e n ∨ StartBlockedAt b e n := by
  let : Host := mkX64HostExt spec lay X hX
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb off Sw V eno e hk hld P hF hP I hRC hdk hge hL hS hSw hv hrate ht h0
  exact prove_each_execution_of_call (hk ▸ hW) (callOnFile_first hX hok (hk ▸ hW.prove) hld P hF hP I) (pathMask_of_file hX hmask hld) hRC hdk hge hL hS hSw hv hrate ht h0

end

#guard_axioms prove_each_execution
#guard_axioms prove_each_execution_of_call
#guard_axioms prove_each_execution_on_loaded
#guard_axioms prove_each_execution_on_loaded_first

end ProverEnd
