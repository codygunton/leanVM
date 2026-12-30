module

public import ProverEnd.EachExecution
public import ProverX64V3Clmul.Execute.ExecOnce.WarmEach
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks

/-!
# A later call of Prove, with the pool set up, on each execution, in a process that loaded a checked file (x86-64)

**`prove_warm_at_on_loaded`**: `prove_warm_at` with the code, the linked file and the image from the checks on a file and from the loader's rule, and with the random bytes from the contracts of the calls that ask for them (`HrkCallsOn`). One execution `e` is given. It has a place where `WarmEnd` holds
of its states, or where the system refused random bytes, or it asks for them again for ever, or a request has no return. No end is listed as a stop inside a setup.

What is open and what is not said is in `prove_warm_at` and in `prove_each_execution_on_loaded`.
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
open ProverX64V3Clmul.Shim.StartK (StartRefusedAt StartEndlessAt StartBlockedAt)
open ProverAsm.Model.End (EntryTypes)
open ProverAsm.Model.Orch (Callees)
open ProverX64V3Clmul.DispKit (Met Trace)

-- a witness in the imports has a concrete `Host`; this theorem is for every host and for every layout
set_option linter.concreteInstances false

public section

/-- **A call of Prove with the pool set up, on each execution, in a process that loaded a checked file.** -/
theorem prove_warm_at_on_loaded {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file. `hmask`: the value of the path's constant.
    (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) (hmask : pathMaskFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ kp cd, (∃ k ks ke, RunPlaces kp cd k ks ke) ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr}
      {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog} {V : Seen} {eno : BitVec 64} {e : Nat → MachineState}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      -- The pool was set up before this call, and no instruction's hints look at more than `2 ^ 30 - 8` cells.
      (_hpool : ¬ PoolUninit b.m0.dmem) (_hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
      -- The process and the call. `hMx`: the memory of an earlier call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_C : CallRest b x R tb cell off M t)
      (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
      -- The library's contracts and the stacks. `hL`: the five functions that ask for random bytes. They may refuse, ask again for ever, or have no return.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : DfKept) (_hge : GetenvDbgProfSpec b.rt b.rt.budget) (_hL : HrkCallsOn e b.rt b.rt.budget eno V)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The input, and the statement's executor halts on it.
      (_hv : ProverAsm.Statement.ValidInput x) (_hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex)
      -- `e` is one execution from Prove's entry.
      (_ht : Trace e) (_h0 : e 0 = ⟨b.m0, Host.addrOf b.k⟩),
      ∃ n, Met e (WarmEnd C₀ b tb off cd M t x (replayFactsOf hex)) n ∨ StartRefusedAt b V eno e n ∨ StartEndlessAt b eno e n ∨ StartBlockedAt b e n := by
  let : Host := mkX64HostExt spec lay X hX
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, ⟨k, ks, ke, hW⟩, ?_⟩
  intro b x R tb cell off Sw M t Block C₀ ex V eno e hk hld hpool hfit P C hMx hRC hdk hge hL hS hSw hv hρ hex ht h0
  have W := hk ▸ hW
  have F := callOnFile_of_loaded hX hok hld P C hMx
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibrary_of_stacks hRC hdk hS hSw
  obtain ⟨_, _, _, _, _, E⟩ := F.secs
  exact prove_warm_at hpool hfit F.list F.more W.prove W.execution W.once W.segments W.walk F.link E F.exec F.objects B hge h1 h2 h3 F.legal F.apart hv hρ hex (replayFactsOf hex) (replayParts_of_execute hex _) ht h0
    (startOnTrace_calls F.list B F.tables ht hL F.legal.image (pathMask_of_file hX hmask hld))

end

#guard_axioms prove_warm_at_on_loaded

end ProverEnd
