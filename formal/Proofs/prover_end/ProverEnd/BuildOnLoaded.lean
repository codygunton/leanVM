module

public import ProverX64V3Clmul.Runtime.DispKit.LibDf
public import ProverEnd.CallOnFile
public import ProverX64V3Clmul.Execute.ExecOnce.ProveBuildFirst
public import ProverX64V3Clmul.Shim.StartK.RandomStateMasked
public import ProverEnd.PathMaskOnFile
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks
import ProverAsm.Heavy

/-!
# The build in one execution of Prove, in a process that loaded a checked file (x86-64)

**`prove_build_on_loaded`**: `prove_build_each` where the code, the linked file and the image come from two checks on a layout and a file and from the loader's rule, as in `prove_run_on_loaded`. One execution from Prove's entry comes to the build's start, and from there to the window at 1856
and to the packet at 2656 and at 2658, for one state of the pool and one witness, with each stop of the build after the cuts that it passed and before the next; or it is at no state at 118 with `BuildStart`, and Prove returned or it is at a listed state (`BuildOrEnd`). `prove_build_of_call`: the same with the
call as one premise (`CallOnFile`).

**`prove_build_on_loaded_on`**, **`prove_build_of_call_on`**: the same by `prove_build_first_on`: each place at the next cut's address before the one that the theorem names is inside a dispatch of the pool, and so is each place at a wrong address before the build's start or the first end (`FirstOrStartEnd`). With the contracts of the five functions for random bytes on the execution (`HrkCallsOn`) in the place of the random keys. The path's constant is in memory by a third check on the file (`pathMaskFileOk`). They have the three ends of `start` without random bytes (`FirstOrStartEnd`). Two more premises: `LibraryAnswers` and `PassesFront`.

**The premises are those of `prove_run_on_loaded`**; `hmd` asks `eventsFit` for `md = .alloc` only. `LibDf` asks that `bcmp` and the two setups return with the direction flag clear. The random keys: `RandomStateMasked`, for memory with the
path's constant, has no end for a refused request for random bytes, and it is not known that it can hold; `start`'s contract at Prove's call comes from it (`startEnds_of_keys`).

**Not said**: what `prove_build_each` does not say, and that a file passes `proverFileOk`.
-/

namespace ProverEnd

open ProverX64V3Clmul.DispKit (LibDf)
open NativeRustcX64 NativeRustcX64.BinaryBridge LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End (EntryTypes)
open ProverAsm.Model.Orch (Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.DispKit (Trace)
open ProverX64V3Clmul.Shim.StartK (RandomStateMasked startWrites startEnds_of_keys startEnds_of_keys_or)

public section

/-- **`prove_build_each` for a call on a file.**
`LibDf`: `bcmp` and the two setups return with the direction flag clear. An assumption on the process.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_build_of_call [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw cd k ks ke : Nat}
    {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog} {md : SegRun.Top.SegMode} (hmd : md.Ok x.adv)
    (_hrule : CallRule b.m0)
    (W : RunPlaces b.k cd k ks ke) (F : CallOnFile b x R tb cell off M t)
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : LibDf b.rt b.rt.budget tb off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    (hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex)
    {r : Nat → MachineState} (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) : BuildOrEnd md C₀ b tb off cd M t x (replayFactsOf hex) r := by
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC hdk hS hSw
  obtain ⟨_, _, _, _, _, E⟩ := F.secs
  exact prove_build_each hmd F.list F.more W.prove W.execution W.once W.segments W.walk F.link E F.exec F.objects B hge h1 h2 h3 F.legal F.apart hv hρ
    (startEnds_of_keys F.list B F.tables hrk F.legal.image) hex (replayFactsOf hex) (replayParts_of_execute hex _) hr hbase h0

/-- **One execution of Prove in a process that loaded a checked file**, for each call, first or later: the build from its start; or no state at 118 with `BuildStart`, and a return of Prove or a listed state (`BuildOrEnd`).
`LibDf`: `bcmp` and the two setups return with the direction flag clear. An assumption on the process.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_build_on_loaded {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file.
    (hX : lay.structuralOkExt spec X = true) {Lb Rf tp} (hok : proverFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type}
      {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog} {md : SegRun.Top.SegMode} {r : Nat → MachineState}
      -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
      (_hmd : md.Ok x.adv)
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      (_hrule : CallRule b.m0)
      -- The process and the call. `hMx`: the memory of an earlier call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_C : CallRest b x R tb cell off M t)
      (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
      -- The library's contracts and the stacks.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : LibDf b.rt b.rt.budget tb off) (_hge : GetenvDbgProfSpec b.rt b.rt.budget)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The random keys, for memory with the path's constant. There is no end for a refused request for random bytes.
      (_hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
      -- The input, and the statement's executor halts on it.
      (_hv : ProverAsm.Statement.ValidInput x) (_hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex)
      -- `r` is one execution from the entry, which goes on as long as the machine can step.
      (_hr : Trace r) (_hbase : (r 0).data.fsBase = Host.tp) (_h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩), BuildOrEnd md C₀ b tb off cd M t x (replayFactsOf hex) r := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb cell off Sw M t Block C₀ ex md r hmd hk hld hrule P C hMx hRC hdk hge hS hSw hrk hv hρ hex hr hbase h0
  exact prove_build_of_call hmd hrule (hk ▸ hW) (callOnFile_of_loaded hX hok hld P C hMx) hRC hdk hge hS hSw hrk hv hρ hex hr hbase h0

/-- **`prove_build_first_on` for a call on a file.** `LibDf`: only `bcmp` and the two setups return with the direction flag clear.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_build_of_call_on [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw cd k ks ke : Nat}
    {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog} {md : SegRun.Top.SegMode} (hmd : md.Ok x.adv)
    (_hrule : CallRule b.m0)
    (W : RunPlaces b.k cd k ks ke) (F : CallOnFile b x R tb cell off M t)
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : LibDf b.rt b.rt.budget tb off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    (hA : ProverX64V3Clmul.DispKit.LibraryAnswers b.rt b.rt.budget tb)
    (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex)
    {r : Nat → MachineState} (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    {V : Hrk.Seen} {e : BitVec 64} (hL : Hrk.HrkCallsOn r b.rt b.rt.budget e V) (hmask : Hrk.PathMaskAt b.m0.dmem) (hP : PassesFront b cd tb off r e V) :
    FirstOrStartEnd md C₀ b tb off cd Sw M t x (replayFactsOf hex) V e r := by
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC hdk hS hSw
  obtain ⟨_, _, _, _, _, E⟩ := F.secs
  exact prove_build_first_on hmd F.list F.more W.prove W.execution W.once W.segments W.walk F.link E F.exec F.objects F.tables B hge hA h1 h2 h3 F.legal F.apart hv hρ
    hex (replayFactsOf hex) (replayParts_of_execute hex _) hr hbase h0 hL hmask hP

/-- **One execution of Prove in a process that loaded a checked file**, for each call, first or later, where `start`'s random bytes come from the contracts of the single calls that ask for them:
the build from its start; or no state at 118 with `BuildStart`, and a return of Prove, a listed state, or `start` without random bytes (`FirstOrStartEnd`).
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_build_on_loaded_on {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file. `hmask`: the value of the path's constant.
    (hX : lay.structuralOkExt spec X = true) {Lb Rf tp} (hok : proverFileOk spec lay X bs = true) (hmask : pathMaskFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type}
      {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog} {md : SegRun.Top.SegMode} {r : Nat → MachineState}
      -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
      (_hmd : md.Ok x.adv)
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      (_hrule : CallRule b.m0)
      -- The process and the call. `hMx`: the memory of an earlier call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_C : CallRest b x R tb cell off M t)
      (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
      -- The library's contracts and the stacks.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : LibDf b.rt b.rt.budget tb off) (_hge : GetenvDbgProfSpec b.rt b.rt.budget)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The C library's answers.
      (_hA : ProverX64V3Clmul.DispKit.LibraryAnswers b.rt b.rt.budget tb)
      -- The input, and the statement's executor halts on it.
      (_hv : ProverAsm.Statement.ValidInput x) (_hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex)
      -- `r` is one execution from the entry, which goes on as long as the machine can step.
      (_hr : Trace r) (_hbase : (r 0).data.fsBase = Host.tp) (_h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
      -- The five functions for random bytes: what holds if a call returns. Not that it returns, nor that it succeeds.
      {V : Hrk.Seen} {e : BitVec 64} (_hL : Hrk.HrkCallsOn r b.rt b.rt.budget e V)
      -- What is neither the prover's code nor a dispatch passes none of five addresses (`WrongPlace`), nor `drain`'s entry. Of a dispatch nothing is asked but its contract.
      (_hP : PassesFront b cd tb off r e V), FirstOrStartEnd md C₀ b tb off cd Sw M t x (replayFactsOf hex) V e r := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb cell off Sw M t Block C₀ ex md r hmd hk hld hrule P C hMx hRC hdk hge hS hSw hA hv hρ hex hr hbase h0 V e hL hP
  exact prove_build_of_call_on hmd hrule (hk ▸ hW) (callOnFile_of_loaded hX hok hld P C hMx) hRC hdk hge hS hSw hA hv hρ hex hr hbase h0 hL (pathMask_of_file hX hmask hld) hP

end

end ProverEnd

#guard_axioms ProverEnd.prove_build_of_call
#guard_axioms ProverEnd.prove_build_on_loaded
#guard_axioms ProverEnd.prove_build_of_call_on
#guard_axioms ProverEnd.prove_build_on_loaded_on
