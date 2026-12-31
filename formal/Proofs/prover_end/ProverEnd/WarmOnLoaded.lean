module

public import ProverX64V3Clmul.Runtime.DispKit.LibDf
public import ProverEnd.CallOnFile
public import ProverX64V3Clmul.Execute.ExecOnce.ProveWarm
public import ProverX64V3Clmul.Execute.ExecOnce.AllocOnlyOr
public import ProverX64V3Clmul.Shim.StartK.RandomStateMasked
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks

/-!
# A later call of Prove, with the pool set up, in a process that loaded a checked file

**`prove_warm_on_loaded`**: `prove_warm` with the code, the linked file and the image from two checks on a layout and a file and from the loader's rule. No premise is on the replay, or on `start` but `RandomStateSpec`, the contract of the random keys: **it excludes a refused request for random bytes; coverage of a real process is not established.**

The premises that stay, and what is open, are those of `prove_run_on_loaded`, with two more: `POOL` is set up at the call (`_hpool`), and the hints are within the limit (`_hfit`). A process with one thread only never sets `POOL` up, so this
does not speak of it.
-/

namespace ProverEnd

open ProverX64V3Clmul.DispKit (LibDf)
open NativeRustcX64 NativeRustcX64.BinaryBridge LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (EntryTypes)
open ProverAsm.Model.Orch (Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.DispKit (Steps)
open ProverX64V3Clmul.Shim.StartK (RandomStateSpec RandomStateMasked startWrites startSpec_of_library startEnds_masked)

-- a witness in the imports has a concrete `Host`; these theorems are for every host and for every layout
set_option linter.concreteInstances false

public section

/-- **A call of Prove with the pool set up, in a process that loaded a checked file**: it comes to a return with an error of the input, to the end of the build, or to a failed allocation. No end is listed as a stop inside a setup.
`LibDf` stands for `DfKept`: only `bcmp` and the two setups return with the direction flag clear. An assumption on the process. -/
theorem prove_warm_on_loaded_libDf {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file.
    (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ kp cd, (∃ k ks ke, RunPlaces kp cd k ks ke) ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type}
      {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      -- The pool was set up before this call, and no instruction's hints look at more than `2 ^ 30 - 8` cells.
      (_hpool : ¬ PoolUninit b.m0.dmem) (_hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
      -- The process and the call. `hMx`: the memory of an earlier call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_C : CallRest b x R tb cell off M t)
      (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
      -- The library's contracts and the stacks.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : LibDf b.rt b.rt.budget tb off) (_hge : GetenvDbgProfSpec b.rt b.rt.budget)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The random keys.
      (_hrk : RandomStateSpec b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
      -- The input, and the statement's executor halts on it.
      (_hv : ProverAsm.Statement.ValidInput x) (_hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex),
      Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
        WarmEnd C₀ b tb off cd M t x (replayFactsOf hex) (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, ⟨k, ks, ke, hW⟩, ?_⟩
  intro b x R tb cell off Sw M t Block C₀ ex hk hld hpool hfit P C hMx hRC hdk hge hS hSw hrk hv hρ hex
  have W := hk ▸ hW
  have F := callOnFile_of_loaded hX hok hld P C hMx
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC hdk hS hSw
  obtain ⟨_, _, _, _, _, E⟩ := F.secs
  exact prove_warm hpool hfit F.list F.more W.prove W.execution W.once W.segments W.walk F.link E F.exec F.objects B hge h1 h2 h3 F.legal F.apart hv hρ (startSpec_of_library F.list B F.tables hrk) hex
    (replayFactsOf hex) (replayParts_of_execute hex _)

/-- `prove_warm_on_loaded_libDf`, on a host where every step keeps the direction flag. -/
theorem prove_warm_on_loaded {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file.
    (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ kp cd, (∃ k ks ke, RunPlaces kp cd k ks ke) ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type}
      {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      -- The pool was set up before this call, and no instruction's hints look at more than `2 ^ 30 - 8` cells.
      (_hpool : ¬ PoolUninit b.m0.dmem) (_hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
      -- The process and the call. `hMx`: the memory of an earlier call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_C : CallRest b x R tb cell off M t)
      (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
      -- The library's contracts and the stacks.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : DfKept) (_hge : GetenvDbgProfSpec b.rt b.rt.budget)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The random keys.
      (_hrk : RandomStateSpec b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
      -- The input, and the statement's executor halts on it.
      (_hv : ProverAsm.Statement.ValidInput x) (_hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex),
      Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
        WarmEnd C₀ b tb off cd M t x (replayFactsOf hex) (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX
  obtain ⟨kp, cd, hW, H⟩ := prove_warm_on_loaded_libDf hX hok
  refine ⟨kp, cd, hW, ?_⟩
  intro b x R tb cell off Sw M t Block C₀ ex hk hld hpool hfit P C hMx hRC hdk hge hS hSw hrk hv hρ hex
  exact H hk hld hpool hfit P C hMx hRC (.of_contracts hdk hRC) hge hS hSw hrk hv hρ hex

/-- **`prove_warm_on_loaded` with the contract of the random keys for memory with the path's constant** (`RandomStateMasked`). `RandomStateSpec` asks the keys also of memory without it,
where the pinned code panics (`RandomStateFalse.not_randomStateSpec`); `start`'s contract is asked here at Prove's one call (`startEnds_masked`). -/
theorem prove_warm_on_loaded_masked {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file.
    (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ kp cd, (∃ k ks ke, RunPlaces kp cd k ks ke) ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type}
      {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      -- The pool was set up before this call, and no instruction's hints look at more than `2 ^ 30 - 8` cells.
      (_hpool : ¬ PoolUninit b.m0.dmem) (_hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
      -- The process and the call. `hMx`: the memory of an earlier call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_C : CallRest b x R tb cell off M t)
      (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
      -- The library's contracts and the stacks.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : DfKept) (_hge : GetenvDbgProfSpec b.rt b.rt.budget)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The random keys, for memory with the path's constant.
      (_hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
      -- The input, and the statement's executor halts on it.
      (_hv : ProverAsm.Statement.ValidInput x) (_hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex),
      Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
        WarmEnd C₀ b tb off cd M t x (replayFactsOf hex) (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, ⟨k, ks, ke, hW⟩, ?_⟩
  intro b x R tb cell off Sw M t Block C₀ ex hk hld hpool hfit P C hMx hRC hdk hge hS hSw hrk hv hρ hex
  have W := hk ▸ hW
  have F := callOnFile_of_loaded hX hok hld P C hMx
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC (.of_contracts hdk hRC) hS hSw
  obtain ⟨_, _, _, _, _, E⟩ := F.secs
  exact (prove_warm_or (E' := fun _ ↦ False) hpool hfit F.list F.more W.prove W.execution W.once W.segments W.walk F.link E F.exec F.objects B hge h1 h2 h3 F.legal F.apart hv hρ
    (startEnds_masked F.list B F.tables hrk F.legal.image) hex (replayFactsOf hex) (replayParts_of_execute hex _)).mono fun _ ⟨l, hs, h⟩ ↦ ⟨l, hs, h.resolve_right fun ⟨_, _, h⟩ ↦ h⟩

end

#guard_axioms prove_warm_on_loaded_libDf
#guard_axioms prove_warm_on_loaded
#guard_axioms prove_warm_on_loaded_masked

end ProverEnd
