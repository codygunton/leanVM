module

public import ProverX64V3Clmul.Runtime.DispKit.LibDf
public import ProverEnd.CallOnFile
public import ProverX64V3Clmul.Execute.ExecOnce.ProveRun
public import ProverX64V3Clmul.Execute.ExecOnce.ProveRunOr
public import ProverX64V3Clmul.Shim.StartK.RandomStateMasked
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks

/-!
# One call of Prove in a process that loaded a checked file

- `prove_run_of_call`: `prove_run` with the call as one premise (`CallOnFile`), and with no premise on the replay or on `start`.
- **`prove_run_on_loaded`**: the code, the linked file and the image come from two checks on a layout and a file and from the loader's rule. The places of the code are found, not assumed: the call
  starts at Prove's own.
- **`prove_run_on_loaded_first`**: the same at the first call of a process. No memory of an earlier call is named.

**Premises that stay**: the two checks; the loader's rule; the process and the call; the library's contracts, with the direction flag; the two bounds on the stacks; the random keys; and the input, on
which the statement's executor halts.

**Open**, as for `prove_published_on_loaded`: no layout of the linked file is shown to pass `proverFileOk`, and `verifyX64Elf`, a part of it, refuses a layout whose GOT slots are in `X`; the code of `X` is not compared with the file; the run is at load base 0; the premises
contradict each other if `X` has no code at `malloc`; and it is not known that `RandomStateSpec` can hold.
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

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}

/-- **`prove_run` for a call on a file.**
`LibDf` stands for `DfKept`: only `bcmp` and the two setups return with the direction flag clear. An assumption on the process. -/
theorem prove_run_of_call_libDf (W : RunPlaces b.k cd k ks ke) (F : CallOnFile b x R tb cell off M t)
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : LibDf b.rt b.rt.budget tb off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    (hrk : RandomStateSpec b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      RunOut .any AtStop AtStop AtStop LayoutCause C₀ b tb off cd (b.rt.budget + 5896) k ks ke M t x (replayFactsOf hex) (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC hdk hS hSw
  obtain ⟨_, _, _, _, _, E⟩ := F.secs
  exact prove_run F.list F.more W.prove W.execution W.once W.segments W.walk F.link E F.exec F.objects B hge h1 h2 h3 F.legal F.apart hv hρ (startSpec_of_library F.list B F.tables hrk) hex
    (replayFactsOf hex) (replayParts_of_execute hex _)

/-- `prove_run_of_call_libDf`, on a host where every step keeps the direction flag. -/
theorem prove_run_of_call (W : RunPlaces b.k cd k ks ke) (F : CallOnFile b x R tb cell off M t)
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : DfKept) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    (hrk : RandomStateSpec b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      RunOut .any AtStop AtStop AtStop LayoutCause C₀ b tb off cd (b.rt.budget + 5896) k ks ke M t x (replayFactsOf hex) (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_run_of_call_libDf W F hRC (.of_contracts hdk hRC) hge hS hSw hrk hv hρ hex

/-- **`prove_run_of_call` with the contract of the random keys for memory with the path's constant** (`RandomStateMasked`). `RandomStateSpec` asks the keys also of memory without it, where
the pinned code panics (`RandomStateFalse.not_randomStateSpec`); `start`'s contract is asked here at Prove's one call (`startEnds_masked`).
`LibDf` stands for `DfKept`: only `bcmp` and the two setups return with the direction flag clear. An assumption on the process. -/
theorem prove_run_of_call_masked_libDf (W : RunPlaces b.k cd k ks ke) (F : CallOnFile b x R tb cell off M t)
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : LibDf b.rt b.rt.budget tb off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    (hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      RunOut .any AtStop AtStop AtStop LayoutCause C₀ b tb off cd (b.rt.budget + 5896) k ks ke M t x (replayFactsOf hex) (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC hdk hS hSw
  obtain ⟨_, _, _, _, _, E⟩ := F.secs
  exact (prove_run_or (md := .any) (W := AtStop) (Et := AtStop) (Ep := AtStop) (E' := fun _ ↦ False) trivial (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ ↦ .wide) F.list F.more W.prove
    W.execution W.once W.segments W.walk F.link E F.exec F.objects B hge h1 h2 h3 F.legal F.apart hv hρ (startEnds_masked F.list B F.tables hrk F.legal.image) hex (replayFactsOf hex)
    (replayParts_of_execute hex _)).mono fun _ ⟨l, hs, h⟩ ↦ ⟨l, hs, h.resolve_right fun ⟨_, _, h⟩ ↦ h⟩

/-- `prove_run_of_call_masked_libDf`, on a host where every step keeps the direction flag. -/
theorem prove_run_of_call_masked (W : RunPlaces b.k cd k ks ke) (F : CallOnFile b x R tb cell off M t)
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : DfKept) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    (hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      RunOut .any AtStop AtStop AtStop LayoutCause C₀ b tb off cd (b.rt.budget + 5896) k ks ke M t x (replayFactsOf hex) (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_run_of_call_masked_libDf W F hRC (.of_contracts hdk hRC) hge hS hSw hrk hv hρ hex

end

/-- **One call of Prove in a process that loaded a checked file**: `prove_run`'s conclusion, for each call, first or later.
`LibDf` stands for `DfKept`: only `bcmp` and the two setups return with the direction flag clear. An assumption on the process. -/
theorem prove_run_on_loaded_libDf {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file.
    (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type}
      {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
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
        RunOut .any AtStop AtStop AtStop LayoutCause C₀ b tb off cd (b.rt.budget + 5896) k ks ke M t x (replayFactsOf hex) (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb cell off Sw M t Block C₀ ex hk hld P C hMx hRC hdk hge hS hSw hrk hv hρ hex
  exact prove_run_of_call_libDf (hk ▸ hW) (callOnFile_of_loaded hX hok hld P C hMx) hRC hdk hge hS hSw hrk hv hρ hex

/-- `prove_run_on_loaded_libDf`, on a host where every step keeps the direction flag. -/
theorem prove_run_on_loaded {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file.
    (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type}
      {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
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
        RunOut .any AtStop AtStop AtStop LayoutCause C₀ b tb off cd (b.rt.budget + 5896) k ks ke M t x (replayFactsOf hex) (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX
  obtain ⟨kp, cd, k, ks, ke, hW, H⟩ := prove_run_on_loaded_libDf hX hok
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb cell off Sw M t Block C₀ ex hk hld P C hMx hRC hdk hge hS hSw hrk hv hρ hex
  exact H hk hld P C hMx hRC (.of_contracts hdk hRC) hge hS hSw hrk hv hρ hex

/-- **`prove_run_on_loaded` with the contract of the random keys for memory with the path's constant** (`RandomStateMasked`).
`LibDf` stands for `DfKept`: only `bcmp` and the two setups return with the direction flag clear. An assumption on the process. -/
theorem prove_run_on_loaded_masked_libDf {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file.
    (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type}
      {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      -- The process and the call. `hMx`: the memory of an earlier call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_C : CallRest b x R tb cell off M t)
      (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
      -- The library's contracts and the stacks.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : LibDf b.rt b.rt.budget tb off) (_hge : GetenvDbgProfSpec b.rt b.rt.budget)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The random keys, for memory with the path's constant.
      (_hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
      -- The input, and the statement's executor halts on it.
      (_hv : ProverAsm.Statement.ValidInput x) (_hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex),
      Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
        RunOut .any AtStop AtStop AtStop LayoutCause C₀ b tb off cd (b.rt.budget + 5896) k ks ke M t x (replayFactsOf hex) (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb cell off Sw M t Block C₀ ex hk hld P C hMx hRC hdk hge hS hSw hrk hv hρ hex
  exact prove_run_of_call_masked_libDf (hk ▸ hW) (callOnFile_of_loaded hX hok hld P C hMx) hRC hdk hge hS hSw hrk hv hρ hex

/-- `prove_run_on_loaded_masked_libDf`, on a host where every step keeps the direction flag. -/
theorem prove_run_on_loaded_masked {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file.
    (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type}
      {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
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
        RunOut .any AtStop AtStop AtStop LayoutCause C₀ b tb off cd (b.rt.budget + 5896) k ks ke M t x (replayFactsOf hex) (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb cell off Sw M t Block C₀ ex hk hld P C hMx hRC hdk hge hS hSw hrk hv hρ hex
  exact prove_run_of_call_masked_libDf (hk ▸ hW) (callOnFile_of_loaded hX hok hld P C hMx) hRC (.of_contracts hdk hRC) hge hS hSw hrk hv hρ hex

/-- **The first call of Prove in a process that loaded a checked file.**
`LibDf` stands for `DfKept`: only `bcmp` and the two setups return with the direction flag clear. An assumption on the process. -/
theorem prove_run_on_loaded_first_libDf {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file.
    (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb : BitVec 64} {off Sw : Nat} {Block : Type}
      {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      -- The process at its first call, and the call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_hF : FirstState proveImageAll tb b.m0.dmem)
      (_hP : ProcessStart b.σ₀ tb off b.m0.dmem) (_I : ProveInput b x R)
      -- The library's contracts and the stacks.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (_hdk : LibDf b.rt b.rt.budget tb off) (_hge : GetenvDbgProfSpec b.rt b.rt.budget)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The random keys.
      (_hrk : RandomStateSpec b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
      -- The input, and the statement's executor halts on it.
      (_hv : ProverAsm.Statement.ValidInput x) (_hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex),
      Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
        RunOut .any AtStop AtStop AtStop LayoutCause C₀ b tb off cd (b.rt.budget + 5896) k ks ke (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none x (replayFactsOf hex) (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb off Sw Block C₀ ex hk hld P hF hP I hRC hdk hge hS hSw hrk hv hρ hex
  exact prove_run_of_call_libDf (hk ▸ hW) (callOnFile_first hX hok (hk ▸ hW.prove) hld P hF hP I) hRC hdk hge hS hSw hrk hv hρ hex

/-- `prove_run_on_loaded_first_libDf`, on a host where every step keeps the direction flag. -/
theorem prove_run_on_loaded_first {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file.
    (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb : BitVec 64} {off Sw : Nat} {Block : Type}
      {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      -- The process at its first call, and the call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_hF : FirstState proveImageAll tb b.m0.dmem)
      (_hP : ProcessStart b.σ₀ tb off b.m0.dmem) (_I : ProveInput b x R)
      -- The library's contracts and the stacks.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (_hdk : DfKept) (_hge : GetenvDbgProfSpec b.rt b.rt.budget)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The random keys.
      (_hrk : RandomStateSpec b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
      -- The input, and the statement's executor halts on it.
      (_hv : ProverAsm.Statement.ValidInput x) (_hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex),
      Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
        RunOut .any AtStop AtStop AtStop LayoutCause C₀ b tb off cd (b.rt.budget + 5896) k ks ke (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none x (replayFactsOf hex) (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX
  obtain ⟨kp, cd, k, ks, ke, hW, H⟩ := prove_run_on_loaded_first_libDf hX hok
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb off Sw Block C₀ ex hk hld P hF hP I hRC hdk hge hS hSw hrk hv hρ hex
  exact H hk hld P hF hP I hRC (.of_contracts hdk hRC) hge hS hSw hrk hv hρ hex

/-- **`prove_run_on_loaded_first` with the contract of the random keys for memory with the path's constant** (`RandomStateMasked`). -/
theorem prove_run_on_loaded_first_masked {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file.
    (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb : BitVec 64} {off Sw : Nat} {Block : Type}
      {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      -- The process at its first call, and the call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_hF : FirstState proveImageAll tb b.m0.dmem)
      (_hP : ProcessStart b.σ₀ tb off b.m0.dmem) (_I : ProveInput b x R)
      -- The library's contracts and the stacks.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (_hdk : DfKept) (_hge : GetenvDbgProfSpec b.rt b.rt.budget)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The random keys, for memory with the path's constant.
      (_hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
      -- The input, and the statement's executor halts on it.
      (_hv : ProverAsm.Statement.ValidInput x) (_hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex),
      Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
        RunOut .any AtStop AtStop AtStop LayoutCause C₀ b tb off cd (b.rt.budget + 5896) k ks ke (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none x (replayFactsOf hex) (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb off Sw Block C₀ ex hk hld P hF hP I hRC hdk hge hS hSw hrk hv hρ hex
  exact prove_run_of_call_masked (hk ▸ hW) (callOnFile_first hX hok (hk ▸ hW.prove) hld P hF hP I) hRC hdk hge hS hSw hrk hv hρ hex

end

#guard_axioms prove_run_of_call_libDf
#guard_axioms prove_run_of_call
#guard_axioms prove_run_on_loaded_libDf
#guard_axioms prove_run_on_loaded
#guard_axioms prove_run_on_loaded_first_libDf
#guard_axioms prove_run_on_loaded_first
#guard_axioms prove_run_of_call_masked_libDf
#guard_axioms prove_run_of_call_masked
#guard_axioms prove_run_on_loaded_masked_libDf
#guard_axioms prove_run_on_loaded_masked
#guard_axioms prove_run_on_loaded_first_masked

end ProverEnd
