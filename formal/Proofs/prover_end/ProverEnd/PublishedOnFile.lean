module

public import ProverX64V3Clmul.Runtime.DispKit.LibDf
public import ProverEnd.Published
public import ProverAsm.Runtime.X64.ProverLayout
public import ProverAsm.Contract.Prove.ListsOfLayout

/-!
# The published run on the host of a checked layout

`prove_published_on_file` is `prove_published_of_execute` on `mkX64HostExt spec lay X hX`: the code and the data at the addresses of a layout. One evaluation, `proverLayoutOk`, stands for
the premises on the linked file: `ListPlaced`, `MorePlaced`, `LayoutSecs`, `ExecLink`, `TABLES` not at `0`, `LinkOk` of `LegalCall.image`, `BuildRunLink`, and the fields of
`ExecOnlyAt` on linked addresses.

**The premises that stay**:

- `hp`, `hcd`: where Prove's and `prove_execution`'s code is. `ListPlaced` gives that there is such a place;
- `hfile`, `hheld`, `hcells`: the process has the bytes of `execOnly`, off the runtime, the heap, the call's objects and the dispatcher's thread-locals;
- `I`: the process and the call, where `LinkOk` is given; `hMx`: the memory of an earlier call;
- `hRC`, `hdk`, `hge`: the library's contracts; `hS`, `hSw`: the two bounds on the stacks; `hrk`: the entropy;
- `hv`, `hρ`, `hex`: the input is valid, and the statement's executor halts on it.

No premise says that the file has the bytes of the layout: `verifyX64Elf` checks this for `spec`, and not for `X`.

**Where the premises contradict each other**: the contracts of `hRC` are runs of `Host`'s own steps. If the program of the host (`spec` and `X`) has no directive at `malloc`, a run there never
returns, so `hRC`, `I` and `hS` give `False`, and the theorem says nothing. `proverLayoutOk` does not ask for code there. So a use of the theorem needs a host whose program has the library's
functions.
-/

namespace ProverEnd

open ProverX64V3Clmul.DispKit (LibDf)
open NativeRustcX64 NativeRustcX64.BinaryBridge LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (EntryTypes)
open ProverAsm.Model.Orch (Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Shim.StartK (RandomStateSpec RandomStateMasked startWrites)

-- a witness in the imports has a concrete `Host`; these theorems are for every host and for every layout
set_option linter.concreteInstances false

public section

section
variable [Host] {σ : RtState} {tb buf : BitVec 64} {n unit cap : Nat} {R : BitVec 64 → Prop} {m : MachineData}

/-- `ExecLink`, from the facts on linked addresses. -/
theorem execLink_of_facts (F : ProverAsm.Runtime.X64.LinkedFacts proveImageAll execOnly) : ExecLink := ⟨F.path, F.tableAt, F.tablePos⟩

/-- `BuildRunLink`, from these facts. -/
theorem buildRunLink_of_facts (F : ProverAsm.Runtime.X64.LinkedFacts proveImageAll execOnly) : BuildRunLink := ⟨F.build, F.path⟩

/-- `ExecOnlyAt`, from these facts and what it says of the process. -/
theorem execOnlyAt_of_facts (F : ProverAsm.Runtime.X64.LinkedFacts proveImageAll execOnly) (hfile : FileAt execOnly m.dmem)
    (hheld : ∀ r ∈ execOnly.readOnly, Mapped m.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun σ n unit R buf cap m q)
    (hcells : ∀ r ∈ execOnly.readOnly, ∀ c ∈ proveImage.cells tb, ∀ q, InRange r.1 r.2 q → ¬ InRange c.1 c.2 q) : ExecOnlyAt σ tb n unit R buf cap m where
  file := hfile
  align := F.align
  noWrap := F.noWrap
  got := F.got
  held := hheld
  off := fun r hr w hw ↦ (List.mem_append.1 hw).elim (fun hw ↦ F.off r hr w (prove_sub_all.writable hw)) fun hw ↦ hcells r hr w hw
  gotOff := fun r hr l hl ↦ F.gotOff r hr l (append_sub prove_sub_all.got prove_sub_all.weak hl)
  tlsOff := fun l hl ↦ F.tlsOff l (prove_sub_all.tls hl)

end

/-- **`leanvm_prover_prove` from its entry to the cuts of `prove_execution`'s build**, or to one of the other ends of `PublishedEnd`, on the host of a checked layout. `hlay` is one
evaluation on the layout.
`LibDf` stands for `DfKept`: only `bcmp` and the two setups return with the direction flag clear. An assumption on the process. -/
theorem prove_published_on_file_libDf {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} (hX : lay.structuralOkExt spec X = true)
    (hlay : ProverAsm.Runtime.X64.proverLayoutOk spec lay X = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw cd : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}
      -- The two places of code that the run names.
      (_hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (_hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
      -- The process has the executor's own read-only objects.
      (_hfile : FileAt execOnly b.m0.dmem)
      (_hheld : ∀ r ∈ execOnly.readOnly,
        Mapped b.m0.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun b.σ₀ (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 q)
      (_hcells : ∀ r ∈ execOnly.readOnly, ∀ c ∈ proveImage.cells tb, ∀ q, InRange r.1 r.2 q → ¬ InRange c.1 c.2 q)
      -- The library, the stacks and the entropy.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : LibDf b.rt b.rt.budget tb off) (_hge : GetenvDbgProfSpec b.rt b.rt.budget)
      (_hrk : RandomStateSpec b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The state at the call, with the input.
      (_I : LinkOk proveImageAll → LegalCall b x R tb cell off M t) (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
      (_hv : ProverAsm.Statement.ValidInput x) (_hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
      -- The statement's executor halts.
      (hex : Exec.execute x.prog x.input x.adv = .ok ex),
      Eventually (step1 Host.exe) (PublishedEnd C₀ b tb cell off cd (b.rt.budget + 5896) (callMem tb M t) x (replayFactsOf hex)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX
  intro b x R tb cell off Sw cd M t Block C₀ ex hp hcd hfile hheld hcells hRC hdk hge hrk hS hSw I hMx hv hρ hex
  obtain ⟨hl, hm, F, sp, sq, sv, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := ProverAsm.Runtime.X64.proverLayout_facts hX hlay
  exact prove_published_of_execute_libDf hl hm hp hcd (buildRunLink_of_facts F) ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ (execLink_of_facts F)
    (execOnlyAt_of_facts F hfile hheld hcells) F.tables hRC hdk hge hrk hS hSw (I F.link) hMx hv hρ hex

/-- `prove_published_on_file_libDf`, on a host where every step keeps the direction flag. -/
theorem prove_published_on_file {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} (hX : lay.structuralOkExt spec X = true)
    (hlay : ProverAsm.Runtime.X64.proverLayoutOk spec lay X = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw cd : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}
      -- The two places of code that the run names.
      (_hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (_hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
      -- The process has the executor's own read-only objects.
      (_hfile : FileAt execOnly b.m0.dmem)
      (_hheld : ∀ r ∈ execOnly.readOnly,
        Mapped b.m0.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun b.σ₀ (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 q)
      (_hcells : ∀ r ∈ execOnly.readOnly, ∀ c ∈ proveImage.cells tb, ∀ q, InRange r.1 r.2 q → ¬ InRange c.1 c.2 q)
      -- The library, the stacks and the entropy.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : DfKept) (_hge : GetenvDbgProfSpec b.rt b.rt.budget)
      (_hrk : RandomStateSpec b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The state at the call, with the input.
      (_I : LinkOk proveImageAll → LegalCall b x R tb cell off M t) (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
      (_hv : ProverAsm.Statement.ValidInput x) (_hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
      -- The statement's executor halts.
      (hex : Exec.execute x.prog x.input x.adv = .ok ex),
      Eventually (step1 Host.exe) (PublishedEnd C₀ b tb cell off cd (b.rt.budget + 5896) (callMem tb M t) x (replayFactsOf hex)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX
  intro b x R tb cell off Sw cd M t Block C₀ ex hp hcd hfile hheld hcells hRC hdk hge hrk hS hSw I hMx hv hρ hex
  exact prove_published_on_file_libDf hX hlay hp hcd hfile hheld hcells hRC (.of_contracts hdk hRC) hge hrk hS hSw I hMx hv hρ hex

/-- **`prove_published_on_file` with the random keys for memory with the path's constant** (`RandomStateMasked`). `RandomStateSpec` asks the keys also of memory without it, where the
pinned code panics (`RandomStateFalse.not_randomStateSpec`). -/
theorem prove_published_on_file_masked {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} (hX : lay.structuralOkExt spec X = true)
    (hlay : ProverAsm.Runtime.X64.proverLayoutOk spec lay X = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw cd : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}
      -- The two places of code that the run names.
      (_hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (_hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
      -- The process has the executor's own read-only objects.
      (_hfile : FileAt execOnly b.m0.dmem)
      (_hheld : ∀ r ∈ execOnly.readOnly,
        Mapped b.m0.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun b.σ₀ (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 q)
      (_hcells : ∀ r ∈ execOnly.readOnly, ∀ c ∈ proveImage.cells tb, ∀ q, InRange r.1 r.2 q → ¬ InRange c.1 c.2 q)
      -- The library, the stacks and the entropy, for memory with the path's constant.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : DfKept) (_hge : GetenvDbgProfSpec b.rt b.rt.budget)
      (_hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The state at the call, with the input.
      (_I : LinkOk proveImageAll → LegalCall b x R tb cell off M t) (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
      (_hv : ProverAsm.Statement.ValidInput x) (_hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
      -- The statement's executor halts.
      (hex : Exec.execute x.prog x.input x.adv = .ok ex),
      Eventually (step1 Host.exe) (PublishedEnd C₀ b tb cell off cd (b.rt.budget + 5896) (callMem tb M t) x (replayFactsOf hex)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX
  intro b x R tb cell off Sw cd M t Block C₀ ex hp hcd hfile hheld hcells hRC hdk hge hrk hS hSw I hMx hv hρ hex
  obtain ⟨hl, hm, F, sp, sq, sv, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := ProverAsm.Runtime.X64.proverLayout_facts hX hlay
  exact prove_published_of_execute_masked hl hm hp hcd (buildRunLink_of_facts F) ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ (execLink_of_facts F)
    (execOnlyAt_of_facts F hfile hheld hcells) F.tables hRC hdk hge hrk hS hSw (I F.link) hMx hv hρ hex

end

#guard_axioms prove_published_on_file_libDf
#guard_axioms prove_published_on_file
#guard_axioms prove_published_on_file_masked

end ProverEnd
