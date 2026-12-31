module

public import ProverX64V3Clmul.Runtime.DispKit.LibDf
public import ProverEnd.PublishedOnFile
public import ProverAsm.Runtime.X64.LoadedLayout

/-!
# The published run on a checked file that the loader has loaded

`prove_published_on_loaded` is `prove_published_on_file`, where the executor's read-only objects and the image of `LegalCall` come from the file. The premises are in groups:

- **checks**, `Bool`s on the layout and the file: `structuralOkExt`, and `proverFileOk`, which has `verifyX64Elf`, `proverLayoutOk` and `imageOk` of `proveImageAll` and of `execOnly`;
- **the loader's rule**, `BytesLoaded`: the memory that the program can not write is the relocated file;
- **the process and the call**, `ProcessAt`, `CallRest` and `hMx`: the functions that the loader bound, the statics, the thread-locals, that no object is the runtime's, the heap's or the
  call's, and the call itself;
- **the library's contracts** and the stacks; **the entropy**, `RandomStateSpec`; the input, and that the statement's executor halts on it.

**Open on the file**: `hp` and `hcd` say where two functions are. The code of `X` is not compared
with the file (`LoadedLayout.lean`).

**Open on the check**: no layout of the linked file is shown to pass `proverFileOk`. `verifyX64Elf` refuses a layout whose GOT slots are in `X`.

**Open on the library**: the premises contradict each other if `X` has no code at `malloc` (`PublishedOnFile.lean`).

**Open on the process**: the run is at load base 0, the addresses of the file. Nothing ties it to a process that the kernel put at another base (`FileLoaded`).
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
open ProverX64V3Clmul.Shim.StartK (RandomStateSpec RandomStateMasked startWrites)

-- a witness in the imports has a concrete `Host`; these theorems are for every host and for every layout
set_option linter.concreteInstances false

public section

/-- **`LegalCall` without its image**, field by field. The caller gives `hyp`, `inputHole`, `inputMapped`, `apart` and `live`. The process gives the others: they speak of the runtime, of the
memory `M` that earlier calls left, and of the thread's block. -/
structure CallRest [Host] (b : ProverX64V3Clmul.Shim.Ctx) (x : ProverAsm.Statement.Input) (R : BitVec 64 → Prop) (tb cell : BitVec 64) (off : Nat) (M : BitVec 64 → Prop)
    (t : Option ProverX64V3Clmul.Hints.GPowHdr) : Prop where
  hyp : ProverX64V3Clmul.Shim.EntryHyp b x R
  inputHole : ∀ p, R p → ¬ InHole p
  inputMapped : ∀ p, R p → (b.m0.dmem.get? p).isSome
  apart : ∀ q, HeldMem b.σ₀ (sharedMem tb M t) q → ¬ CallByte (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 q
  live : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + ProverX64V3Clmul.Shim.frameSize + 8)
  hole : HoleUnmapped b.m0.dmem
  ready : ReadyCall b.σ₀ tb cell off M t b.m0.dmem
  safe : MemSafe proveImageAll b.σ₀ M
  mapped : ∀ p, M p → (b.m0.dmem.get? p).isSome
  cellEq : cell = tb + addrOf workerIdDtpoffLabel
  keys : ∀ p, M p → ¬ InRange (ProverX64V3Clmul.Shim.StartK.keysCell tb) 24 p

/-- `LegalCall`, with the image. -/
theorem CallRest.legal [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off : Nat} {M : BitVec 64 → Prop}
    {t : Option ProverX64V3Clmul.Hints.GPowHdr} (C : CallRest b x R tb cell off M t)
    (h : CallImage proveImageAll b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) : LegalCall b x R tb cell off M t where
  hyp := C.hyp
  image := h
  hole := C.hole
  ready := C.ready
  safe := C.safe
  mapped := C.mapped
  cellEq := C.cellEq
  inputHole := C.inputHole
  apart := C.apart
  keys := C.keys
  inputMapped := C.inputMapped
  live := C.live

/-- **`leanvm_prover_prove` from its entry to the cuts of `prove_execution`'s build**, or to one of the other ends of `PublishedEnd`, in a process that loaded a checked file.
`LibDf` stands for `DfKept`: only `bcmp` and the two setups return with the direction flag clear. An assumption on the process. -/
theorem prove_published_on_loaded_libDf {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file.
    (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw cd : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}
      -- Open on the file: the two places of code that the run names.
      (_hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (_hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      -- The process and the call. `hMx`: the memory of an earlier call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_C : CallRest b x R tb cell off M t)
      (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
      -- The library's contracts and the stacks.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : LibDf b.rt b.rt.budget tb off) (_hge : GetenvDbgProfSpec b.rt b.rt.budget)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The entropy.
      (_hrk : RandomStateSpec b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
      -- The input, and the statement's executor halts on it.
      (_hv : ProverAsm.Statement.ValidInput x) (_hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex),
      Eventually (step1 Host.exe) (PublishedEnd C₀ b tb cell off cd (b.rt.budget + 5896) (callMem tb M t) x (replayFactsOf hex)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX
  intro b x R tb cell off Sw cd M t Block C₀ ex hp hcd hld P C hMx hRC hdk hge hS hSw hrk hv hρ hex
  obtain ⟨f1, m1, f2, m2⟩ := proverFile_facts hX hok hld
  obtain ⟨h1, h2⟩ := objects_of_process m2 P
  exact prove_published_on_file_libDf hX (proverFile_layout hok) hp hcd f2 h1 (fun r hr c hc ↦ h2 r hr c (prove_sub_all.cells tb hc)) hRC hdk hge hrk hS hSw
    (fun hl ↦ C.legal (callImage_of_process hl f1 m1 P)) hMx hv hρ hex

/-- `prove_published_on_loaded_libDf`, on a host where every step keeps the direction flag. -/
theorem prove_published_on_loaded {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file.
    (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw cd : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}
      -- Open on the file: the two places of code that the run names.
      (_hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (_hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      -- The process and the call. `hMx`: the memory of an earlier call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_C : CallRest b x R tb cell off M t)
      (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
      -- The library's contracts and the stacks.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : DfKept) (_hge : GetenvDbgProfSpec b.rt b.rt.budget)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The entropy.
      (_hrk : RandomStateSpec b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
      -- The input, and the statement's executor halts on it.
      (_hv : ProverAsm.Statement.ValidInput x) (_hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex),
      Eventually (step1 Host.exe) (PublishedEnd C₀ b tb cell off cd (b.rt.budget + 5896) (callMem tb M t) x (replayFactsOf hex)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX
  intro b x R tb cell off Sw cd M t Block C₀ ex hp hcd hld P C hMx hRC hdk hge hS hSw hrk hv hρ hex
  exact prove_published_on_loaded_libDf hX hok hp hcd hld P C hMx hRC (.of_contracts hdk hRC) hge hS hSw hrk hv hρ hex

/-- **`prove_published_on_loaded` with the random keys for memory with the path's constant** (`RandomStateMasked`). `RandomStateSpec` asks the keys also of memory without it, where the
pinned code panics (`RandomStateFalse.not_randomStateSpec`). -/
theorem prove_published_on_loaded_masked {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file.
    (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw cd : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}
      -- Open on the file: the two places of code that the run names.
      (_hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (_hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      -- The process and the call. `hMx`: the memory of an earlier call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_C : CallRest b x R tb cell off M t)
      (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
      -- The library's contracts and the stacks.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : DfKept) (_hge : GetenvDbgProfSpec b.rt b.rt.budget)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The entropy, for memory with the path's constant.
      (_hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
      -- The input, and the statement's executor halts on it.
      (_hv : ProverAsm.Statement.ValidInput x) (_hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex),
      Eventually (step1 Host.exe) (PublishedEnd C₀ b tb cell off cd (b.rt.budget + 5896) (callMem tb M t) x (replayFactsOf hex)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX
  intro b x R tb cell off Sw cd M t Block C₀ ex hp hcd hld P C hMx hRC hdk hge hS hSw hrk hv hρ hex
  obtain ⟨f1, m1, f2, m2⟩ := proverFile_facts hX hok hld
  obtain ⟨h1, h2⟩ := objects_of_process m2 P
  exact prove_published_on_file_masked hX (proverFile_layout hok) hp hcd f2 h1 (fun r hr c hc ↦ h2 r hr c (prove_sub_all.cells tb hc)) hRC hdk hge hrk hS hSw
    (fun hl ↦ C.legal (callImage_of_process hl f1 m1 P)) hMx hv hρ hex

end

#guard_axioms prove_published_on_loaded_libDf
#guard_axioms prove_published_on_loaded
#guard_axioms prove_published_on_loaded_masked

end ProverEnd
