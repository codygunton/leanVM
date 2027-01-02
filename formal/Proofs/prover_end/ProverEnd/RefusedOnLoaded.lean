module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverEnd.PathMaskOnFile
public import ProverEnd.Refused

/-!
# The published run and one call of Prove in a process that loaded a checked file, where the system may refuse random bytes

The forms of `Refused.lean` on a call, and in a process that loaded a file that passes two checks: `proverFileOk`, and `pathMaskFileOk` for the value of one constant. No contract of `start` or of `RandomState::new` is a premise.
The contracts of the C library's five functions that ask for random bytes are (`HrkLibc`), and they allow a refusal. So there is one more end, `StartRefusedOn`: on the list of the run's states there are, in this order, the entry of `start`, the entry of
`hashmap_random_keys`, the request, its return with the failure, and one of the two stops. `EntropyArm` has the two apart: `fatal`, `getrandom` failed with an error for which std has no fallback; `device`, `getrandom` was not available and `/dev/urandom` gave
nothing.

- **`prove_published_refused_on_loaded`**, **`prove_published_refused_on_loaded_first`**: from Prove's entry to the cuts of the build;
- **`prove_run_refused_on_loaded`**, **`prove_run_refused_on_loaded_first`**: `RunOut` on the list of all states of the run, or a refusal at a state of it;
- `prove_published_refused_on_file`: the first one on the host of a checked layout, with the bytes in memory as premises;
- `prove_published_refused_of_call`, `prove_run_refused_of_call`: the same for a call as one premise (`CallOnFile`).

**Which run.** The list is one of some run of the machine to the state at the end. A given execution at that state may have come another way; `RunAt.lean` speaks of a given one.

**Open**: `Retries`, a part of `HrkLibc`'s premise: only finitely many results of the five functions ask for the same call again, and a correct library that gives `EINTR` twice in a row with nothing else changed does not meet it. Else as in `RunOnLoaded.lean`: the two checks
on a file, the loader's rule, the process and the call, the library's contracts, the direction flag, and the two bounds on the stacks.
-/

namespace ProverEnd

open NativeRustcX64 NativeRustcX64.BinaryBridge LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End (EntryTypes)
open ProverAsm.Model.Orch (Callees)
open NativeRustc.ElfWitness (FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.DispKit (RunsBy Steps)
open ProverX64V3Clmul.Shim.StartK (StartRefusedOn)

-- a witness in the imports has a concrete `Host`; these theorems are for every host and for every layout
set_option linter.concreteInstances false

public section

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {V : Seen} {Q : Retries b.rt} {eno : BitVec 64}
  {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}

/-- **The published run for a call on a file, where the system may refuse random bytes.**
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem prove_published_refused_of_call (W : RunPlaces b.k cd k ks ke) (hrule : CallRule b.m0) (F : CallOnFile b x R tb cell off M t) (hmask : PathMaskAt b.m0.dmem)
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (hge : GetenvDbgProfSpec b.rt b.rt.budget) (hL : HrkLibc Q b.rt.budget eno V)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (fun st ↦ PublishedEnd C₀ b tb cell off cd (b.rt.budget + 5896) (callMem tb M t) x (replayFactsOf hex) st ∨
      (∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) st) ∧ RunsBy Host.exe (AtCpuProve b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨_, _, _, _, _, E⟩ := F.secs
  exact prove_published_of_execute_refused F.list F.more W.prove W.execution F.link E F.exec F.objects hRC hdk hge hL hmask F.tables hS hSw hrule F.legal F.apart hv hρ hex

/-- **One call of Prove on a file, where the system may refuse random bytes.** `md`: how much is said of a stop in `segments::run`.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem prove_run_refused_of_call {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} (W : RunPlaces b.k cd k ks ke) (hrule : CallRule b.m0) (F : CallOnFile b x R tb cell off M t) (hmask : PathMaskAt b.m0.dmem)
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (hge : GetenvDbgProfSpec b.rt b.rt.budget) (hL : HrkLibc Q b.rt.budget eno V)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex) (hmd : md.Ok x.adv) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      (RunOut md (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) ProverAsm.Contract.Prove.EntryImage.LayoutCause C₀ b tb off cd (b.rt.budget + 5896) k ks ke M t x (replayFactsOf hex) (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q, StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) q)) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨_, _, _, _, _, E⟩ := F.secs
  exact prove_run_of_execute_refused hmd F.list F.more W.prove W.execution W.once W.segments W.walk F.link E F.exec F.objects hRC hdk hge hL hmask F.tables hS hSw hrule F.legal F.apart hv hρ hex

end

/-- **The published run on the host of a checked layout, where the system may refuse random bytes** (`prove_published_on_file`).
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_published_refused_on_file {Lb Rf tp} {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} (hX : lay.structuralOkExt spec X = true)
    (hlay : ProverAsm.Runtime.X64.proverLayoutOk spec lay X = true) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw cd : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}
      {V : Seen} {Q : Retries b.rt} {eno : BitVec 64}
      -- The two places of code that the run names.
      (_hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (_hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
      -- The process has the executor's own read-only objects, and the path's constant.
      (_hfile : FileAt execOnly b.m0.dmem) (_hmask : PathMaskAt b.m0.dmem)
      (_hheld : ∀ r ∈ execOnly.readOnly,
        Mapped b.m0.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun b.σ₀ (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 q)
      (_hcells : ∀ r ∈ execOnly.readOnly, ∀ c ∈ proveImage.cells tb, ∀ q, InRange r.1 r.2 q → ¬ InRange c.1 c.2 q)
      -- The library and the stacks. `hL`: the five functions that ask for random bytes. They may refuse.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (_hge : GetenvDbgProfSpec b.rt b.rt.budget) (_hL : HrkLibc Q b.rt.budget eno V)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      (_hrule : CallRule b.m0)
      -- The state at the call, with the input.
      (_I : LinkOk proveImageAll → LegalCall b x R tb cell off M t) (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
      (_hv : ProverAsm.Statement.ValidInput x) (_hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
      -- The statement's executor halts.
      (hex : Exec.execute x.prog x.input x.adv = .ok ex),
      Eventually (step1 Host.exe) (fun st ↦ PublishedEnd C₀ b tb cell off cd (b.rt.budget + 5896) (callMem tb M t) x (replayFactsOf hex) st ∨
        (∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) st) ∧ RunsBy Host.exe (AtCpuProve b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  intro b x R tb cell off Sw cd M t Block C₀ ex V Q eno hp hcd hfile hmask hheld hcells hRC hdk hge hL hS hSw hrule I hMx hv hρ hex
  obtain ⟨hl, hm, F, sp, sq, sv, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := ProverAsm.Runtime.X64.proverLayout_facts hX hlay
  exact prove_published_of_execute_refused hl hm hp hcd (buildRunLink_of_facts F) ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ (execLink_of_facts F)
    (execOnlyAt_of_facts F hfile hheld hcells) hRC hdk hge hL hmask F.tables hS hSw hrule (I F.link) hMx hv hρ hex

/-- **`leanvm_prover_prove` from its entry to the cuts of the build, in a process that loaded a checked file**, first call or later: an end of `PublishedEnd`, or a refusal of random bytes before `cpu::prove`'s entry.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_published_refused_on_loaded {Lb Rf tp} {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file. `hmask`: the value of the path's constant.
    (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) (hmask : pathMaskFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr}
      {V : Seen} {Q : Retries b.rt} {eno : BitVec 64} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      (_hrule : CallRule b.m0)
      -- The process and the call. `hMx`: the memory of an earlier call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_C : CallRest b x R tb cell off M t)
      (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
      -- The library's contracts and the stacks. `hL`: the five functions that ask for random bytes. They may refuse.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (_hge : GetenvDbgProfSpec b.rt b.rt.budget) (_hL : HrkLibc Q b.rt.budget eno V)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The input, and the statement's executor halts on it.
      (_hv : ProverAsm.Statement.ValidInput x) (_hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex),
      Eventually (step1 Host.exe) (fun st ↦ PublishedEnd C₀ b tb cell off cd (b.rt.budget + 5896) (callMem tb M t) x (replayFactsOf hex) st ∨
        (∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) st) ∧ RunsBy Host.exe (AtCpuProve b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb cell off Sw M t V Q eno Block C₀ ex hk hld hrule P C hMx hRC hdk hge hL hS hSw hv hρ hex
  exact prove_published_refused_of_call (hk ▸ hW) hrule (callOnFile_of_loaded hX hok hld P C hMx) (pathMask_of_file hX hmask hld) hRC hdk hge hL hS hSw hv hρ hex

/-- **The same at the first call of the process.**
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_published_refused_on_loaded_first {Lb Rf tp} {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file. `hmask`: the value of the path's constant.
    (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) (hmask : pathMaskFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb : BitVec 64} {off Sw : Nat}
      {V : Seen} {Q : Retries b.rt} {eno : BitVec 64} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      -- The process at its first call, and the call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_hF : FirstState proveImageAll tb b.m0.dmem)
      (_hrule : CallRule b.m0)
      (_hP : ProcessStart b.σ₀ tb off b.m0.dmem) (_I : ProveInput b x R)
      -- The library's contracts and the stacks. `hL`: the five functions that ask for random bytes. They may refuse.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (_hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (_hge : GetenvDbgProfSpec b.rt b.rt.budget) (_hL : HrkLibc Q b.rt.budget eno V)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The input, and the statement's executor halts on it.
      (_hv : ProverAsm.Statement.ValidInput x) (_hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex),
      Eventually (step1 Host.exe) (fun st ↦ PublishedEnd C₀ b tb (tb + addrOf workerIdDtpoffLabel) off cd (b.rt.budget + 5896) (callMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none) x (replayFactsOf hex) st ∨
        (∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) st) ∧ RunsBy Host.exe (AtCpuProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb off Sw V Q eno Block C₀ ex hk hld P hF hrule hP I hRC hdk hge hL hS hSw hv hρ hex
  exact prove_published_refused_of_call (hk ▸ hW) hrule (callOnFile_first hX hok (hk ▸ hW.prove) hld P hF hP I) (pathMask_of_file hX hmask hld) hRC hdk hge hL hS hSw hv hρ hex

/-- **One call of Prove in a process that loaded a checked file**, first or later: `RunOut` on the list of all states of the run, or a refusal of random bytes at a state of it.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_run_refused_on_loaded {Lb Rf tp} {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file. `hmask`: the value of the path's constant.
    (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) (hmask : pathMaskFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr}
      {V : Seen} {Q : Retries b.rt} {eno : BitVec 64}
      {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      (_hrule : CallRule b.m0)
      -- The process and the call. `hMx`: the memory of an earlier call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_C : CallRest b x R tb cell off M t)
      (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
      -- The library's contracts and the stacks. `hL`: the five functions that ask for random bytes. They may refuse.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (_hge : GetenvDbgProfSpec b.rt b.rt.budget) (_hL : HrkLibc Q b.rt.budget eno V)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The input, and the statement's executor halts on it.
      (_hv : ProverAsm.Statement.ValidInput x) (_hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex)
      -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
      (_hmd : md.Ok x.adv),
      Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
        (RunOut md (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) ProverAsm.Contract.Prove.EntryImage.LayoutCause C₀ b tb off cd (b.rt.budget + 5896) k ks ke M t x (replayFactsOf hex) (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q, StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) q)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb cell off Sw M t V Q eno md Block C₀ ex hk hld hrule P C hMx hRC hdk hge hL hS hSw hv hρ hex hmd
  exact prove_run_refused_of_call (hk ▸ hW) hrule (callOnFile_of_loaded hX hok hld P C hMx) (pathMask_of_file hX hmask hld) hRC hdk hge hL hS hSw hv hρ hex hmd

/-- **The first call of Prove in a process that loaded a checked file.**
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_run_refused_on_loaded_first {Lb Rf tp} {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file. `hmask`: the value of the path's constant.
    (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) (hmask : pathMaskFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb : BitVec 64} {off Sw : Nat}
      {V : Seen} {Q : Retries b.rt} {eno : BitVec 64}
      {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      -- The process at its first call, and the call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_hF : FirstState proveImageAll tb b.m0.dmem)
      (_hrule : CallRule b.m0)
      (_hP : ProcessStart b.σ₀ tb off b.m0.dmem) (_I : ProveInput b x R)
      -- The library's contracts and the stacks. `hL`: the five functions that ask for random bytes. They may refuse.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (_hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (_hge : GetenvDbgProfSpec b.rt b.rt.budget) (_hL : HrkLibc Q b.rt.budget eno V)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The input, and the statement's executor halts on it.
      (_hv : ProverAsm.Statement.ValidInput x) (_hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex)
      -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
      (_hmd : md.Ok x.adv),
      Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
        (RunOut md (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) ProverAsm.Contract.Prove.EntryImage.LayoutCause C₀ b tb off cd (b.rt.budget + 5896) k ks ke (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none x (replayFactsOf hex) (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q, StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) q)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb off Sw V Q eno md Block C₀ ex hk hld P hF hrule hP I hRC hdk hge hL hS hSw hv hρ hex hmd
  exact prove_run_refused_of_call (hk ▸ hW) hrule (callOnFile_first hX hok (hk ▸ hW.prove) hld P hF hP I) (pathMask_of_file hX hmask hld) hRC hdk hge hL hS hSw hv hρ hex hmd

end

#guard_axioms prove_published_refused_of_call
#guard_axioms prove_published_refused_on_file
#guard_axioms prove_run_refused_of_call
#guard_axioms prove_published_refused_on_loaded
#guard_axioms prove_published_refused_on_loaded_first
#guard_axioms prove_run_refused_on_loaded
#guard_axioms prove_run_refused_on_loaded_first

end ProverEnd
