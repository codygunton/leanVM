module

public import ProverEnd.PathMaskOnFile
public import ProverX64V3Clmul.Execute.ExecOnce.PublicationEnds
import ProverEnd.ReplayParts
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks
-- a witness in the imports has a concrete `Host`; these theorems are for every host and for every layout

/-!
# Where each execution of a call of Prove stands, where the system may refuse random bytes, ask again for ever or not answer (x86-64)

`publication_ends_run` speaks of one modeled execution `e` of a legal call, from the library's contracts as `ProveLibraryDf`. Here the library and the stacks are the premises of `prove_published_of_execute`,
the code and the call come from a checked file, and the random bytes from the contracts of the single calls that ask for them (`HrkCallsOn`): they may refuse, ask for the same call again for ever, or
have no return. `e` comes to a case of `PublicationEnds` (a return before `cpu::prove`'s call, a rate that is not taken, or that call and what follows it), or to a place where:

- `StartRefusedAt`: the system refused random bytes: `e` made the request, had its return with the failure, and is at the stop, in this order;
- `StartEndlessAt`: after each place `e` makes one more request for random bytes whose result asks for the same call again. It does not say that these are requests of this call: it can hold for an execution that
  has returned from it and calls again on the same stack;
- `StartBlockedAt`: `e` made a request for random bytes, and no later place is a return of it.

- **`prove_each_execution`**, `prove_each_execution_of_call`, **`prove_each_execution_on_loaded`**, `prove_each_execution_on_loaded_first`: for any valid input within `eventsFit`; an end inside a setup is a named end of its contract,
  with its call in `e` (`TopoOwn`, `PoolOwn`);
- **`prove_warm_at`**, **`prove_warm_at_on_loaded`**: a later call, with `POOL` set up at Prove's entry: no end is inside a setup (`Et`, `Ep` empty). That the run calls neither setup is not said.

**Not said.** That a call returns a proof: what `CallEnds.lean` does not say. That only one case holds, or that an execution exists.

**Open.** No theorem gives these premises for a real process: the runtime's contracts (`RuntimeContracts`), `LibDf`, `HrkCallsOn`, the loader's rule, the two bounds on the stacks, the caller's part, and
`eventsFit`. The two checks are not shown to pass for a linked file.
-/

namespace ProverEnd

open NativeRustcX64 NativeRustcX64.BinaryBridge LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (EntryTypes)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverAsm.Runtime.Hrk (HrkCallsOn PathMaskAt Seen)
open ProverX64V3Clmul.DispKit (Trace TopoOwn PoolOwn)
open ProverX64V3Clmul.Shim.StartK (StartRefusedAt StartEndlessAt StartBlockedAt)

set_option linter.concreteInstances false

public section

section
variable [Host] {e : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw cd kp : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {V : Seen} {eno : BitVec 64}

/-- **Where each execution of a call of Prove stands**, for any valid input within `eventsFit`.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem prove_each_execution
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    -- The linked file, and the executor's read-only objects at the entry. `hT0`: `TABLES` is not at address 0.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    -- The random bytes: the calls on `e` that ask for them. They may refuse, ask for the same call again for ever, or have no return.
    (hL : HrkCallsOn e b.rt b.rt.budget eno V)
    -- The 16 bytes of the constant `.LCPI1124_0` at the entry.
    (hmask : PathMaskAt b.m0.dmem)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    (hrule : CallRule b.m0)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- `e` is one execution from Prove's entry.
    (ht : Trace e) (hbase : (e 0).data.fsBase = Host.tp) (h0 : e 0 = ⟨b.m0, Host.addrOf b.k⟩) :
    PublicationEnds e Unit PagesOf (TopoOwn e b.rt tb) (PoolOwn e b.rt tb off) (LayoutStop e b.rt (execStack b) cd) kp cd b tb off R M t (PoolStartAt e b cd tb off x) x ∨
      ∃ n, StartRefusedAt b V eno e n ∨ StartEndlessAt b eno e n ∨ StartBlockedAt b e n := by
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC hdk hS hSw
  exact publication_ends_run (Block := Unit) hf hl hm hp hcd hkp L E hlk hxo B hge h1 h2 h3 hrule I hMx hv hrate ht hbase h0 hL hmask hT0 fun _ hx ↦ ⟨replayFactsOf hx, replayParts_of_execute hx _⟩

/-- **A later call, with `POOL` set up at Prove's entry** (`hwarm`), on each execution: as `prove_each_execution`, and no end is inside a setup.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem prove_warm_at
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    -- The linked file, and the executor's read-only objects at the entry. `hT0`: `TABLES` is not at address 0.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    -- The random bytes: the calls on `e` that ask for them. They may refuse, ask for the same call again for ever, or have no return.
    (hL : HrkCallsOn e b.rt b.rt.budget eno V)
    -- The 16 bytes of the constant `.LCPI1124_0` at the entry.
    (hmask : PathMaskAt b.m0.dmem)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    (hrule : CallRule b.m0)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call. `hwarm`: `POOL` is set up.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    (hwarm : ¬ PoolUninit b.m0.dmem)
    -- `e` is one execution from Prove's entry.
    (ht : Trace e) (hbase : (e 0).data.fsBase = Host.tp) (h0 : e 0 = ⟨b.m0, Host.addrOf b.k⟩) :
    PublicationEnds e Unit PagesOf (fun _ ↦ False) (fun _ ↦ False) (LayoutStop e b.rt (execStack b) cd) kp cd b tb off R M t (PoolStartAt e b cd tb off x) x ∨
      ∃ n, StartRefusedAt b V eno e n ∨ StartEndlessAt b eno e n ∨ StartBlockedAt b e n := by
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks hRC hdk hS hSw
  exact publication_ends (Block := Unit) hf hl hm hp hcd hkp L E hlk hxo B hge h1 h2 h3 hrule I hMx hv hrate ht hbase h0 (startOnTrace_calls hl B hT0 ht hbase hL I.image hmask) (fun hu ↦ absurd hu hwarm)
    fun _ hx ↦ ⟨replayFactsOf hx, replayParts_of_execute hx _⟩

/-- **The same for a call as one premise** (`CallOnFile`).
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem prove_each_execution_of_call {cd k ks ke : Nat} (W : RunPlaces b.k cd k ks ke) (hrule : CallRule b.m0) (F : CallOnFile b x R tb cell off M t) (hmask : PathMaskAt b.m0.dmem)
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (hge : GetenvDbgProfSpec b.rt b.rt.budget) (hL : HrkCallsOn e b.rt b.rt.budget eno V)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    (ht : Trace e) (hbase : (e 0).data.fsBase = Host.tp) (h0 : e 0 = ⟨b.m0, Host.addrOf b.k⟩) :
    ∃ kp, Placed ProverX64V3Clmul.Prove.CpuProve.code kp ∧
      (PublicationEnds e Unit PagesOf (TopoOwn e b.rt tb) (PoolOwn e b.rt tb off) (LayoutStop e b.rt (execStack b) cd) kp cd b tb off R M t (PoolStartAt e b cd tb off x) x ∨
        ∃ n, StartRefusedAt b V eno e n ∨ StartEndlessAt b eno e n ∨ StartBlockedAt b e n) := by
  obtain ⟨_, _, _, _, _, E⟩ := F.secs
  obtain ⟨kp, hkp⟩ := (runCode F.list F.more W.execution).cpuProve
  exact ⟨kp, hkp, prove_each_execution hf F.list F.more W.prove W.execution hkp F.link E F.exec F.objects F.tables hRC hdk hge hL hmask hS hSw hrule F.legal F.apart hv hrate ht hbase h0⟩

/-- **The same for a later call with `POOL` set up**, as one premise (`CallOnFile`).
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem prove_warm_at_of_call {cd k ks ke : Nat} (W : RunPlaces b.k cd k ks ke) (hrule : CallRule b.m0) (F : CallOnFile b x R tb cell off M t) (hmask : PathMaskAt b.m0.dmem)
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (hge : GetenvDbgProfSpec b.rt b.rt.budget) (hL : HrkCallsOn e b.rt b.rt.budget eno V)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32) (hwarm : ¬ PoolUninit b.m0.dmem)
    (ht : Trace e) (hbase : (e 0).data.fsBase = Host.tp) (h0 : e 0 = ⟨b.m0, Host.addrOf b.k⟩) :
    ∃ kp, Placed ProverX64V3Clmul.Prove.CpuProve.code kp ∧
      (PublicationEnds e Unit PagesOf (fun _ ↦ False) (fun _ ↦ False) (LayoutStop e b.rt (execStack b) cd) kp cd b tb off R M t (PoolStartAt e b cd tb off x) x ∨
        ∃ n, StartRefusedAt b V eno e n ∨ StartEndlessAt b eno e n ∨ StartBlockedAt b e n) := by
  obtain ⟨_, _, _, _, _, E⟩ := F.secs
  obtain ⟨kp, hkp⟩ := (runCode F.list F.more W.execution).cpuProve
  exact ⟨kp, hkp, prove_warm_at hf F.list F.more W.prove W.execution hkp F.link E F.exec F.objects F.tables hRC hdk hge hL hmask hS hSw hrule F.legal F.apart hv hrate hwarm ht hbase h0⟩

end

/-- **Where each execution of a call of Prove stands, in a process that loaded a checked file.**
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_each_execution_on_loaded {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file. `hmask`: the value of the path's constant.
    (hX : lay.structuralOkExt spec X = true) {Lb Rf tp} (hok : proverFileOk spec lay X bs = true) (hmask : pathMaskFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr} {V : Seen} {eno : BitVec 64} {e : Nat → MachineState}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      (_hrule : CallRule b.m0)
      -- The process and the call. `hMx`: the memory of an earlier call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_C : CallRest b x R tb cell off M t)
      (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
      -- The library's contracts and the stacks. `hL`: the calls on `e` that ask for random bytes. They may refuse, ask again for ever, or have no return.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (_hge : GetenvDbgProfSpec b.rt b.rt.budget) (_hL : HrkCallsOn e b.rt b.rt.budget eno V)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The input.
      (_hf : ProverAsm.Model.Segments.eventsFit x.adv = true) (_hv : ProverAsm.Statement.ValidInput x) (_hrate : x.rho < 2 ^ 32)
      -- `e` is one execution from Prove's entry.
      (_ht : Trace e) (_hbase : (e 0).data.fsBase = Host.tp) (_h0 : e 0 = ⟨b.m0, Host.addrOf b.k⟩),
      ∃ kc, Placed ProverX64V3Clmul.Prove.CpuProve.code kc ∧
        (PublicationEnds e Unit PagesOf (TopoOwn e b.rt tb) (PoolOwn e b.rt tb off) (LayoutStop e b.rt (execStack b) cd) kc cd b tb off R M t (PoolStartAt e b cd tb off x) x ∨
          ∃ n, StartRefusedAt b V eno e n ∨ StartEndlessAt b eno e n ∨ StartBlockedAt b e n) := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb cell off Sw M t V eno e hk hld hrule P C hMx hRC hdk hge hL hS hSw hf hv hrate ht hbase h0
  exact prove_each_execution_of_call (hk ▸ hW) hrule (callOnFile_of_loaded hX hok hld P C hMx) (pathMask_of_file hX hmask hld) hRC hdk hge hL hS hSw hf hv hrate ht hbase h0

/-- **The same for the first call of a process.**
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_each_execution_on_loaded_first {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file. `hmask`: the value of the path's constant.
    (hX : lay.structuralOkExt spec X = true) {Lb Rf tp} (hok : proverFileOk spec lay X bs = true) (hmask : pathMaskFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb : BitVec 64} {off Sw : Nat}
      {V : Seen} {eno : BitVec 64} {e : Nat → MachineState}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      -- The process at its first call, and the call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_hF : FirstState proveImageAll tb b.m0.dmem)
      (_hrule : CallRule b.m0)
      (_hP : ProcessStart b.σ₀ tb off b.m0.dmem) (_I : ProveInput b x R)
      -- The library's contracts and the stacks. `hL`: the calls on `e` that ask for random bytes. They may refuse, ask again for ever, or have no return.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (_hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (_hge : GetenvDbgProfSpec b.rt b.rt.budget) (_hL : HrkCallsOn e b.rt b.rt.budget eno V)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The input.
      (_hf : ProverAsm.Model.Segments.eventsFit x.adv = true) (_hv : ProverAsm.Statement.ValidInput x) (_hrate : x.rho < 2 ^ 32)
      -- `e` is one execution from Prove's entry.
      (_ht : Trace e) (_hbase : (e 0).data.fsBase = Host.tp) (_h0 : e 0 = ⟨b.m0, Host.addrOf b.k⟩),
      ∃ kc, Placed ProverX64V3Clmul.Prove.CpuProve.code kc ∧
        (PublicationEnds e Unit PagesOf (TopoOwn e b.rt tb) (PoolOwn e b.rt tb off) (LayoutStop e b.rt (execStack b) cd) kc cd b tb off (InMem R b.m0.dmem) (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none
          (PoolStartAt e b cd tb off x) x ∨ ∃ n, StartRefusedAt b V eno e n ∨ StartEndlessAt b eno e n ∨ StartBlockedAt b e n) := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb off Sw V eno e hk hld P hF hrule hP I hRC hdk hge hL hS hSw hf hv hrate ht hbase h0
  exact prove_each_execution_of_call (hk ▸ hW) hrule (callOnFile_first hX hok (hk ▸ hW.prove) hld P hF hP I) (pathMask_of_file hX hmask hld) hRC hdk hge hL hS hSw hf hv hrate ht hbase h0

/-- **A later call of Prove with `POOL` set up, in a process that loaded a checked file**: on each execution, a case of `PublicationEnds` with no end inside a setup, or a place where the random
bytes were refused, are asked for again for ever, or a request has no return.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_warm_at_on_loaded {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file. `hmask`: the value of the path's constant.
    (hX : lay.structuralOkExt spec X = true) {Lb Rf tp} (hok : proverFileOk spec lay X bs = true) (hmask : pathMaskFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr} {V : Seen} {eno : BitVec 64} {e : Nat → MachineState}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      (_hrule : CallRule b.m0)
      -- The process and the call. `hMx`: the memory of an earlier call. `hwarm`: `POOL` is set up.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_C : CallRest b x R tb cell off M t)
      (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (_hwarm : ¬ PoolUninit b.m0.dmem)
      -- The library's contracts and the stacks. `hL`: the calls on `e` that ask for random bytes. They may refuse, ask again for ever, or have no return.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (_hge : GetenvDbgProfSpec b.rt b.rt.budget) (_hL : HrkCallsOn e b.rt b.rt.budget eno V)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The input.
      (_hf : ProverAsm.Model.Segments.eventsFit x.adv = true) (_hv : ProverAsm.Statement.ValidInput x) (_hrate : x.rho < 2 ^ 32)
      -- `e` is one execution from Prove's entry.
      (_ht : Trace e) (_hbase : (e 0).data.fsBase = Host.tp) (_h0 : e 0 = ⟨b.m0, Host.addrOf b.k⟩),
      ∃ kc, Placed ProverX64V3Clmul.Prove.CpuProve.code kc ∧
        (PublicationEnds e Unit PagesOf (fun _ ↦ False) (fun _ ↦ False) (LayoutStop e b.rt (execStack b) cd) kc cd b tb off R M t (PoolStartAt e b cd tb off x) x ∨
          ∃ n, StartRefusedAt b V eno e n ∨ StartEndlessAt b eno e n ∨ StartBlockedAt b e n) := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb cell off Sw M t V eno e hk hld hrule P C hMx hwarm hRC hdk hge hL hS hSw hf hv hrate ht hbase h0
  exact prove_warm_at_of_call (hk ▸ hW) hrule (callOnFile_of_loaded hX hok hld P C hMx) (pathMask_of_file hX hmask hld) hRC hdk hge hL hS hSw hf hv hrate hwarm ht hbase h0

end

#guard_axioms prove_each_execution
#guard_axioms prove_warm_at
#guard_axioms prove_each_execution_of_call
#guard_axioms prove_warm_at_of_call
#guard_axioms prove_each_execution_on_loaded
#guard_axioms prove_each_execution_on_loaded_first
#guard_axioms prove_warm_at_on_loaded

end ProverEnd
