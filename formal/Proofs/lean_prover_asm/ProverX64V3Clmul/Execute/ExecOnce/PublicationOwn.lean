module

public import ProverX64V3Clmul.Execute.ExecOnce.CallPublication
public import ProverX64V3Clmul.Execute.ExecOnce.EachCall
public import ProverX64V3Clmul.Execute.ExecOnce.SetupsKnown
import ProverX64V3Clmul.Execute.ExecOnce.CallRet
import ProverAsm.Heavy

/-!
# The published run in one given execution of Prove, and the way to it (x86-64)

**`publication_own_each`**: `r` is one execution from Prove's entry (`Trace`), of a legal call with a valid input whose hints fit, at a rate of 1 to 4, on which the statement's executor halts. `r` is in one of the cases of `PublicationOwn`, or a request for random bytes has no good end (refused, asked again for ever, or no return). The main case is `cpu::prove`'s
call and what `r` came to from there (`CallPublication`): the published run at 23, 69 and 118, the range error at 112, or a listed stop; with the way of `r` outside the three calls.

**The number of pages** is a parameter (`N`). The theorem is for `PagesOf`: the serial run's number, or one more if its cells fill their last page. `PagesExact` is the other form: the serial run's number alone. No theorem here has it.

**`publication_own_ends`** is the same for any sets of ends of the two setups with `SetupsEnd`, which is asked only where the pool is not set up at the entry. **`publication_own_later`**: a call with the pool set up has no end inside a setup.

**Not said**: that 23, 69, 118 and 112 are first arrivals among all states of `r` (`CallPublication.lean`). What follows 118 and 112. Anything of an input on which the executor does not halt.

**Open**: the premises on `POOL`'s setup, above all the bound on the threads and the contract of a new thread's start (`SpawnExternal`); `HrkCallsOn`; the real caller's state. The exact list of `TOPOLOGY`'s stops. The case `other` of the sets of the setups' ends (`OwnEnd`): another way of the machine through the same call reaches the stop.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Contract.Prove.Handoff (ProgramPowersAt)
open ProverAsm.Contract.Layout (LayoutOfFragErr TablesBuilt proveLayoutOfLoc)
open ProverAsm.Runtime.Hrk (HrkCallsOn PathMaskAt)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (NoneYet OrOff SetupEndOn SetupsEnd TopoOwn Trace)
open ProverAsm.Contract.Bus.Callees (layoutOfLabel)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open ProverX64V3Clmul.Shim.StartK (StartBlockedAt StartEndlessAt StartRefusedAt)


@[expose] public section

/-- **What one execution `r` of a call of Prove from `b` came to**, for an input on which the statement's executor halts.

- `called`: Prove's call of `cpu::prove` at the place `c`, after `start`'s return at `i`, on the program that `start` made (`ProveCall`); `way`: what `r` came to from there (`CallPublication`): the published run, or a listed stop;
- `early`: after `start`'s return Prove has returned with status 4 (`ALLOC_FAILED`): the return registers, the memory and the process there (`EarlyBack`). `before`: up to there `r` made no call of `cpu::prove` with the facts of `ProveCall`. That `r` was not at this address at all is not said;
- `startup`: the first failed allocation of `r`. `before`: as for `early`. So a run with a call before it is in `called`. -/
inductive PublicationOwn [CallShape] [Host] (r : Nat → MachineState) (Block : Type) (N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop) (Et Ep : MachineState → Prop) (Ly : MachineData → Nat → Nat → Prop) (kp ke : Nat)
    (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (t : Option ProverX64V3Clmul.Hints.GPowHdr) (x : Input) : Prop
  | called {i c : Nat} {m : MachineData} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} (call : ProveCall r b tb off M t x i c σ program bl m) (way : CallPublication r Block N Et Ep Ly kp ke b tb off x σ program bl m c)
  | early {i n : Nat} (order : i ≤ n) (started : StartReturned callRepr b tb x (r i)) (back : EarlyBack (Block := Block) noRun b tb off M x (r n)) (status : ProverAsm.Statement.status (r n).data = 4)
      (before : NoneYet (fun c ↦ ∃ i σ program bl m, ProveCall r b tb off M t x i c σ program bl m) n)
  | startup {n : Nat} (stop : AllocAbort (r n)) (first : ∀ j < n, ¬ AllocAbort (r j)) (before : NoneYet (fun c ↦ ∃ i σ program bl m, ProveCall r b tb off M t x i c σ program bl m) n)

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc kp ke : Nat} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : LeanVM.Semantics.Execution x.prog} {Et Ep : MachineState → Prop}

/-- A pool that is set up at Prove's entry is set up at the call of `cpu::prove`. -/
theorem pool_stays [CallShape] {Hm : DataMem → BitVec 64 → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (A : AtProve b tb cell off Hm x σ program bl m) (hu : ¬ PoolUninit b.m0.dmem) : ¬ PoolUninit m.dmem := by
  obtain ⟨_, _, h, -⟩ := vocab_iff.1 A.shared.shared.1
  exact (h.thr.2 hu).2

/-- **The way to the published run and on in one given execution of Prove**, for any ends `Et`, `Ep` of the two setups. -/
theorem publication_own_ends {V : Hrk.Seen} {eno : BitVec 64}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution from Prove's entry.
    {r : Nat → MachineState} (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- Only where the pool is not set up at the entry: the ends of the two setups that are allowed, `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`. `setupsEnd_run` gives them with no premise, `setupsEnd_known` with named ends for `POOL`.
    (hN : PoolUninit b.m0.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) b.rt tb off)
    -- The random bytes: what the single calls of the five functions that ask for them may do on `r`: they refuse, they ask for the same call again for ever, or they have no return.
    (hL : HrkCallsOn r b.rt b.rt.budget eno V)
    -- The 16 bytes of the constant `.LCPI1124_0` at the entry. A checked and loaded file has them (`pathMask_of_loaded`, `pathMask_of_check`). `hT0`: `TABLES` is not at address 0.
    (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The statement's executor halts.
    (hex : LeanVM.Prover.Exec.execute x.prog x.input x.adv = .ok ex) :
    PublicationOwn r Block PagesOf Et Ep (LayoutStop r b.rt (execStack b) ke) kp ke b tb off M t x ∨ ∃ i, StartRefusedAt b V eno r i ∨ StartEndlessAt b eno r i ∨ StartBlockedAt b r i := by
  obtain rfl := I.cellEq
  have called : ∀ {i c σ program bl m}, ProveCall r b tb off M t x i c σ program bl m → PublicationOwn r Block PagesOf Et Ep (LayoutStop r b.rt (execStack b) ke) kp ke b tb off M t x := fun {i c σ program bl m} h ↦
    .called h (call_publication hf hl hm hke hkp L E B hge h1 h2 h3 hv hρ hr hex (fun n _ ↦ h0 ▸ hr.runs (Nat.zero_le n)) h.call h.apart h.loaded h.tables h.entry fun hu ↦ hN (Classical.byContradiction fun h0 ↦ pool_stays h.call h0 hu))
  have startup : ∀ {i}, AllocAbort (r i) → PublicationOwn r Block PagesOf Et Ep (LayoutStop r b.rt (execStack b) ke) kp ke b tb off M t x := fun {i} h ↦ by
    classical
    have hx : ∃ j, AllocAbort (r j) := ⟨i, h⟩
    by_cases hy : ∃ c ≤ Nat.find hx, ∃ i σ program bl m, ProveCall r b tb off M t x i c σ program bl m
    · obtain ⟨c, -, _, _, _, _, _, h⟩ := hy
      exact called h
    · exact .startup (Nat.find_spec hx) (fun _ hj ↦ Nat.find_min hx hj) fun c hc h ↦ hy ⟨c, hc, h⟩
  refine (entry_on_trace (G := fun _ ↦ PublicationOwn r Block PagesOf Et Ep (LayoutStop r b.rt (execStack b) ke) kp ke b tb off M t x ∨ ∃ i, StartRefusedAt b V eno r i ∨ StartEndlessAt b eno r i ∨ StartBlockedAt b r i) hp L I hr h0
    (startOnTrace_calls hl B hT0 hr hL I.image hmask) (fun i h ↦ .inr ⟨i, h⟩) (fun i h ↦ .inl (startup h)) fun s hs _ ↦ .done _ fun i _ hi ↦ ⟨i, Nat.le_refl _, .inl ?_⟩).elim fun _ h ↦ h
  subst hi
  obtain ⟨c, hic, h⟩ := (call_of_started_built (C₀ := noRun (Block := Block)) hl hp hlk hxo B I hMx hs).along_trace hr rfl
  rcases h with (h | h) | ⟨hpc, σ, program, bl, h, htab⟩
  · by_cases hy : ∃ c' ≤ c, ∃ i σ program bl m, ProveCall r b tb off M t x i c' σ program bl m
    · obtain ⟨c', -, _, _, _, _, _, h⟩ := hy
      exact called h
    have hbuf : ¬ (b.cap ≠ 0 ∧ b.buf.toNat = 0) := fun ⟨h1, h2⟩ ↦ (I.hyp.output.2.2.2.2 h1).1 (BitVec.eq_of_toNat_eq h2)
    exact .early hic hs h ((noRun_status hv (by omega) hbuf h.ret.2.2.2.2.1).resolve_right fun h ↦ h.1 hρ) fun c' hc h ↦ hy ⟨c', hc, h⟩
  · exact startup h
  have hret := h.ret
  obtain ⟨A, hap, hld, -, -⟩ := h
  obtain ⟨m, hc⟩ : ∃ m, r c = ⟨m, Kraken.label! cpuProveLabel⟩ := ⟨(r c).data, by rw [← hpc]⟩
  rw [hc] at A hap hld htab hret
  exact called ⟨hic, hs, hc, hret, A, hap, hld, htab⟩

/-- **The published run in one given execution of Prove.** `TOPOLOGY`'s setup may stop at any stop entry, in the call that `r` makes (`TopoOwn`); `POOL`'s only at the named ends of `SetupEndOn`. -/
theorem publication_own_each {V : Hrk.Seen} {eno : BitVec 64} {Sp S0 k0 k1 kl St lib : Nat} {At : Attrs} {K : PthreadKeys} {W : MachineState → Prop}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution from Prove's entry.
    {r : Nat → MachineState} (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- `POOL`'s setup: few threads at each entry of it on `r`, its placed code, its stack in the library's, and the contracts of what it calls. `W`: the ends of a new thread's start.
    (hfew : ∀ p T, (r p).pc = Kraken.label! poolInitLabel → TopologyAt T (r p).data.dmem → T < threadCap) (hb : initStack Sp ≤ b.rt.budget) (hp0 : Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hloop : LoopPlaced kl) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal b.rt Sp S0 off At K St lib W)
    (hS : S0 + 400 ≤ Sp) (hS' : 416 ≤ Sp) (hmal : MallocSpec b.rt S0) (hre : ReallocSpec b.rt S0) (hpos : PosixMemalignSpec b.rt Sp) (hmc : MemcpySpec S0) (hcxa : CxaThreadAtexitSpec b.rt S0)
    (htls : TlsGetAddrSpec b.rt Sp tb) (hplt : PltJmp "__tls_get_addr")
    -- The random bytes: what the single calls of the five functions that ask for them may do on `r`: they refuse, they ask for the same call again for ever, or they have no return.
    (hL : HrkCallsOn r b.rt b.rt.budget eno V)
    -- The 16 bytes of the constant `.LCPI1124_0` at the entry. A checked and loaded file has them (`pathMask_of_loaded`, `pathMask_of_check`). `hT0`: `TABLES` is not at address 0.
    (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The statement's executor halts.
    (hex : LeanVM.Prover.Exec.execute x.prog x.input x.adv = .ok ex) :
    PublicationOwn r Block PagesOf (TopoOwn r b.rt tb) (SetupEndOn kl W b.rt tb off r) (LayoutStop r b.rt (execStack b) ke) kp ke b tb off M t x ∨ ∃ i, StartRefusedAt b V eno r i ∨ StartEndlessAt b eno r i ∨ StartBlockedAt b r i :=
  publication_own_ends hf hl hm hp hke hkp L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hr h0 (fun _ ↦ setupsEnd_known hr B hfew hb hp0 hp1 hloop hP H hS hS' hmal hre hpos hmc hcxa htls hplt) hL hmask hT0 hex

/-- **The published run in one given execution of a later call of Prove**, where the pool is set up at the entry. No end inside a setup is listed: a listed stop is a failed allocation (`listedStop_none`). -/
theorem publication_own_later {V : Hrk.Seen} {eno : BitVec 64}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution from Prove's entry.
    {r : Nat → MachineState} (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The pool is set up at the entry.
    (hpool : ¬ PoolUninit b.m0.dmem)
    -- The random bytes: what the single calls of the five functions that ask for them may do on `r`: they refuse, they ask for the same call again for ever, or they have no return.
    (hL : HrkCallsOn r b.rt b.rt.budget eno V)
    -- The 16 bytes of the constant `.LCPI1124_0` at the entry. A checked and loaded file has them (`pathMask_of_loaded`, `pathMask_of_check`). `hT0`: `TABLES` is not at address 0.
    (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The statement's executor halts.
    (hex : LeanVM.Prover.Exec.execute x.prog x.input x.adv = .ok ex) :
    PublicationOwn r Block PagesOf (fun _ ↦ False) (fun _ ↦ False) (LayoutStop r b.rt (execStack b) ke) kp ke b tb off M t x ∨ ∃ i, StartRefusedAt b V eno r i ∨ StartEndlessAt b eno r i ∨ StartBlockedAt b r i :=
  publication_own_ends hf hl hm hp hke hkp L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hr h0 (fun h ↦ absurd h hpool) hL hmask hT0 hex

/-- With no allowed end of a setup, a listed stop is a failed allocation. -/
theorem listedStop_none {q : MachineState} (h : ListedStop (fun _ ↦ False) (fun _ ↦ False) b tb off q) : AllocAbort q :=
  h.resolve_right fun h ↦ h.elim (fun ⟨_, _, _, _, h⟩ ↦ h.1) fun ⟨_, _, _, _, _, h⟩ ↦ h.1

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.publication_own_ends
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.publication_own_each
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.publication_own_later
