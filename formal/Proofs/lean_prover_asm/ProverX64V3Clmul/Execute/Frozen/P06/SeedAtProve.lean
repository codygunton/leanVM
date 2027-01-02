module

public import ProverX64V3Clmul.Execute.Frozen.P06.EventsAtProve
public import ProverX64V3Clmul.Execute.Frozen.P06.SeedFixed
public import ProverX64V3Clmul.Execute.ExecOnce.PublicationEnds
public import ProverX64V3Clmul.Shim.StartK.PathMaskEntry
import ProverX64V3Clmul.Execute.ExecOnce.CallRet
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.OnceTotal
import ProverX64V3Clmul.Execute.ExecOnce.StartTrace
import ProverX64V3Clmul.Shim.StartK.PlacedOfList
import ProverAsm.Contract.Prove.PublishCaller
import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Heavy

/-!
# Both P.06 texts at the prover's own calls (x86-64)

`r` is one execution of the prover from its C entry `b`, in a legal call (`LegalCall`) on a valid input.

- **`seed_at_prove`**: `r` comes to the call of `start`, where the first clause of `P06SeedFixed` has its premises (`StartMeets`). It comes to a call of `execute_once`, where the second clause has them (`OnceMeets`); or in the place of it Prove returns before this call, an
  allocation fails, or a request for random bytes does not give them (`BeforeOnce`).
- **`events_at_prove`**: the same for `P06EventsFixed`, from the call of `execute_once` with segments on (`EventsAtRun`: the call of `segments::run` and each of its passes).

`StartMeets.goes`, `OnceMeets.goes`: with these premises the clause gives its conclusion at this state. So no premise is left out.

**The premises that stay**, in groups:

- the linked file and its image: `ListPlaced`, `MorePlaced`, the places of the code, `BuildRunLink`, `ExecLink`, `ExecOnlyAt`, `PathMaskAt`, `TABLES` not at the address 0;
- the library and the stacks: `ProveLibraryDf`, and the bounds `h1` to `h3`; `HrkCallsOn`, on the calls of `r` that ask for random bytes; `GetenvDbgProfSpec`: `DBG_PROF` is not set, an approved limit;
- the call: `LegalCall`, a valid input, a rate from 1 to 4, a statement whose executor halts; for the events `eventsFit`, an approved limit;
- only for a process with no pool: `SetupConditions` at Prove's entry.

It speaks of the setups that the runs from there call. No theorem gives it for a process.
-/

namespace Frozen.P06

open NativeRustcX64 ProverAsm.Runtime
open LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (eventsFit)
open ProverAsm.Runtime.Hrk (HrkCallsOn PathMaskAt Seen)
open ProverAsm.Runtime.Spawn (StartRefused)
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul
open ProverX64V3Clmul.DispKit (Later NamedSetupStop Runs SetupConditions Trace later_of_eventually)
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Shim.StartK (StartPreK startWrites StartRefusedAt StartEndlessAt StartBlockedAt)

@[expose] public section

/-- **The premises of the first clause of `P06SeedFixed` at the place `i` of `r`.** -/
structure StartMeets [Host] (rt : Runtime) (startStack L : Nat) (tls : BitVec 64) (x : Input) (V : Seen) (e : BitVec 64) (r : Nat → MachineState) (i : Nat) : Prop where
  place : ∃ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k ∧ (r i).pc = Host.addrOf k
  trace : Trace r
  base : (r 0).data.fsBase = Host.tp
  calls : HrkCallsOn r rt L e V
  pre : ∃ σ R buf cap, σ.tls 0 = tls ∧ StartPreK rt startStack (StartWrites tls) tls σ x R buf cap (r i).data
  mask : PathMaskAt (r i).data.dmem

/-- **The premises of the second clause of `P06SeedFixed` at the state `st`**, for the call `c`, that the run `w` makes. -/
structure OnceMeets [Host] (rt : Runtime) (L : Nat) (tls cell : BitVec 64) (off kl : Nat) (x : Input) (p : ProverAsm.Model.Shim.Program) (c : ExecOnce.Call) (seg : Bool) (w : RunStart) (st : MachineState) : Prop where
  data : st.data = c.m0
  runtime : c.rt = rt
  thread : c.σ.tls 0 = tls
  room : OnceRoom L c
  code : ∃ k ke ks, st.pc = Host.addrOf k ∧ Placed ExecuteExecuteOnce.code k ∧ Placed ExecuteMem.code ke ∧ Placed SegmentsRun.code ks
  program : Shim.StartProgram x p
  tables : WordAt c.m0.dmem (addrOf gPowTablesLabel + 48#64) 4 0
  frame : c.mf = p.decoded.mainFrame ∧ c.mf < maxCells
  names : c.names = p.decoded.witness.map Prod.fst
  pool : ∃ pool : PoolSt, pool.At c.σ (c.σ.tls 0) cell off c.m0.dmem
  call : SeedCallFacts tls off x p c seg w
  setups : PoolUninit w.m0.dmem → SetupConditions rt tls off kl StartRefused st

/-- **What stands in `r` in the place of a call of `execute_once`**, at the place `k`: Prove returned before `cpu::prove`'s call, an allocation failed, or a request for random bytes, in the call of `start`, does not give them. -/
def BeforeOnce [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (x : Input) (V : Seen) (e : BitVec 64) (r : Nat → MachineState) (k : Nat) : Prop :=
  EarlyBack (Block := Block) noRun b tb off M x (r k) ∨ AllocAbort (r k) ∨ StartRefusedAt b V e r k ∨ StartEndlessAt b e r k ∨ StartBlockedAt b r k

end

public section

variable [H : Host] {fns : List (Kraken.Label × List Directive)} {rt : Runtime} {startStack L Sw off kl : Nat} {tls cell : BitVec 64}

/-! ## The premises are all -/

/-- **The first clause gives its conclusion at this place.** -/
theorem StartMeets.goes {x : Input} {V : Seen} {e : BitVec 64} {r : Nat → MachineState} {i : Nat} (h : StartMeets rt startStack L tls x V e r i) (hRC : RuntimeContracts rt L Sw tls cell off) (hG : GetenvDbgProfSpec rt L)
    (hF : SeedLinked fns) (hdk : ProverX64V3Clmul.DispKit.LibDf rt L tls off) (hS : SeedStacks startStack L Sw) :
    ∃ σ j, i ≤ j ∧ ((r j).pc = retOf (r i).data ∧ rspOf (r j).data = rspOf (r i).data + 8#64 ∧ StartPostTables rt startStack σ x (r i).data (r j).data ∨ AllocationAbort (r j) ∨ RandomBytesEnd r V e i j) := by
  obtain ⟨⟨k, hk, hpc⟩, ht, hb, hL, ⟨σ, R, buf, cap, h1, h2⟩, h3⟩ := h
  exact ⟨σ, (p06_seedFixed hRC hG hF hdk hS).1 k hk r i V e ht hb hL σ x R buf cap (r i).data (by rw [← hpc]) h1 h2 h3⟩

/-- **The second clause gives its conclusion at this state**: the interpreter's call, of which the first facts stand here, or an end with a name. -/
theorem OnceMeets.goes {x : Input} {p : ProverAsm.Model.Shim.Program} {c : ExecOnce.Call} {seg : Bool} {w : RunStart} {st : MachineState} (h : OnceMeets rt L tls cell off kl x p c seg w st) (hRC : RuntimeContracts rt L Sw tls cell off)
    (hG : GetenvDbgProfSpec rt L) (hF : SeedLinked fns) (hdk : ProverX64V3Clmul.DispKit.LibDf rt L tls off) (hS : SeedStacks startStack L Sw) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocationAbort st' ∨ (PoolUninit w.m0.dmem ∧ NamedSetupStop rt tls off kl StartRefused st st') ∨
      SegRun.Top.SeedCall c st'.data ∧ NoWrap (reg st'.data .rsi) 48 ∧ WalkMem.InsMatch (planOf p) x.prog) st := by
  obtain ⟨d, pc⟩ := st
  obtain ⟨rfl, h1, h2, h3, ⟨k, ke, ks, rfl, a1, a2, a3⟩, h4, h5, h6, h7, ⟨pool, h8⟩, h9, h10⟩ := h
  obtain ⟨-, H, -, g⟩ := p06_seedFixed (startStack := startStack) hRC hG hF hdk hS
  exact (g x p c seg k ke ks pool w kl h1 h2 h3 a1 a2 a3 h4 h5 h6.1 h6.2 h7 h8 h9 h10).mono fun _ h ↦ h.imp_right (.imp_right fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)

/-! ## The premises hold -/

/-- **`SeedLinked` for the pinned prover.** -/
theorem seedLinked_of (hl : ListPlaced) (hm : MorePlaced) (hT0 : addrOf gPowTablesLabel ≠ 0) : SeedLinked pinnedFns :=
  ⟨⟨List.append_subset.2 ⟨List.append_subset.2 ⟨startCode_seedCode_sub, seedExtraCode_sub⟩, randomCode_sub⟩, fun f hf ↦ (List.mem_append.1 hf).elim (hl f) (hm f)⟩, hT0⟩

variable {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R M : BitVec 64 → Prop} {t : Option GPowHdr} {tb eno : BitVec 64} {V : Seen} {S Sc cd k ks ke : Nat} {ex : Execution x.prog} {r : Nat → MachineState}

/-- **One execution of the prover from its entry comes to the call of `start` with the premises of the first clause.**
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem start_at_prove (hl : ListPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (L : BuildRunLink) (_hrule : CallRule b.m0) (I : LegalCall b x R tb cell off M t) (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    (hL : HrkCallsOn r b.rt b.rt.budget eno V) (hmask : PathMaskAt b.m0.dmem) : ∃ i, StartMeets b.rt b.S b.rt.budget tb x V eno r i := by
  obtain ⟨i, -, m, hi, hat, hpre, -⟩ := (to_start (PR := shimRepr) I.hyp I.image hp L.path I.hole I.ready.random I.live fun q hq hx ↦
    I.apart q (.inl (.inl (.inl (I.ready.tablesMem q hq)))) (.inr (.inl hx))).along_trace hr hbase h0
  obtain ⟨ks, hks⟩ : ∃ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k :=
    hl (_, _) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 9) (a := ProverAsm.Statement.X64.proveFns) rfl, List.mem_of_getElem? (i := 8) rfl⟩)
  refine ⟨i, ⟨ks, hks, by rw [hi]; exact hks.label (j := 0) rfl⟩, hr, hbase, hL, ⟨b.σ₀, R, b.buf, b.cap, I.ready.toReadyState.poolSt.elim fun _ h ↦ h.1.tls, by rw [hi]; exact startPre_fixed hpre⟩, by
    rw [hi]; exact ProverX64V3Clmul.Shim.StartK.pathMask_start I.image (ProverX64V3Clmul.Shim.StartK.pathMaskImage_iff.2 hmask) hat⟩

/-- **One execution of the prover from its entry comes to a call of `execute_once`** (`OwnOnce`); or in the place of it to a `BeforeOnce`.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem own_at_prove (Block : Type) {So : Nat} (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (B : ProveLibraryDf b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off)
    (_hrule : CallRule b.m0)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    (hL : HrkCallsOn r b.rt b.rt.budget eno V) (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf gPowTablesLabel ≠ 0) :
    ∃ n, AtOwnOnce b tb off So (callMem tb M t) x (r n) ∨ BeforeOnce Block b tb off M x V eno r n := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcp⟩ := K.cpuProve
  obtain ⟨_, hcw⟩ := K.executeWith
  have b1 := B.build
  have b2 := B.once
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  refine entry_on_start (G := fun n ↦ AtOwnOnce b tb off So (callMem tb M t) x (r n) ∨ BeforeOnce Block b tb off M x V eno r n) hp L I hr hbase h0 (startOnTrace_calls hl B hT0 hr hbase hL I.image hmask)
    (fun k h ↦ .inr (.inr (.inr h))) (fun k h ↦ .inr (.inr (.inl h))) fun r1 hr1 hruns ↦ ?_
  have done : ∀ {st : MachineState}, (AtOwnOnce b tb off So (callMem tb M t) x st ∨ EarlyBack (Block := Block) noRun b tb off M x st ∨ AllocAbort st) →
      Later r 0 (fun n ↦ AtOwnOnce b tb off So (callMem tb M t) x (r n) ∨ BeforeOnce Block b tb off M x V eno r n) st := fun h i _ hi ↦ by
    subst hi
    exact ⟨i, Nat.le_refl _, h.imp_right (.imp_right .inl)⟩
  refine ((ProverX64V3Clmul.DispKit.eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (call_of_started_owned (C₀ := noRun (Block := Block)) hl hp hlk hxo B I hMx hr1))).bind fun st ⟨h, hr2⟩ ↦ ?_
  rcases h with h | ⟨hpc, σ0, program, bl0, C, htab, Lw, hpre, hin, hLw⟩
  · exact .done _ (done (.inr h))
  obtain ⟨m0, pc⟩ := st
  obtain rfl : pc = Kraken.label! cpuProveLabel := hpc
  have hruns0 : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m0, Kraken.label! cpuProveLabel⟩ := hruns.trans (hr2.mono fun _ h ↦ h.elim)
  have hs : PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (callMem tb M t m0.dmem) m0 := publish_start C.1.pre C.1.shared C.2.1 hρ L.path
  refine (ProverX64V3Clmul.DispKit.eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (once_of_prove (V := publishVocab tb off σ0 m0 m0.dmem) (Sc := b.S - 1024) (So := So) hcp hcw hρ hpre ⟨tabled_start hs.shared.1, hs.shared.2⟩ hin C.1.shared.hole
    (fun q hq ↦ C.1.shared.live q (.inl hq)) hlib.1 (by omega) (by omega))).mono fun st' ⟨⟨h1, bl, seg, h2⟩, hr3⟩ ↦ done (.inl ⟨h1, program, bl0, σ0, m0, bl, seg, ?_⟩)
  obtain ⟨h3, h4⟩ := h2.own hLw
  obtain ⟨m, pc⟩ := st'
  obtain rfl : pc = _ := h1
  exact ⟨C.1.made, C.1.shared, hruns0, hs, C.2.2.1, htab, h3, h4, hr3⟩

/-- **Both clauses of `P06SeedFixed` apply in each execution of the prover from its entry**: at the call of `start`, and at the call of `execute_once`, or in the place of the second one stands a `BeforeOnce`. The premises: see the module's docstring.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem seed_at_prove (Block : Type)
    -- The linked file and its image.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd) (hpl : Placed ExecuteExecuteOnce.code k)
    (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke) (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: an approved limit.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hrule : CallRule b.m0)
    -- The call.
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex)
    -- One execution from the entry, and its calls that ask for random bytes.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) (hL : HrkCallsOn r b.rt b.rt.budget eno V)
    -- Only for a process with no pool.
    (hC : PoolUninit b.m0.dmem → SetupConditions b.rt tb off kl StartRefused ⟨b.m0, Host.addrOf b.k⟩) :
    (RuntimeContracts b.rt b.rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off ∧ GetenvDbgProfSpec b.rt b.rt.budget ∧ SeedLinked pinnedFns ∧ ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off ∧ SeedStacks b.S b.rt.budget Sw) ∧
      (∃ i, StartMeets b.rt b.S b.rt.budget tb x V eno r i) ∧
      ∃ n, (∃ p c seg w, OnceMeets b.rt b.rt.budget tb (tb + addrOf workerIdDtpoffLabel) off kl x p c seg w (r n)) ∨ BeforeOnce Block b tb off M x V eno r n := by
  obtain ⟨hst, hroom⟩ := seedStacks_of_library B h1 h2 h3
  refine ⟨⟨B.contracts, hge, seedLinked_of hl hm hT0, B.df, hst⟩, start_at_prove hl hp L hrule I hr hbase h0 hL hmask, ?_⟩
  obtain ⟨n, ⟨hpc, p, bl0, σ0, m0, bl, seg, A⟩ | h⟩ := own_at_prove Block hl hm hp hcd L hlk hxo B hrule I hMx hρ hr hbase h0 hL hmask hT0
  swap
  · exact ⟨n, .inr h⟩
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv A.made hex
  obtain ⟨a1, a2, a3, a4, ⟨pool, a5⟩, a6⟩ := seedCall_facts A hv hser
  obtain rfl : σ0.tls 0 = tb := a5.tls
  exact ⟨n, .inl ⟨p, ⟨b.rt, S + segRunFrame, σ0, p.decoded.witness.map Prod.fst, p.decoded.mainFrame, (r n).data⟩, seg, _, rfl, rfl, rfl, hroom _ rfl, ⟨k, ke, ks, hpc.trans (hpl.label (j := 0) rfl), hpl, hke, hks⟩, a1, a2, ⟨rfl, a3⟩, rfl,
    ⟨pool, a5⟩, a4, fun hu ↦ setupConditions_later (hC (a6 hu)) (h0 ▸ hr.runs (Nat.zero_le n))⟩⟩

/-- **Each clause of `P06EventsFixed` applies in each execution of the prover from its entry**, from a call of `execute_once` with segments on, at each pass; or in the place of this call stands a `BeforeOnce`. A call without segments has one walk only: there the first clause applies.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem events_at_prove (Block : Type)
    -- An approved limit: each segment has room for its events.
    (hf : eventsFit x.adv = true)
    -- The linked file and its image.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd) (hpl : Placed ExecuteExecuteOnce.code k)
    (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke) (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: an approved limit.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hA : ProverX64V3Clmul.DispKit.LibraryAnswers b.rt b.rt.budget tb) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hrule : CallRule b.m0)
    -- The call.
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex)
    -- One execution from the entry, and its calls that ask for random bytes.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) (hL : HrkCallsOn r b.rt b.rt.budget eno V)
    -- Only for a process with no pool.
    (hC : PoolUninit b.m0.dmem → SetupConditions b.rt tb off kl StartRefused ⟨b.m0, Host.addrOf b.k⟩)
    -- The linkage table's entry of `__tls_get_addr` does not pass the launch of a dispatch, and the setup of `POOL`, with no pool, not the join.
    (hplt : @PltJmp (ProverX64V3Clmul.DispKit.cutHost H (ks + 2006)) "__tls_get_addr") (hcode : PoolUninit b.m0.dmem → ProverX64V3Clmul.DispKit.PoolCodeAt (ks + 2131) b.rt tb off kl) :
    ∃ n, EventsAtRun (NamedStop b tb off kl) b.rt b.rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off kl r n ∨ BeforeOnce Block b tb off M x V eno r n ∨
      ∃ p j, n ≤ j ∧ (NamedStop b tb off kl (r j) ∨ ∃ c, WalkMeets b.rt b.rt.budget c (firstState x p) .never (r j)) := by
  obtain ⟨n, ⟨hpc, p, bl0, σ0, m0, bl, seg, A⟩ | h⟩ := own_at_prove Block hl hm hp hcd L hlk hxo B hrule I hMx hρ hr hbase h0 hL hmask hT0
  · cases seg with
    | true => exact ⟨n, .inl (events_at_own hf hl hm hpl hks hke L B hA hge h1 h2 h3 hv hex hC hplt hcode A hr hbase h0 (by rw [← hpc]))⟩
    | false => exact ⟨n, .inr (.inr ⟨p, serial_at_own hl hm hpl hks hke L B hge h1 h2 h3 hv hex hC A hr hbase h0 (by rw [← hpc])⟩)⟩
  · exact ⟨n, .inr (.inl h)⟩

end

end Frozen.P06

#guard_axioms Frozen.P06.StartMeets.goes
#guard_axioms Frozen.P06.OnceMeets.goes
#guard_axioms Frozen.P06.start_at_prove
#guard_axioms Frozen.P06.own_at_prove
#guard_axioms Frozen.P06.seed_at_prove
#guard_axioms Frozen.P06.events_at_prove
