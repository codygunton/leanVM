module

public import ProverX64V3Clmul.Execute.ExecOnce.ProveBuildFirst
public import ProverX64V3Clmul.Shim.StartK.RandomStateMasked

/-!
# P.09 and P.10: the build in one execution of Prove, the statements

`P09` and `P10` are the statement of `prove_build_first_on` (`BuildEach`), on each modeled execution `r` from the entry of the C shim `leanvm_prover_prove`, placed at `b.k`. **They are not `Frozen.P09` and `Frozen.P10`**, which start at 118 of `prove_execution` for every state with `Entry`.
One text gives both rows. P.09's part is the first place of `FirstPlaces`: 1856, with `WindowAt`. P.10's part is the rest: the join at 2009 with
the state's words, the packet at 2656 and, after the trace's drop, at 2658 (`PacketPlaces`), for one state of the pool and one witness. Each place
is that or a stop of the build (`StopAt`) after the cuts that it passed, and at the stop or later a stop entry (`StopEntry`). Each place before, from
the last cut on, at the next cut's address is inside a dispatch of the pool (`CutOrStopFirst`, `InDispatch`). Before the build's start, and on an
execution that is never there, each place at the address of 118, of a cut or of Prove's return, before the start or the end that the text names, is
inside a dispatch too (`FirstOrStartEnd`, `WrongPlace`).

**Premises left.**
- *Linked file:* the placed code (`ListPlaced`, `MorePlaced`, the shim, `prove_execution`, `execute_once`, `segments::run`, `execute`'s memory
  walk), the link (`BuildRunLink`, `LayoutSecs`, `ExecLink`) and the executor's read-only objects at the entry (`ExecOnlyAt`). That the real file
  meets them is not shown.
- *Runtime:* the C library's answers (`LibraryAnswers`); what is neither the prover's code nor a dispatch passes none of these five addresses, nor
  `drain`'s entry (`PassesFront`): the setups of `TOPOLOGY` and `POOL`, the stub of `__tls_get_addr`, `getenv` of `DBG_PROF`, and each request for
  random bytes up to its return; the return address is in neither the prover's code nor the C library's; the library's contracts and stacks (`ProveLibraryDf`, with `LibDf`: only `bcmp` and the two setups return with the direction flag
  clear), `getenv` of
  `DBG_PROF` (`GetenvDbgProfSpec`), the three stack bounds `h1`–`h3`, the tables' label at a nonzero address (`hT0`), the contracts of the five
  functions that `start` asks for random bytes, on the execution `r` (`HrkCallsOn`: what holds if a call returns; not that it returns, nor that
  it succeeds), and the 16 bytes of the path's constant at `.LCPI1124_0` at the entry (`PathMaskAt`). No contract of `start` is a premise.
- *Earlier ends and the caller:* the legal call of the shim (`LegalCall`), the memory of an earlier call off the executor's read-only objects
  (`hMx`), a valid input with rate 1 to 4, the statement's executor halts on it, with its replay's facts (`ReplayFacts`, `ReplayParts`), and
  `md.Ok x.adv` (nothing for `md = .any`; `eventsFit` for `md = .alloc`).

**Ends beside the window and the packet.** In the case that `r` is at no state at 118 with `BuildStart`: Prove's return before `cpu::prove`'s call
(`EarlyBack`; status 4 where the callees have no run), its return with status 18 (`LateBack`), and the stops that `RunStop` lists (`start`,
`execute_once`, `segments::run`, `layout_of`, `TOPOLOGY`'s setup). That case does not exclude a state at 118 with `Entry` alone. And, again
with no state of `r` at 118 with `BuildStart` (`FirstOrStartEnd`): `start` got no random bytes, as the system refused them (`StartRefusedAt`),
or they are asked again for ever (`StartEndlessAt`), or a request has no answer (`StartBlockedAt`).

**What three constants say here.** `Entry` is a conclusion (in `BuildStart`).
- `TraceAt`, at 118 and at 2656: the bytecode counts' buffer is a `Vec32At`, so its alignment is 4, not 8.
- `LinkOk`, at 118: tables of equal bytes may share an address (`groups` is `GroupApart`).
- `PoolPlaces`, at 118 (a warm pool), 2656 and 2658: it has the clause `words : WordsOff`.
-/

namespace ProverAsm.Wave0.Build

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.DispKit (Trace LibraryAnswers)
open ProverAsm.Runtime.Hrk (HrkCallsOn PathMaskAt Seen)

@[expose] public section

/-- **One execution of Prove comes to the build's start, and from there to the window and to the packet**; or it is at no state at 118 with
`BuildStart`, and Prove returned, or it is at a listed state, or `start` got no random bytes (`FirstOrStartEnd`). The text of `prove_build_first_on`,
the one statement of `P09` and `P10`.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
def BuildEach [Host] : Prop :=
  ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
    {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
    {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}
    {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode}
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    (_hmd : md.Ok x.adv)
    -- The placed code.
    (_hl : ListPlaced) (_hm : MorePlaced) (_hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (_hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (_hpl : Placed ExecuteExecuteOnce.code k) (_hks : Placed SegmentsRun.code ks) (_hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (_L : BuildRunLink) (_E : LayoutSecs szs secs sp sq sv) (_hlk : ExecLink) (_hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (_hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (_B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (_hge : GetenvDbgProfSpec b.rt b.rt.budget)
    -- The C library's answers.
    (_hA : LibraryAnswers b.rt b.rt.budget tb)
    (_h1 : b.rt.budget + 6128 ≤ Sc) (_h2 : Sc + SegRun.workerFrame ≤ Sw) (_h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (_hrule : CallRule b.m0)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (_I : LegalCall b x R tb cell off M t) (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (_hv : ProverAsm.Statement.ValidInput x) (_hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts, with the facts on its replay.
    (_hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (_hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from the entry, which goes on as long as the machine can step. `_hbase`: it is the host's thread.
    {r : Nat → MachineState} (_hr : Trace r) (_hbase : (r 0).data.fsBase = Host.tp) (_h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The five functions for random bytes: what holds if a call returns. Not that it returns, nor that it succeeds. `_hmask`: 16 bytes of a constant are as in the file.
    {V : Seen} {e : BitVec 64} (_hL : HrkCallsOn r b.rt b.rt.budget e V) (_hmask : PathMaskAt b.m0.dmem)
    -- What is neither the prover's code nor a dispatch passes none of five addresses (`WrongPlace`), nor `drain`'s entry. Of a dispatch nothing is asked but its contract.
    (_hP : PassesFront b cd tb off r e V),
    FirstOrStartEnd md C₀ b tb off cd Sw M t x Rp V e r

/-- **P.09**: from the build's start at 118, the window at 1856, or a stop of the build before the window (`BuildEach`).
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
def P09 [Host] : Prop := BuildEach

/-- **P.10**: from the window, the join at 2009, the packet at 2656 and, after the trace's drop, at 2658, or a stop of the build after
the cuts that it passed and before the next (`BuildEach`).
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
def P10 [Host] : Prop := BuildEach

end

end ProverAsm.Wave0.Build
