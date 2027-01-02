module

public import ProverX64V3Clmul.Execute.ExecOnce.ProveBuildFirst
public import ProverEnd.CallOnFile
public import ProverX64V3Clmul.Execute.ExecOnce.ProveBuildEach
public import ProverEnd.PathMaskOnFile

/-!
# P.09 and P.10 in a process that loaded a checked file, the statements

`P09OnLoaded` and `P10OnLoaded` are the statement of `prove_build_on_loaded`. The code, the link and the image come from two checks on a layout and a
file and from the loader's rule. **They are not `Frozen.P09` and `Frozen.P10`**, which start at 118 of
`prove_execution` for every state with `Entry`. One text gives both rows: P.09's part is the window at 1856 (the first place of `BuildPlaces`),
P.10's the join at 2009, the packet at 2656 and, after the trace's drop, at 2658 (`PacketPlaces`), each or a stop of the build after the cuts
that it passed (`StopAt`), with no place from the last cut up to the stop at the next cut with its claim (`CutOrStop`).

**Premises left.**
- *Linked file:* the three checks `structuralOkExt`, `proverFileOk` and `pathMaskFileOk` (the path's constant; that the real file passes them is
  not shown) and the loader's rule (`BytesLoaded`).
- *Runtime:* the process at the call (`ProcessAt`), the library's contracts (`RuntimeContracts`), `LibDf` (only `bcmp` and the two setups
  return with the direction flag clear), `getenv` of `DBG_PROF` (`GetenvDbgProfSpec`), the stacks `max (budget + 128448) (2 * budget + 9936) ≤ b.S` and
  `budget + 51888 ≤ Sw`, and the contracts of the five functions that `start` asks for random bytes, on the execution (`HrkCallsOn`: what holds
  if a call returns; not that it returns, nor that it succeeds). No contract of `start` is a premise. The C library's answers (`LibraryAnswers`);
  and what is neither the prover's code nor a dispatch passes none of five addresses, nor `drain`'s entry (`PassesFront`).
- *Earlier ends and the caller:* the rest of the call (`CallRest`), the memory of an earlier call off the executor's read-only objects (`hMx`),
  a valid input with rate 1 to 4, the statement's executor halts on it, and `md.Ok x.adv` (nothing for `md = .any`; `eventsFit` for
  `md = .alloc`).

**Ends beside the window and the packet.** In the case that the execution is at no state at 118 with `BuildStart` (`FirstOrStartEnd`): `start` got
no random bytes (`StartRefusedAt`, `StartEndlessAt`, `StartBlockedAt`); Prove's return before
`cpu::prove`'s call (`EarlyBack`; status 4 where the callees have no run), its return with status 18 (`LateBack`), and the stops that `RunStop`
lists (`start`, `execute_once`, `segments::run`, `layout_of`, `TOPOLOGY`'s setup). That case does not exclude a state at 118 with `Entry` alone.

**What three constants say here.** `Entry` is a conclusion (in `BuildStart`).
- `TraceAt`, at 118 and at 2656: the bytecode counts' buffer is a `Vec32At`, so its alignment is 4, not 8.
- `LinkOk`, at 118: tables of equal bytes may share an address (`groups` is `GroupApart`).
- `PoolPlaces`, at 118 (a warm pool), 2656 and 2658: it has the clause `words : WordsOff`.
-/

namespace ProverAsm.Wave0.Build

open NativeRustcX64 NativeRustcX64.BinaryBridge LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End (EntryTypes)
open ProverAsm.Model.Orch (Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.DispKit (Trace)
open ProverEnd

@[expose] public section

/-- The text of `prove_build_on_loaded_on`, the one statement of `P09OnLoaded` and `P10OnLoaded`.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
def BuildOnLoaded : Prop :=
  ∀ {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file. `_hmask`: the value of the path's constant.
    (hX : lay.structuralOkExt spec X = true) (_hok : proverFileOk spec lay X bs = true) (_hmask : pathMaskFileOk spec lay X bs = true) {Lb Rf tp},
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
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (_hge : GetenvDbgProfSpec b.rt b.rt.budget)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The C library's answers.
      (_hA : ProverX64V3Clmul.DispKit.LibraryAnswers b.rt b.rt.budget tb)
      -- The input, and the statement's executor halts on it.
      (_hv : ProverAsm.Statement.ValidInput x) (_hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex)
      -- `r` is one execution from the entry, which goes on as long as the machine can step.
      (_hr : Trace r) (_hbase : (r 0).data.fsBase = Host.tp) (_h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
      -- The five functions for random bytes: what holds if a call returns. Not that it returns, nor that it succeeds.
      {V : ProverAsm.Runtime.Hrk.Seen} {e : BitVec 64} (_hL : ProverAsm.Runtime.Hrk.HrkCallsOn r b.rt b.rt.budget e V)
      -- What is neither the prover's code nor a dispatch passes none of five addresses (`WrongPlace`), nor `drain`'s entry. Of a dispatch nothing is asked but its contract.
      (_hP : PassesFront b cd tb off r e V), FirstOrStartEnd md C₀ b tb off cd Sw M t x (replayFactsOf hex) V e r

/-- **P.09 in a process that loaded a checked file**: the window at 1856, or a stop of the build before the window (`BuildOnLoaded`).
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
def P09OnLoaded : Prop := BuildOnLoaded

/-- **P.10 in a process that loaded a checked file**: from the window, the join at 2009 and the packet at 2656 and 2658, or a stop of
the build after the cuts that it passed and before the next (`BuildOnLoaded`).
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
def P10OnLoaded : Prop := BuildOnLoaded

end

end ProverAsm.Wave0.Build
