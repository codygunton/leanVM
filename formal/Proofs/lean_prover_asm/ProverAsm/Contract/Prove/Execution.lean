module

public import ProverX64V3Clmul.Shim.Contracts
public import ProverAsm.Contract.Prove.ExecArgs
public import ProverAsm.Contract.Prove.ExecRel
public import ProverAsm.Contract.Prove.Env

/-!
# `cpu::prove`'s callees: `execute_with` and `prove_execution`, as hypotheses

`cpu::prove(res, &program, witness, len, &public, rate)` (`CpuProveSpec`, `Shim/Contracts.lean`)
checks the rate, calls `execute::execute_with(slot, &program, witness, len, &public, &mut lanes)`,
copies its `Result<Execution, ExecError>` (296 bytes), and on `Ok` tail-calls
`prove_execution(res, &program, exec, blocks, &public, rate)`, on `Err` returns
`ProveError::Execution` and frees the lanes' buffer. This module states the two callees' contracts,
against the model's run with segments (`ExecRel`) and `Orch.proveExecution`:

* `ExecuteWithSpec`: on a `Program` holding `program` and its witness slice, with an empty
  `Vec<[u64; 25]>`, the slot holds a run the model allows (`ExecRel`: the model's run with segments
  is a relation) as an execution (`ExecRepr.execAt`) or its error, as `cpu::prove`'s result holds
  `ProveError::Execution` one word further (`ResultAt`), and the `Vec` its Keccak lanes
  (`ExecRepr.lanesAt`).
* `ProveExecutionSpec`: on the program, a run, its lanes and the public input, at a rate in
  `1..=4`, the slot holds `proveExecBytes`, the model's `prove_execution` run from the sponge's
  seed; the run's and the lanes' blocks go back to the runtime.

How a run and the lanes sit in memory is open (`ExecRepr`), as the program's is (`ProgramRepr`):
an instance comes with `execute_with`'s proof (ExecOnce2, B2.1). Each callee writes the caller's
slots it is given and does not keep them (`SlotsKept`). `ProveExecutionSpec` is what B2.7's proof of
`prove_execution` (lane A's fragments and lane B's glue) concludes.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Statement ProverX64V3Clmul.Shim
open LeanVM LeanVM.Prover ProverAsm.Model.Orch LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open LeanVM.Extraction
open ProverAsm.Statement.Commit.X64 (Scratches InRegions)

@[expose] public section

/-- The caller's slots `L` are not the runtime's in `σ'`: a callee that writes them (its gift
`G`) does not keep them. -/
def SlotsKept (σ' : RtState) (L : List (BitVec 64 × Nat)) : Prop :=
  ∀ q ∈ L, ∀ i < q.2, ¬ σ'.own (q.1 + BitVec.ofNat 64 i)

/-- The blocks `bl` were handed out since `m` (the runtime at `σ`), or are among the blocks `gvn` the call was
handed: each once, none empty, live at `σ'` (`Owned`, with the given blocks allowed: a result that moves a
block of its argument out). -/
def OwnedOrGiven (σ : RtState) (m : MachineData) (σ' : RtState) (gvn bl : List HeapBlock) : Prop :=
  bl.Nodup ∧ ∀ b ∈ bl, 0 < b.2 ∧ b ∈ σ'.live ∧ (b ∈ gvn ∨ ∀ i < b.2,
    σ.own (b.1 + BitVec.ofNat 64 i) ∨ (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone)

/-- The call gives the runtime nothing but the blocks `freed` it frees: at its return the runtime owns only what it
owned, what was unmapped at its entry `m`, or a byte of `freed` (`NoGift`, with the freed blocks allowed). -/
def NoGiftExcept (σ σ' : RtState) (m : MachineData) (freed : List HeapBlock) : Prop :=
  ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ ∃ b ∈ freed, InRange b.1 b.2 p

/-- Blocks handed out since `m` are handed out or given. -/
theorem Owned.orGiven {σ σ' : RtState} {m : MachineData} {bl : List HeapBlock} (gvn : List HeapBlock)
    (h : Owned σ m σ' bl) : OwnedOrGiven σ m σ' gvn bl :=
  ⟨h.1, fun b hb ↦ let ⟨h0, hl, hi⟩ := h.2 b hb; ⟨h0, hl, .inr hi⟩⟩

/-- **Composing with the call that handed the given blocks out**: blocks handed out or given since `m1` are
handed out since `m0`, when the given ones were (`Owned σ0 m0 σ1 gvn`) and the runtime's or unmapped bytes at
`m1` were the runtime's or unmapped at `m0`. -/
theorem OwnedOrGiven.owned {σ0 σ1 σ2 : RtState} {m0 m1 : MachineData} {gvn bl : List HeapBlock}
    (h : OwnedOrGiven σ1 m1 σ2 gvn bl) (hg : Owned σ0 m0 σ1 gvn)
    (hup : ∀ a, σ1.own a ∨ (m1.dmem.get? a).isNone → σ0.own a ∨ (m0.dmem.get? a).isNone) :
    Owned σ0 m0 σ2 bl :=
  ⟨h.1, fun b hb ↦ let ⟨h0, hl, hc⟩ := h.2 b hb
    ⟨h0, hl, hc.elim (fun hgv i hi ↦ (hg.2 b hgv).2.2 i hi) fun hi i hii ↦ hup _ (hi i hii)⟩⟩

/-- `execute::execute_with`. -/
def executeWithLabel : Label :=
  "_RNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute12execute_with"

/-- `cpu::prove_execution`. -/
def proveExecutionLabel : Label :=
  "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu15prove_execution"

/-- **How a run and the Keccak lanes sit in memory** (open, as `ProgramRepr`): `execAt d a e bl`,
the 296-byte `Execution` at `a` holds `e`, its heap the blocks `bl`; `lanesAt d p n ks`, the `n`
lanes `[u64; 25]` at `p` are `ks`. Each depends only on the bytes it names. A run moves
(`execAt_move`: `cpu::prove` moves it from `execute_with`'s slot to `prove_execution`'s
argument, a range that does not wrap), so an instance's 296 bytes hold no pointer into themselves.

What `build` reads of a run (`execArgs`): its bytes are `build`'s arguments (`ExecAtUr`, lane A's
`ExecAt` with the unconstrained reads `e.unconstrainedReads`), the memory image's words and length,
the trace (`traceData`: the rows, `bytecode_count`, `counts`), `cycles` and `mem_used` the run's;
every cell's access count and every bytecode count below `counts` (`execute_once` sets `counts`
one past the highest of both, so these are facts of its proof), hence below the powers `build`
tabulates (`Run.span ≥ counts`, whatever the fields `execArgs` leaves free: the program, the steps,
the layout), which kills `build`'s internal panics on `g_powers[count]`; the run's heap blocks
(`execBlocks`) among `bl`, each once (execute_once allocates each page). -/
structure ExecRepr (Trace Block : Type) where
  execAt : DataMem → BitVec 64 → Execution (EntryTypes Trace Block) → List HeapBlock → Prop
  execAt_move : ∀ {d d' : DataMem} {a a' : BitVec 64} {e : Execution (EntryTypes Trace Block)}
    {bl : List HeapBlock}, execAt d a e bl → NoWrap a' 296 →
    (∀ i < 296, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) →
    (∀ b ∈ bl, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) →
    execAt d' a' e bl
  lanesAt : DataMem → BitVec 64 → Nat → Blocks → Prop
  lanesAt_frame : ∀ {d d' : DataMem} {p : BitVec 64} {n : Nat} {ks : Blocks}, lanesAt d p n ks →
    (∀ i < 200 * n, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) →
    lanesAt d' p n ks
  traceData : Trace → ProverAsm.Model.Witness.Tables.Trace × Array Nat × Nat
  execArgs : ∀ {d : DataMem} {a : BitVec 64} {e : Execution (EntryTypes Trace Block)}
    {bl : List HeapBlock}, execAt d a e bl →
    ∃ ba : ProverAsm.Contract.Layout.BuildArgs, ExecAtUr d a ba e.unconstrainedReads ∧
      ba.mem.len = e.mem.len ∧ (∀ i, (ba.mem.cell i).word = e.mem.word i) ∧
      (ba.trace, ba.bytecodeCount, ba.counts) = traceData e.trace ∧ ba.cycles = e.cycles ∧
      ba.memUsed = e.memUsed ∧ (∀ i < ba.mem.len, (ba.mem.cell i).count < ba.counts) ∧
      (∀ i (h : i < ba.bytecodeCount.size), ba.bytecodeCount[i] < ba.counts) ∧
      (∀ b ∈ execBlocks d a ba, b ∈ bl) ∧ (execBlocks d a ba).Nodup

/-- The `Vec<[u64; 25]>` at `a` (`(cap, ptr, len)`) holds the lanes `ks`, its buffer the blocks
`bl` (`vecBlock 200`). -/
def ExecRepr.vecAt {Trace Block : Type} (XR : ExecRepr Trace Block) (d : DataMem) (a : BitVec 64)
    (ks : Blocks) (bl : List HeapBlock) : Prop :=
  fieldOf d a 2 ≤ fieldOf d a 0 ∧ 200 * fieldOf d a 0 < 2 ^ 63 ∧
    XR.lanesAt d (BitVec.ofNat 64 (fieldOf d a 1)) (fieldOf d a 2) ks ∧
    bl = vecBlock 200 (fieldOf d a 0) (fieldOf d a 1)

/-- `execute_with(slot, &program, witness, len, &public, &mut lanes)`'s precondition (RDI, RSI,
RDX, RCX, R8, R9): `CpuProvePre`'s, without the rate, and an empty `Vec` (capacity and length `0`)
at R9; the slot, the program, the public input and the `Vec` apart from the runtime's memory and
the call's stack; the plan `Plan::new` builds well formed (`PW`, `PlanWF`: its hints computed as
the model computes them, none a print, which `cpu::prove`'s glue discharges from the valid input);
the process's environment as the executor's contract takes it (`NP`: no `DBG_PROF`, so that
`execute_once` runs without a profile, an assumption on the environment the end theorem makes);
the environment it dispatches in (`ProveFrame`, and `ProveState` with the pool ready or
`ProveStateUninit` with the pool not yet set up: `execute_with` is the first code that dispatches),
the bytes it reads off the call's stack, the slot and the `Vec` (`EnvApart`); the witness's blocks
live, and the `Vec` apart from them, from the slot, the program, its blocks and the public input,
the slot and the `Vec` from the GOT slots (`execute_with` reruns `execute_once` on what the first
run left of them, and writes the `Vec`'s length and the slot itself). -/
def ExecuteWithPre [Kraken.Labels] (PR : ProgramRepr) (rt : Runtime) (S : Nat) (σ : RtState)
    (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (x : Input) (PW : ProverAsm.Model.Execute.Plan → Prop) (NP : RtState → DataMem → Prop)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) :
    Prop :=
  let res := reg m .rdi; let pa := reg m .rsi; let pi := reg m .r8; let v := reg m .r9
  RtPre rt S σ m ∧ m.df = false ∧ ProveFrame S m ∧
    (ProveState σ T pool wp cell tb sc m ∨ ProveStateUninit S σ T pool wp tb sc m) ∧
    EnvApart S [(res, 296), (v, 24)] σ T pool wp cell tb sc m m.dmem ∧
    PR.programAt m.dmem pa program bl ∧ (∀ b ∈ bl, b ∈ σ.live) ∧
    (∀ b ∈ bl, ∀ i < b.2, ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i)) ∧
    SliceAt 48 8 PR.witnessElem m.dmem (reg m .rdx).toNat program.decoded.witness ∧
    (∃ wbl, WitnessIn PR m.dmem (reg m .rdx).toNat program.decoded.witness wbl ∧
      (∀ b ∈ wbl, ∀ i < b.2, ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i)) ∧ (∀ b ∈ wbl, b ∈ σ.live) ∧
      ProverAsm.Statement.Commit.X64.RegionsApart wbl [(v, 24)]) ∧
    (reg m .rcx).toNat = program.decoded.witness.length ∧
    (∀ j < 6, fieldOf m.dmem pi j = (publicInputWords x.input).getD j 0) ∧
    fieldOf m.dmem v 0 = 0 ∧ fieldOf m.dmem v 2 = 0 ∧ PW (planOf program) ∧ NP σ m.dmem ∧
    CallerObjs σ m S [(res, 296), (pa, 216), (pi, 48), (v, 24)] ∧ GotApart res 296 ∧ GotApart v 24 ∧
    ProverAsm.Statement.Commit.X64.RegionsApart ([(res, 296), (pa, 216), (pi, 48)] ++ bl) [(v, 24)]

/-- `execute_with`'s postcondition: the runtime from `σ` to some `σ'`, every live block still
live, memory changed in the slot and the `Vec`, the hole left alone (`HoleKept`), the pool ready
(`ProveState`, the scratches' new lines `sc'`), the environment reading only what it read or the
runtime's (`EnvGrown`); for a run `run` the model allows on the pool's `T`
threads (`ExecRel`), the `Vec` holds its lanes; the slot holds its
execution (its first word not the error's niche `-1`, its trace's `bytecode_count` one count per
instruction, its memory's length a power of two: `cells = mem_used.next_power_of_two()`,
`execute.rs:923`) or its error, as `ResultAt` has `ProveError::Execution` one word further. The run's
and the lanes' blocks are handed out, none holding a byte the environment reads or one of the
scratches' lines `sc'`. -/
def ExecuteWithPostM [Kraken.Labels] {Trace Block : Type} (XR : ExecRepr Trace Block)
    (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (x : Input) (program : ProverAsm.Model.Shim.Program) (m m' : MachineData) : Prop :=
  let res := reg m .rdi; let v := reg m .r9
  ∃ σ', RtPostW rt S σ σ' (fun p ↦ InRange res 296 p ∨ InRange v 24 p) m m' ∧ m'.df = false ∧
    HoleKept m m' ∧ SlotsKept σ' [(res, 296), (v, 24)] ∧ KeepsLive σ σ' ∧
    EnvGrown σ σ' T pool wp cell tb sc m m'.dmem ∧
    ∃ sc' : Scratches, sc'.tbs = sc.tbs ∧ sc'.off = sc.off ∧ ProveState σ' T pool wp cell tb sc' m' ∧
    ∃ run : Except (EntryTypes Trace Block).ExecError (Execution (EntryTypes Trace Block)) × Blocks,
    ExecRel T (planOf program) program.decoded.witness (x.input.word0, x.input.word1) run ∧
    ∃ ebl kbl, XR.vecAt m'.dmem v run.2 kbl ∧ Owned σ m σ' (ebl ++ kbl) ∧
    (∀ q, EnvReads T pool wp cell tb sc m'.dmem q → ¬ InRegions (ebl ++ kbl) q) ∧
    (∀ b ∈ ebl ++ kbl, b ∉ sc'.blocks T) ∧
    match run.1 with
    | .ok e => fieldOf m'.dmem res 0 ≠ 2 ^ 64 - 1 ∧ XR.execAt m'.dmem res e ebl ∧
      (XR.traceData e.trace).2.1.size = program.decoded.prog.length ∧ e.mem.len = 2 ^ Nat.log2 e.mem.len
    | .error e => fieldOf m'.dmem res 0 = 2 ^ 64 - 1 ∧
      ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
        (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault)
        (fun k ↦ fieldOf m'.dmem res (k + 1)) m'.dmem (.error (.execution e)) ebl

/-- **The process's environment `NP` is the runtime's memory**: memory that agrees with `d` on the
bytes the runtime owns at `σ` keeps it (`getenv` reads `environ` and its strings, libc's). So the
writes of a call and its caller, none of them the runtime's, keep `NP` (rule 38 kind (c), with `NP`
itself: the end theorem's assumption that `DBG_PROF` is unset). -/
def NPFramed (NP : RtState → DataMem → Prop) : Prop :=
  ∀ σ (d d' : DataMem), NP σ d → (∀ a, σ.own a → d'.get? a = d.get? a) → NP σ d'

/-- **`execute_with`'s contract** on the input `x`, worker `0`'s thread-local block `tb`, the
scratches at offset `off`. -/
def ExecuteWithSpec [Host] {Trace Block : Type} (PR : ProgramRepr) (XR : ExecRepr Trace Block)
    (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) (x : Input)
    (PW : ProverAsm.Model.Execute.Plan → Prop) (NP : RtState → DataMem → Prop) : Prop :=
  ∀ σ T pool wp (sc : Scratches) program bl, sc.off = off →
    SpecOrAlloc (Kraken.label! executeWithLabel)
      (ExecuteWithPre PR rt S σ T pool wp cell tb sc x PW NP program bl)
      (ExecuteWithPostM XR rt S σ T pool wp cell tb sc x program)

/-- **The bytes `prove_execution` writes**: the model's `prove_execution`'s transcript run from
the sponge's seed, `GrindFailed` if a grind finds no nonce (`proveBytes` past the executor). -/
def proveExecBytes {Trace Block : Type} (C : Callees (EntryTypes Trace Block))
    (prog : LeanIsaProgram) (input : PublicInput) (program : ProverAsm.Model.Shim.Program)
    (e : Execution (EntryTypes Trace Block)) (ks : Blocks) (ρ : Nat) :
    Except (ProveError (EntryTypes Trace Block)) Proof :=
  match proveExecution C program e ks (input.word0, input.word1) ρ with
  | .error err => .error err
  | .ok (S, _) =>
    match transcriptBytes prog input S with
    | some bytes => .ok bytes
    | none => .error .grindFailed

/-- `prove_execution(res, &program, exec, blocks, &public, rate)`'s precondition (RDI, RSI, RDX,
RCX, R8, R9): the runtime's; the program at RSI; the run `e` at RDX (its trace's `bytecode_count`
one count per instruction, its memory's length a power of two) and its lanes `ks` in the `Vec`
at RCX (both moved in), their blocks live and off the call's stack; the public input; the rate `ρ`, in `1..=4`; the slot,
the program, the run, the `Vec` and the public input apart from the runtime's memory and the
call's stack; the slot, the run and the `Vec` apart from each other, from the GOT and from the blocks (each
once); the environment the fragments dispatch in (`ProveEnv`); the run's and the lanes' blocks none of
the scratches' lines (which `prove_execution` keeps live while it frees those). -/
def ProveExecutionPre [Kraken.Labels] {Trace Block : Type} (PR : ProgramRepr)
    (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp cell tb : BitVec 64) (sc : Scratches) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock)
    (e : Execution (EntryTypes Trace Block)) (ks : Blocks) (ebl kbl : List HeapBlock) (ρ : Nat)
    (m : MachineData) : Prop :=
  let res := reg m .rdi; let pa := reg m .rsi; let ea := reg m .rdx; let v := reg m .rcx
  let pi := reg m .r8
  RtPre rt S σ m ∧ m.df = false ∧ ProveEnv S ([(res, 296), (ea, 296), (v, 24)] ++ ebl ++ kbl) σ T pool wp cell tb sc m ∧
    PR.programAt m.dmem pa program bl ∧
    XR.execAt m.dmem ea e ebl ∧ (XR.traceData e.trace).2.1.size = program.decoded.prog.length ∧
    e.mem.len = 2 ^ Nat.log2 e.mem.len ∧
    XR.vecAt m.dmem v ks kbl ∧
    (∀ b ∈ bl ++ ebl ++ kbl, b ∈ σ.live) ∧
    (∀ b ∈ bl ++ ebl ++ kbl, ∀ i < b.2, ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i)) ∧
    (∀ j < 6, fieldOf m.dmem pi j = (publicInputWords x.input).getD j 0) ∧
    (reg m .r9).toNat = ρ ∧ 1 ≤ ρ ∧ ρ ≤ 4 ∧
    CallerObjs σ m S [(res, 296), (pa, 216), (ea, 296), (v, 24), (pi, 48)] ∧
    (∀ q ∈ [(res, 296), (ea, 296), (v, 24)], GotApart q.1 q.2) ∧
    [(res, 296), (ea, 296), (v, 24)].Pairwise (fun q q' ↦ Apart q.1 q.2 q'.1 q'.2) ∧
    ProverAsm.Statement.Commit.X64.RegionsApart (bl ++ ebl ++ kbl) [(res, 296), (ea, 296), (v, 24)] ∧
    (bl ++ ebl ++ kbl).Nodup ∧ ∀ b ∈ ebl ++ kbl, b ∉ sc.blocks T

/-- `prove_execution`'s postcondition: the runtime from `σ` to some `σ'`, memory changed in the
slot, the moved run and `Vec` and their blocks, which go back to the runtime, the runtime owning
afterwards only what it owned, was unmapped, or the freed blocks `ebl ++ kbl` (`NoGiftExcept`:
`RtPostW`'s `NoGift` can't hold when the given blocks are freed); every other live
block that is not empty still live; the slot holds `proveExecBytes` (`ResultAt`), its blocks handed out or the run's own
(`OwnedOrGiven`: `UnconstrainedReads` moves the run's `Vec<u32>`);
the hole left alone (`HoleKept`, decision 11); the pool ready (`ProveState`, the scratches' new
lines `sc'`), the environment reading only what it read or the runtime's (`EnvGrown`). -/
def ProveExecutionPostM [Kraken.Labels] {Trace Block : Type}
    (C : Callees (EntryTypes Trace Block)) (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp cell tb : BitVec 64) (sc : Scratches) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (e : Execution (EntryTypes Trace Block)) (ks : Blocks)
    (ebl kbl : List HeapBlock) (ρ : Nat) (m m' : MachineData) : Prop :=
  let res := reg m .rdi
  ∃ σ', RtPost rt S σ σ' (fun p ↦ InRange res 296 p ∨ InRange (reg m .rdx) 296 p ∨
      InRange (reg m .rcx) 24 p ∨ ∃ b ∈ ebl ++ kbl, InRange b.1 b.2 p) m m' ∧
    NoGiftExcept σ σ' m (ebl ++ kbl) ∧ m'.df = false ∧
    HoleKept m m' ∧ (∃ sc', sc'.tbs = sc.tbs ∧ sc'.off = sc.off ∧ ProveState σ' T pool wp cell tb sc' m') ∧
    EnvGrown σ σ' T pool wp cell tb sc m m'.dmem ∧ SlotsKept σ' [(res, 296), (reg m .rdx, 296), (reg m .rcx, 24)] ∧
    (∀ b ∈ σ.live, 0 < b.2 → b ∉ ebl ++ kbl → b ∈ σ'.live) ∧
    ∃ rbl, ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
      (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault) (fieldOf m'.dmem res) m'.dmem
      (proveExecBytes C x.prog x.input program e ks ρ) rbl ∧ OwnedOrGiven σ m σ' ebl rbl

/-- **`prove_execution`'s contract** on the input `x`. -/
def ProveExecutionSpec [Host] {Trace Block : Type} (PR : ProgramRepr)
    (C : Callees (EntryTypes Trace Block)) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat)
    (cell tb : BitVec 64) (off : Nat) (x : Input) : Prop :=
  ∀ σ T pool wp (sc : Scratches) program bl e ks ebl kbl ρ, sc.off = off →
    SpecOrAlloc (Kraken.label! proveExecutionLabel)
      (ProveExecutionPre PR XR rt S σ T pool wp cell tb sc x program bl e ks ebl kbl ρ)
      (ProveExecutionPostM C rt S σ T pool wp cell tb sc x program e ks ebl kbl ρ)

end

end ProverAsm.Contract.Prove
