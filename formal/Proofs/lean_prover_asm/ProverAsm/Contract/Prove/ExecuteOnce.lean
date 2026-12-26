module

public import ProverAsm.Contract.Prove.Execution
public import ProverAsm.Contract.Prove.Env
public import ProverAsm.Contract.Prove.ExecRel
public import ProverX64V3Clmul.Execute.ExecOnce.Statics

/-!
# `execute_with`'s callee: `execute_once`, as a hypothesis

`execute::execute_with` (`execute.rs:790`) is `execute_as` with segments (`execute.rs:800`): it
calls `execute_once(slot, &program, witness, len, &public, &mut lanes, segments)` with segments,
and when a segment's check failed (`None`) truncates the lanes to where they started and calls it
again without segments, whose `None` would be `expect`'s panic. This module states
`execute_once`'s contract against the model's `execute_once` (`OnceRel`): with segments a result
`Segments.ExecuteOnceSeg` allows (a relation: the segments' tiling and the merge), without them
the serial run `Execute.executeOnce`, which is never `None`. The profile (`DBG_PROF`) is off: its
lookup (directive 1192) meets the runtime's `EnvVarDbgProfSpec` (`Statement/Runtime/Env.lean`, part
of `Contracts`), so `execute_once`'s proof takes no environment parameter.

* `ExecuteOncePre`: `ExecuteWithPre`'s arguments; the environment it dispatches in (`ProveFrame`,
  the pool ready or not yet set up), the plan well formed (`PW`);
  the `Vec` of lanes empty with any capacity (the rerun gets the first run's buffer); the segments
  flag in the byte above the return address (written by none, apart from the environment's reads
  with the slot and the `Vec`, `PoolEnv.Off`); the read-only data `segments::run` reads and
  `execute_once`'s own (`ExecOnceStatics`, as `StartPre` takes `StartStatics`) apart from the call's
  stack and objects; `bounded_dlog`'s `TABLE`, built or not (`DlogTableAt`, its blocks `dt`), which a
  hint may build; no live block on the call's stack or the flag's byte (`StackOffLive`), the objects
  pairwise apart. Producer of the last two: `execute_with`'s frame at the call; of `TABLE`'s state:
  `StaticsOk` at the entry.
* `ExecuteOncePostM`: the runtime from `σ` to some `σ'`, with new threads if the call set the pool up (`ThreadsStep`),
  memory changed in the slot, the `Vec` and the
  bytes its dispatches write (`PoolEnv.Writes`: `TOPOLOGY`, `POOL`, the pool's memory, the scratches, `IN_TASK`,
  std's statics that the setups write, the threads' own memory),
  the `Vec`'s buffer at the call (the rerun writes its lanes in place) and `TABLE` with its blocks (`TableMem`),
  the hole left alone, the pool it leaves, ready or still not set up, reading only
  what it read, the runtime's or what the run freed (`PoolEnv.Next`); every live block still live but
  what the run may have freed (`OnceFreed`): the `Vec`'s buffer at the call, which it may have grown, and the
  scratches' lines, which a dispatch may have regrown; new blocks may be made of them (`OwnedFrom`);
  for a result `o` the model allows,
  the slot (`Option<Result<Execution, ExecError>>`) holds `None` (the niche `-1`), the error (the
  niche `-2`, `ExecError` at word `1`) or the execution, with some trace, and the `Vec` its lanes.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Statement ProverX64V3Clmul.Shim
open LeanVM LeanVM.Prover ProverAsm.Model.Orch LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.ExecOrch (toOrch blocksOf)
open ProverAsm.Statement.Commit.X64 (Scratches InRegions)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt TableMem TableStep tableNew)

@[expose] public section

/-- `execute::execute_once`. -/
def executeOnceLabel : Label :=
  "_RNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute12execute_once"

/-- **A result `execute_once` may return** on the program, with segments or not, on `threads`
threads: with segments one `Segments.ExecuteOnceSeg` allows, without them the serial run. -/
def OnceRel (threads : Nat) (x : Input) (program : ProverAsm.Model.Shim.Program) (seg : Bool)
    (o : Except ProverAsm.Model.Execute.ExecError (Option ProverAsm.Model.Execute.Execution)) :
    Prop :=
  if seg then
    ProverAsm.Model.Segments.ExecuteOnceSeg ProverAsm.Model.Hints.GPow (planOf program)
      (ProverAsm.Model.Segments.segMachine (planOf program)) threads program.decoded.witness
      (x.input.word0, x.input.word1) o
  else
    o = (ProverAsm.Model.Execute.executeOnce ProverAsm.Model.Hints.GPow (planOf program)
      program.decoded.witness (x.input.word0, x.input.word1)).map some

/-- **The blocks a call may free**: the `Vec`'s buffer at the call, `kbl0`, and the scratches' lines of the
pool `E`. -/
def OnceFreed (E : PoolEnv) (kbl0 : List HeapBlock) (b : HeapBlock) : Prop :=
  b ∈ kbl0 ∨ b ∈ E.sc.blocks E.T

/-- `execute_once(slot, &program, witness, len, &public, &mut lanes, segments)`'s precondition
(RDI, RSI, RDX, RCX, R8, R9, the flag in the byte at `8(%rsp)`): `ExecuteWithPre`'s arguments, the
environment (`ProveFrame`, `PW`) and the pool `E` (`PoolEnv.State`, `PoolEnv.Off`), the `Vec` at
R9 of length `0` and any capacity, its buffer (`vecBlock 200`) live, none of the scratches' lines and
off the call's stack;
the flag's byte apart from the runtime's memory and the call's stack; the read-only data
`segments::run` reads and `execute_once`'s own (`ExecOnceStatics`) apart from the call's stack and
those objects; no live block on the call's stack, its return address or the flag's byte; the objects pairwise
apart; `TABLE` in the state `dt` (`DlogTableAt`), its bytes and blocks off the call's stack and the objects it
writes; the `Vec`'s buffer off `TABLE`'s blocks; neither a byte the environment reads or writes. -/
def ExecuteOncePre [Host] (PR : ProgramRepr) (rt : Runtime) (S : Nat) (σ : RtState)
    (E : PoolEnv) (dt : Option GPowHdr) (x : Input) (PW : ProverAsm.Model.Execute.Plan → Prop)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (seg : Bool)
    (m : MachineData) : Prop :=
  let res := reg m .rdi; let pa := reg m .rsi; let pi := reg m .r8; let v := reg m .r9
  let kbl0 := vecBlock 200 (fieldOf m.dmem v 0) (fieldOf m.dmem v 1)
  RtPre rt S σ m ∧ m.df = false ∧ ProveFrame S m ∧
    E.State σ m ∧ E.Off S [(res, 296), (v, 24), (rspOf m + 8#64, 1)] σ m m.dmem ∧
    PR.programAt m.dmem pa program bl ∧ (∀ b ∈ bl, b ∈ σ.live) ∧
    (∀ b ∈ bl, ∀ i < b.2, ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i)) ∧
    SliceAt 48 8 PR.witnessElem m.dmem (reg m .rdx).toNat program.decoded.witness ∧
    (∃ wbl, WitnessIn PR m.dmem (reg m .rdx).toNat program.decoded.witness wbl ∧
      ∀ b ∈ wbl, ∀ i < b.2, ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i)) ∧
    (reg m .rcx).toNat = program.decoded.witness.length ∧
    (∀ j < 6, fieldOf m.dmem pi j = (publicInputWords x.input).getD j 0) ∧
    fieldOf m.dmem v 2 = 0 ∧ 200 * fieldOf m.dmem v 0 < 2 ^ 63 ∧
    (∀ b ∈ kbl0, b ∈ σ.live ∧ b ∉ E.sc.blocks E.T ∧
      ∀ i < b.2, ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i)) ∧
    WordAt m.dmem (rspOf m + 8#64) 1 seg.toNat ∧ PW (planOf program) ∧
    CallerObjs σ m S [(res, 296), (pa, 216), (pi, 48), (v, 24), (rspOf m + 8#64, 1)] ∧
    ProverX64V3Clmul.Execute.ExecOnce.ExecOnceStatics σ m.dmem (TranscriptTier.stackRegion m S)
      [(res, 296), (pa, 216), (pi, 48), (v, 24), (rspOf m + 8#64, 1)] ∧
    StackOffLive σ (rspOf m - BitVec.ofNat 64 S) (S + 16) ∧
    TranscriptTier.Disjoint [(res, 296), (pa, 216), (pi, 48), (v, 24), (rspOf m + 8#64, 1)] ∧
    DlogTableAt σ m.dmem dt ∧
    (∀ p, TableMem dt p → ¬ scratchRet m S p ∧
      ¬ InRegions [(res, 296), (v, 24), (rspOf m + 8#64, 1)] p ∧ ¬ InRegions kbl0 p) ∧
    ∀ p, InRegions kbl0 p ∨ TableMem dt p → ¬ E.Bytes m.dmem p

/-- `execute_once`'s postcondition: the runtime from `σ` to some `σ'`, its threads the same unless the call set the pool
up (`ThreadsStep`), memory changed in the slot,
the `Vec`, the bytes its dispatches write (`PoolEnv.Writes`), the `Vec`'s buffer at the call (`kbl0`) and `TABLE`
with its blocks (`TableMem`), the hole left
alone, the pool `E'` it leaves, ready or still not set up (`PoolEnv.Next`); every live block still live but those the
run may have freed (`OnceFreed`), of which the runtime's new memory and the new blocks may be made (`SourceOf`);
`TABLE` built or not (`dt'`), its bytes and blocks none the environment, the slot or the `Vec` owns;
for a result `o` the model allows on `E'`'s threads (`OnceRel`), the `Vec` holds lanes `ks`
in the buffer `kbl`, the old one, live, or handed out since the call (`OwnedFrom`);
the slot holds `None` (the niche `-1`, no
block), the error (the niche `-2`, `ResultAt`'s `ProveError::Execution` one word further) or the
execution `r` with some trace (`execAt`, its first word neither niche, its trace's `bytecode_count`
one count per instruction) and `ks` its lanes; the slot's blocks `ebl` handed out since the call;
no block of the slot's or the `Vec`'s holding a byte a dispatch reads or writes (`Next`), nor one of `E'`'s scratches'
lines, nor twice among them. `TABLE`'s new blocks (`tableNew`) and the scratches' new lines come from the same memory as
the new blocks (`SourceOf`): a rerun may free those lines. -/
def ExecuteOncePostM [Kraken.Labels] {Trace Block : Type} (XR : ExecRepr Trace Block)
    (rt : Runtime) (S : Nat) (σ : RtState) (E : PoolEnv) (dt : Option GPowHdr) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (seg : Bool) (m m' : MachineData) : Prop :=
  let res := reg m .rdi; let v := reg m .r9
  let kbl0 := vecBlock 200 (fieldOf m.dmem v 0) (fieldOf m.dmem v 1)
  ∃ (σ' : RtState) (dt' : Option GPowHdr),
    CallPost rt S σ σ' (fun p ↦ InRange res 296 p ∨ InRange v 24 p ∨
      E.Writes m.dmem p ∨ InRegions kbl0 p ∨ TableMem dt' p) (fun p ↦ ∃ b, OnceFreed E kbl0 b ∧ InRange b.1 b.2 p)
      m m' ∧ ThreadsStep σ σ' m m' ∧
    (∀ p, σ'.own p → SourceOf σ m (OnceFreed E kbl0) p) ∧
    (∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ i < b.2, SourceOf σ m (OnceFreed E kbl0) (b.1 + BitVec.ofNat 64 i)) ∧
    DlogTableAt σ' m'.dmem dt' ∧ TableStep dt dt' ∧
    (∀ b ∈ tableNew dt dt', ∀ i < b.2, SourceOf σ m (OnceFreed E kbl0) (b.1 + BitVec.ofNat 64 i)) ∧
    m'.df = false ∧ HoleKept m m' ∧ SlotsKept σ' [(res, 296), (v, 24)] ∧
    (∀ b ∈ σ.live, ¬ OnceFreed E kbl0 b → b ∈ σ'.live) ∧
    ∃ E' : PoolEnv, ∃ o, OnceRel E'.threads x program seg o ∧ ∃ ks ebl kbl, XR.vecAt m'.dmem v ks kbl ∧
      OwnedFrom σ m (OnceFreed E kbl0) σ' (ebl ++ kbl.filter (· ∉ kbl0)) ∧ (∀ b ∈ kbl, b ∈ kbl0 → b ∈ σ'.live) ∧
      E.Next E' (InRegions kbl0) σ σ' m m' (ebl ++ kbl) ∧ (∀ b ∈ ebl ++ kbl, b ∉ E'.sc.blocks E'.T) ∧
      (∀ b ∈ E'.sc.blocks E'.T, b ∈ E.sc.blocks E.T ∨
        ∀ i < b.2, SourceOf σ m (OnceFreed E kbl0) (b.1 + BitVec.ofNat 64 i)) ∧ (ebl ++ kbl).Nodup ∧
      (∀ p, TableMem dt' p → ¬ E'.Bytes m'.dmem p ∧ ¬ InRegions (ebl ++ kbl) p) ∧
      match o with
      | .ok none => fieldOf m'.dmem res 0 = 2 ^ 64 - 1 ∧ ebl = []
      | .ok (some r) => ks = blocksOf r ∧ fieldOf m'.dmem res 0 ≠ 2 ^ 64 - 1 ∧
        fieldOf m'.dmem res 0 ≠ 2 ^ 64 - 2 ∧ ∃ tr : Trace,
          XR.execAt m'.dmem res (toOrch (Block := Block) (KeccakWitness :=
            ProverAsm.Model.KeccakGkr.Witness.WitnessM) (Program := ProverAsm.Model.Shim.Program) r tr)
            ebl ∧ (XR.traceData tr).2.1.size = program.decoded.prog.length
      | .error e => fieldOf m'.dmem res 0 = 2 ^ 64 - 2 ∧
        ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
          (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault)
          (fun k ↦ fieldOf m'.dmem res (k + 1)) m'.dmem (.error (.execution e)) ebl

/-- **`execute_once`'s contract** on the input `x`, worker `0`'s thread-local block `tb`, the
scratches at offset `off`. -/
def ExecuteOnceSpec [Host] {Trace Block : Type} (PR : ProgramRepr) (XR : ExecRepr Trace Block)
    (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) (x : Input)
    (PW : ProverAsm.Model.Execute.Plan → Prop) : Prop :=
  ∀ σ (E : PoolEnv) (dt : Option GPowHdr) program bl seg, E.On cell tb off →
    SpecOrAlloc (Kraken.label! executeOnceLabel)
      (ExecuteOncePre PR rt S σ E dt x PW program bl seg)
      (ExecuteOncePostM XR rt S σ E dt x program seg)

end

end ProverAsm.Contract.Prove
