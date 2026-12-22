module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Hints.Contract
public import ProverAsm.Model.Execute.Emit
public import ProverAsm.Model.Execute.GPow
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem.Names

/-!
# `walk::<Mem>`'s contract (x86-64)

`execute::walk::<Mem>` (`execute.rs:938`), ingested as `ProverX64V3Clmul.Execute.ExecuteMem`, is
the serial run's interpreter loop. `execute_once` (`execute.rs:820`) calls it once, with
`Stop::Never`. Its arguments: RDI the result (`Result<bool, ExecError>`, `walkResBytes`), RSI the
plan, RDX the `Mem`, RCX the `Run`, R8 the Keccak steps' `Vec<Lanes>`, R9 the `Stop`.

Its model is `ProverAsm.Model.Execute.walk`, the loop that `executeOnce` runs, over the
`GPow` model the hints' contracts use (`Hints.GPowAt`); the rows it pushes are `walkEmits`.

- `Mem` in memory: `SegRun.MemAt` (the page table, the links, `used`, `counts`), the g-power table
  at `48` (`GPowAt`, 648 bytes) and the unwritten reads' `Vec<u32>` at `24` (`MemReadsAt`).
- `Run`: `SegRun.RunAt` (registers, step count, streams, bytecode counts), its profile `None`
  (`-1` at `240`: `execute_once` runs without `DBG_PROF`).
- What it keeps abstract is a `MemWalkKit`: the plan (`Shared`), the streams' entries (`Entries`),
  and the rows and the Keccak steps (`Held`, which also owns the objects' heap blocks). Its laws
  are frame laws: each holds where memory agrees on what it reads.

The postcondition bounds what the runtime comes to own by the live blocks it had (`ownBound`): the
walk frees blocks (a grown `Vec`'s old one, a link list), never a caller's object.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Mem Run Plan Stop ExecError walk walkEmits)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt gpowBytes)
open ProverX64V3Clmul.Execute.SegRun (MemAt RunAt runBytes walkResBytes ErrAt)
open ProverAsm.Model.Segments (RawTable)

@[expose] public section

/-- A `Mem`'s bytes. -/
def memBytes : Nat := 768

/-- **The `Stop` at `a` is `stop`** (`enum Stop`, a `u32` tag at `0`): `Never` `0`, `First` `1`,
`At` `2` with its pc and stream (`u32` at `4`, `8`) and its pops (at `16`). -/
def StopAtE (d : DataMem) (a : BitVec 64) : Stop → Prop
  | .never => WordAt d a 4 0
  | .first => WordAt d a 4 1
  | .at pc stream pops => WordAt d a 4 2 ∧ WordAt d (a + 4#64) 4 pc ∧
      WordAt d (a + 8#64) 4 stream ∧ WordAt d (a + 16#64) 8 pops

/-- **The unwritten reads at `a`**: the `Vec<u32>` `h` of the cells read before written. -/
def MemReadsAt (d : DataMem) (a : BitVec 64) (h : VecHdr) (rs : Array Nat) : Prop :=
  VecHdrAt d a h rs.size ∧ ∀ i (hi : i < rs.size), WordAt d (h.ptr + BitVec.ofNat 64 (4 * i)) 4 rs[i]

/-- **What `walk::<Mem>`'s representation keeps abstract**, with its frame laws:

- `Shared d pl plan prog`: the plan at `pl` is `plan`, its program `prog`, reading only `reads`;
- `Entries d e st`: the entries' slice `e` of a stream holds `st`'s entries, reading only `reads`
  and not the cursor;
- `Held d ra la es ks bl`: the run's rows (at `48` of the `Run` at `ra`) hold the steps `es` the
  walk has handed the trace, the `Vec<Lanes>` at `la` the Keccak steps `ks`, and the objects (the
  `Mem`, the `Run`, the `Vec`) own exactly the heap blocks `bl`; it reads only the `Run`'s and the
  `Vec`'s bytes and the blocks. -/
structure MemWalkKit where
  Shared : DataMem → BitVec 64 → Plan → LeanIsaProgram → Prop
  Entries : DataMem → BitVec 64 × Nat → ProverAsm.Model.Execute.Stream → Prop
  reads : BitVec 64 → Prop
  shared_frame : ∀ d d' pl plan prog, Shared d pl plan prog →
    (∀ p, reads p → d'.get? p = d.get? p) → Shared d' pl plan prog
  entries_frame : ∀ d d' e st, Entries d e st → (∀ p, reads p → d'.get? p = d.get? p) →
    Entries d' e st
  entries_next : ∀ d e st k, Entries d e st → Entries d e { st with next := k }
  Held : DataMem → BitVec 64 → BitVec 64 → List ProverAsm.Model.Trace.Emit →
    Array KeccakState → List Region → Prop
  held_frame : ∀ d d' ra la es ks bl, Held d ra la es ks bl →
    (∀ p, InRange ra runBytes p ∨ InRange la 24 p ∨ InRegions bl p → d'.get? p = d.get? p) →
    Held d' ra la es ks bl

/-- **The objects at `ma`, `ra`, `la` hold the walk's state `x`**: the `Mem` (`MemAt`, its g-power
table, its unwritten reads), the `Run` (`RunAt`, its streams' entries `Entries`, its profile
`None`), and `Held` with the steps `es` and the blocks `bl`. -/
structure ObjsAt (K : MemWalkKit) (d : DataMem) (ma ra la : BitVec 64)
    (x : Mem GPow × Run × Array KeccakState) (es : List ProverAsm.Model.Trace.Emit)
    (bl : List Region) : Prop where
  mem : ∃ (h : VecHdr) (pg : Nat → BitVec 64) (ctrl : BitVec 64) (t : RawTable (List Nat)),
    MemAt d ma h pg ctrl t x.1
  gpow : ∃ gh : GPowHdr, GPowAt d (ma + 48#64) gh x.1.g ∧ x.1.g.Inv
  unwritten : ∃ h, MemReadsAt d (ma + 24#64) h x.1.unwrittenReads
  run : ∃ hs es' hc pcs, RunAt d ra hs es' hc pcs x.2.1 ∧
    ∀ i (hi : i < x.2.1.streams.size), K.Entries d (es' i) x.2.1.streams[i]
  prof : WordAt d (ra + 240#64) 8 (2 ^ 64 - 1)
  held : K.Held d ra la es x.2.2 bl

/-- The regions a walk from `m` writes: the result, its objects and their blocks. -/
def WalkW (m : MachineData) (bl : List Region) (p : BitVec 64) : Prop :=
  InRegions ([(reg m .rdi, walkResBytes), (reg m .rdx, memBytes), (reg m .rcx, runBytes),
    (reg m .r8, 24)] ++ bl) p

/-- **`walk::<Mem>`'s precondition**, the runtime at `σ` with `S` bytes of stack, from the state
`x` (the steps `es` handed already) to `stop`: RDI the result's bytes, RSI the plan (`Shared`,
program `prog`), RDX, RCX, R8 the objects (`ObjsAt`, owning the live blocks `bl`), R9 the stop;
what the walk writes (`WalkW`) is data memory apart from the stack, the runtime's memory, its GOT
slots, the shared reads and the other live blocks, the objects and blocks pairwise apart. -/
structure WalkMemPre [Kraken.Labels] (K : MemWalkKit) (rt : Runtime) (S : Nat) (σ : RtState)
    (plan : Plan) (prog : LeanIsaProgram) (x : Mem GPow × Run × Array KeccakState)
    (es : List ProverAsm.Model.Trace.Emit) (stop : Stop) (bl : List Region) (m : MachineData) :
    Prop where
  rt : RtPre rt S σ m
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  stop : StopAtE m.dmem (reg m .r9) stop
  shared : K.Shared m.dmem (reg m .rsi) plan prog
  objs : ObjsAt K m.dmem (reg m .rdx) (reg m .rcx) (reg m .r8) x es bl
  live : BlocksLive σ m.dmem bl
  disj : Disjoint ([(reg m .rdi, walkResBytes), (reg m .rdx, memBytes), (reg m .rcx, runBytes),
    (reg m .r8, 24)] ++ bl)
  res : Mapped m.dmem (reg m .rdi) walkResBytes
  wOk : ∀ p, WalkW m bl p → ¬ σ.own p ∧ ¬ scratchRet m S p ∧ ¬ K.reads p ∧
    ∀ b ∈ σ.live, b ∉ bl → ¬ InRange b.1 b.2 p
  wGot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ WalkW m bl (gotAddr l + BitVec.ofNat 64 i)

/-- **`walk::<Mem>`'s postcondition**: the model's `walk` from `x` to `stop` ends in `r`; the runtime
goes to `σ'`, memory changing only in what the walk writes, and it comes to own only blocks of
`bl` (the ones the walk freed); the objects hold a state `y` with the steps `walkEmits` appended
(the end's, if the walk returned) and own `bl'`, the live blocks `bl` swapped for `bl'` and the
error's `eb`, each new one handed out; the result is `Ok(b)` (`-1`, then `b`) or an error owning
`eb` (`ErrAt`). -/
def WalkMemPost [Kraken.Labels] (K : MemWalkKit) (rt : Runtime) (S : Nat) (σ : RtState)
    (plan : Plan) (prog : LeanIsaProgram) (x : Mem GPow × Run × Array KeccakState)
    (es : List ProverAsm.Model.Trace.Emit) (stop : Stop) (bl : List Region)
    (m m' : MachineData) : Prop :=
  ∃ (σ' : RtState) (y : Mem GPow × Run × Array KeccakState) (bl' eb : List Region),
    RtPost rt S σ σ' (WalkW m bl) m m' ∧ m'.df = false ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions bl p) ∧
    ObjsAt K m'.dmem (reg m .rdx) (reg m .rcx) (reg m .r8) y
      (es ++ walkEmits plan prog stop x.2.2 x.1 x.2.1) bl' ∧
    LiveSwap σ σ' bl (bl' ++ eb) ∧
    (∀ b ∈ bl' ++ eb, b ∈ bl ∨ Handed S σ σ' (InRegions bl) m m' b.1 b.2) ∧
    (match (walk plan stop x.2.2 x.1 x.2.1 : Except ExecError (Bool × Mem GPow × Run × Array KeccakState)) with
      | .ok (b, m1, r1, ks1) => y = (m1, r1, ks1) ∧ eb = [] ∧
          WordAt m'.dmem (reg m .rdi) 8 (2 ^ 64 - 1) ∧
          WordAt m'.dmem (reg m .rdi + 8#64) 1 (if b then 1 else 0)
      | .error _ => ErrAt m'.dmem (reg m .rdi) eb)

/-- **The contract of `walk::<Mem>`**, at its entry. -/
def WalkMemSpec [Host] (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ plan prog x es stop bl,
    SpecOrStop (Kraken.label! ExecuteMem.entryLabel)
      (WalkMemPre K rt S σ plan prog x es stop bl)
      (WalkMemPost K rt S σ plan prog x es stop bl)

end

end ProverX64V3Clmul.Execute.WalkMem
