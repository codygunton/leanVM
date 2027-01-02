module

public import ProverAsm.Bus.X64.Table.Jobs.Basic
public import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageClosure0Closure1

/-!
# The job of `table_sumcheck::fold_and_message`: its contract

From sixteen rows a half, `fold_and_message` folds a table's state in place by the challenge and adds up the next round's message, by
`map_reduce_chunks_mut` over the state's four quarters. Task `t` takes the blocks `32 t` to `32 t + 31` of every quarter (the last task
the rest): it writes the folded block `k` of the two lower quarters, reads the same block of the two upper ones, and adds the
block's terms to the worker's accumulators.

`fold_claims` is the contract (`FoldClaims`), and `fold_use` what the claims share (`FoldShares`): their worker's slot. `ClaimRunSlots.dispatch`
takes both. A claim returns; it has no stop, so the set of stops is free. What its panic calls need is in `FoldJob.In`:

| call (Rust) | excluded by |
| --- | --- |
| `panic_const_div_by_zero` (a chunk's width), `panic_fmt` (`chunks_exact(0)`), `panic_bounds_check` (`end[g + 1]`, twice) | the width is `1 + 2 · groups` |
| `slice_index_fail` (`eqr[8 k ..][.. 8]`) | `eqrLen` |
| `panic_bounds_check` (the worker's slot) | the claim's worker is below `T`, and the number that it reads is its own |
-/

namespace ProverAsm.Bus.X64.Table

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Model.Table

@[expose] public section

/-- **The job's memory and values.** The addresses on the way from the environment `data`: the slots' view `view`; `run`, whose third word
is `mrc`; `mrc`'s two words, the fold closure `fcl` and the four chunk views `chunks`. `fcl` holds the addresses of the width, of the number of
blocks and of the challenge in eight lanes, `eqr`'s slice, and the address of `at_one`. The state is at `base`, worker `w`'s slot at
`slots + 896 w`. -/
structure FoldJob where
  data : BitVec 64
  view : BitVec 64
  run : BitVec 64
  mrc : BitVec 64
  fcl : BitVec 64
  chunks : BitVec 64
  widthA : BitVec 64
  blocksA : BitVec 64
  rA : BitVec 64
  eqrP : BitVec 64
  atOneA : BitVec 64
  slots : BitVec 64
  base : BitVec 64
  T : Nat
  /-- The table's summand, of which the job sees only the width. -/
  s : Summand
  /-- The state at the dispatch's start. -/
  state : State
  r : E
  half : Nat
  eqr : List E
  atOne : Bool

namespace FoldJob

/-- The blocks of eight rows in a quarter. -/
def blocks (y : FoldJob) : Nat := y.half / 16

/-- The vectors in a quarter. -/
def quarter (y : FoldJob) : Nat := y.blocks * y.s.width

/-- Vector `v` of the state. -/
def vec (y : FoldJob) (v : Nat) : BitVec 64 := off y.base (192 * v)

/-- Worker `w`'s slot, an `Option<((), [Prod8; 2])>`: its tag byte, the accumulators at `32` and `416`. -/
def slot (y : FoldJob) (w : Nat) : BitVec 64 := off y.slots (896 * w)

/-- The words that the trampoline reads. -/
def chain (y : FoldJob) : Chain :=
  [(y.data, [y.view.toNat, y.run.toNat]), (y.view, [y.slots.toNat, 1, y.T]), (off y.run 16, [y.mrc.toNat]), (y.mrc, [y.fcl.toNat, y.chunks.toNat]),
    (y.chunks, (List.range 4).flatMap fun j ↦ [(y.vec (j * y.quarter)).toNat, foldBlocks * y.s.width, y.quarter]),
    (y.fcl, [y.widthA.toNat, y.blocksA.toNat, y.rA.toNat, y.eqrP.toNat, y.eqr.length, y.atOneA.toNat]), (y.widthA, [y.s.width]),
    (y.blocksA, [y.blocks])]

/-- The reduction's table, which the trampoline reads by aligned 32-byte loads. -/
def table : Label × List UInt8 := (".LCPI358_0", reduceNibbles ++ reduceNibbles)

/-- What the claims read and none writes: the words, the challenge, `eqr`, `at_one`, the two upper quarters, the constant and `WORKER_ID`'s
`tls_index`. -/
def objs [Kraken.Labels] (y : FoldJob) : List (BitVec 64 × Nat) :=
  y.chain.regions ++ [(y.rA, 192), (y.eqrP, 24 * y.eqr.length), (y.atOneA, 1), (y.vec (2 * y.quarter), 192 * (2 * y.quarter)), workerIdx] ++
    tableRegions [table]

/-- The bytes of worker `w`'s slot that its claims write. -/
def slotV (y : FoldJob) (w : Nat) (q : BitVec 64) : Prop := InRange (y.slot w) 800 q

/-- The vectors that task `t` writes: its blocks of the two lower quarters. -/
def taskVecs (y : FoldJob) (t : Nat) : List Nat :=
  (taskRange t y.blocks foldBlocks).flatMap fun k ↦ (List.range y.s.width).flatMap fun c ↦ [k * y.s.width + c, (y.blocks + k) * y.s.width + c]

/-- The state's bytes that claim `c` writes. Its code also reads them: they still hold the state of the dispatch's start. -/
def own (y : FoldJob) (c : Claim) (q : BitVec 64) : Prop := ∃ t ∈ tasksOf c, ∃ v ∈ y.taskVecs t, InRange (y.vec v) 192 q

/-- The accumulators after the claims `ks`: the sum of their tasks' terms, lane by lane. -/
def acc (y : FoldJob) (ks : List Claim) : Vec8 × Vec8 :=
  (ks.flatMap tasksOf).foldl (fun a t ↦ add2 a (foldTaskValue y.s y.state y.r y.half y.eqr.toArray y.atOne t)) (zero8, zero8)

/-- **The workers' slots**: no heap block; `None` before the worker's first claim, then `Some` of the accumulators of its claims. -/
def K (y : FoldJob) : Slots where
  V := y.slotV
  H _ _ := []
  I w ks d := ks = [] ∧ BytesAt d (y.slot w) [0] ∨
    ks ≠ [] ∧ BytesAt d (y.slot w) [1] ∧ Prod8At d (off (y.slot w) 32) (y.acc ks).1 ∧ Prod8At d (off (y.slot w) 416) (y.acc ks).2

/-- What claim `c` writes. -/
def W (y : FoldJob) (c : Claim) (q : BitVec 64) : Prop := y.slotV c.worker q ∨ y.own c q

/-- What claim `c` leaves besides its slot: no block, and its tasks' vectors folded as the model folds them. -/
def Q (y : FoldJob) (c : Claim) (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  bs = [] ∧ ∀ t ∈ tasksOf c, ∀ v ∈ y.taskVecs t, X8At d (y.vec v) ((foldAndMessage y.s y.state y.r y.half y.eqr.toArray y.atOne).1 v)

/-- **The job's memory `e` at the dispatch's start.** -/
structure In [Kraken.Labels] (y : FoldJob) (e : DataMem) : Prop where
  large : 16 ≤ y.half
  words : y.chain.At e
  state : ∀ v < 4 * y.quarter, X8At e (y.vec v) (y.state v)
  stateEnd : NoWrap y.base (192 * (4 * y.quarter))
  stateAlign : y.base.toNat % 32 = 0
  /-- A buffer is not at the null address, which would be an iterator's end. -/
  baseNe : y.base ≠ 0
  r : X8At e y.rA fun _ ↦ y.r
  rAlign : y.rA.toNat % 32 = 0
  eqr : EsAt e y.eqrP y.eqr
  eqrLen : y.eqr.length = 8 * y.blocks
  atOne : BytesAt e y.atOneA [if y.atOne then 1 else 0]
  const : TableDataAt e table
  idx : WordAt e (addrOf workerIdTlsIndexLabel + 8#64) 8 0
  slotsEnd : NoWrap y.slots (896 * y.T)
  slotsAlign : y.slots.toNat % 32 = 0
  empty : ∀ w < y.T, BytesAt e (y.slot w) [0]

end FoldJob

/-- The trampoline's frame: six registers, 2024 bytes of locals and a callee's return address. -/
abbrev foldFrame : Nat := 2080

/-- **`fold_and_message`'s job**: each claim folds its tasks' blocks and adds their terms to its worker's accumulators, and has no stop. Its one segment
end is the call of `__tls_get_addr`. -/
def FoldClaims [Host] (k : Nat) : Prop :=
  NativeRustcX64.Placed ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1.code k →
    ∀ (y : FoldJob) (rt : Runtime) (S S' : Nat) (tbs : Nat → BitVec 64) (job : Job) (cell : BitVec 64) (J : BitVec 64 → Prop) (e : DataMem)
      (stp : MachineState → Prop),
      Entered rt k job y.data (taskCount y.blocks foldBlocks) foldFrame S S' → y.In e → Places y.T job.tasks J y.objs y.slotV y.own →
        ClaimRunSlots rt S y.T tbs True job cell J y.K (fun _ ↦ InRegions y.objs) y.W y.Q (fun _ ↦ 1) stp e

/-- **The claims share only their worker's slot.** -/
def FoldShares [Host] : Prop :=
  ∀ (y : FoldJob) (J : BitVec 64 → Prop) (e : DataMem), y.In e → Places y.T (taskCount y.blocks foldBlocks) J y.objs y.slotV y.own →
    SlotUse y.T (taskCount y.blocks foldBlocks) J y.K (fun _ ↦ InRegions y.objs) y.W y.Q e

end

end ProverAsm.Bus.X64.Table
