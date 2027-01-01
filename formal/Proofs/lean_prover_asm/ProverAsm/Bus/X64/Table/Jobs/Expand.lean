module

public import ProverAsm.Bus.X64.Table.Jobs.Basic
public import ProverAsm.Model.Table.KernelEq
public import Bridge.ProverX64V3Clmul.Code.Bus.Closure6Closure0Closure1
public import Bridge.ProverX64V3Clmul.Code.Bus.ExpandClosure2

/-!
# The job of `table_sumcheck::expand`: its contract

From eight rows a half, `expand` builds a table's state from its columns, and the three sums of the round's message, by
`map_reduce_chunks_mut` over the state's two halves. Task `t` takes the blocks `16 t` to `16 t + 15` of both halves (the last task the rest):
it copies the rows of the used columns into the worker's scratch, writes the two blocks' state vectors (`entries`, called twice a block), and
adds the block's terms to the worker's accumulators.

A worker's first claim allocates its scratch (`vec![zero; 2 n · 16]`), which stays in the worker's slot for its later claims; the dispatcher
frees it after the wait. `ExpandClaims` is the contract, `ExpandShares` what the claims share. A claim stops only where that one allocation
failed (`expandCalls`). What the other panic calls need is in `ExpandJob.In`:

| call (Rust) | excluded by |
| --- | --- |
| `capacity_overflow` (the scratch's `2048 n` bytes) | `colsFew` |
| `panic_fmt` (`chunks_exact_mut(2 n)`, `chunks_exact(2 n)`) | `colsPos` |
| `panic_fmt` (`chunks_exact(0)`), `panic_const_div_by_zero` | the width is `1 + 2 · groups` |
| `panic_fmt` (`split_at(n)`) | a row of the scratch has `2 n` vectors |
| `slice_index_fail` (`col[i ..][.. 8]`, twice), (`eqr[i ..][.. 8]`) | `colLen`, `eqrLen` |
| `panic_bounds_check` (`cols[c]`, `v[c]`, `v[n + c]`, `lo_k[left]`, `hi_k[left]`; in `entries`, `vals[c]`) | `usedLt`, `covers` |
| `panic_bounds_check` (`lo[2 + 2 g]`; in `entries`, `out[0]`, `out[1 + 2 g]`, `out[2 + 2 g]`) | the width |
| `panic_bounds_check` (the worker's slot) | the claim's worker is below `T`, and the number that it reads is its own |
-/

namespace ProverAsm.Bus.X64.Table

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Model.Table

@[expose] public section

/-- **The job's memory and values.** The addresses on the way from the environment `data`: the slots' view `view`; `run`, whose first word is the
scratch's closure `isc` and whose third is `mrc`; `mrc`'s two words, the fold closure `fcl` and the two chunk views `chunks`. `fcl` holds the addresses
of the number of blocks, of the `Form`, of `n`, the columns' slice, the addresses of `half`, of the width and of the closure `ent` (`entries`),
and `eqr`'s slice. `linV` and `rightsV` are the `Vec`s of the linear form and of the groups' right sides, their coefficients in eight lanes. The
state is at `base`, worker `w`'s slot at `slots + 1280 w`. -/
structure ExpandJob where
  data : BitVec 64
  view : BitVec 64
  run : BitVec 64
  isc : BitVec 64
  zeroA : BitVec 64
  nA : BitVec 64
  mrc : BitVec 64
  chunks : BitVec 64
  fcl : BitVec 64
  blocksA : BitVec 64
  form : BitVec 64
  nB : BitVec 64
  colsP : BitVec 64
  halfA : BitVec 64
  widthA : BitVec 64
  ent : BitVec 64
  eqrP : BitVec 64
  linV : BitVec 64
  linP : BitVec 64
  rightsV : BitVec 64
  rightsP : BitVec 64
  /-- The buffer of group `g`'s right side. -/
  rightP : Nat → BitVec 64
  groupsP : BitVec 64
  usedP : BitVec 64
  /-- Column `c`'s words. -/
  colP : Nat → BitVec 64
  slots : BitVec 64
  base : BitVec 64
  T : Nat
  s : Summand
  cols : List (List K)
  half : Nat
  eqr : List E

namespace ExpandJob

/-- The number of columns. -/
def n (y : ExpandJob) : Nat := y.cols.length

/-- The blocks of eight rows in a half. -/
def blocks (y : ExpandJob) : Nat := y.half / 8

/-- The state's vectors in a half. -/
def side (y : ExpandJob) : Nat := y.blocks * y.s.width

/-- Vector `v` of the state. -/
def vec (y : ExpandJob) (v : Nat) : BitVec 64 := off y.base (192 * v)

/-- Worker `w`'s slot, an `Option<(Vec<F64x8>, [Prod8; 3])>`: the scratch's `Vec` at `0`, the accumulators at `32`, `416` and `800`. -/
def slot (y : ExpandJob) (w : Nat) : BitVec 64 := off y.slots (1280 * w)

/-- The words that the trampoline and `entries` read. -/
def chain (y : ExpandJob) : Chain :=
  [(y.data, [y.view.toNat, y.run.toNat]), (y.view, [y.slots.toNat, 1, y.T]), (y.run, [y.isc.toNat]), (off y.run 16, [y.mrc.toNat]),
    (y.isc, [y.zeroA.toNat, y.nA.toNat]), (y.nA, [y.n]), (y.mrc, [y.fcl.toNat, y.chunks.toNat]),
    (y.chunks, (List.range 2).flatMap fun j ↦ [(y.vec (j * y.side)).toNat, taskBlocks * y.s.width, y.side]),
    (y.fcl, [y.blocksA.toNat, y.form.toNat, y.nB.toNat, y.colsP.toNat, y.n, y.halfA.toNat, y.widthA.toNat, y.ent.toNat, y.eqrP.toNat, y.eqr.length]),
    (y.blocksA, [y.blocks]), (y.nB, [y.n]), (y.halfA, [y.half]), (y.widthA, [y.s.width]),
    (off y.form 32, [y.groupsP.toNat, y.s.groups.length]), (off y.form 56, [y.usedP.toNat, y.s.used.length]),
    (off y.ent 8, [y.linV.toNat, y.form.toNat, y.rightsV.toNat]), (off y.linV 8, [y.linP.toNat, y.s.lin.length]),
    (off y.rightsV 8, [y.rightsP.toNat, y.s.groups.length]), (y.usedP, y.s.used),
    (y.colsP, (y.cols.zipIdx).flatMap fun c ↦ [(y.colP c.2).toNat, c.1.length])] ++
  (y.s.groups.zipIdx).flatMap fun g ↦ [(off y.groupsP (32 * g.2), [g.1.1]), (off y.rightsP (24 * g.2 + 8), [(y.rightP g.2).toNat, g.1.2.length])]

/-- The reduction's tables, the trampoline's and `entries`', which both read by aligned 32-byte loads. -/
def tables : List (Label × List UInt8) := [(".LCPI355_0", reduceNibbles ++ reduceNibbles), (".LCPI356_0", reduceNibbles ++ reduceNibbles)]

/-- What the claims read and none writes: the words, the zero vector, the columns, `eqr`, the linear forms, the constants and `WORKER_ID`'s
`tls_index`. -/
def objs [Kraken.Labels] (y : ExpandJob) : List (BitVec 64 × Nat) :=
  y.chain.regions ++ [(y.zeroA, 64), (y.eqrP, 24 * y.eqr.length), (y.linP, 256 * y.s.lin.length), workerIdx] ++
    (y.cols.zipIdx.map fun c ↦ (y.colP c.2, 8 * c.1.length)) ++ (y.s.groups.zipIdx.map fun g ↦ (y.rightP g.2, 256 * g.1.2.length)) ++ tableRegions tables

/-- The bytes of worker `w`'s slot that its claims write. -/
def slotV (y : ExpandJob) (w : Nat) (q : BitVec 64) : Prop := InRange (y.slot w) 1184 q

/-- The vectors that task `t` writes: its blocks of both halves. -/
def taskVecs (y : ExpandJob) (t : Nat) : List Nat :=
  (taskRange t y.blocks taskBlocks).flatMap fun b ↦ (List.range y.s.width).flatMap fun c ↦ [b * y.s.width + c, (y.blocks + b) * y.s.width + c]

/-- The state's bytes that claim `c` writes. -/
def own (y : ExpandJob) (c : Claim) (q : BitVec 64) : Prop := ∃ t ∈ tasksOf c, ∃ v ∈ y.taskVecs t, InRange (y.vec v) 192 q

/-- The columns as the model takes them. -/
def mcols (y : ExpandJob) : List (Array K) := y.cols.map List.toArray

/-- The accumulators after the claims `ks`: the sum of their tasks' terms, lane by lane. -/
def acc (y : ExpandJob) (ks : List Claim) : Vec8 × Vec8 × Vec8 :=
  (ks.flatMap tasksOf).foldl (fun a t ↦ add3 a (expandValue y.s y.mcols y.eqr.toArray y.half t)) (zero8, zero8, zero8)

/-- The scratch's `Vec` in a slot: `32 n` vectors of 64 bytes in the block at `p`. What the block holds is not said: a task writes each vector of a used
column before it reads it, and reads no other. -/
def ScratchVec (y : ExpandJob) (w : Nat) (d : DataMem) (p : BitVec 64) : Prop :=
  WordAt d (y.slot w) 8 (32 * y.n) ∧ WordAt d (off (y.slot w) 8) 8 p.toNat ∧ WordAt d (off (y.slot w) 16) 8 (32 * y.n) ∧ p.toNat % 32 = 0

/-- **The workers' slots**: `None` before the worker's first claim (its first word `2^64 - 1`), then `Some` of the scratch, whose block the slot holds, and
of the accumulators of the worker's claims. -/
def K (y : ExpandJob) : Slots where
  V := y.slotV
  H w d := if wordOf d (y.slot w) 8 = 2 ^ 64 - 1 then [] else [(BitVec.ofNat 64 (wordOf d (off (y.slot w) 8) 8), 2048 * y.n)]
  I w ks d := ks = [] ∧ WordAt d (y.slot w) 8 (2 ^ 64 - 1) ∨
    ks ≠ [] ∧ (∃ p, y.ScratchVec w d p) ∧ Prod8At d (off (y.slot w) 32) (y.acc ks).1 ∧ Prod8At d (off (y.slot w) 416) (y.acc ks).2.1 ∧
      Prod8At d (off (y.slot w) 800) (y.acc ks).2.2

/-- What claim `c` writes. -/
def W (y : ExpandJob) (c : Claim) (q : BitVec 64) : Prop := y.slotV c.worker q ∨ y.own c q

/-- What claim `c` leaves besides its slot: its tasks' vectors, those of the model's state. It says nothing of the blocks that the claim keeps: the slots
say which blocks they hold (`SlotsAt`), and the dispatcher frees these. -/
def Q (y : ExpandJob) (c : Claim) (_ : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  ∀ t ∈ tasksOf c, ∀ v ∈ y.taskVecs t, X8At d (y.vec v) ((expandLarge y.s y.mcols y.eqr.toArray y.half).1 v)

/-- **The job's memory `e` at the dispatch's start.** -/
structure In [Kraken.Labels] (y : ExpandJob) (e : DataMem) : Prop where
  /-- From eight rows a half, a whole number of blocks. -/
  large : 0 < y.blocks ∧ y.half = 8 * y.blocks
  words : y.chain.At e
  zero : BytesAt e y.zeroA (List.replicate 64 0)
  zeroAlign : y.zeroA.toNat % 32 = 0
  lin : SplatsAt e y.linP y.s.lin
  linAlign : y.linP.toNat % 32 = 0
  rights : ∀ g (h : g < y.s.groups.length), SplatsAt e (y.rightP g) y.s.groups[g].2 ∧ (y.rightP g).toNat % 32 = 0
  cols : ∀ c (h : c < y.cols.length), KsAt e (y.colP c) y.cols[c]
  colLen : ∀ c ∈ y.cols, c.length = 2 * y.half
  colsPos : 0 < y.n
  colsFew : y.n < 2 ^ 52
  usedLt : ∀ c ∈ y.s.used, c < y.n
  covers : UsedCovers y.s
  eqr : EsAt e y.eqrP y.eqr
  eqrLen : y.eqr.length = y.half
  const : ∀ t ∈ tables, TableDataAt e t
  idx : WordAt e (addrOf workerIdTlsIndexLabel + 8#64) 8 0
  stateEnd : NoWrap y.base (192 * (2 * y.side))
  stateAlign : y.base.toNat % 32 = 0
  slotsEnd : NoWrap y.slots (1280 * y.T)
  slotsAlign : y.slots.toNat % 32 = 0
  empty : ∀ w < y.T, WordAt e (y.slot w) 8 (2 ^ 64 - 1)

end ExpandJob

/-- The trampoline's frame: six registers, 1888 bytes of locals aligned to 32, and a callee's return address. -/
abbrev expandFrame : Nat := 1968

/-- **The one call of a claim that may fail**: the scratch's `posix_memalign`, which answers an error number in EAX; the code then comes to
`raw_vec::handle_error`. -/
def expandCalls [Host] (k : Nat) : List LibSite :=
  [⟨"posix_memalign", Host.addrOf (k + 1281), fun a ↦ a.setWidth 32 ≠ 0, VecExit, fun _ _ ↦ True⟩]

/-- **`expand`'s job**: each claim writes its tasks' state vectors and adds their terms to its worker's accumulators, or stops where its scratch's allocation
failed. It has at most two segment ends: the calls of `__tls_get_addr` and of `posix_memalign`. -/
def ExpandClaims [Host] (k ke : Nat) : Prop :=
  NativeRustcX64.Placed ProverX64V3Clmul.Bus.Closure6Closure0Closure1.code k → NativeRustcX64.Placed ProverX64V3Clmul.Bus.ExpandClosure2.code ke →
    ∀ (y : ExpandJob) (rt : Runtime) (S S' : Nat) (tbs : Nat → BitVec 64) (job : Job) (cell : BitVec 64) (J : BitVec 64 → Prop) (e : DataMem)
      (stp : MachineState → Prop),
      40 ≤ S' → (∀ st, ClaimNull (expandCalls k) st → stp st) →
      Entered rt k job y.data (taskCount y.blocks taskBlocks) expandFrame S S' → y.In e → Places y.T job.tasks J y.objs y.slotV y.own →
        ClaimRunSlots rt S y.T tbs True job cell J y.K (fun _ ↦ InRegions y.objs) y.W y.Q (fun _ ↦ 2) stp e

/-- **The claims share only their worker's slot.** -/
def ExpandShares [Host] : Prop :=
  ∀ (y : ExpandJob) (J : BitVec 64 → Prop) (e : DataMem), y.In e → Places y.T (taskCount y.blocks taskBlocks) J y.objs y.slotV y.own →
    SlotUse y.T (taskCount y.blocks taskBlocks) J y.K (fun _ ↦ InRegions y.objs) y.W y.Q e

end

end ProverAsm.Bus.X64.Table
