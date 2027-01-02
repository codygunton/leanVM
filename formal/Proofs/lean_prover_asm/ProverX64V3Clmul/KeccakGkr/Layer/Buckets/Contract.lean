module

public import ProverX64V3Clmul.KeccakGkr.Layer.Slot
public import ProverX64V3Clmul.KeccakGkr.Skip.Contract
public import ProverX64V3Clmul.KeccakGkr.WitLayer.Spec
public import ProverAsm.Runtime.X64.StageStop
public import ProverX64V3Clmul.Field.Powers.Contract
public import ProverAsm.Model.KeccakGkr.Callees.Buckets
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverPartClosure1

/-!
# `pack_products_buckets`' claim closure: its contract (x86-64)

`ProverPartClosure1` is `drain_into_slots`' claim closure (`parallel/src/lib.rs:626`) with
`map_reduce_with_state`'s and `Layer::pack_products_buckets`' closures inlined
(`keccak_gkr/src/prover.rs:297`). Per claim it takes the worker's slot (`WORKER_ID`,
`Chunks::get`), fills it on the worker's first claim with the state `(vec![[Part::ZERO; BITS]; 1],
vec![[Part::ZERO; 192]; 1])` and the sums `vec![F192Unreduced::ZERO; PAYLOAD_BITS]` (three
`calloc`s), and runs each task `task`: the block `Witness::layer(rounds[task / held], task % held)`
(a call, `Skip.LayerSpec`), the payloads of its positions (`payloadsLoop`), the rows
(`Groups::add_rows`, on the groups' `order` and `starts` as memory holds them: `rowsOf`), then the
transposes' loop adding `weights[task]` times each payload bit's element into the sums
(`sumsLoop`). The model of one task is `partTask`.

The slot (`Slot`, `align(128)`): the payloads' `Vec` header (capacity, pointer, length `1`), the
rows' (likewise), the sums' (capacity, pointer, length `1536`). An empty slot is `None`, its first
word `-1`. A slot's state between claims is its sums: each task writes every payload and every row
before it reads them (`payloadsLoop_eq`; `add_rows` assigns its rows), so the payloads' and rows'
blocks carry nothing from one task to the next, and they are no bytes of the job's.

The environment (`PartEnv`): RDI the 16 bytes `[&view, &run]`; `view` `[slots, 1, T]`; `run`
`[_, _, fold]`; `fold` (the task closure) `[&layer, &groups, &weights]`; `layer` (`Layer`)
`[_, rounds, rounds' length, &witness]`; the witness's `written` at `80` and its `n_blocks`' log at
`64` (`n_blocks = 2 ^ lg / 512`); `groups` (`Groups`) `[_, order, order's length, _, starts,
starts' length]`, `order[d]` `1600` `u16`s, `starts[d]` `257`; `weights` (`Vec<F192>`)
`[_, pointer, length]`. The closure's read-only constants are `.LCPI231_0` to `.LCPI231_25`
(`PartConstsAt`).

- `partSlot`: the workers' slots as `WSlot`. `PartIn`: the job's memory at the dispatch's start, and what refutes the closure's panics. `PartRuns`: what is to be
  proved of the closure's code; a claim stops only where a `calloc` failed (`partCalls`).
- `part_dispatch`: the dispatch from it: each worker's slot is empty or holds the sums of the tasks that it ran (`PartLeft`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 ProverAsm.Runtime ProverAsm.FieldE ProverAsm.Model.KeccakGkr
open ProverAsm.Model.KeccakGkr.Callees (Part partZero payloadsLoop lowHighW nibbleRowsW sumsLoop)
open ProverX64V3Clmul.Field.Powers (F192At)
open ProverX64V3Clmul.KeccakGkr.Skip (wordAt)
open ProverX64V3Clmul.KeccakGkr.ProverPartClosure1 (code)

@[expose] public section

/-! ## The model -/

/-- **The closure's inputs**: `T` workers; the layer's rounds, `written` and `n_blocks`' log `lg`;
the witness `V`; the groups' `order` (`ord d p`) and
`starts` (`st d v`) for the `24` digits; the tasks' weights `wt`, `nW` of them. -/
structure PartModel where
  T : Nat
  rounds : List ℕ
  written : Nat
  lg : Nat
  V : WitLayer.WitV
  ord : ℕ → ℕ → ℕ
  st : ℕ → ℕ → ℕ
  wt : ℕ → F192
  nW : Nat

/-- `n_blocks`: `2 ^ lg / 512`. -/
def PartModel.nBlocks (M : PartModel) : Nat := 2 ^ M.lg / 512

/-- `Layer::held`: the blocks written, and the padding block if there is one. -/
def PartModel.held (M : PartModel) : Nat := M.written + if M.written < M.nBlocks then 1 else 0

/-- The job's tasks: `rounds.len() · held`. -/
def PartModel.tasks (M : PartModel) : Nat := M.rounds.length * M.held

/-- **`Groups::add_rows`** on the groups' `order` and `starts` as memory holds them: row `8d + i`
from digit `d`'s nibble sums. -/
def rowsOf (ord st : ℕ → ℕ → ℕ) (pl : ℕ → Part) (r : ℕ) : Part :=
  let lh := lowHighW pl (ord (r / 8)) (st (r / 8))
  if r % 8 < 4 then nibbleRowsW lh.1 (r % 8) else nibbleRowsW lh.2 (r % 8 - 4)

/-- A task's block: block `task % held` of round `rounds[task / held]`. -/
def PartModel.block (M : PartModel) (task : Nat) : ℕ → BitVec 64 :=
  WitLayer.blocksOf M.V (M.rounds.getD (task / M.held) 0) (task % M.held)

/-- **A task on the sums**: the transposes' loop at the task's weight, on the rows of its block's
payloads. -/
def partTask (M : PartModel) (sums : ℕ → F192Unreduced) (task : Nat) : ℕ → F192Unreduced :=
  sumsLoop sums (M.wt task).toE (rowsOf M.ord M.st (payloadsLoop (M.block task) fun _ ↦ partZero))

/-- The sums of a new slot: zero. -/
def zeroSums : ℕ → F192Unreduced := fun _ ↦ ⟨0, 0, 0⟩

/-! ## The read-only constants -/

/-- The label `.LCPI231_<n>`, `n ≤ 25`: written out, so that the kernel can compare it. -/
def lcpi : Nat → Label
  | 0 => ".LCPI231_0"
  | 1 => ".LCPI231_1"
  | 2 => ".LCPI231_2"
  | 3 => ".LCPI231_3"
  | 4 => ".LCPI231_4"
  | 5 => ".LCPI231_5"
  | 6 => ".LCPI231_6"
  | 7 => ".LCPI231_7"
  | 8 => ".LCPI231_8"
  | 9 => ".LCPI231_9"
  | 10 => ".LCPI231_10"
  | 11 => ".LCPI231_11"
  | 12 => ".LCPI231_12"
  | 13 => ".LCPI231_13"
  | 14 => ".LCPI231_14"
  | 15 => ".LCPI231_15"
  | 16 => ".LCPI231_16"
  | 17 => ".LCPI231_17"
  | 18 => ".LCPI231_18"
  | 19 => ".LCPI231_19"
  | 20 => ".LCPI231_20"
  | 21 => ".LCPI231_21"
  | 22 => ".LCPI231_22"
  | 23 => ".LCPI231_23"
  | 24 => ".LCPI231_24"
  | _ => ".LCPI231_25"

/-- The bytes of `.LCPI231_<n>`, as the pinned assembly writes them. -/
def lcpiBytes : Nat → List UInt8
  | 0 => [64, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 192, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
  | 1 => let h : List UInt8 := [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15]; h ++ h
  | 2 => let h : List UInt8 := [0, 11, 242, 249, 10, 1, 248, 243, 12, 7, 254, 245, 6, 13, 244, 255]; h ++ h
  | 3 => let h : List UInt8 := [0, 218, 158, 68, 110, 180, 240, 42, 70, 156, 216, 2, 40, 242, 182, 108]; h ++ h
  | 4 => let h : List UInt8 := [0, 220, 126, 162, 84, 136, 42, 246, 252, 32, 130, 94, 168, 116, 214, 10]; h ++ h
  | 5 => let h : List UInt8 := [0, 200, 112, 184, 134, 78, 246, 62, 22, 222, 102, 174, 144, 88, 224, 40]; h ++ h
  | 6 => [255, 0]
  | 7 => let h : List UInt8 := [0, 197, 121, 188, 78, 139, 55, 242, 116, 177, 13, 200, 58, 255, 67, 134]; h ++ h
  | 8 => let h : List UInt8 := [0, 87, 28, 75, 190, 233, 162, 245, 82, 5, 78, 25, 236, 187, 240, 167]; h ++ h
  | 9 => let h : List UInt8 := [0, 124, 158, 226, 20, 104, 138, 246, 60, 64, 162, 222, 40, 84, 182, 202]; h ++ h
  | 10 => let h : List UInt8 := [0, 252, 87, 171, 115, 143, 36, 216, 138, 118, 221, 33, 249, 5, 174, 82]; h ++ h
  | 11 => [0, 255]
  | 12 => let h : List UInt8 := [0, 64, 127, 63, 75, 11, 52, 116, 114, 50, 13, 77, 57, 121, 70, 6]; h ++ h
  | 13 => let h : List UInt8 := [0, 83, 29, 78, 4, 87, 25, 74, 120, 43, 101, 54, 124, 47, 97, 50]; h ++ h
  | 14 => let h : List UInt8 := [0, 9, 16, 25, 31, 22, 15, 6, 33, 40, 49, 56, 62, 55, 46, 39]; h ++ h
  | 15 => let h : List UInt8 := [0, 76, 119, 59, 24, 84, 111, 35, 129, 205, 246, 186, 153, 213, 238, 162]; h ++ h
  | 16 => [177, 185, 177, 0, 0, 0, 0, 0]
  | 17 => [48, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0]
  | 18 => [16, 0, 0, 0, 0, 0, 0, 0, 48, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0]
  | 19 => [32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0]
  | 20 => let h : List UInt8 := [255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0]; h ++ h
  | 21 => [15, 15, 15, 15, 15, 15, 15, 15]
  | 22 => [51, 51, 51, 51, 51, 51, 51, 51]
  | 23 => [85, 85, 85, 85, 85, 85, 85, 85]
  | 24 => [0, 1, 8, 9, 0, 1, 8, 9, 2, 3, 10, 11, 2, 3, 10, 11, 20, 21, 28, 29, 20, 21, 28, 29, 22, 23, 30, 31, 22, 23, 30, 31]
  | _ => [15]

/-- The numbers of the constants that the code names: all but `1` and `20`. -/
def lcpiNs : List Nat := (List.range 26).filter fun n ↦ n ≠ 1 && n ≠ 20

/-- The constants whose alignment the code needs: those of `16` and `32` bytes but `.LCPI231_0`. -/
def lcpiAl (n : Nat) : Bool := n ≠ 0 && decide ((lcpiBytes n).length ∈ [16, 32])

/-- **The constants in `d`**: each `.LCPI231_<n>` that the code names holds its bytes, aligned to its size where the code needs it, not wrapping around. -/
def PartConstsAt [Kraken.Labels] (d : DataMem) : Prop :=
  ∀ n ∈ lcpiNs, BytesAt d (addrOf (lcpi n)) (lcpiBytes n) ∧
    NoWrap (addrOf (lcpi n)) (lcpiBytes n).length ∧
    (lcpiAl n = true → (addrOf (lcpi n)).toNat % (lcpiBytes n).length = 0)

/-- The constants' bytes. -/
def PartConstFp [Kraken.Labels] (p : BitVec 64) : Prop :=
  ∃ n ∈ lcpiNs, InRange (addrOf (lcpi n)) (lcpiBytes n).length p

/-! ## The environment and the slots -/

/-- **The closure's pointer chain** (see the module's docstring). -/
structure PartEnv where
  env : BitVec 64
  view : BitVec 64
  run : BitVec 64
  fold : BitVec 64
  slots : BitVec 64
  layer : BitVec 64
  rounds : BitVec 64
  wit : BitVec 64
  groups : BitVec 64
  order : BitVec 64
  starts : BitVec 64
  weightsV : BitVec 64
  weights : BitVec 64

/-- Slot `i`'s address: one 128-byte line each. -/
def slotAddr (E : PartEnv) (i : Nat) : BitVec 64 := E.slots + BitVec.ofNat 64 (128 * i)

/-- The payloads', rows' and sums' blocks' bytes. -/
abbrev plBytes : Nat := 307200
abbrev rowsBytes : Nat := 36864
abbrev sumsBytes : Nat := 73728

/-- Where a slot's blocks are: the payloads, the rows, the sums. -/
structure Place where
  pl : BitVec 64
  rows : BitVec 64
  sums : BitVec 64

/-- A placement's blocks, with their byte counts. -/
def Place.blocks (p : Place) : List (BitVec 64 × Nat) :=
  [(p.pl, plBytes), (p.rows, rowsBytes), (p.sums, sumsBytes)]

/-- Slot `i`'s placement, as its words point. -/
def slotPlace (d : DataMem) (E : PartEnv) (i : Nat) : Place :=
  ⟨wordAt d (slotAddr E i + 8#64), wordAt d (slotAddr E i + 32#64), wordAt d (slotAddr E i + 56#64)⟩

/-- **An unreduced element at `a`**: its coefficients' low and high words, `y^0` first. -/
def UnredAt (d : DataMem) (a : BitVec 64) (u : F192Unreduced) : Prop :=
  ∀ k < 6, WordAt d (a + BitVec.ofNat 64 (8 * k)) 8
    ((([u.d0, u.d1, u.d2].getD (k / 2) 0) >>> (64 * (k % 2))).toNat % 2 ^ 64)

/-- **A full slot holds the sums `v`**: its vectors' capacities and lengths (`1`, `1`, `1536`), and the `1536` sums in the third block. The other two blocks are no state:
each task writes all of them before it reads them. The payloads' block is `16`-aligned, as the code's aligned stores ask. -/
def SlotHolds (E : PartEnv) (i : Nat) (v : ℕ → F192Unreduced) (d : DataMem) : Prop :=
  (∀ j < 9, j % 3 ≠ 1 → WordAt d (slotAddr E i + BitVec.ofNat 64 (8 * j)) 8 (if j < 6 then 1 else 1536)) ∧
    (∀ n < 1536, UnredAt d ((slotPlace d E i).sums + BitVec.ofNat 64 (48 * n)) (v n)) ∧ (slotPlace d E i).pl.toNat % 16 = 0

/-- **The workers' slots** (`WSlot`): three blocks each, and the sums. -/
def partSlot (E : PartEnv) (M : PartModel) : WSlot (ℕ → F192Unreduced) where
  at_ := slotAddr E
  size := 128
  blocks i d := (slotPlace d E i).blocks
  Holds := SlotHolds E
  zero := zeroSums
  step := partTask M

/-- **The bytes the job reads**, with the witness's bytes: the
pointer chain's words, the rounds, the groups' tables, the weights, the `tls_index` of
`WORKER_ID`, the constants. -/
def PartRd [Kraken.Labels] (E : PartEnv) (M : PartModel)
    (p : BitVec 64) : Prop :=
  InRange E.env 16 p ∨ InRange E.view 24 p ∨ InRange (E.run + 16#64) 8 p ∨ InRange E.fold 24 p ∨
    InRange E.layer 32 p ∨ InRange E.groups 48 p ∨ InRange E.weightsV 24 p ∨
    InRange E.rounds (8 * M.rounds.length) p ∨ InRange E.order (3200 * 24) p ∨
    InRange E.starts (514 * 24) p ∨ InRange E.weights (24 * M.nW) p ∨ InRange (addrOf workerIdTlsIndexLabel) 16 p ∨
    PartConstFp p ∨ WitLayer.WitFp E.wit M.V p

/-- **The job's bytes**: those it reads and the slots' lines. -/
def PartJ [Kraken.Labels] (E : PartEnv) (M : PartModel)
    (p : BitVec 64) : Prop :=
  PartRd E M p ∨ InRange E.slots (128 * M.T) p

/-- The closure's frame below its entry's RSP, to its callees' RSP: six pushes (`48`), at most `24`
bytes dropped by the 32-alignment (RSP is `8` modulo `16` at the entry), `4064 + 4096 + 2592`
bytes of locals (probed), a call's return address. -/
abbrev partFrame : Nat := 48 + 24 + 4064 + 4096 + 2592 + 8

/-- **The job at the dispatch's start**, with `S` bytes of stack for a claim and `S'` for what it calls: memory holds the pointer chain and the model's inputs, the witness,
the groups' `24` digits, the constants; the numbers fit; the slots are empty, and their lines are apart from the bytes that the job reads. `starts`, `order`, `weights` and
the blocks are as the code's checks ask, so no panic is reached. -/
structure PartIn [Host] (rt : Runtime) (S S' : Nat) (E : PartEnv) (M : PartModel) (d : DataMem) : Prop where
  room : partFrame + S' ≤ S
  budget : rt.budget ≤ S'
  call : 16 ≤ S'
  env : WordAt d E.env 8 E.view.toNat ∧ WordAt d (E.env + 8#64) 8 E.run.toNat
  view : WordAt d E.view 8 E.slots.toNat ∧ WordAt d (E.view + 8#64) 8 1 ∧
    WordAt d (E.view + 16#64) 8 M.T
  run : WordAt d (E.run + 16#64) 8 E.fold.toNat
  fold : WordAt d E.fold 8 E.layer.toNat ∧ WordAt d (E.fold + 8#64) 8 E.groups.toNat ∧
    WordAt d (E.fold + 16#64) 8 E.weightsV.toNat
  layer : WordAt d (E.layer + 8#64) 8 E.rounds.toNat ∧
    WordAt d (E.layer + 16#64) 8 M.rounds.length ∧ WordAt d (E.layer + 24#64) 8 E.wit.toNat
  wit : WordAt d (E.wit + 80#64) 8 M.written ∧ WordAt d (E.wit + 64#64) 1 M.lg ∧ M.lg < 64
  rounds : ∀ s < M.rounds.length, WordAt d (E.rounds + BitVec.ofNat 64 (8 * s)) 8 (M.rounds.getD s 0)
  groups : WordAt d (E.groups + 8#64) 8 E.order.toNat ∧ WordAt d (E.groups + 16#64) 8 24 ∧
    WordAt d (E.groups + 32#64) 8 E.starts.toNat ∧ WordAt d (E.groups + 40#64) 8 24
  order : ∀ dg < 24, ∀ p < 1600, WordAt d (E.order + BitVec.ofNat 64 (3200 * dg + 2 * p)) 2 (M.ord dg p)
  starts : ∀ dg < 24, ∀ v < 257, WordAt d (E.starts + BitVec.ofNat 64 (514 * dg + 2 * v)) 2 (M.st dg v)
  weightsV : WordAt d (E.weightsV + 8#64) 8 E.weights.toNat ∧ WordAt d (E.weightsV + 16#64) 8 M.nW
  weights : ∀ j < M.nW, F192At d (E.weights + BitVec.ofNat 64 (24 * j)) (M.wt j)
  witAt : WitLayer.WitAt E.wit M.V d ∧ M.V.written = M.written
  blocks : ∀ t < M.tasks, WitLayer.HasBlock M.V (M.rounds.getD (t / M.held) 0) (t % M.held)
  digits : ∀ dg < 24, (∀ v < 256, M.st dg v ≤ M.st dg (v + 1)) ∧ M.st dg 256 ≤ 1600 ∧ ∀ p < 1600, M.ord dg p < 1600
  enough : M.tasks ≤ M.nW
  tls : Mapped d (addrOf workerIdTlsIndexLabel) 16 ∧ WordAt d (addrOf workerIdTlsIndexLabel + 8#64) 8 0
  consts : PartConstsAt d
  /-- `held` and the rounds' tasks fit the machine's words, so the closure's 64-bit division and
  index are the model's. -/
  fit : M.tasks < 2 ^ 64 ∧ M.written < 2 ^ 64
  noWrap : NoWrap E.env 16 ∧ NoWrap E.view 24 ∧ NoWrap (E.run + 16#64) 8 ∧ NoWrap E.fold 24 ∧
    NoWrap E.layer 32 ∧ NoWrap E.groups 48 ∧ NoWrap E.weightsV 24 ∧
    NoWrap E.rounds (8 * M.rounds.length) ∧ NoWrap E.order (3200 * 24) ∧
    NoWrap E.starts (514 * 24) ∧ NoWrap E.weights (24 * M.nW) ∧ NoWrap (addrOf workerIdTlsIndexLabel) 16 ∧
    NoWrap E.slots (128 * M.T) ∧ NoWrap (E.wit + 64#64) 24
  mapped : ∀ p, PartRd E M p → (d.get? p).isSome
  slotsMapped : Mapped d E.slots (128 * M.T)
  slotsApart : ∀ p, InRange E.slots (128 * M.T) p → ¬ PartRd E M p
  /-- A claim writes its slot's line and then calls `memset` and `memcpy` through the GOT. -/
  slotsGot : ∀ p, InRange E.slots (128 * M.T) p → ¬ HeapGot p
  empty : ∀ i < M.T, wordOf d (slotAddr E i) 8 = emptyWord

/-! ## The contract -/

/-- The job: the closure at `entry` on the environment, `rounds.len() · held` tasks. -/
def partJob (E : PartEnv) (M : PartModel) (vt : BitVec 64) (entry : Int64) : Job := ⟨E.env, vt, M.tasks, entry⟩

/-- **The calls whose failures are the claim's only stops**: the three `calloc`s of a new slot. -/
def partCalls [Host] (k : Nat) : List LibSite :=
  [.c "calloc" (Host.addrOf (k + 43)) VecExit, .c "calloc" (Host.addrOf (k + 49)) VecExit, .c "calloc" (Host.addrOf (k + 60)) VecExit]

/-- **What is to be proved of the closure**: placed at `k`, with `Witness::layer` at `kL`, its claims walk as `ClaimRunSlots` says: a claim reads the job's bytes and its
worker's number, writes its worker's slot, and stops only as `partCalls` says. Its run ends a segment at `__tls_get_addr`, and at each `calloc` of a new slot. -/
def PartRuns : Prop := ∀ [Host] {k kL S S' : Nat} {rt : Runtime} {tbs : Nat → BitVec 64} {cell vt : BitVec 64} {stop : MachineState → Prop} {e : DataMem},
  Placed code k → Placed WitnessLayer.code kL → (∀ s, ClaimNull (partCalls k) s → stop s) → ∀ {E : PartEnv} {M : PartModel}, PartIn rt S S' E M e →
    ClaimRunSlots rt S M.T tbs True (partJob E M vt (Host.addrOf (k + 0))) cell (PartJ E M) (partSlot E M).slots (fun _ ↦ PartRd E M)
      ((partSlot E M).Wr fun _ _ ↦ False) (fun _ _ _ ↦ True) (fun _ ↦ 4) stop e

/-- Where the job's bytes lie: mapped, off what the pool and the runtime own, and the slots not in what the dispatch keeps fixed. -/
def PartPlace [Kraken.Labels] (E : PartEnv) (M : PartModel) (D : Disp) : Prop :=
  (∀ q, PartJ E M q → (D.m.dmem.get? q).isSome ∧ ¬ scratch D.m (D.S + drainFrame) q ∧ ¬ D.Id q ∧ ¬ D.Barred q ∧ OffRt D.σ D.T D.tbs D.off D.lines q) ∧
    ∀ q, InRange E.slots (128 * M.T) q → ¬ D.Fixed q

/-- **What the job leaves** in the memory `d` when the site's wait is over, for the dispatch `D`: there are claims `cs` that tile the tasks, so that worker `w`'s slot is
empty if it ran none of them, and else holds the sums of the tasks of its own, in their order. The full slots' blocks are live blocks in memory that the runtime could hand
out at the dispatch's start; no two slots share one, and none is a worker's scratch line. -/
def PartLeft [Host] (E : PartEnv) (M : PartModel) (D : Disp) (d : DataMem) : Prop :=
  ∃ cs γ, Tiles D.T 0 M.tasks cs ∧
    (∀ w < D.T, (partSlot E M).After w (cs.filter (·.worker == w)) d ∧ ∀ b ∈ (partSlot E M).slots.H w d, b ∈ γ.rt.live ∧
      (∀ q, InRange b.1 b.2 q → RtMem D.σ D.T D.lines D.m.dmem q) ∧ (∀ w' < D.T, w' ≠ w → b ∉ (partSlot E M).slots.H w' d) ∧ ∀ w' < D.T, b ∉ lineTok (D.lines w')) ∧
    LocalReal D False ((partSlot E M).Wr fun _ _ ↦ False) (fun _ _ _ ↦ True) γ d

end

public section

section
variable [Host] {rt : Runtime} {S S' : Nat} {E : PartEnv} {M : PartModel} {d : DataMem}

theorem PartIn.slotsNw (h : PartIn rt S S' E M d) : E.slots.toNat + 128 * M.T ≤ 2 ^ 64 := h.noWrap.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- A slot's line, as numbers. -/
theorem PartIn.line_iff (h : PartIn rt S S' E M d) {w : Nat} (hw : w < M.T) {q : BitVec 64} : (partSlot E M).Line w q ↔
    E.slots.toNat + 128 * w ≤ q.toNat ∧ q.toNat < E.slots.toNat + 128 * w + 128 := by
  have h1 := h.slotsNw
  have e : (slotAddr E w).toNat = E.slots.toNat + 128 * w := Sym.toNat_add_ofNat _ _ (show E.slots.toNat + 128 * w < 2 ^ 64 by omega)
  show InRange (slotAddr E w) 128 q ↔ _
  rw [Sym.inRange_iff (by rw [e]; omega), e]

theorem PartIn.line_slots (h : PartIn rt S S' E M d) {w : Nat} (hw : w < M.T) {q : BitVec 64} (hq : (partSlot E M).Line w q) :
    InRange E.slots (128 * M.T) q := by
  have := (h.line_iff hw).1 hq
  refine (Sym.inRange_iff h.slotsNw).2 ?_
  omega

omit [Host] in
/-- A byte of a slot is in its line. -/
theorem line_at {i o : Nat} (ho : o < 128) : (partSlot E M).Line i (slotAddr E i + BitVec.ofNat 64 o) := by
  show InRange (slotAddr E i) 128 _
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ho

omit [Host] in
theorem slotPlace_eq {i : Nat} {d d' : DataMem} (h : ∀ q, (partSlot E M).Line i q → d'.get? q = d.get? q) : slotPlace d' E i = slotPlace d E i := by
  have w : ∀ o : Nat, o + 8 ≤ 128 → wordAt d' (slotAddr E i + BitVec.ofNat 64 o) = wordAt d (slotAddr E i + BitVec.ofNat 64 o) := fun o ho ↦ by
    unfold wordAt
    rw [wordOf_congr fun j hj ↦ h _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact line_at (by omega))]
  unfold slotPlace
  exact congr (congr (congrArg Place.mk (w 8 (by decide))) (w 32 (by decide))) (w 56 (by decide))

/-- **The claims share nothing but their worker's slot.** -/
theorem PartIn.ok (h : PartIn rt S S' E M d) :
    (partSlot E M).Ok M.T M.tasks (PartJ E M) (PartRd E M) (fun _ _ ↦ False) (fun _ _ ↦ True) d where
  word := by show 8 ≤ 128; decide
  apart w w' hw hw' hne q h1 h2 := by
    have h1 := (h.line_iff hw).1 h1
    have h2 := (h.line_iff hw').1 h2
    omega
  line w q hw hq := ⟨.inr (h.line_slots hw hq), h.slotsApart q (h.line_slots hw hq)⟩
  out _ _ _ h := h.elim
  outApart _ _ _ _ _ _ h := h.elim
  post _ _ _ _ _ _ := trivial
  blocks w d1 d2 hd := by
    show (slotPlace d2 E w).blocks = (slotPlace d1 E w).blocks
    rw [slotPlace_eq hd]
  holds w v d1 d2 hv hd := by
    have hp := slotPlace_eq fun q hq ↦ hd q (.inl hq)
    refine ⟨fun j hj hj' ↦ (hv.1 j hj hj').of_agree fun i hi ↦ hd _ (.inl (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact line_at (by omega))), fun n hn k hk ↦ ?_,
      by rw [hp]; exact hv.2.2⟩
    rw [hp]
    refine (hv.2.1 n hn k hk).of_agree fun i hi ↦ hd _ (.inr ⟨((slotPlace d1 E w).sums, sumsBytes), by simp [partSlot, Place.blocks], ?_⟩)
    show InRange _ _ _
    unfold InRange
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (show 48 * n + (8 * k + i) < 73728 by omega)
  init w hw := h.empty w hw

end

section
variable [Host] {k kL S S' off : Nat} {rt : Runtime} {tbs : Nat → BitVec 64} {vt cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}

/-- The job does not name the cause of a refused request. -/
theorem PartIn.because {E : PartEnv} {M : PartModel} {e : DataMem} (h : PartIn rt S S' E M e) (short : Prop) : @PartIn (Host.because short) rt S S' E M e := by
  because_of h at short

theorem partCalls_exits : AllocExits (partCalls k) := fun s hs st h _ ↦ by
  simp only [partCalls, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> exact FailStop.alloc h

/-- The claims' walk for each cause of a refused request. -/
theorem part_each (hruns : PartRuns) (hp : Placed code k) (hpL : Placed WitnessLayer.code kL) (hst : ∀ s, ClaimNull (partCalls k) s → stop s)
    {E : PartEnv} {M : PartModel} {e : DataMem} (h : PartIn rt S S' E M e) :
    EachCause (fun h s ↦ @ClaimRunSlots h rt S M.T tbs True (partJob E M vt (Host.addrOf (k + 0))) cell (PartJ E M) (partSlot E M).slots (fun _ ↦ PartRd E M)
      ((partSlot E M).Wr fun _ _ ↦ False) (fun _ _ _ ↦ True) (fun _ ↦ 4) s e) stop :=
  ⟨_, (CauseStops.null (calls := fun h ↦ @partCalls h k) (fun h ↦ @partCalls_exits h k) fun short hs ↦
    .cons (LibSite.vecTo short hs) (.cons (LibSite.vecTo short hs) (.cons (LibSite.vecTo short hs) .nil))).mono hst, fun short ↦ by
    have t := @hruns (Host.because short)
    exact t hp hpL (fun _ h ↦ h) (h.because short)⟩

/-- **`pack_products_buckets`' dispatch**, from its claims' walk: a claim stops, or the site is at `out` in a state of `I`, the wait over, and the sums are done (`PartLeft`). -/
theorem part_dispatch (hruns : PartRuns) (hp : Placed code k) (hpL : Placed WitnessLayer.code kL) (hst : ∀ s, ClaimNull (partCalls k) s → stop s)
    {E : PartEnv} {M : PartModel} (h : PartIn rt S S' E M m.dmem) (hd : DrainSpecMachine rt S cell off)
    (hA : DispatchAt rt S M.T tbs off (partJob E M vt (Host.addrOf (k + 0))) cell σ lines wp o m slot priv out J₀ I stop)
    (hJ : ∀ stk mem, PartPlace E M (dispOf rt S M.T tbs off (partJob E M vt (Host.addrOf (k + 0))) cell σ lines 0 m slot priv stop stk mem))
    (hhu : HoleUnmapped m.dmem) (hnw : ∀ w < M.T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      PartLeft E M (dispOf rt S M.T tbs off (partJob E M vt (Host.addrOf (k + 0))) cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) st.data.dmem) o := by
  refine (ClaimRunSlots.dispatch_each hd hA (part_each hruns hp hpL hst h) h.ok.use (fun stk mem ↦ ?_) hhu fun _ ↦ hnw).mono fun st hs ↦ hs.imp_right fun ⟨h1, h2, h3, γ, h4⟩ ↦
    ⟨h1, h2, h3, h4.outS.imp fun _ h ↦ ⟨γ, h⟩⟩
  obtain ⟨P1, P2⟩ := hJ stk mem
  refine ⟨fun q hq ↦ (P1 q hq).1, fun q hq ↦ (P1 q hq).2, fun _ q _ hq ↦ .inl (.inl hq), fun c q hc hq ↦ ?_⟩
  have := h.line_slots hc.2.2 (hq.resolve_right id)
  exact ⟨.inr this, P2 q this⟩

#guard_axioms part_dispatch

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
