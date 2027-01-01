module

public import ProverX64V3Clmul.KeccakGkr.Skip.Contract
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

The effect (`partEff`): the claim's tasks by `partTask` from the slot's sums (zero on an empty slot),
written back to the slot; an empty slot gets its three blocks at a placement chosen in memory
(`goodPlace`), which `PartSame` relates to the allocator's, as `Skip.SkipSame` does.

The environment (`PartEnv`): RDI the 16 bytes `[&view, &run]`; `view` `[slots, 1, T]`; `run`
`[_, _, fold]`; `fold` (the task closure) `[&layer, &groups, &weights]`; `layer` (`Layer`)
`[_, rounds, rounds' length, &witness]`; the witness's `written` at `80` and its `n_blocks`' log at
`64` (`n_blocks = 2 ^ lg / 512`); `groups` (`Groups`) `[_, order, order's length, _, starts,
starts' length]`, `order[d]` `1600` `u16`s, `starts[d]` `257`; `weights` (`Vec<F192>`)
`[_, pointer, length]`. The closure's read-only constants are `.LCPI231_0` to `.LCPI231_25`
(`partConsts`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 ProverAsm.Runtime ProverAsm.FieldE ProverAsm.Model.KeccakGkr
open ProverAsm.Model.KeccakGkr.Callees (Part partZero payloadsLoop lowHighW nibbleRowsW sumsLoop)
open ProverX64V3Clmul.Field.Powers (F192At)
open ProverX64V3Clmul.KeccakGkr.Skip (wordAt noneCap putWords workerId LayerSpec WitFrame)

@[expose] public section

/-! ## The model -/

/-- **The closure's inputs**: `T` workers; the layer's rounds, `written` and `n_blocks`' log `lg`;
the blocks `Witness::layer` returns (`blocks round g`); the groups' `order` (`ord d p`) and
`starts` (`st d v`) for the `24` digits; the tasks' weights `wt`, `nW` of them. -/
structure PartModel where
  T : Nat
  rounds : List ℕ
  written : Nat
  lg : Nat
  blocks : ℕ → ℕ → ℕ → BitVec 64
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
  M.blocks (M.rounds.getD (task / M.held) 0) (task % M.held)

/-- **A task on the sums**: the transposes' loop at the task's weight, on the rows of its block's
payloads. -/
def partTask (M : PartModel) (sums : ℕ → F192Unreduced) (task : Nat) : ℕ → F192Unreduced :=
  sumsLoop sums (M.wt task).toE (rowsOf M.ord M.st (payloadsLoop (M.block task) fun _ ↦ partZero))

/-- The sums of a filled slot: zero. -/
def zeroSums : ℕ → F192Unreduced := fun _ ↦ ⟨0, 0, 0⟩

/-- **A claim's model**: from the slot's sums, or zero on an empty slot, `partTask` on each of the
claim's tasks in order. -/
def claimSums (M : PartModel) (v : Option (ℕ → F192Unreduced)) (c : Claim) : ℕ → F192Unreduced :=
  (List.range' c.start (c.stop - c.start)).foldl (partTask M) (v.getD zeroSums)

/-! ## The read-only constants -/

/-- The label `.LCPI231_<n>`, `n ≤ 25`. -/
def lcpi (n : Nat) : Label := ".LCPI231_" ++ toString n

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

/-- The constants' numbers. -/
def lcpiNs : List Nat := List.range 26

/-- **The constants in `d`**: each `.LCPI231_<n>` holds its bytes, aligned to its size when that is
`8`, `16` or `32` (`.p2align`), not wrapping around. -/
def PartConstsAt [Kraken.Labels] (d : DataMem) : Prop :=
  ∀ n ∈ lcpiNs, BytesAt d (addrOf (lcpi n)) (lcpiBytes n) ∧
    NoWrap (addrOf (lcpi n)) (lcpiBytes n).length ∧
    ((lcpiBytes n).length ∈ [8, 16, 32] → (addrOf (lcpi n)).toNat % (lcpiBytes n).length = 0)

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
  tlsIndex : BitVec 64
  cell : BitVec 64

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

instance : Nonempty Place := ⟨⟨0, 0, 0⟩⟩

/-- A placement's blocks, with their byte counts. -/
def Place.blocks (p : Place) : List (BitVec 64 × Nat) :=
  [(p.pl, plBytes), (p.rows, rowsBytes), (p.sums, sumsBytes)]

/-- Slot `i` is full: its first word is not the niche. -/
def SlotFull (d : DataMem) (E : PartEnv) (i : Nat) : Prop := wordAt d (slotAddr E i) ≠ noneCap

/-- Slot `i`'s placement, as its words point. -/
def slotPlace (d : DataMem) (E : PartEnv) (i : Nat) : Place :=
  ⟨wordAt d (slotAddr E i + 8#64), wordAt d (slotAddr E i + 32#64), wordAt d (slotAddr E i + 56#64)⟩

/-- **An unreduced element at `a`**: its coefficients' low and high words, `y^0` first. -/
def UnredAt (d : DataMem) (a : BitVec 64) (u : F192Unreduced) : Prop :=
  ∀ k < 6, WordAt d (a + BitVec.ofNat 64 (8 * k)) 8
    ((([u.d0, u.d1, u.d2].getD (k / 2) 0) >>> (64 * (k % 2))).toNat % 2 ^ 64)

/-- An unreduced element read from `a`. -/
def unredOf (d : DataMem) (a : BitVec 64) : F192Unreduced :=
  let w (k : Nat) : BitVec 128 := BitVec.ofNat 128 (wordOf d (a + BitVec.ofNat 64 (8 * k)) 8)
  ⟨w 0 ||| w 1 <<< 64, w 2 ||| w 3 <<< 64, w 4 ||| w 5 <<< 64⟩

/-- **Slot `i`'s state in `d`**: none if it is empty, else its `1536` sums, zero past them. -/
noncomputable def slotAbs (d : DataMem) (E : PartEnv) (i : Nat) : Option (ℕ → F192Unreduced) := by
  classical
  exact if SlotFull d E i then
    some fun n ↦ if n < 1536 then unredOf d ((slotPlace d E i).sums + BitVec.ofNat 64 (48 * n))
      else ⟨0, 0, 0⟩
  else none

/-- **A full slot is well formed in `d`**: its vectors' capacities and lengths (`1`, `1`, `1536`);
its blocks nonzero, data memory that does not wrap around, pairwise apart and apart from the job's
bytes `J`. -/
def SlotWf (d : DataMem) (E : PartEnv) (J : BitVec 64 → Prop) (i : Nat) : Prop :=
  let pl := slotPlace d E i
  (∀ j < 9, j % 3 ≠ 1 → wordAt d (slotAddr E i + BitVec.ofNat 64 (8 * j)) =
    if j < 6 then 1#64 else 1536#64) ∧
    pl.blocks.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) ∧
    ∀ b ∈ pl.blocks, b.1 ≠ 0 ∧ Mapped d b.1 b.2 ∧ NoWrap b.1 b.2 ∧
      ∀ j < b.2, ¬ J (b.1 + BitVec.ofNat 64 j)

/-- **The bytes the job reads**, with the witness's bytes `WitFp` and the caller's `Keep`: the
pointer chain's words, the rounds, the groups' tables, the weights, the `tls_index`, `WORKER_ID`,
the constants. -/
def PartRd [Kraken.Labels] (E : PartEnv) (M : PartModel) (WitFp Keep : BitVec 64 → Prop)
    (p : BitVec 64) : Prop :=
  InRange E.env 16 p ∨ InRange E.view 24 p ∨ InRange (E.run + 16#64) 8 p ∨ InRange E.fold 24 p ∨
    InRange E.layer 32 p ∨ InRange E.groups 48 p ∨ InRange E.weightsV 24 p ∨
    InRange E.rounds (8 * M.rounds.length) p ∨ InRange E.order (3200 * 24) p ∨
    InRange E.starts (514 * 24) p ∨ InRange E.weights (24 * M.nW) p ∨ InRange E.tlsIndex 16 p ∨
    InRange E.cell 8 p ∨ PartConstFp p ∨ WitFp p ∨ Keep p

/-- **The job's bytes**: those it reads and the slots' lines. -/
def PartJ [Kraken.Labels] (E : PartEnv) (M : PartModel) (WitFp Keep : BitVec 64 → Prop)
    (p : BitVec 64) : Prop :=
  PartRd E M WitFp Keep p ∨ InRange E.slots (128 * M.T) p

/-- The slots' pointer words, which a renaming of the blocks changes. -/
def PartP (E : PartEnv) (M : PartModel) (p : BitVec 64) : Prop :=
  ∃ i < M.T, ∃ o ∈ [8, 32, 56], InRange (slotAddr E i + BitVec.ofNat 64 o) 8 p

/-- **The job's invariant**: memory holds the pointer chain and the model's inputs, the witness's
`written` and `n_blocks`' log (its `WitAt` is the caller's `WitInv`), the groups' `24` digits, the
constants; the numbers fit; the slots' lines are apart from the bytes the job reads, and every full
slot is well formed with its blocks apart from every other slot's. -/
structure PartInv [Kraken.Labels] (E : PartEnv) (M : PartModel) (WitInv : DataMem → Prop)
    (WitFp Keep : BitVec 64 → Prop) (d : DataMem) : Prop where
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
  witInv : WitInv d
  tls : Mapped d E.tlsIndex 16 ∧ WordAt d (E.tlsIndex + 8#64) 8 0
  consts : PartConstsAt d
  /-- `held` and the rounds' tasks fit the machine's words, so the closure's 64-bit division and
  index are the model's. -/
  fit : M.tasks < 2 ^ 64 ∧ M.written < 2 ^ 64
  noWrap : NoWrap E.env 16 ∧ NoWrap E.view 24 ∧ NoWrap (E.run + 16#64) 8 ∧ NoWrap E.fold 24 ∧
    NoWrap E.layer 32 ∧ NoWrap E.groups 48 ∧ NoWrap E.weightsV 24 ∧
    NoWrap E.rounds (8 * M.rounds.length) ∧ NoWrap E.order (3200 * 24) ∧
    NoWrap E.starts (514 * 24) ∧ NoWrap E.weights (24 * M.nW) ∧ NoWrap E.tlsIndex 16 ∧
    NoWrap E.cell 8 ∧ NoWrap E.slots (128 * M.T) ∧ NoWrap (E.wit + 64#64) 24
  mapped : ∀ p, PartRd E M WitFp Keep p → (d.get? p).isSome
  witBytes : ∀ j < 24, WitFp (E.wit + 64#64 + BitVec.ofNat 64 j)
  slotsMapped : Mapped d E.slots (128 * M.T)
  slotsApart : ∀ p, InRange E.slots (128 * M.T) p → ¬ PartRd E M WitFp Keep p
  slotsWf : ∀ i < M.T, SlotFull d E i → SlotWf d E (PartJ E M WitFp Keep) i
  slotsApartEach : ∀ i < M.T, ∀ i' < M.T, i ≠ i' → SlotFull d E i → SlotFull d E i' →
    ∀ b ∈ (slotPlace d E i).blocks, ∀ b' ∈ (slotPlace d E i').blocks, Apart b.1 b.2 b'.1 b'.2

/-! ## The effect -/

/-- **Slot `i` holding the sums `s` at the placement `pl`**: the slot's nine words and the sums'
words. -/
def writeSlot (d : DataMem) (E : PartEnv) (i : Nat) (pl : Place) (s : ℕ → F192Unreduced) :
    DataMem :=
  let hdr : List (BitVec 64) := [1, pl.pl, 1, 1, pl.rows, 1, 1536, pl.sums, 1536]
  let d := putWords d (slotAddr E i) 9 (fun j ↦ hdr.getD j 0)
  putWords d pl.sums (6 * 1536) fun n ↦
    let u := s (n / 6)
    BitVec.ofNat 64 ((([u.d0, u.d1, u.d2].getD (n % 6 / 2) 0) >>> (64 * (n % 2))).toNat % 2 ^ 64)

/-- **A placement for slot `i`'s new blocks** in `d`: as `SlotWf` asks of them, and apart from
every other full slot's blocks. -/
def GoodPlace (d : DataMem) (E : PartEnv) (M : PartModel) (J : BitVec 64 → Prop) (i : Nat)
    (pl : Place) : Prop :=
  pl.blocks.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) ∧
    (∀ b ∈ pl.blocks, b.1 ≠ 0 ∧ NoWrap b.1 b.2 ∧ ∀ j < b.2, ¬ J (b.1 + BitVec.ofNat 64 j)) ∧
    ∀ i' < M.T, i' ≠ i → SlotFull d E i' →
      ∀ b ∈ pl.blocks, ∀ b' ∈ (slotPlace d E i').blocks, Apart b.1 b.2 b'.1 b'.2

/-- Slot `i`'s placement after a claim: its own if it is full, else one chosen in `d`. -/
noncomputable def goodPlace (d : DataMem) (E : PartEnv) (M : PartModel) (J : BitVec 64 → Prop)
    (i : Nat) : Place := by
  classical
  exact if SlotFull d E i then slotPlace d E i else Classical.epsilon (GoodPlace d E M J i)

/-- **A claim's effect**: the worker's slot holds the claim's model (`claimSums`) from its sums. -/
noncomputable def partEff (E : PartEnv) (M : PartModel) (J : BitVec 64 → Prop) (c : Claim)
    (d : DataMem) : DataMem :=
  writeSlot d E c.worker (goodPlace d E M J c.worker) (claimSums M (slotAbs d E c.worker) c)

/-- **Equal up to the slots' blocks**: equal on the job's bytes `J` but the slots' pointer words,
with the same sums in every slot. -/
def PartSame (E : PartEnv) (M : PartModel) (J : BitVec 64 → Prop) (d d' : DataMem) : Prop :=
  (∀ p, J p → ¬ PartP E M p → d.get? p = d'.get? p) ∧ ∀ i < M.T, slotAbs d E i = slotAbs d' E i

/-- **The job's heap**: the blocks of the full slots. -/
noncomputable def partHeap (E : PartEnv) (M : PartModel) (d : DataMem) : List (BitVec 64 × Nat) := by
  classical
  exact (List.range M.T).flatMap fun i ↦ if SlotFull d E i then (slotPlace d E i).blocks else []

/-! ## The contract -/

/-- The job: the closure on the environment, `rounds.len() · held` tasks. -/
def partJob [Kraken.Labels] (E : PartEnv) (M : PartModel) (vt : BitVec 64) : Job :=
  ⟨E.env, vt, M.tasks, Kraken.label! ProverPartClosure1.entryLabel⟩

/-- **The closure's contract**: on every claim, from the job's invariant, the effect `partEff` up
to `PartSame`, for any readiness. -/
def PartContract [Host] (rt : Runtime) (S : Nat) (tbs : Nat → BitVec 64) (off : Nat) (E : PartEnv)
    (M : PartModel) (vt : BitVec 64) (WitInv : DataMem → Prop) (WitFp Keep : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop) : Prop :=
  let J := PartJ E M WitFp Keep
  JobSpec rt S M.T tbs off (partJob E M vt) E.cell (PartInv E M WitInv WitFp Keep) J Ready
    (partEff E M J) (PartSame E M J) (partHeap E M)

/-- The closure's frame below its entry's RSP, to its callees' RSP: six pushes (`48`), at most `24`
bytes dropped by the 32-alignment (RSP is `8` modulo `16` at the entry), `4064 + 4096 + 2592`
bytes of locals (probed), a call's return address. -/
abbrev partFrame : Nat := 48 + 24 + 4064 + 4096 + 2592 + 8

/-- **What is to be proved of the closure**: placed at `k` in a host whose steps keep the direction
flag, with `S` bytes of stack for its frame and its callees' `S'`, the C library's contracts, the
loader's `__tls_get_addr` (called through its procedure linkage table entry, `PltJmp`) on the
dispatcher's block `tbs 0` with `WORKER_ID` at `E.cell = tbs 0 + WORKER_ID@DTPOFF`, and
`Witness::layer`'s contract on the witness `E.wit` whose invariant reads only `WitFp`, the closure
meets its contract. It calls `calloc`, `memset` and `memcpy`; `free` and `Scratch`'s drop only from
its unwinding paths, which a panic's stop never reaches. -/
def PartStatement [Host] (k : Nat) (rt : Runtime) (S S' : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (E : PartEnv) (M : PartModel) (vt : BitVec 64) (WitInv : DataMem → Prop)
    (WitFp Keep : BitVec 64 → Prop) : Prop :=
  Placed ProverPartClosure1.code k → DfKept → partFrame + S' ≤ S →
    CallocSpec rt S' → MemsetSpec rt S' → MemcpySpec rt S' → TlsGetAddrSpec rt S' (tbs 0) →
    PltJmp "__tls_get_addr" →
    E.cell = tbs 0 + (Kraken.label! (workerId ++ "@DTPOFF")).toBitVec →
    E.tlsIndex = (Kraken.label! (workerId ++ "@TLSLD")).toBitVec →
    LayerSpec S' E.wit WitInv WitFp M.written M.blocks → WitFrame WitInv WitFp →
    ∀ Ready, PartContract rt S tbs off E M vt WitInv WitFp Keep Ready

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
