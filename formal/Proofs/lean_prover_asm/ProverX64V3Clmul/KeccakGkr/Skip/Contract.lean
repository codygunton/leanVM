module

public import ProverX64V3Clmul.KeccakGkr.Shim
public import ProverAsm.Model.KeccakGkr.Clmul.LayerLink
public import ProverAsm.Runtime.Bytes

/-!
# `skip_sums`' claim closure: its contract (x86-64)

`SkipClmulSkipBlockClosure1` is `drain_into_slots`' claim closure (`parallel/src/lib.rs:626`)
with `map_reduce_with_state`'s and `skip_sums`' closures inlined (`keccak_gkr/src/prover.rs:374`).
The job's vtable holds it at `+32` and `+40` (`call`), so `drain` calls it directly, with RDI the
closure's 16 bytes `[&view, &run]` and RSI, RDX the claim's range. Per claim it takes the worker's
slot (`WORKER_ID`, `Chunks::get`), fills it on the worker's first claim with
`(Box::new(SkipBlock::new(weights)), vec![[0; 7]; 65])` (`get_or_insert_with`), and runs each task:
`SkipBlock::run` on the task's block (`Witness::layer`), then `add_mul` of every slot's sum into the
totals. The model of one task is `skipTask` (`LayerLink.lean`), the one `mixedTotals` folds.

The contract is a `JobSpec` (`Closure1Contract`):

- `SkipEnv` names the addresses the closure's pointer chain reaches; `EnvAt` says memory holds them
  and the model's inputs (`SkipModel`): the weights `ws`, the groups `gs`, the layer's rounds and
  counts, and the witness's invariant for `Witness::layer` (`LayerSpec`).
- A slot's state that outlives a claim is its weights' three vectors and its totals (`SlotVal`,
  read by `slotAbs`): `run` clears the sums and overwrites the packs, cofactors and factors before
  it reads them.
- `skipEff` is a claim on that state: from the slot's state, or `SkipBlock::new(ws)` and zero
  totals on an empty slot, the claim's tasks by `skipTask`, written back to the slot. An empty slot
  gets its blocks at a placement chosen in memory (`goodPlace`): the allocator's actual blocks are
  another, and `SkipSame` relates the two, equal on the job's bytes `J` but for the slots' pointer
  words, with the same states in every slot.

`shim_claim` instantiates `Shim.shim_spec`'s `Closure1Spec` with the contract's pre- and
postcondition on each claim.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.KeccakGkr ProverAsm.Model.KeccakGkr.Clmul

@[expose] public section

/-! ## The callees -/

/-- `Witness::layer`'s label in the pinned prover. -/
def layerLabel : Label := "_RNvMs1_NtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witnessNtB5_7Witness5layer"

/-- Words in a block `Witness::layer` returns: `5 · 5 · 64` positions of eight words. -/
abbrev blockWords : Nat := 12800

/-- **`Witness::layer`'s contract** (`witness.rs:497`), `layer(&self, round, g)` (RDI, RSI, RDX) on
the witness at `wit`, from a memory in which the witness's invariant `WitInv` holds and a stack
apart from its bytes `WitFp`: either a stop entry (`expect` on a missing block) or RAX points to
the `blockWords` words of block `g` of round `round`, `blocks round g`, inside `WitFp`; memory is
as it was but for the scratch stack, and still mapped; the callee-saved registers are kept. -/
def LayerSpec [Host] (S : Nat) (wit : BitVec 64) (WitInv : DataMem → Prop)
    (WitFp : BitVec 64 → Prop) (written : Nat) (blocks : ℕ → ℕ → ℕ → BitVec 64) : Prop :=
  SpecOrStop (Kraken.label! layerLabel)
    (fun m ↦ StackOk m S ∧ reg m .rdi = wit ∧ (reg m .rdx).toNat < written ∧ WitInv m.dmem ∧
      (∀ p, scratchRet m S p → ¬ WitFp p) ∧ m.df = false)
    (fun m m' ↦ let b := reg m' .rax
      (∀ i < blockWords, WordAt m'.dmem (b + BitVec.ofNat 64 (8 * i)) 8
        (blocks (reg m .rsi).toNat (reg m .rdx).toNat i).toNat) ∧
      NoWrap b (8 * blockWords) ∧ (∀ i < 8 * blockWords, WitFp (b + BitVec.ofNat 64 i)) ∧
      NoEffectPost S m m' ∧ Kept m.dmem m'.dmem ∧ m'.df = false)

/-- `WitInv` reads only `WitFp`. -/
def WitFrame (WitInv : DataMem → Prop) (WitFp : BitVec 64 → Prop) : Prop :=
  ∀ d d', WitInv d → (∀ p, WitFp p → d'.get? p = d.get? p) → WitInv d'

/-! ## The environment -/

/-- **The closure's pointer chain.** `env`: `[view, run]`. `view` (`Chunks`): `[slots, 1, T]`.
`run` (`map_reduce_with_state`'s closure): `[initS, _, fold]`. `initS` (`|| SkipBlock::new(weights)`):
`[weights, ws.size]`. `fold` (`skip_sums`' task closure): `[writtenP, nbP, layer, groupsV]`.
`layer` (`Layer`): `[_, rounds, rounds' length, wit]`. `groupsV` (`Vec<Element>`): `[_, groups, n]`.
`tlsIndex`: `WORKER_ID@TLSLD`'s `tls_index`. `cell`: the thread's `WORKER_ID`, which the closure reads
after `__tls_get_addr`. -/
structure SkipEnv where
  env : BitVec 64
  view : BitVec 64
  run : BitVec 64
  initS : BitVec 64
  fold : BitVec 64
  slots : BitVec 64
  weights : BitVec 64
  writtenP : BitVec 64
  nbP : BitVec 64
  layer : BitVec 64
  rounds : BitVec 64
  wit : BitVec 64
  groupsV : BitVec 64
  groups : BitVec 64
  tlsIndex : BitVec 64
  cell : BitVec 64

/-- **The model's inputs.** `T` workers (slots); the layer's witness `W` at step `step` (its
rounds, `written` and `n_blocks`); the blocks `blocks round g` `Witness::layer` returns; the
weights `ws` (three words each); the `nGroups` groups' weights `gs` (three words each). -/
structure SkipModel where
  T : Nat
  W : Layer.LayerWitness
  step : Nat
  blocks : ℕ → ℕ → ℕ → BitVec 64
  ws : Array (ℕ → BitVec 64)
  gs : ℕ → ℕ → BitVec 64
  nGroups : Nat

/-- The tasks: `rounds.len() * written`. -/
def SkipModel.tasks (M : SkipModel) : Nat := (M.W.rounds M.step).length * M.W.written

/-- The word at `a`. -/
def wordAt (d : DataMem) (a : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (wordOf d a 8)

/-- Slot `i`'s address: one 128-byte line each (`Slot`, `align(128)`). -/
def slotAddr (E : SkipEnv) (i : Nat) : BitVec 64 := E.slots + BitVec.ofNat 64 (128 * i)

/-- The capacity word of an empty slot (`Option`'s niche in the `Vec`'s capacity). -/
abbrev noneCap : BitVec 64 := BitVec.ofNat 64 18446744073709551615

/-- `SkipBlock`'s bytes (`posix_memalign(32, 30112)`), its three weight vectors' headers from byte
`30016`. -/
abbrev boxBytes : Nat := 30112
abbrev hdrOff : Nat := 30016

/-- Bytes of a weight vector (`1600` words) and of the totals (`65` of seven words). -/
abbrev wBytes : Nat := 12800
abbrev totBytes : Nat := 3640

/-- The label `.LCPI236_<n>` (`n` from `1` to `15`): Closure1's read-only constants. -/
def lcpi : Nat → Label
  | 1 => ".LCPI236_1" | 2 => ".LCPI236_2" | 3 => ".LCPI236_3" | 4 => ".LCPI236_4"
  | 5 => ".LCPI236_5" | 6 => ".LCPI236_6" | 7 => ".LCPI236_7" | 8 => ".LCPI236_8"
  | 9 => ".LCPI236_9" | 10 => ".LCPI236_10" | 11 => ".LCPI236_11" | 12 => ".LCPI236_12"
  | 13 => ".LCPI236_13" | 14 => ".LCPI236_14" | _ => ".LCPI236_15"

/-- The bytes of `.LCPI236_<n>` (`n` from `1` to `15`): the 32-byte nibble tables, two copies of
16 bytes, and the broadcast constants `5`, `10` (two bytes) and `15` (one). -/
def lcpiBytes : Nat → List UInt8
  | 1 => let h : List UInt8 := [0, 11, 242, 249, 10, 1, 248, 243, 12, 7, 254, 245, 6, 13, 244, 255]; h ++ h
  | 2 => let h : List UInt8 := [0, 218, 158, 68, 110, 180, 240, 42, 70, 156, 216, 2, 40, 242, 182, 108]; h ++ h
  | 3 => let h : List UInt8 := [0, 220, 126, 162, 84, 136, 42, 246, 252, 32, 130, 94, 168, 116, 214, 10]; h ++ h
  | 4 => let h : List UInt8 := [0, 200, 112, 184, 134, 78, 246, 62, 22, 222, 102, 174, 144, 88, 224, 40]; h ++ h
  | 5 => [255, 0]
  | 6 => let h : List UInt8 := [0, 197, 121, 188, 78, 139, 55, 242, 116, 177, 13, 200, 58, 255, 67, 134]; h ++ h
  | 7 => let h : List UInt8 := [0, 87, 28, 75, 190, 233, 162, 245, 82, 5, 78, 25, 236, 187, 240, 167]; h ++ h
  | 8 => let h : List UInt8 := [0, 124, 158, 226, 20, 104, 138, 246, 60, 64, 162, 222, 40, 84, 182, 202]; h ++ h
  | 9 => let h : List UInt8 := [0, 252, 87, 171, 115, 143, 36, 216, 138, 118, 221, 33, 249, 5, 174, 82]; h ++ h
  | 10 => [0, 255]
  | 11 => let h : List UInt8 := [0, 64, 127, 63, 75, 11, 52, 116, 114, 50, 13, 77, 57, 121, 70, 6]; h ++ h
  | 12 => let h : List UInt8 := [0, 83, 29, 78, 4, 87, 25, 74, 120, 43, 101, 54, 124, 47, 97, 50]; h ++ h
  | 13 => let h : List UInt8 := [0, 9, 16, 25, 31, 22, 15, 6, 33, 40, 49, 56, 62, 55, 46, 39]; h ++ h
  | 14 => let h : List UInt8 := [0, 76, 119, 59, 24, 84, 111, 35, 129, 205, 246, 186, 153, 213, 238, 162]; h ++ h
  | 15 => [15]
  | _ => []

/-- The constants' numbers. -/
def lcpiNs : List Nat := List.range' 1 15

/-- Closure1's jump table `t` (`t < 2`). -/
def skipJt (t : Nat) : Label := if t = 0 then ".LJTI236_0" else ".LJTI236_1"

/-- The targets of jump table `t`'s four entries, Closure1's blocks `.LSkipClmulSkipBlockClosure1_<n>`
(`.LBB236_<n>` in the assembly): `run_group`'s dispatch on `k - 4` and on `kv - 4`. -/
def skipJtTargets : Nat → List Nat
  | 0 => [122, 121, 120, 124]
  | _ => [142, 141, 139, 138]

/-- The constants as a table list (`TablesAt`'s form), which `rodata.sh --check` compares with the
assembly's `.LCPI236_*`. -/
def skipTables : List (Label × List UInt8) := lcpiNs.map fun n ↦ (lcpi n, lcpiBytes n)

/-- **Closure1's read-only data in `d`**: each `.LCPI236_<n>` holds its bytes, the 32-byte ones
`32`-aligned (`vmovdqa`); entry `j` of jump table `t`, the `i32` at `.LJTI236_<t> + 4 j`, is its
target block's offset from the table; none wraps around. -/
def SkipConstsAt [Kraken.Labels] (d : DataMem) : Prop :=
  (∀ n ∈ lcpiNs, BytesAt d (addrOf (lcpi n)) (lcpiBytes n) ∧
    NoWrap (addrOf (lcpi n)) (lcpiBytes n).length ∧
    ((lcpiBytes n).length = 32 → (addrOf (lcpi n)).toNat % 32 = 0)) ∧
  (∀ t < 2, ∀ j < 4, ∃ v : BitVec 32,
    WordAt d (addrOf (skipJt t) + BitVec.ofNat 64 (4 * j)) 4 v.toNat ∧
    addrOf (skipJt t) + v.signExtend 64 =
      addrOf (".LSkipClmulSkipBlockClosure1_" ++ toString ((skipJtTargets t).getD j 0))) ∧
  ∀ t < 2, NoWrap (addrOf (skipJt t)) 16

/-- **Closure1's read-only constants' bytes**: `.LCPI236_1` to `15` and the two jump tables. -/
def SkipConstFp [Kraken.Labels] (p : BitVec 64) : Prop :=
  (∃ n ∈ lcpiNs, InRange (addrOf (lcpi n)) (lcpiBytes n).length p) ∨
    ∃ t < 2, InRange (addrOf (skipJt t)) 16 p

/-- **The bytes the job reads** for the model `M`, with the witness's bytes `WitFp` and the
caller's `Keep`: the pointer chain's words, the weights, the rounds, the groups, the `tls_index`,
`WORKER_ID`, Closure1's constants. -/
def SkipRd [Kraken.Labels] (E : SkipEnv) (M : SkipModel) (WitFp Keep : BitVec 64 → Prop) (p : BitVec 64) : Prop :=
  InRange E.env 16 p ∨ InRange E.view 24 p ∨ InRange E.run 24 p ∨ InRange E.initS 16 p ∨
    InRange E.fold 32 p ∨ InRange E.writtenP 8 p ∨ InRange E.nbP 8 p ∨ InRange E.layer 32 p ∨
    InRange E.groupsV 24 p ∨ InRange E.tlsIndex 16 p ∨ InRange E.cell 8 p ∨
    InRange E.weights (24 * M.ws.size) p ∨ InRange E.rounds (8 * (M.W.rounds M.step).length) p ∨
    InRange E.groups (24 * M.nGroups) p ∨ SkipConstFp p ∨ WitFp p ∨ Keep p

/-- **The job's bytes**: those it reads and the slots' lines. -/
def SkipJ [Kraken.Labels] (E : SkipEnv) (M : SkipModel) (WitFp Keep : BitVec 64 → Prop) (p : BitVec 64) : Prop :=
  SkipRd E M WitFp Keep p ∨ InRange E.slots (128 * M.T) p

/-- The slots' pointer words: each slot's box and totals' buffer, which a renaming of the blocks
changes. -/
def SkipP (E : SkipEnv) (M : SkipModel) (p : BitVec 64) : Prop :=
  ∃ i < M.T, InRange (slotAddr E i) 8 p ∨ InRange (slotAddr E i + 16#64) 8 p

/-! ## A slot -/

/-- Where a slot's blocks are: the box, the weights' three buffers (`wb k`), the totals' buffer. -/
structure Place where
  box : BitVec 64
  wb : ℕ → BitVec 64
  buf : BitVec 64

instance : Nonempty Place := ⟨⟨0, fun _ ↦ 0, 0⟩⟩

/-- A placement's blocks, with their byte counts. -/
def Place.blocks (pl : Place) : List (BitVec 64 × Nat) :=
  [(pl.box, boxBytes), (pl.wb 0, wBytes), (pl.wb 1, wBytes), (pl.wb 2, wBytes), (pl.buf, totBytes)]

/-- Header word `t` (`0` capacity, `1` buffer, `2` length) of weight vector `k` in the box `b`. -/
def hdrAddr (b : BitVec 64) (k t : Nat) : BitVec 64 := b + BitVec.ofNat 64 (hdrOff + 24 * k + 8 * t)

/-- Slot `i` is full: its capacity word is not the niche. -/
def SlotFull (d : DataMem) (E : SkipEnv) (i : Nat) : Prop := wordAt d (slotAddr E i + 8#64) ≠ noneCap

/-- Slot `i`'s placement, as its words in `d` point. -/
def slotPlace (d : DataMem) (E : SkipEnv) (i : Nat) : Place :=
  let b := wordAt d (slotAddr E i)
  ⟨b, fun k ↦ wordAt d (hdrAddr b k 1), wordAt d (slotAddr E i + 16#64)⟩

/-- **A slot's state between claims**: the weights' words `w k j` (`k < 3`, `j < 1600`) and the
totals' words `tot i t` (`i < 65`, `t < 7`), zero elsewhere. -/
structure SlotVal where
  w : ℕ → ℕ → BitVec 64
  tot : ℕ → ℕ → BitVec 64

/-- **Slot `i`'s state in `d`**: none if it is empty, else its weights and totals as its words
point. -/
noncomputable def slotAbs (d : DataMem) (E : SkipEnv) (i : Nat) : Option SlotVal := by
  classical
  exact if SlotFull d E i then
    let pl := slotPlace d E i
    some ⟨fun k j ↦ if k < 3 ∧ j < 1600 then wordAt d (pl.wb k + BitVec.ofNat 64 (8 * j)) else 0,
      fun i t ↦ if i < 65 ∧ t < 7 then wordAt d (pl.buf + BitVec.ofNat 64 (56 * i + 8 * t)) else 0⟩
  else none

/-- **A full slot is well formed in `d`**: its capacity and length `65`, its vectors' capacities
and lengths `1600`; its blocks nonzero, data memory that does not wrap around, pairwise apart and
apart from the job's bytes `J`; the box 32-aligned (`run` stores its sums with aligned moves). -/
def SlotWf (d : DataMem) (E : SkipEnv) (J : BitVec 64 → Prop) (i : Nat) : Prop :=
  let pl := slotPlace d E i
  wordAt d (slotAddr E i + 8#64) = 65#64 ∧ wordAt d (slotAddr E i + 24#64) = 65#64 ∧
    (∀ k < 3, wordAt d (hdrAddr pl.box k 0) = 1600#64 ∧ wordAt d (hdrAddr pl.box k 2) = 1600#64) ∧
    pl.blocks.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) ∧
    (∀ b ∈ pl.blocks, b.1 ≠ 0 ∧ Mapped d b.1 b.2 ∧ NoWrap b.1 b.2 ∧
      ∀ j < b.2, ¬ J (b.1 + BitVec.ofNat 64 j)) ∧
    pl.box.toNat % 32 = 0

/-! ## The invariant -/

/-- `n` words `f j` at `a`, each `8` bytes. -/
def WordsAt (d : DataMem) (a : BitVec 64) (n : Nat) (f : ℕ → BitVec 64) : Prop :=
  ∀ j < n, WordAt d (a + BitVec.ofNat 64 (8 * j)) 8 (f j).toNat

/-- **The job's invariant**: memory holds the pointer chain and the model's inputs, the witness's
invariant holds, the slots' lines are apart from the other bytes the job reads, and every full
slot is well formed with its blocks apart from every other slot's. -/
structure SkipInv [Kraken.Labels] (E : SkipEnv) (M : SkipModel) (WitInv : DataMem → Prop)
    (WitFp Keep : BitVec 64 → Prop) (d : DataMem) : Prop where
  env : WordsAt d E.env 2 (fun j ↦ [E.view, E.run].getD j 0)
  view : WordsAt d E.view 3 (fun j ↦ [E.slots, 1#64, BitVec.ofNat 64 M.T].getD j 0)
  run : WordAt d E.run 8 E.initS.toNat ∧ WordAt d (E.run + 16#64) 8 E.fold.toNat
  initS : WordsAt d E.initS 2 (fun j ↦ [E.weights, BitVec.ofNat 64 M.ws.size].getD j 0)
  fold : WordsAt d E.fold 4 (fun j ↦ [E.writtenP, E.nbP, E.layer, E.groupsV].getD j 0)
  written : WordAt d E.writtenP 8 M.W.written
  nb : WordAt d E.nbP 8 M.W.shape.nBlocks
  layer : WordsAt d (E.layer + 8#64) 3
    (fun j ↦ [E.rounds, BitVec.ofNat 64 (M.W.rounds M.step).length, E.wit].getD j 0)
  groupsV : WordsAt d (E.groupsV + 8#64) 2 (fun j ↦ [E.groups, BitVec.ofNat 64 M.nGroups].getD j 0)
  tls : Mapped d E.tlsIndex 16 ∧ WordAt d (E.tlsIndex + 8#64) 8 0
  weights : ∀ j < M.ws.size, WordsAt d (E.weights + BitVec.ofNat 64 (24 * j)) 3 (M.ws.getD j fun _ ↦ 0)
  rounds : WordsAt d E.rounds (M.W.rounds M.step).length
    fun s ↦ BitVec.ofNat 64 ((M.W.rounds M.step).getD s 0)
  groups : ∀ n < M.nGroups, WordsAt d (E.groups + BitVec.ofNat 64 (24 * n)) 3 (M.gs n)
  wit : WitInv d
  consts : SkipConstsAt d
  /-- The tasks' rows fit the machine's words: `2 · row + 1`, `row = g + nb · segment` for
  `g < written` and `segment < rounds.len()`, is below `2 ^ 64`, so the closure's 64-bit row and group
  index are the model's (`skipTask`), and an index past `groups.len()` panics (the bounds check)
  rather than wrapping. A size bound, not a bound on the groups: the dispatch site discharges it from
  the witness's allocation, whose blocks those counts index, each live block below `2 ^ 63` bytes
  (`LiveMapped`). -/
  rowsFit : 2 * (M.W.written + M.W.shape.nBlocks * ((M.W.rounds M.step).length - 1)) + 1 < 2 ^ 64
  mapped : ∀ p, SkipRd E M WitFp Keep p → (d.get? p).isSome
  noWrap : NoWrap E.env 16 ∧ NoWrap E.view 24 ∧ NoWrap E.run 24 ∧ NoWrap E.initS 16 ∧
    NoWrap E.fold 32 ∧ NoWrap E.writtenP 8 ∧ NoWrap E.nbP 8 ∧ NoWrap E.layer 32 ∧
    NoWrap E.groupsV 24 ∧ NoWrap E.tlsIndex 16 ∧ NoWrap E.weights (24 * M.ws.size) ∧
    NoWrap E.rounds (8 * (M.W.rounds M.step).length) ∧ NoWrap E.groups (24 * M.nGroups) ∧
    NoWrap E.slots (128 * M.T) ∧ NoWrap E.cell 8
  slotsMapped : Mapped d E.slots (128 * M.T)
  slotsApart : ∀ p, InRange E.slots (128 * M.T) p → ¬ SkipRd E M WitFp Keep p
  slotsWf : ∀ i < M.T, SlotFull d E i → SlotWf d E (SkipJ E M WitFp Keep) i
  slotsApartEach : ∀ i < M.T, ∀ i' < M.T, i ≠ i' → SlotFull d E i → SlotFull d E i' →
    ∀ b ∈ (slotPlace d E i).blocks, ∀ b' ∈ (slotPlace d E i').blocks, Apart b.1 b.2 b'.1 b'.2

/-! ## The effect -/

/-- A slot's state as the model's: `SkipBlock::new(ws)` with the slot's weights, and its totals. -/
def SlotVal.model (ws : Array (ℕ → BitVec 64)) (v : SlotVal) : SkipBlock × (ℕ → ℕ → BitVec 64) :=
  ({ SkipBlock.new ws with weights := fun k ↦ Array.ofFn (n := 1600) fun j ↦ v.w k j }, v.tot)

/-- The model's state as a slot's. -/
def SlotVal.ofModel (st : SkipBlock × (ℕ → ℕ → BitVec 64)) : SlotVal :=
  ⟨fun k j ↦ if k < 3 ∧ j < 1600 then (st.1.weights k).getD j 0 else 0,
    fun i t ↦ if i < 65 ∧ t < 7 then st.2 i t else 0⟩

/-- **A claim's model**: from the slot's state `v`, or `SkipBlock::new(ws)` and zero totals on an
empty slot, `skipTask` on each of the claim's tasks in order. -/
def claimVal (M : SkipModel) (v : Option SlotVal) (c : Claim) : SlotVal :=
  SlotVal.ofModel <| (List.range' c.start (c.stop - c.start)).foldl
    (skipTask M.W M.step M.blocks M.gs)
    (match v with
      | none => (SkipBlock.new M.ws, fun _ _ ↦ 0#64)
      | some v => v.model M.ws)

/-- The word `v` at `a`, little-endian. -/
def putWord (d : DataMem) (a v : BitVec 64) : DataMem :=
  writeBytes d a (fun i ↦ UInt8.ofNat (v.toNat / 256 ^ i)) 8

/-- The words `f j`, `j < n`, from `a`. -/
def putWords (d : DataMem) (a : BitVec 64) (n : Nat) (f : ℕ → BitVec 64) : DataMem :=
  (List.range n).foldl (fun d j ↦ putWord d (a + BitVec.ofNat 64 (8 * j)) (f j)) d

/-- **Slot `i` holding `v` at the placement `pl`**: the slot's words (box, capacity `65`, buffer,
length `65`), the box's three vector headers (capacity `1600`, buffer, length `1600`), the
weights' words and the totals' words. -/
def writeSlot (d : DataMem) (E : SkipEnv) (i : Nat) (pl : Place) (v : SlotVal) : DataMem :=
  let s := slotAddr E i
  let d := putWords d s 4 (fun j ↦ [pl.box, 65#64, pl.buf, 65#64].getD j 0)
  let d := (List.range 3).foldl (fun d k ↦ putWords d (hdrAddr pl.box k 0) 3 (fun j ↦ [1600#64, pl.wb k, 1600#64].getD j 0)) d
  let d := (List.range 3).foldl (fun d k ↦ putWords d (pl.wb k) 1600 (v.w k)) d
  putWords d pl.buf 455 fun n ↦ v.tot (n / 7) (n % 7)

/-- **A placement for slot `i`'s new blocks** in `d`: as `SlotWf` asks of them, and apart from
every other full slot's blocks. -/
def GoodPlace (d : DataMem) (E : SkipEnv) (M : SkipModel) (J : BitVec 64 → Prop) (i : Nat)
    (pl : Place) : Prop :=
  pl.blocks.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) ∧
    (∀ b ∈ pl.blocks, b.1 ≠ 0 ∧ NoWrap b.1 b.2 ∧ ∀ j < b.2, ¬ J (b.1 + BitVec.ofNat 64 j)) ∧
    pl.box.toNat % 32 = 0 ∧
    ∀ i' < M.T, i' ≠ i → SlotFull d E i' →
      ∀ b ∈ pl.blocks, ∀ b' ∈ (slotPlace d E i').blocks, Apart b.1 b.2 b'.1 b'.2

/-- Slot `i`'s placement after a claim: its own if it is full, else one chosen in `d`. -/
noncomputable def goodPlace (d : DataMem) (E : SkipEnv) (M : SkipModel) (J : BitVec 64 → Prop)
    (i : Nat) : Place := by
  classical
  exact if SlotFull d E i then slotPlace d E i else Classical.epsilon (GoodPlace d E M J i)

/-- **A claim's effect**: the worker's slot holds the claim's model (`claimVal`) from its state. -/
noncomputable def skipEff (E : SkipEnv) (M : SkipModel) (J : BitVec 64 → Prop) (c : Claim)
    (d : DataMem) : DataMem :=
  writeSlot d E c.worker (goodPlace d E M J c.worker) (claimVal M (slotAbs d E c.worker) c)

/-- **Equal up to the slots' blocks**: equal on the job's bytes `J` but the slots' pointer words,
with the same state in every slot. The allocator's choice of blocks is outside `J`. -/
def SkipSame (E : SkipEnv) (M : SkipModel) (J : BitVec 64 → Prop) (d d' : DataMem) : Prop :=
  (∀ p, J p → ¬ SkipP E M p → d.get? p = d'.get? p) ∧ ∀ i < M.T, slotAbs d E i = slotAbs d' E i

/-- **The job's heap**: the blocks of the full slots, which `JobSpec` keeps live and off the
stack. -/
noncomputable def skipHeap (E : SkipEnv) (M : SkipModel) (d : DataMem) : List (BitVec 64 × Nat) := by
  classical
  exact (List.range M.T).flatMap fun i ↦ if SlotFull d E i then (slotPlace d E i).blocks else []

/-! ## The contract -/

/-- The job: Closure1 on the environment, `rounds.len() * written` tasks. -/
def skipJob [Kraken.Labels] (E : SkipEnv) (M : SkipModel) (vt : BitVec 64) : Job :=
  ⟨E.env, vt, M.tasks, Kraken.label! SkipClmulSkipBlockClosure1.entryLabel⟩

/-- **Closure1's contract**: on every claim, from the job's invariant, the effect `skipEff` up to
`SkipSame`, for any readiness. -/
def Closure1Contract [Host] (rt : Runtime) (S : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (E : SkipEnv) (M : SkipModel) (vt : BitVec 64) (WitInv : DataMem → Prop)
    (WitFp Keep : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop) : Prop :=
  JobSpec rt S M.T tbs off (skipJob E M vt) E.cell (SkipInv E M WitInv WitFp Keep)
    (SkipJ E M WitFp Keep) Ready (skipEff E M (SkipJ E M WitFp Keep))
    (SkipSame E M (SkipJ E M WitFp Keep)) (skipHeap E M)

/-- `parallel::WORKER_ID`'s thread-local value. -/
def workerId : Label := "_RNvNCNKNvCsbEINLP2WzYj_8parallel9WORKER_ID0s_023___RUST_STD_INTERNAL_VAL"

/-- Closure1's frame below its entry's RSP, to its callees' RSP: its six pushes (`48`), at most
`24` bytes dropped by the 32-alignment (RSP is `8` modulo `16` at the entry), `32` more, `32768`
bytes probed, `1088` more, and a call's return address. -/
abbrev closure1Frame : Nat := 48 + 24 + 32 + 32768 + 1088 + 8

/-- **What is to be proved of Closure1**: placed at `k` in a host whose steps keep the direction
flag, with `S` bytes of stack for its frame and its callees' `S'`, the C library's contracts, the
loader's `__tls_get_addr` on the dispatcher's block `tbs 0` with `WORKER_ID` at
`E.cell = tbs 0 + WORKER_ID@DTPOFF`, called through its procedure linkage table entry (`PltJmp`),
and `Witness::layer`'s contract on the witness `E.wit` whose invariant reads only `WitFp`, Closure1
meets its contract. It calls `malloc`, `calloc`,
`posix_memalign`, `memset` and `memcpy`; `free` only from its unwinding paths, which a panic's stop
never reaches. -/
def Closure1Statement [Host] (k : Nat) (rt : Runtime) (S S' : Nat) (tbs : Nat → BitVec 64)
    (off : Nat) (E : SkipEnv) (M : SkipModel) (vt : BitVec 64) (WitInv : DataMem → Prop)
    (WitFp Keep : BitVec 64 → Prop) : Prop :=
  Placed SkipClmulSkipBlockClosure1.code k → DfKept → closure1Frame + S' ≤ S →
    MallocSpec rt S' → CallocSpec rt S' → PosixMemalignSpec rt S' →
    MemsetSpec S' → MemcpySpec S' → TlsGetAddrSpec rt S' (tbs 0) →
    PltJmp "__tls_get_addr" →
    E.cell = tbs 0 + (Kraken.label! (workerId ++ "@DTPOFF")).toBitVec →
    E.tlsIndex = (Kraken.label! (workerId ++ "@TLSLD")).toBitVec →
    LayerSpec S' E.wit WitInv WitFp M.W.written M.blocks → WitFrame WitInv WitFp →
    ∀ Ready, Closure1Contract rt S tbs off E M vt WitInv WitFp Keep Ready

end

/-! ## The shim -/

/-- **The shim on a claim, from Closure1's contract**: `Shim.shim_spec` with `Closure1Spec` the
contract's pre- and postcondition on the claim `c`, from the runtime's state `σ` and the workers'
scratches `lines`. -/
public theorem shim_claim [Host] {k : Nat} (hp : Placed SkipClmulSkipBlockShim.code k) (hdk : DfKept)
    {rt : Runtime} {S : Nat} {tbs : Nat → BitVec 64} {off : Nat} {E : SkipEnv} {M : SkipModel}
    {vt : BitVec 64} {WitInv : DataMem → Prop} {WitFp Keep : BitVec 64 → Prop}
    {Ready : Claim → DataMem → Prop}
    (hc : Closure1Contract rt S tbs off E M vt WitInv WitFp Keep Ready) {c : Claim}
    (hcl : ClaimOf M.T M.tasks c) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (w0 w1 : BitVec 64) :
    let J := SkipJ E M WitFp Keep
    let P := fun m ↦ ClaimPre S (skipJob E M vt) E.cell (SkipInv E M WitInv WitFp Keep) J Ready c m ∧
      HeapPre S σ M.T tbs off lines (skipHeap E M) m ∧ RtAt rt σ m.dmem ∧ TlsScratch σ M.T tbs off lines m.dmem ∧
      ∀ p, J p ∨ scratchRet m S p → OffRt σ M.T tbs off lines p
    let Q := fun m m' ↦ ∃ σ' lines', ClaimPost S (skipEff E M J) (SkipSame E M J) σ σ' M.T lines
      lines' c m m' ∧ RtStep rt M.T tbs off σ lines σ' lines' m m' ∧
      JobHeap σ' M.T tbs off lines' (skipHeap E M) m'.dmem
    SpecOrStop (Kraken.label! SkipClmulSkipBlockShim.entryLabel) (Shim.ShimPre k P Q w0 w1)
      (Shim.ShimPost k Q w0 w1) :=
  Shim.shim_spec hp hdk (hc c hcl σ lines) w0 w1

end ProverX64V3Clmul.KeccakGkr.Skip
