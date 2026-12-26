module

public import ProverAsm.Contract.Bus.Balance
public import ProverAsm.Contract.Bus.Lanes
public import ProverAsm.Model.Layout.LayoutOf
public import ProverAsm.Model.Bus.Leaves.Fill
public import ProverAsm.Model.Table.Kernel
public import ProverAsm.Bus.X64.LayoutTables.Contract
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Contract
public import Bridge.ProverAsm.Statement.Build.X64
public import ProverAsm.Contract.Bus.JumpTable
public import ProverAsm.Contract.Bus.LayoutDrop

/-!
# The machine-code contracts of `layout_of` and the bus's small callees, on the models

The out-of-line functions of `cpu::layout`, `lean_vm_core::leaf`, `gkr` and `table_sumcheck` in the pinned
`x86v3clmul` tier that the bus's entry points call, each stated on its Rust-shaped model:

| symbol | arguments | model |
| --- | --- | --- |
| `cpu::layout::layout_of(log_bytecode, log_mem, rows) -> Layout` | RDI the result; RSI, RDX; RCX the six row counts' address | `Model.Layout.layoutOf` |
| `leaf::accumulate_form(c, w, base, form)` | RDI; RSI `w`'s address; RDX; RCX | `Model.Bus.Balance.accumulateForm` |
| `leaf::push_terms(c, w, public, terms, constant)` | RDI; RSI `w`'s address; RDX; RCX; R8 | `Model.Bus.Leaves.pushTerms` |
| `LeafBlock::fill(&self, z0, out, cols)` | RDI; RSI; RDX, RCX; R8, R9 | `Model.Bus.Leaves.LeafBlock.fill` |
| `table_sumcheck::message_small(form, state, eqr, half, at_one) -> [F192; 2]` | RDI the result; RSI; RDX, RCX the state's vectors; R8, R9; then `half`, `at_one` on the stack | `Model.Table.messageSmall` |
| `QuaternaryLayerState::leave_groups(&mut self)` | RDI | `Model.Gkr.LayerState.leaveGroups`, the model's vertical kernels |
| `vertical::Message::flush(&mut self)` | RDI | `Model.Gkr.Vertical.Message.flush` |

`message_small`'s state and `eqr` arrive as slices (LLVM's argument promotion of `&State`), as its two call sites in
`table_sumcheck::prove` pass them. The bus's other helpers have no symbol of their own in the tier: `build_leaves`,
`decompose_prove`, `prove_bytecode_share` (in `prove_balance`), `expand`, `fold_and_message`, `fold_small`
(in `table_sumcheck::prove`), `vertical::{message, fold}`, `next_level`, `build_layers` (in
`gkr::prove_products_with`); their contracts are their callers'.

The layouts are the pinned toolchain's: `-Zprint-type-sizes` on `lean_vm_core_x86v3clmul` and `verifier` with the
tier's flags, which lists each type's fields by offset (2026-12-22):

| type | bytes | fields |
| --- | --- | --- |
| `cpu::layout::Layout` | 208 | `push` 0, `pull` 24, `count` 48, `placements` 72, `shape` 96 (`mu` 96, `n_lanes` 104), `taus` 112, `rows` 160 |
| `Option<Placement>` | 24 | the discriminant word at `0`, `variables` at `8`, `index` at `16` |
| `leaf::Source` | 24 | the discriminant word (`Col`, `Prod`, `Index`) at `0`, its fields from `8`; a term `(Source, F192)` 48 bytes, the coefficient at `24` |
| `leaf::LeafBlock` | 88 | `terms` 0, `side` 24, `offset` 32, `kappa` 40, `rows` 48, `const_part` 56, `onto` 80 (a byte) |
| `table_sumcheck::Form` | 96 | `lin` 0 (`(usize, F192)`s, 32 bytes), `groups` 24 (`(usize, Lin)`s, 32 bytes), `used` 48, `constant` 72 |
| `gkr::QuaternaryLayerState` | 104 | `values` 0, `groups` 24 (`[F192x8; 8]`s, 1536 bytes), `spare` 48, `ones` 72, `logical_rows` 96 |
| `vertical::Message` | 512 | `sums` 0 (four `Sum4`s), `total` 384, `block` 480, `eq` 488 |
| `gkr::SplitEq` | 80 | `lo` 0, `hi` 24, `lo8` 48, `lo_bits` 72 |
| `F192x8` | 192 | two `F192x4`s, lanes `0..4` then `4..8` |

The bits of an `F192x4` (three `__m256i`) and of an unreduced `Sum4` are the field library's: the contracts that read
them read through lane B's `F192x4.get` and `Sum4.reduce` (`Lanes.lean`: `X4At`, `Sum4At`).
-/

@[expose] public section

namespace ProverAsm.Contract.Bus.Callees

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement.Bus.X64
open ProverAsm.Bus.X64.LayoutTables (ConstsAt RefTableAt strRefs valueColumnRodata ValueColumnJtElf)
open ProverAsm.Bus.X64.LayoutOf.StackOffsets (PoolsAt poolWords labelAddr)

/-! ## Labels -/

/-- `cpu::layout::layout_of`. -/
def layoutOfLabel : Label := "_RNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu6layout9layout_of"

/-- `leaf::accumulate_form`. -/
def accumulateFormLabel : Label := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf15accumulate_form"

/-- `leaf::push_terms`. -/
def pushTermsLabel : Label := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf10push_terms"

/-- `LeafBlock::fill`. -/
def fillLabel : Label := "_RNvMs0_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leafNtB5_9LeafBlock4fill"

/-- `table_sumcheck::message_small`. -/
def messageSmallLabel : Label := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul14table_sumcheck13message_small"

/-- `QuaternaryLayerState::leave_groups`. -/
def leaveGroupsLabel : Label :=
  "_RNvMs0_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkrNtB5_20QuaternaryLayerState12leave_groups"

/-- `vertical::Message::flush`. -/
def flushLabel : Label := "_RNvMNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkr8verticalNtB2_7Message5flush"

/-! ## Lanes -/

/-- The 192 bytes at `a` hold an `F192x8` of the lanes `v`: lanes `0..4`, then `4..8`. -/
def X8At (d : DataMem) (a : BitVec 64) (v : Nat → E) : Prop :=
  X4At d a (fun p ↦ v p.val) ∧ X4At d (off a 96) (fun p ↦ v (4 + p.val))

/-! ## `cpu::layout::layout_of` -/

mutual

/-- **The `Coord` at `a`** is the layout model's `c` (the same layout as `Balance.CoordAt`). -/
def LCoordAt (d : DataMem) : BitVec 64 → ProverAsm.Model.Layout.Coord → Prop
  | a, .const v => UsizeAt d a 0 ∧ BytesAt d (off a 8) v.toBytes
  | a, .col i => UsizeAt d a 1 ∧ UsizeAt d (off a 8) i
  | a, .scaled i k => UsizeAt d a 2 ∧ UsizeAt d (off a 8) i ∧ BytesAt d (off a 16) k.toBytes
  | a, .prod i j k =>
    UsizeAt d a 3 ∧ UsizeAt d (off a 8) i ∧ UsizeAt d (off a 16) j ∧ BytesAt d (off a 24) k.toBytes
  | a, .index => UsizeAt d a 4
  | a, .pub s => UsizeAt d a 5 ∧ UsizeAt d (off a 8) s
  | a, .sum cs => UsizeAt d a 6 ∧ ∃ p, VecAt d (off a 8) p cs.length ∧ LCoordsAt d p cs

/-- The layout model's `Coord`s `cs` from `p`, 32 bytes each. -/
def LCoordsAt (d : DataMem) : BitVec 64 → List ProverAsm.Model.Layout.Coord → Prop
  | _, [] => True
  | p, c :: cs => LCoordAt d p c ∧ LCoordsAt d (off p 32) cs

end

/-- A `Vec<Block>` at `a` holding the layout model's blocks `bs`. -/
def LBlocksVecAt (d : DataMem) (a : BitVec 64) (bs : List ProverAsm.Model.Layout.Block) : Prop :=
  ∃ p, VecAt d a p bs.length ∧ ∀ i (h : i < bs.length),
    (∃ q, VecAt d (off p (40 * i)) q bs[i].coords.length ∧ LCoordsAt d q bs[i].coords) ∧
      UsizeAt d (off p (40 * i + 24)) bs[i].kappa ∧ UsizeAt d (off p (40 * i + 32)) bs[i].rows

/-- An `Option<Placement>` at `a`. -/
def OptPlacementAt (d : DataMem) (a : BitVec 64) : Option Placement → Prop
  | none => UsizeAt d a 0
  | some p => UsizeAt d a 1 ∧ UsizeAt d (off a 8) p.variableCount ∧ UsizeAt d (off a 16) p.index

/-- The six words `v` from `a`. -/
def Words6At (d : DataMem) (a : BitVec 64) (v : Vector Nat 6) : Prop :=
  ∀ i (h : i < 6), UsizeAt d (off a (8 * i)) v[i]

/-- **The `Layout` at `a`** is the model's `L`. -/
def LayoutAt (d : DataMem) (a : BitVec 64) (L : ProverAsm.Model.Layout.LayoutRs) : Prop :=
  LBlocksVecAt d a L.push ∧ LBlocksVecAt d (off a 24) L.pull ∧ LBlocksVecAt d (off a 48) L.count ∧
    (∃ p, VecAt d (off a 72) p L.placements.length ∧
      ∀ i (h : i < L.placements.length), OptPlacementAt d (off p (24 * i)) L.placements[i]) ∧
    UsizeAt d (off a 96) L.shape.mu ∧ UsizeAt d (off a 104) L.shape.nLanes ∧
    Words6At d (off a 112) L.taus ∧ Words6At d (off a 160) L.rows

/-- All the read-only data `layout_of` and its callees read as bytes, but for `value_column`'s jump table (whose bytes
depend on the labels): its own (`Build.X64.layoutOfTables`) and `verifier::layout::tables`' (`TablesPre`'s
`clmulRodata`, `squareRodata`, `tablesRodata`, the `Flushes` methods' and `flushes_arith`'s constants
`stateDerivedRodata`, `flushesRodata`, `flushesArithRodata`, and `keccak_f`'s round constants `keccakFTables`). -/
def layoutOfRodata : List (Label × List UInt8) :=
  Statement.Build.X64.layoutOfTables ++ clmulRodata ++ squareRodata ++ tablesRodata ++ stateDerivedRodata ++
    flushesRodata ++ flushesArithRodata ++ Statement.Keccak.keccakFTables

/-- **What `layout_of` and its callees read of the image**, with `S` bytes of stack, apart from the caller's
`areas`: the read-only data (`layoutOfRodata`) at their labels, off the stack (`TablesAt`), none of it the
runtime's; `tables()`' constants `1` and `g` (`ConstsAt`, apart from `areas`) and its two slice tables
(`RefTableAt`: `KECCAK_HEAD`'s and the `JUMP` columns' names); the `dyn Table` vtables' `count_columns` slots
(`TableCountVtablesAt`), the five vtables (`tableVtableSizes`) data memory, off the stack and none of them the
runtime's; the rest of `TablesPre`'s image: `value_column`'s jump table (`valueColumnRodata`, none of it the
runtime's) and its ELF facts (`ValueColumnJtElf`, an image fact that only the linked-host checks of the pinned image
(F2) discharge), the slice tables `DEREF_COLUMNS`, `SET_COLUMNS`, `ARITH_COLUMNS`
and `TOWER_LANES`, `KECCAK_HEAD`'s table ending strictly below `2 ^ 64`; `stack_offsets`' constant pools
(`PoolsAt`, apart from `areas`). -/
def LayoutOfImage [Kraken.Labels] (σ : RtState) (S : Nat) (areas : List (BitVec 64 × Nat)) (m : MachineData) :
    Prop :=
  Statement.TablesAt m S layoutOfRodata ∧
    (∀ t ∈ layoutOfRodata, ∀ i < t.2.length, ¬ σ.own (off (Kraken.label! t.1).toBitVec i)) ∧
    ConstsAt σ S areas [(oneLabel, ProverAsm.Model.Layout.Verifier.eNew 1 0 0),
      (genLabel, ProverAsm.Model.Layout.Verifier.eGen)] m ∧
    RefTableAt σ S keccakHeadLabel (strRefs keccakHeadNames) m ∧
    RefTableAt σ S jumpColumnsLabel (strRefs jumpColumnNames) m ∧
    Statement.Build.X64.TableCountVtablesAt m.dmem ∧
    (∀ v ∈ Statement.Build.X64.tableVtableSizes, Mapped m.dmem (addrOf v.1) v.2 ∧ OffStack m S (addrOf v.1) v.2 ∧
      ∀ i < v.2, ¬ σ.own (off (addrOf v.1) i)) ∧
    Statement.TablesAt m S valueColumnRodata ∧
    (∀ t ∈ valueColumnRodata, ∀ i < t.2.length, ¬ σ.own (off (Kraken.label! t.1).toBitVec i)) ∧
    ValueColumnJtElf ∧
    RefTableAt σ S derefColumnsLabel (strRefs derefColumnNames) m ∧
    RefTableAt σ S setColumnsLabel (strRefs setColumnNames) m ∧
    RefTableAt σ S arithColumnsLabel (strRefs arithColumnNames) m ∧
    RefTableAt σ S towerLanesLabel (towerLanesSlices.map fun t ↦ (t.1, t.2.length / 16)) m ∧
    (Kraken.label! keccakHeadLabel).toBitVec.toNat + 16 * (strRefs keccakHeadNames).length < 2 ^ 64 ∧
    PoolsAt σ S areas m

/-- The regions `LayoutOfImage` reads: the read-only data, the vtables, `tables()`' two constants (24 bytes each)
and its two slice tables (16 bytes a slice); `value_column`'s jump table, the four other slice tables and
`stack_offsets`' constant pools. -/
def layoutOfImageRegions [Kraken.Labels] : List (BitVec 64 × Nat) :=
  Statement.tableRegions layoutOfRodata ++ Statement.vtableRegions Statement.Build.X64.tableVtableSizes ++
    [(addrOf oneLabel, 24), (addrOf genLabel, 24), (addrOf keccakHeadLabel, 16 * keccakHeadNames.length),
      (addrOf jumpColumnsLabel, 16 * jumpColumnNames.length)] ++
    (Statement.tableRegions valueColumnRodata ++
      [(addrOf derefColumnsLabel, 16 * derefColumnNames.length), (addrOf setColumnsLabel, 16 * setColumnNames.length),
        (addrOf arithColumnsLabel, 16 * arithColumnNames.length),
        (addrOf towerLanesLabel, 16 * towerLanesSlices.length)] ++
      poolWords.map fun p ↦ (labelAddr p.1, 8 * p.2.length))

/-- `layout_of`'s entry state, with `S` bytes of stack: the runtime at `σ`; the result's 208 bytes at RDI;
`log_bytecode`, `log_mem` in RSI, RDX; the six row counts at RCX. The sizes are bounded where the code's 64- and 32-bit arithmetic stops matching the model's
natural numbers (`Bus.X64.LayoutOf.Bounds`):

- `log_bytecode ≤ 32`: `final_pc = (1 << log_bytecode) - 1 as u32` is computed in 32 bits (`andl $31`, `movl $-1`,
  `shlxl`, `notl`, assembly lines 111093 to 111097), so it is the model's `2^log_bytecode - 1` only below `2^32`;
  the caller's program has at most `2^32` instructions (its `u32` index, `cpu/hints.rs:160`);
- `log_mem ≤ 32` and at most `2^30` rows a table: every stacked column's log-size (`kappa`: `log_mem`,
  `log_bytecode`, a table's height, `q_keccak`'s height plus its `6` slot bits) is then at most `36`, so each
  `1 << kappa` (`shlxq`, masked mod 64) and the stack's running sums over its `108` blocks stay below `2^43`.

`layout_of` is called before `prove_execution` checks the stack's size against `MAX_STACKED_LOG`, so these are
wider than the verifier's window; the result's `mu` is not bounded here (`LayoutOfPost`).

What `layout_of` and its callees read of the pinned image: the direction flag clear and RSP `8` modulo `16` (its
frame is fixed, so it calls `verifier::layout::tables` at `TablesPre`'s alignment, assembly lines 111322 and
111598); the read-only data (`layoutOfRodata`) at their labels, off the stack, none of it the runtime's;
`tables()`' constants and slice tables (`TablesPre`'s `ConstsAt` and `RefTableAt`); the `dyn Table` vtables'
`count_columns` slots (`TableCountVtablesAt`, called at line 111507), the vtables off the stack and none of them
the runtime's; the rest of `TablesPre`'s image (`value_column`'s jump table and its ELF facts, the slice tables of
`flushes_deref`, `flushes_set` and `flushes_arith`); `stack_offsets`' constant pools (`StackOffsetsPre`'s
`PoolsAt`). -/
def LayoutOfPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (logBc logMem : Nat) (rows : Vector Nat 6)
    (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) 208 ∧ (reg m .rsi).toNat = logBc ∧ (reg m .rdx).toNat = logMem ∧
    Words6At m.dmem (reg m .rcx) rows ∧ Regions σ m S [(reg m .rdi, 208), (reg m .rcx, 48)] ∧
    logBc ≤ 32 ∧ logMem ≤ 32 ∧ (∀ i (h : i < 6), rows[i] ≤ 2 ^ 30) ∧
    m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ LayoutOfImage σ S [(reg m .rdi, 208), (reg m .rcx, 48)] m

/-- The `Layout` at `a` reads only its 208 bytes and the heap blocks `bs` (the `push`, `pull` and `count` blocks'
buffers, each block's coordinates' buffers, the placements' buffer): in every memory `d'` that agrees with `d`
there, it is `L`, its drop frees the blocks `bs` in order (`LayoutDrop.layoutFree`) and reads only inside them
(`LayoutDrop.layoutReads`). -/
def LayoutIn (d : DataMem) (a : BitVec 64) (bs : List (BitVec 64 × Nat)) (L : ProverAsm.Model.Layout.LayoutRs) :
    Prop :=
  ∀ d', (∀ p, (InRange a 208 p ∨ InRegions bs p) → d'.get? p = d.get? p) →
    LayoutAt d' a L ∧ bs.map (·.1) = LayoutDrop.layoutFree L d' a ∧
      ∀ r ∈ LayoutDrop.layoutReads L d' a, ∃ b ∈ bs, LayoutDrop.Within r.1 r.2 b.1 b.2

/-- **The heap blocks `bl` of the `Layout` at `a` holding `L`** in `d`, from `m` with the runtime at `σ` to `m'`
with it at `σ'`: distinct, not empty, each handed out since `m` and live (`Fresh`: none of the runtime's after it, off
the stack), the layout in them and its 208 bytes, its drop freeing exactly them, in order, and reading only inside
them (`LayoutIn`); and no other new block is live at `σ'`. So the caller may take the layout's bytes as its own, and
drop it later (`drop_glue::<Layout>`'s contract), which gives back every block still live of those handed out since
`m`. -/
def LayoutBlocks (S : Nat) (σ σ' : RtState) (m m' : MachineData) (d : DataMem) (a : BitVec 64)
    (L : ProverAsm.Model.Layout.LayoutRs) (bl : List (BitVec 64 × Nat)) : Prop :=
  bl.Nodup ∧ (∀ b ∈ bl, 0 < b.2 ∧ Fresh S σ σ' m m' b.1 b.2) ∧ LayoutIn d a bl L ∧
    ∀ b ∈ σ'.live, b ∈ σ.live ∨ b ∈ bl

/-- `layout_of`'s return: the model's `layoutOf` at the result, in heap blocks `bl` handed out during the call
(`LayoutBlocks`); memory changed only in the result, the runtime's memory and the stack; the runtime given nothing
(`NoGift`); the hole left alone (`HoleKept`, decision 11: its allocations hand out no byte of the hole); the
direction flag clear. -/
def LayoutOfPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (logBc logMem : Nat) (rows : Vector Nat 6)
    (m m' : MachineData) : Prop :=
  ∃ σ' bl, RtPost rt S σ σ' (InRange (reg m .rdi) 208) m m' ∧ NoGift σ σ' m ∧ KeepsLive σ σ' ∧
    LayoutBlocks S σ σ' m m' m'.dmem (reg m .rdi) (ProverAsm.Model.Layout.layoutOf logBc logMem rows) bl ∧
    HoleKept m m' ∧ m'.df = false

/-- **`layout_of`'s contract.** -/
def LayoutOfSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ logBc logMem rows, SpecOrStop (Kraken.label! layoutOfLabel) (LayoutOfPre rt S σ logBc logMem rows)
    (LayoutOfPost rt S σ logBc logMem rows)

/-! ## `leaf::accumulate_form` -/

/-- `accumulate_form`'s entry state: the runtime at `σ`; the coordinate `c` at RDI, in the bytes `inputs`; `w` at
RSI; `base` in RDX; the form `f` at RCX, its products' buffer of `cap` entries at `pp`, a live heap block. -/
def AccumulatePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (c : ProverAsm.Model.Bus.Balance.Coord) (w : E)
    (base : Nat) (f : ProverAsm.Model.Bus.Balance.BusForm) (pp : BitVec 64) (cap : Nat)
    (inputs : BitVec 64 → Prop) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ Balance.CoordAt m.dmem (reg m .rdi) c ∧
    (∀ d, (∀ p, inputs p → d.get? p = m.dmem.get? p) → Balance.CoordAt d (reg m .rdi) c) ∧
    BytesAt m.dmem (reg m .rsi) w.toBytes ∧ (reg m .rdx).toNat = base ∧
    Balance.BusFormAt m.dmem (reg m .rcx) f ∧ UsizeAt m.dmem (off (reg m .rcx) 32) pp.toNat ∧
    UsizeAt m.dmem (off (reg m .rcx) 24) cap ∧ (cap = 0 ∨ (pp, 40 * cap) ∈ σ.live) ∧
    Regions σ m S ([(reg m .rcx, 72), (reg m .rsi, 24), (pp, 40 * cap)] ++
      [(BitVec.ofNat 64 (wordOf m.dmem (off (reg m .rcx) 8) 8), 24 * f.coeffs.size)]) ∧
    ∀ p, inputs p → ¬ σ.own p ∧ ¬ scratchRet m S p ∧ ¬ InRange (reg m .rcx) 72 p ∧ ¬ InRange pp (40 * cap) p

/-- `accumulate_form`'s return: the form is the model's `accumulateForm`, its products' buffer kept or grown into a
fresh one; every other live block kept. The runtime does not own the form's 72 bytes or its coefficients' buffer:
only the old products' buffer may be freed. The form's products' buffer `pp'` of `cap'` entries is the old one or
regrown from it by `grow_one` (`Regrown`), live when not empty; its coefficients' buffer word is unchanged. -/
def AccumulatePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (c : ProverAsm.Model.Bus.Balance.Coord) (w : E)
    (base : Nat) (f : ProverAsm.Model.Bus.Balance.BusForm) (pp : BitVec 64) (cap : Nat) (m m' : MachineData) :
    Prop :=
  ∃ σ', RtPost rt S σ σ' (fun p ↦ InRange (reg m .rcx) 72 p ∨ InRange pp (40 * cap) p ∨
      InRange (BitVec.ofNat 64 (wordOf m.dmem (off (reg m .rcx) 8) 8)) (24 * f.coeffs.size) p) m m' ∧
    (∀ b ∈ σ.live, b ≠ (pp, 40 * cap) → b ∈ σ'.live) ∧
    Statement.TranscriptTier.NotOwned σ' [(reg m .rcx, 72),
      (BitVec.ofNat 64 (wordOf m.dmem (off (reg m .rcx) 8) 8), 24 * f.coeffs.size)] ∧
    Balance.BusFormAt m'.dmem (reg m .rcx) (ProverAsm.Model.Bus.Balance.accumulateForm base c w f) ∧
    (∃ (pp' : BitVec 64) (cap' : Nat), UsizeAt m'.dmem (off (reg m .rcx) 32) pp'.toNat ∧
      UsizeAt m'.dmem (off (reg m .rcx) 24) cap' ∧ (cap' = 0 ∨ (pp', 40 * cap') ∈ σ'.live) ∧
      Regrown S σ σ' 0 ProverAsm.Statement.Commit.X64.noLines m m' (pp, 40 * cap) (pp', 40 * cap')) ∧
    wordOf m'.dmem (off (reg m .rcx) 8) 8 = wordOf m.dmem (off (reg m .rcx) 8) 8

/-- **`accumulate_form`'s contract.** -/
def AccumulateSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ c w base f pp cap inputs, SpecOrStop (Kraken.label! accumulateFormLabel)
    (AccumulatePre rt S σ c w base f pp cap inputs) (AccumulatePost rt S σ c w base f pp cap)

/-! ## `leaf::push_terms` -/

mutual

/-- **The `Coord` at `a`** is the leaf builder's model's `c` (the same layout as `Balance.CoordAt`). -/
def TCoordAt (d : DataMem) : BitVec 64 → ProverAsm.Model.Bus.Leaves.Coord → Prop
  | a, .const v => UsizeAt d a 0 ∧ BytesAt d (off a 8) v.toBytes
  | a, .col i => UsizeAt d a 1 ∧ UsizeAt d (off a 8) i
  | a, .scaled i k => UsizeAt d a 2 ∧ UsizeAt d (off a 8) i ∧ BytesAt d (off a 16) k.toBytes
  | a, .prod i j k =>
    UsizeAt d a 3 ∧ UsizeAt d (off a 8) i ∧ UsizeAt d (off a 16) j ∧ BytesAt d (off a 24) k.toBytes
  | a, .index => UsizeAt d a 4
  | a, .publicCol s => UsizeAt d a 5 ∧ UsizeAt d (off a 8) s
  | a, .sum cs => UsizeAt d a 6 ∧ ∃ p, VecAt d (off a 8) p cs.length ∧ NoWrap p (32 * cs.length) ∧ TCoordsAt d p cs

/-- The leaf builder's model's `Coord`s `cs` from `p`, 32 bytes each. -/
def TCoordsAt (d : DataMem) : BitVec 64 → List ProverAsm.Model.Bus.Leaves.Coord → Prop
  | _, [] => True
  | p, c :: cs => TCoordAt d p c ∧ TCoordsAt d (off p 32) cs

end

/-- A term `(Source, F192)` at `a`, 48 bytes. -/
def TermAt (d : DataMem) (a : BitVec 64) (t : ProverAsm.Model.Bus.Leaves.Term) : Prop :=
  (match t.1 with
    | .col i => UsizeAt d a 0 ∧ UsizeAt d (off a 8) i
    | .prod i j => UsizeAt d a 1 ∧ UsizeAt d (off a 8) i ∧ UsizeAt d (off a 16) j
    | .index => UsizeAt d a 2) ∧
    BytesAt d (off a 24) t.2.toBytes

/-- A `Vec<Term>` at `a` holding `ts` in the buffer at `p`. -/
def TermsAt (d : DataMem) (a p : BitVec 64) (ts : Array ProverAsm.Model.Bus.Leaves.Term) : Prop :=
  VecAt d a p ts.size ∧ ∀ i (h : i < ts.size), TermAt d (off p (48 * i)) ts[i]

/-- `push_terms`' constant: `G_SPILL_256`'s first 16 bytes (`.LCPI383_0`), which its `mul_base`s read; the entry of
`prove_balance`'s read-only data (`pushTermsTable_mem`). -/
def pushTermsTable : Label × List UInt8 := (".LCPI383_0", reduceNibbles)

theorem pushTermsTable_mem : pushTermsTable ∈ balanceRodata := by decide

/-- The read-only data `push_terms` reads: its constant's 16 bytes and its jump table. -/
def pushTermsRodata [Kraken.Labels] : List (BitVec 64 × Nat) :=
  [(addrOf pushTermsTable.1, 16), jumpTableRegion pushTermsJT pushTermsArms]

/-- `push_terms`'s entry state, with `S` bytes of stack for a coordinate of height `0` and `112` more for each level
of a `Sum` (`push_terms` recurses on a `Sum`'s children: six pushes, 56 bytes of locals and the callee's return
address a level; its caller bounds the coordinates' height): the direction flag clear; the runtime at `σ`; the
coordinate `c` at RDI, in the bytes `inputs`; `w` at RSI; `public` in RDX, each `Public(s)` of `c` naming a column
`public + s` below `2^64` (the code adds them in 64 bits; its caller has them from the stacked bytecode's width); the
terms `ts` at RCX, their buffer of `cap` entries at `tp`, a live heap block; the constant `k` at R8; the read-only
data `pushTermsRodata` in place, none of the runtime's. -/
def PushTermsPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (c : ProverAsm.Model.Bus.Leaves.Coord) (w : E)
    (pub : Nat) (ts : Array ProverAsm.Model.Bus.Leaves.Term) (k : E) (tp : BitVec 64) (cap : Nat)
    (inputs : BitVec 64 → Prop) (m : MachineData) : Prop :=
  let S' := S + 112 * c.height
  m.df = false ∧ RtPre rt S' σ m ∧ TCoordAt m.dmem (reg m .rdi) c ∧ NoWrap (reg m .rdi) 32 ∧
    (∀ d, (∀ p, inputs p → d.get? p = m.dmem.get? p) → TCoordAt d (reg m .rdi) c) ∧
    BytesAt m.dmem (reg m .rsi) w.toBytes ∧ (reg m .rdx).toNat = pub ∧ (∀ s ∈ c.publics, pub + s < 2 ^ 64) ∧
    TermsAt m.dmem (reg m .rcx) tp ts ∧ UsizeAt m.dmem (reg m .rcx) cap ∧ (cap = 0 ∨ (tp, 48 * cap) ∈ σ.live) ∧
    BytesAt m.dmem (reg m .r8) k.toBytes ∧
    Statement.TableDataAt m.dmem pushTermsTable ∧ ProverX64V3Clmul.Shim.RelJtAt m.dmem pushTermsJT pushTermsArms ∧
    Regions σ m S' ([(reg m .rcx, 24), (reg m .rsi, 24), (reg m .r8, 24), (tp, 48 * cap)] ++ pushTermsRodata) ∧
    ∀ p, inputs p → ¬ σ.own p ∧ ¬ scratchRet m S' p ∧ ¬ InRange (reg m .rcx) 24 p ∧ ¬ InRange (reg m .r8) 24 p ∧
      ¬ InRange tp (48 * cap) p

/-- `push_terms`'s return: the terms and the constant are the model's `pushTerms`, the terms' buffer of `cap'`
entries the old one or a fresh one handed out during the call (`Owned`), live; every other live block kept; the
direction flag clear. The runtime does not own the terms' 24 bytes or the constant's: only the old terms' buffer
may be freed. -/
def PushTermsPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (c : ProverAsm.Model.Bus.Leaves.Coord) (w : E)
    (pub : Nat) (ts : Array ProverAsm.Model.Bus.Leaves.Term) (k : E) (tp : BitVec 64) (cap : Nat)
    (m m' : MachineData) : Prop :=
  let r := ProverAsm.Model.Bus.Leaves.pushTerms pub w c (ts, k)
  let S' := S + 112 * c.height
  ∃ σ' tp' cap', RtPost rt S' σ σ' (fun p ↦ InRange (reg m .rcx) 24 p ∨ InRange (reg m .r8) 24 p ∨
      InRange tp (48 * cap) p) m m' ∧ m'.df = false ∧
    (∀ b ∈ σ.live, b ≠ (tp, 48 * cap) → b ∈ σ'.live) ∧
    Statement.TranscriptTier.NotOwned σ' [(reg m .rcx, 24), (reg m .r8, 24)] ∧
    TermsAt m'.dmem (reg m .rcx) tp' r.1 ∧
    UsizeAt m'.dmem (reg m .rcx) cap' ∧ (cap' = 0 ∨ (tp', 48 * cap') ∈ σ'.live) ∧
    ((tp', cap') = (tp, cap) ∨ Owned S' σ σ' (InRange tp (48 * cap)) m m' tp' (48 * cap')) ∧
    BytesAt m'.dmem (reg m .r8) r.2.toBytes

/-- **`push_terms`' contract.** -/
def PushTermsSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ c w pub ts k tp cap inputs, SpecOrStop (Kraken.label! pushTermsLabel)
    (PushTermsPre rt S σ c w pub ts k tp cap inputs) (PushTermsPost rt S σ c w pub ts k tp cap)

/-! ## `LeafBlock::fill` -/

/-- **The `LeafBlock` at `a`** is the model's `lb`, its terms in the buffer at `tp`. -/
def LeafBlockAt (d : DataMem) (a tp : BitVec 64) (lb : ProverAsm.Model.Bus.Leaves.LeafBlock) : Prop :=
  TermsAt d a tp lb.terms ∧ UsizeAt d (off a 24) lb.side ∧ UsizeAt d (off a 32) lb.offset ∧
    UsizeAt d (off a 40) lb.kappa ∧ UsizeAt d (off a 48) lb.rows ∧ BytesAt d (off a 56) lb.constPart.toBytes ∧
    BytesAt d (off a 80) [if lb.onto then 1 else 0]

/-- Slots of scalars from `a`, 24 bytes each, mapped: a written slot (`some`) holds its scalar. -/
def SlotsAt (d : DataMem) (a : BitVec 64) (xs : Array (Option E)) : Prop :=
  NoWrap a (24 * xs.size) ∧ Mapped d a (24 * xs.size) ∧
    ∀ i (h : i < xs.size), ∀ v, xs[i] = some v → BytesAt d (off a (24 * i)) v.toBytes

/-- `fill`'s entry state: the runtime at `σ`; the block `lb` at RDI, its terms at `tp`; `z0` in RSI; the output's
slots `out` at RDX, RCX; the columns at R8, R9, their words at `cs`. The block, its terms and the columns are in the
bytes `inputs`, apart from the output. -/
def FillPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (lb : ProverAsm.Model.Bus.Leaves.LeafBlock) (tp : BitVec 64)
    (z0 : Nat) (out : Array (Option E)) (cols : List (List K)) (cs : List (BitVec 64))
    (inputs : BitVec 64 → Prop) (m : MachineData) : Prop :=
  let inp := fun d ↦ LeafBlockAt d (reg m .rdi) tp lb ∧ ColsAt d (reg m .r8) cs cols
  RtPre rt S σ m ∧ inp m.dmem ∧ (∀ d, (∀ p, inputs p → d.get? p = m.dmem.get? p) → inp d) ∧
    (reg m .rsi).toNat = z0 ∧ (reg m .rcx).toNat = out.size ∧ SlotsAt m.dmem (reg m .rdx) out ∧
    (reg m .r9).toNat = cols.length ∧ Regions σ m S [(reg m .rdx, 24 * out.size)] ∧
    ∀ p, inputs p → ¬ σ.own p ∧ ¬ scratchRet m S p ∧ ¬ InRange (reg m .rdx) (24 * out.size) p

/-- `fill`'s return: the output slice in RAX, RDX (`out.assume_init_mut()`), its slots the model's `fill`; memory
changed only in the output, the runtime's memory and the stack; the live blocks as they were (`fill_lanes` frees the
coefficients' `Vec` it allocates); the runtime given nothing (`NoGift`); the hole left alone (`HoleKept`). -/
def FillPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (lb : ProverAsm.Model.Bus.Leaves.LeafBlock) (z0 : Nat)
    (out : Array (Option E)) (cols : List (List K)) (m m' : MachineData) : Prop :=
  ∃ σ', RtPost rt S σ σ' (InRange (reg m .rdx) (24 * out.size)) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧
    reg m' .rax = reg m .rdx ∧ (reg m' .rdx).toNat = out.size ∧
    SlotsAt m'.dmem (reg m .rdx)
      (ProverAsm.Model.Bus.Leaves.LeafBlock.fill lb z0 out (cols.map List.toArray).toArray) ∧ HoleKept m m'

/-- **`fill`'s contract.** -/
def FillSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ lb tp z0 out cols cs inputs, SpecOrStop (Kraken.label! fillLabel)
    (FillPre rt S σ lb tp z0 out cols cs inputs) (FillPost rt S σ lb z0 out cols)

/-! ## `table_sumcheck::message_small` -/

/-- **The `Form` at `a`** is the model's summand `s`. -/
def SummandAt (d : DataMem) (a : BitVec 64) (s : ProverAsm.Model.Table.Summand) : Prop :=
  (∃ p, VecAt d a p s.lin.length ∧ ∀ i (h : i < s.lin.length),
    UsizeAt d (off p (32 * i)) s.lin[i].1 ∧ BytesAt d (off p (32 * i + 8)) s.lin[i].2.toBytes) ∧
  (∃ p, VecAt d (off a 24) p s.groups.length ∧ ∀ i (h : i < s.groups.length),
    UsizeAt d (off p (32 * i)) s.groups[i].1 ∧ ∃ q, VecAt d (off p (32 * i + 8)) q s.groups[i].2.length ∧
      ∀ j (hj : j < s.groups[i].2.length), UsizeAt d (off q (32 * j)) s.groups[i].2[j].1 ∧
        BytesAt d (off q (32 * j + 8)) s.groups[i].2[j].2.toBytes) ∧
  (∃ p, VecAt d (off a 48) p s.used.length ∧ ∀ i (h : i < s.used.length), UsizeAt d (off p (8 * i)) s.used[i]) ∧
  BytesAt d (off a 72) s.constant.toBytes

/-- `message_small`'s entry state: the runtime at `σ`; the result's 48 bytes at RDI;
the summand `s` at RSI; its state, one `F192x8` a column of its width, at RDX, RCX; `eqr` at R8, R9; `half` and
`at_one` on the stack. The summand, the state and `eqr` are in the bytes `inputs`, apart from the result. -/
def MessageSmallPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (s : ProverAsm.Model.Table.Summand)
    (state : ProverAsm.Model.Table.State) (eqr : List E) (half : Nat) (atOne : Bool)
    (inputs : BitVec 64 → Prop) (m : MachineData) : Prop :=
  let inp := fun d ↦ SummandAt d (reg m .rsi) s ∧
    (∀ c < s.width, X8At d (off (reg m .rdx) (192 * c)) (state c)) ∧ EsAt d (reg m .r8) eqr
  RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) 48 ∧ inp m.dmem ∧
    (∀ d, (∀ p, inputs p → d.get? p = m.dmem.get? p) → inp d) ∧
    (reg m .rcx).toNat = s.width ∧ (reg m .r9).toNat = eqr.length ∧ stackArg m 1 = half ∧
    stackArg m 2 % 256 = (if atOne then 1 else 0) ∧ Mapped m.dmem (off (rspOf m) 8) 16 ∧
    Regions σ m S [(reg m .rdi, 48)] ∧
    ∀ p, inputs p → ¬ σ.own p ∧ ¬ scratch m S p ∧ ¬ InRange (reg m .rdi) 48 p

/-- `message_small`'s return: the model's `messageSmall`, its two scalars at the result; memory changed only in the
result, the runtime's memory and the stack; every live block kept; the runtime given nothing (`NoGift`). -/
def MessageSmallPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (s : ProverAsm.Model.Table.Summand)
    (state : ProverAsm.Model.Table.State) (eqr : List E) (half : Nat) (atOne : Bool) (m m' : MachineData) :
    Prop :=
  let r := ProverAsm.Model.Table.messageSmall s state eqr.toArray half atOne
  ∃ σ', RtPost rt S σ σ' (InRange (reg m .rdi) 48) m m' ∧ NoGift σ σ' m ∧ KeepsLive σ σ' ∧
    EsAt m'.dmem (reg m .rdi) [r.1, r.2]

/-- **`message_small`'s contract**. -/
def MessageSmallSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ s state eqr half atOne inputs, SpecOrStop (Kraken.label! messageSmallLabel)
    (MessageSmallPre rt S σ s state eqr half atOne inputs) (MessageSmallPost rt S σ s state eqr half atOne)

/-! ## `QuaternaryLayerState::leave_groups` -/

/-- The model's layer state, with its vertical kernels' groups. -/
abbrev Layer := ProverAsm.Model.Gkr.LayerState ProverAsm.Model.Gkr.Vertical.kernels

/-- A group (`[F192x8; 8]`, 1536 bytes) at `a`, if written. -/
def GroupAt (d : DataMem) (a : BitVec 64) : Option ProverAsm.Model.Gkr.Vertical.Group → Prop
  | none => Mapped d a 1536
  | some g => ∀ j : Fin 8, X8At d (off a (192 * j.val)) fun p ↦ if h : p < 8 then g j ⟨p, h⟩ else 0

/-- **The buffers of a `QuaternaryLayerState`**: the capacities and pointers of its four `Vec`s. -/
structure LayerBufs where
  values : Statement.TranscriptTier.VecHdr
  groups : Statement.TranscriptTier.VecHdr
  spare : Statement.TranscriptTier.VecHdr
  ones : Statement.TranscriptTier.VecHdr

/-- The blocks that `leave_groups` replaces: the rows', the groups' and the spare groups', by their capacities (none for
capacity `0`). -/
def LayerBufs.old (b : LayerBufs) : List (BitVec 64 × Nat) :=
  b.values.block 24 ++ b.groups.block 1536 ++ b.spare.block 1536

/-- The blocks of a `QuaternaryLayerState`. -/
def LayerBufs.blocks (b : LayerBufs) : List (BitVec 64 × Nat) := b.old ++ b.ones.block 16

/-- **The `QuaternaryLayerState` at `a`** is the model's `st`, its `Vec`s in the buffers `b`. The spare groups' contents
are not the model's: any length up to the capacity. -/
def LayerAt (d : DataMem) (a : BitVec 64) (b : LayerBufs) (st : Layer) : Prop :=
  Statement.TranscriptTier.VecHdrAt d a b.values st.values.size ∧ EsAt d b.values.ptr st.values.toList ∧
    Statement.TranscriptTier.VecHdrAt d (off a 24) b.groups st.groups.size ∧
    (∀ i (h : i < st.groups.size), GroupAt d (off b.groups.ptr (1536 * i)) st.groups[i]) ∧
    (∃ n, Statement.TranscriptTier.VecHdrAt d (off a 48) b.spare n) ∧
    Statement.TranscriptTier.VecHdrAt d (off a 72) b.ones st.ones.length ∧ RangesAt d b.ones.ptr st.ones ∧
    UsizeAt d (off a 96) st.logicalRows

/-- `leave_groups`' entry state: the runtime at `σ`; the state `st` at RDI, in the buffers `b`, each a live heap block
(or none, for capacity `0`); the state and its blocks pairwise apart, off the stack, none of the runtime's. The identity's
runs are sorted by their start (`covered` finds a run by a binary search), and a group they do not cover is written: the
code reads its bytes, which the model has only for a written group. The constant `1`, which the code copies into a covered
group's rows, in place, off the stack and none of the runtime's (the code reads it before it writes the state). -/
def LeaveGroupsPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (st : Layer) (b : LayerBufs)
    (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ LayerAt m.dmem (reg m .rdi) b st ∧ Statement.TranscriptTier.BlocksLive σ m.dmem b.blocks ∧
    Regions σ m S ((reg m .rdi, 104) :: b.blocks) ∧ st.ones.Pairwise (fun r r' ↦ r.1 ≤ r'.1) ∧
    (∀ i (h : i < st.groups.size), ProverAsm.Model.Gkr.Vertical.covered st.ones (16 * i) (16 * i + 16) = false →
      st.groups[i] ≠ none) ∧ m.df = false ∧ ConstsAt σ S [] [(oneLabel, (1 : E))] m

/-- `leave_groups`' return, for a state with groups: the state is the model's `leaveGroups`, its rows in a fresh block of
`1536` bytes a group (`64` rows' values), the groups' and the spare groups' `Vec`s empty, the runs' buffer the old one. The
three old blocks (`LayerBufs.old`) are given back; every other live block is kept, and the only new one is the rows';
memory changed only in the state, the old blocks, the runtime's memory and the stack. The runtime does not own the state's
104 bytes. -/
def LeftGroups [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (st : Layer) (b : LayerBufs)
    (m m' : MachineData) : Prop :=
  let n := st.groups.size
  ∃ σ' q, RtPost rt S σ σ' (fun p ↦ InRange (reg m .rdi) 104 p ∨ InRegions b.old p) m m' ∧ HoleKept m m' ∧
    Statement.TranscriptTier.NotOwned σ' [(reg m .rdi, 104)] ∧ (∀ c ∈ σ.live, c ∉ b.old → c ∈ σ'.live) ∧
    (∀ c ∈ σ'.live, c ∈ σ.live ∨ c = (q, 1536 * n)) ∧ (q, 1536 * n) ∈ σ'.live ∧
    Handed S σ σ' (fun _ ↦ False) m m' q (1536 * n) ∧
    LayerAt m'.dmem (reg m .rdi) ⟨⟨BitVec.ofNat 64 (64 * n), q⟩, ⟨0, 64⟩, ⟨0, 64⟩, b.ones⟩
      (ProverAsm.Model.Gkr.LayerState.leaveGroups st)

/-- `leave_groups`' return: a state without groups is left as it is, whatever its capacities: the runtime at the same
state, only the stack written; else `LeftGroups`. -/
def LeaveGroupsPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (st : Layer) (b : LayerBufs)
    (m m' : MachineData) : Prop :=
  (if st.groups.size = 0 then RtPost rt S σ σ (fun _ ↦ False) m m' ∧ SameOutside m.dmem m'.dmem (scratch m S)
    else LeftGroups rt S σ st b m m') ∧ m'.df = false

/-- **`leave_groups`' contract**. -/
def LeaveGroupsSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ st b, SpecOrStop (Kraken.label! leaveGroupsLabel) (LeaveGroupsPre rt S σ st b) (LeaveGroupsPost rt S σ st b)

/-! ## `vertical::Message::flush` -/

/-- **The `SplitEq` at `a`** is the model's `eq`. -/
def SplitEqAt (d : DataMem) (a : BitVec 64) (eq : ProverAsm.Model.Gkr.SplitEq) : Prop :=
  (∃ p, VecEAt d a p eq.lo.toList) ∧ (∃ p, VecEAt d (off a 24) p eq.hi.toList) ∧ UsizeAt d (off a 72) eq.loBits

/-- **The `Message` at `a`** is the model's `msg`: each `Sum4` reducing to its sum, the totals, the block. -/
def MessageAt (d : DataMem) (a : BitVec 64) (msg : ProverAsm.Model.Gkr.Vertical.Message) : Prop :=
  (∀ i : Fin 4, Sum4At d (off a (96 * i.val)) (msg.sums i)) ∧
    EsAt d (off a 384) (List.ofFn msg.total) ∧ UsizeAt d (off a 480) msg.block

/-- `flush`'s read-only data: `G_SPILL_256`, the reduction's nibble table twice (`.LCPI404_0`, read by `vmovdqa`,
32-aligned in `tableAlign`). -/
def flushTables : List (Label × List UInt8) := [(".LCPI404_0", reduceNibbles ++ reduceNibbles)]

/-- `flush`'s entry state, with `S` bytes of stack: the message `msg` at RDI, 32-aligned (`Message` is
`repr(align(32))`; the code moves its sums and totals with `vmovdqa`), its `SplitEq` `eq` at the word `488`, the
`SplitEq` and its `hi` buffer apart from the message's first 480 bytes (the code zeroes the sums before it reads
them); the message off the stack; the table of `flushTables` in place, apart from the message. -/
def FlushPre [Kraken.Labels] (S : Nat) (eq : ProverAsm.Model.Gkr.SplitEq)
    (msg : ProverAsm.Model.Gkr.Vertical.Message) (m : MachineData) : Prop :=
  StackOk m S ∧ MessageAt m.dmem (reg m .rdi) msg ∧ (reg m .rdi).toNat % 32 = 0 ∧ msg.block < eq.hi.size ∧
    (∃ e, UsizeAt m.dmem (off (reg m .rdi) 488) e.toNat ∧ SplitEqAt m.dmem e eq ∧ NoWrap e 80 ∧
      (∀ p, InRange e 80 p → ¬ InRange (reg m .rdi) 480 p) ∧
      ∀ p, (∃ q, VecEAt m.dmem (off e 24) q eq.hi.toList ∧ InRange q (24 * eq.hi.size) p) →
        ¬ InRange (reg m .rdi) 480 p) ∧
    OffStack m S (reg m .rdi) 512 ∧
    ProverAsm.Statement.TablesAt m S flushTables ∧ ProverAsm.Statement.ApartTables (reg m .rdi) 480 flushTables

/-- `flush`'s return: the message is the model's `Message.flush`; memory changed only in its sums and totals and
the stack; the direction flag kept. -/
def FlushPost (S : Nat) (eq : ProverAsm.Model.Gkr.SplitEq)
    (msg : ProverAsm.Model.Gkr.Vertical.Message) (m m' : MachineData) : Prop :=
  MessageAt m'.dmem (reg m .rdi) (ProverAsm.Model.Gkr.Vertical.Message.flush eq msg) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange (reg m .rdi) 480 p ∨ scratch m S p) ∧ Saved m m' ∧ m'.df = m.df

/-- **`flush`'s contract**. -/
def FlushSpec [Host] (S : Nat) : Prop :=
  ∀ eq msg, SpecOrStop (Kraken.label! flushLabel) (FlushPre S eq msg) (FlushPost S eq msg)

/-! ## The theorems -/

/-- The stack each function uses, and the runtime's callees' budget. -/
structure Frames where
  rt : Nat
  layoutOf : Nat
  accumulate : Nat
  pushTerms : Nat
  fill : Nat
  messageSmall : Nat
  leaveGroups : Nat
  flush : Nat

/-- **The x86-64 contracts of `layout_of` and the bus's small callees**, on any host placing the pinned functions
(`placed`) and under the runtime's contracts. -/
structure Theorems (placed : ∀ [Host], Prop) (F : Frames) : Prop where
  layoutOf : ∀ [Host] rt tb cell off, placed → Contracts rt F.rt tb cell off → LayoutOfSpec rt F.layoutOf
  accumulate : ∀ [Host] rt tb cell off, placed → Contracts rt F.rt tb cell off → AccumulateSpec rt F.accumulate
  pushTerms : ∀ [Host] rt tb cell off, placed → Contracts rt F.rt tb cell off → PushTermsSpec rt F.pushTerms
  fill : ∀ [Host] rt tb cell off, placed → Contracts rt F.rt tb cell off → FillSpec rt F.fill
  messageSmall : ∀ [Host] rt tb cell off, placed → Contracts rt F.rt tb cell off →
    MessageSmallSpec rt F.messageSmall
  leaveGroups : ∀ [Host] rt tb cell off, placed → Contracts rt F.rt tb cell off → LeaveGroupsSpec rt F.leaveGroups
  flush : ∀ [Host], placed → FlushSpec F.flush

end ProverAsm.Contract.Bus.Callees

end
