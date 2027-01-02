module

public import ProverAsm.Contract.Bus.Balance
public import ProverAsm.Contract.Bus.Lanes
public import ProverAsm.Model.Layout.LayoutOf
public import ProverAsm.Contract.Bus.LayoutDrop
public import ProverAsm.Contract.Bus.JumpTable
public import ProverAsm.Model.Bus.Leaves.Fill
public import ProverAsm.Model.Table.Kernel
public import ProverAsm.Runtime.X64.AllocStop
public import ProverX64V3Clmul.Shim.Spec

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
tier's flags, which lists each type's fields by offset:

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

/-- The heap block of a buffer of `c` elements of `n` bytes at `p`: none for `0`. -/
def bufBlock (p : BitVec 64) (n c : Nat) : List (BitVec 64 × Nat) := if c = 0 then [] else [(p, n * c)]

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

/-- `layout_of`'s entry state, with `S` bytes of stack: the runtime at `σ`; the result's 208 bytes at RDI;
`log_bytecode`, `log_mem` in RSI, RDX; the six row counts at RCX. The sizes are bounded where the code's 64- and 32-bit arithmetic stops matching the model's
natural numbers (`Bus.X64.LayoutOf.Bounds`):

- `log_bytecode ≤ 31`: `final_pc = ((1 << log_bytecode) - 1) as u32` is computed in 32 bits, the shift's count masked to
  5 bits (`andl $31`, `movl $-1`, `shlxl`, `notl`, assembly lines 111093 to 111097). At `32` the count is `0`, and the
  code takes `g^0` where the model has `g^(2^32 - 1)`. A program has far fewer instructions: `Program::new`
  (`isa/program.rs`) refuses one of more than `2^MAX_LOG_BYTECODE`, the verifier's `30`;
- `log_mem ≤ 32` and at most `2^30` rows a table: every stacked column's log-size (`kappa`: `log_mem`,
  `log_bytecode`, a table's height, `q_keccak`'s height plus its `6` slot bits) is then at most `36`, so each
  `1 << kappa` (`shlxq`, masked mod 64) and the stack's running sums over its `108` blocks stay below `2^43`.

`layout_of` is called before `prove_execution` checks the stack's size against `MAX_STACKED_LOG`, so these are
wider than the verifier's window; the result's `mu` is not bounded here (`LayoutOfPost`).

At the call the direction flag is clear and RSP is `8` modulo `16`: the frame has a fixed size, and
`verifier::layout::tables`, which `layout_of` calls, asks both (`TablesPre`). What the code reads of the loaded image is
in `LayoutOfImageSpec` (`Contract/Prove/LayoutHeld.lean`). -/
def LayoutOfPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (logBc logMem : Nat) (rows : Vector Nat 6)
    (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) 208 ∧ (reg m .rsi).toNat = logBc ∧ (reg m .rdx).toNat = logMem ∧
    Words6At m.dmem (reg m .rcx) rows ∧ Regions σ m S [(reg m .rdi, 208), (reg m .rcx, 48)] ∧
    logBc ≤ 31 ∧ logMem ≤ 32 ∧ (∀ i (h : i < 6), rows[i] ≤ 2 ^ 30) ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8

/-- The `Layout` at `a` reads only its 208 bytes and the heap blocks `bs` (the `push`, `pull` and `count` blocks'
buffers, each block's coordinates' buffers, the placements' buffer): in every memory that agrees with `d` there it is
`L`, and its heap blocks are `bs` (`LayoutDrop.layoutBlocks`, in the order in which its drop frees them). -/
def LayoutIn (d : DataMem) (a : BitVec 64) (bs : List (BitVec 64 × Nat)) (L : ProverAsm.Model.Layout.LayoutRs) :
    Prop :=
  ∀ d', (∀ p, (InRange a 208 p ∨ InRegions bs p) → d'.get? p = d.get? p) →
    LayoutAt d' a L ∧ bs = LayoutDrop.layoutBlocks L d' a

/-- **What `layout_of` leaves with its layout**, from `m` with the runtime at `σ` to `m'` with it at `σ'`: the `Layout`
`L` at `a` in its heap blocks `bs` (`LayoutIn`), each listed once; no other new block is live, so the code that drops
the layout is left with the blocks that were live at `m`; the hole is left alone, and the direction flag is clear. -/
structure LayoutLeft (σ σ' : RtState) (m m' : MachineData) (a : BitVec 64) (bs : List (BitVec 64 × Nat))
    (L : ProverAsm.Model.Layout.LayoutRs) : Prop where
  layout : LayoutIn m'.dmem a bs L
  nodup : bs.Nodup
  live : ∀ b ∈ σ'.live, b ∈ σ.live ∨ b ∈ bs
  hole : HoleKept m m'
  df : m'.df = false

/-- `layout_of`'s return: the model's `layoutOf` at the result, in heap blocks `bs` handed out during the call,
fresh and live (`Fresh`: none of the runtime's after it, off the stack), so that the caller's code after it may
take the layout's bytes as its own (`LayoutLeft`); memory changed only in the result, the runtime's memory and the
stack; the runtime given nothing (`NoGift`). -/
def LayoutOfPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (logBc logMem : Nat) (rows : Vector Nat 6)
    (m m' : MachineData) : Prop :=
  ∃ σ' bs, RtPost rt S σ σ' (InRange (reg m .rdi) 208) m m' ∧ NoGift σ σ' m ∧ KeepsLive σ σ' ∧
    (∀ b ∈ bs, Fresh S σ σ' m m' b.1 b.2) ∧
    LayoutLeft σ σ' m m' (reg m .rdi) bs (ProverAsm.Model.Layout.layoutOf logBc logMem rows)

/-- **`layout_of`'s contract.** -/
def LayoutOfSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ logBc logMem rows, SpecOrStop (Kraken.label! layoutOfLabel) (LayoutOfPre rt S σ logBc logMem rows)
    (LayoutOfPost rt S σ logBc logMem rows)

/-! ## `leaf::accumulate_form` -/

mutual
/-- The height of the coordinate tree at `c`: a `Sum` one more than its highest child, any other `0`. `accumulate_form` recurses once a level. -/
def coordHeight : ProverAsm.Model.Bus.Balance.Coord → Nat
  | .sum cs => coordHeights cs + 1
  | _ => 0

/-- The highest of `cs`' heights, `0` for none. -/
def coordHeights : List ProverAsm.Model.Bus.Balance.Coord → Nat
  | [] => 0
  | c :: cs => max (coordHeight c) (coordHeights cs)
end

/-- `accumulate_form`'s constant: `G_SPILL_256`'s first 16 bytes (`.LCPI386_0`), which its `mul_base`s read; the entry of `prove_balance`'s read-only
data (`accumulateTable_mem`). -/
def accumulateTable : Label × List UInt8 := (".LCPI386_0", reduceNibbles)

theorem accumulateTable_mem : accumulateTable ∈ balanceRodata := by decide

/-- The read-only data `accumulate_form` reads: its constant's 16 bytes and its jump table. -/
def accumulateRodata [Kraken.Labels] : List (BitVec 64 × Nat) :=
  [(addrOf accumulateTable.1, 16), jumpTableRegion accumulateFormJT accumulateFormArms]

/-- `accumulate_form`'s entry state, with `S` bytes of stack for a coordinate of height `0` and `80` more for each level of a `Sum` (`accumulate_form`
recurses on a `Sum`'s children: five pushes, 32 bytes of locals and the callee's return address a level; its caller bounds the coordinates' height): the
calling rule; the runtime at `σ`; the coordinate `c` at RDI, in the bytes `inputs`; `w` at RSI; `base` in RDX; the form `f` at RCX, its coefficients'
buffer of exactly their number of entries and its products' buffer of `cap` entries at `pp` live heap blocks, the latter below `2 ^ 63` bytes; the read-only data `accumulateRodata` in place, none of the runtime's. -/
def AccumulatePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (c : ProverAsm.Model.Bus.Balance.Coord) (w : E)
    (base : Nat) (f : ProverAsm.Model.Bus.Balance.BusForm) (pp : BitVec 64) (cap : Nat)
    (inputs : BitVec 64 → Prop) (m : MachineData) : Prop :=
  let S' := S + 80 * coordHeight c
  CallRule m ∧ RtPre rt S' σ m ∧ Balance.CoordAt m.dmem (reg m .rdi) c ∧
    (∀ d, (∀ p, inputs p → d.get? p = m.dmem.get? p) → Balance.CoordAt d (reg m .rdi) c) ∧
    BytesAt m.dmem (reg m .rsi) w.toBytes ∧ (reg m .rdx).toNat = base ∧
    Balance.BusFormAt m.dmem (reg m .rcx) f ∧ UsizeAt m.dmem (off (reg m .rcx) 32) pp.toNat ∧
    UsizeAt m.dmem (off (reg m .rcx) 24) cap ∧ (cap = 0 ∨ (pp, 40 * cap) ∈ σ.live) ∧ 40 * cap < 2 ^ 63 ∧
    (f.coeffs.size = 0 ∨ (BitVec.ofNat 64 (wordOf m.dmem (off (reg m .rcx) 8) 8), 24 * f.coeffs.size) ∈ σ.live) ∧
    Statement.TableDataAt m.dmem accumulateTable ∧ ProverX64V3Clmul.Shim.RelJtAt m.dmem accumulateFormJT accumulateFormArms ∧
    RegionsRo σ m S' ([(reg m .rcx, 72), (reg m .rsi, 24)] ++ bufBlock pp 40 cap ++
      bufBlock (BitVec.ofNat 64 (wordOf m.dmem (off (reg m .rcx) 8) 8)) 24 f.coeffs.size) accumulateRodata ∧
    ∀ p, inputs p → ¬ σ.own p ∧ ¬ scratchRet m S' p ∧ ¬ InRange (reg m .rcx) 72 p ∧ ¬ InRange pp (40 * cap) p ∧
      ¬ InRange (BitVec.ofNat 64 (wordOf m.dmem (off (reg m .rcx) 8) 8)) (24 * f.coeffs.size) p

/-- `accumulate_form`'s return: the form is the model's `accumulateForm`, its coefficients in the same buffer (the form's first 24 bytes kept), its
products in a buffer of `cap'` entries at `pp'`, live, below `2 ^ 63` bytes: the old one, or one that took its place (`Moved`), the old one then
freed, and maybe unmapped. Every other live block is kept and no other is new; the direction flag is clear. The runtime owns neither the form's 72 bytes
nor the coefficients. -/
def AccumulatePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (c : ProverAsm.Model.Bus.Balance.Coord)
    (w : E)
    (base : Nat) (f : ProverAsm.Model.Bus.Balance.BusForm) (pp : BitVec 64) (cap : Nat) (m m' : MachineData) :
    Prop :=
  let S' := S + 80 * coordHeight c
  let cf := (BitVec.ofNat 64 (wordOf m.dmem (off (reg m .rcx) 8) 8), 24 * f.coeffs.size)
  ∃ σ' pp' cap', RtPostRel rt S' σ σ' (fun p ↦ InRange (reg m .rcx) 72 p ∨ InRegions (bufBlock pp 40 cap) p ∨ InRange cf.1 cf.2 p)
      (InRegions (bufBlock pp 40 cap)) m m' ∧ m'.df = false ∧
    σ'.live.Perm (bufBlock pp' 40 cap' ++ (bufBlock pp 40 cap).foldl List.erase σ.live) ∧
    Statement.TranscriptTier.BlocksLive σ' m'.dmem (bufBlock pp' 40 cap') ∧
    Statement.TranscriptTier.Moved S' σ σ' m m' (bufBlock pp 40 cap) (bufBlock pp' 40 cap') ∧
    Statement.TranscriptTier.NotOwned σ' [(reg m .rcx, 72), cf] ∧
    Balance.BusFormAt m'.dmem (reg m .rcx) (ProverAsm.Model.Bus.Balance.accumulateForm base c w f) ∧
    (∀ i < 24, m'.dmem.get? (reg m .rcx + BitVec.ofNat 64 i) = m.dmem.get? (reg m .rcx + BitVec.ofNat 64 i)) ∧
    UsizeAt m'.dmem (off (reg m .rcx) 32) pp'.toNat ∧ UsizeAt m'.dmem (off (reg m .rcx) 24) cap' ∧
    40 * cap' < 2 ^ 63 ∧ (cap' = 0 → pp' = pp)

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
address a level; its caller bounds the coordinates' height): the calling rule; the runtime at `σ`; the
coordinate `c` at RDI, in the bytes `inputs`; `w` at RSI; `public` in RDX, each `Public(s)` of `c` naming a column
`public + s` below `2^64` (the code adds them in 64 bits; its caller has them from the stacked bytecode's width); the
terms `ts` at RCX, their buffer of `cap` entries at `tp`, a live heap block (with no entry its address is not stated); the constant `k` at R8; the read-only
data `pushTermsRodata` in place, none of the runtime's. -/
def PushTermsPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (c : ProverAsm.Model.Bus.Leaves.Coord) (w : E)
    (pub : Nat) (ts : Array ProverAsm.Model.Bus.Leaves.Term) (k : E) (tp : BitVec 64) (cap : Nat)
    (inputs : BitVec 64 → Prop) (m : MachineData) : Prop :=
  let S' := S + 112 * c.height
  CallRule m ∧ RtPre rt S' σ m ∧ TCoordAt m.dmem (reg m .rdi) c ∧ NoWrap (reg m .rdi) 32 ∧
    (∀ d, (∀ p, inputs p → d.get? p = m.dmem.get? p) → TCoordAt d (reg m .rdi) c) ∧
    BytesAt m.dmem (reg m .rsi) w.toBytes ∧ (reg m .rdx).toNat = pub ∧ (∀ s ∈ c.publics, pub + s < 2 ^ 64) ∧
    TermsAt m.dmem (reg m .rcx) tp ts ∧ UsizeAt m.dmem (reg m .rcx) cap ∧ (cap = 0 ∨ (tp, 48 * cap) ∈ σ.live) ∧
    BytesAt m.dmem (reg m .r8) k.toBytes ∧
    Statement.TableDataAt m.dmem pushTermsTable ∧ ProverX64V3Clmul.Shim.RelJtAt m.dmem pushTermsJT pushTermsArms ∧
    RegionsRo σ m S' ([(reg m .rcx, 24), (reg m .rsi, 24), (reg m .r8, 24)] ++ bufBlock tp 48 cap) pushTermsRodata ∧
    ∀ p, inputs p → ¬ σ.own p ∧ ¬ scratchRet m S' p ∧ ¬ InRange (reg m .rcx) 24 p ∧ ¬ InRange (reg m .r8) 24 p ∧
      ¬ InRange tp (48 * cap) p

/-- `push_terms`'s return: the terms and the constant are the model's `pushTerms`, the terms in a buffer of `cap'` entries at `tp'`, live: the old one, or
one that took its place (`Moved`), the old one then freed, and maybe unmapped. Every other live block is kept and no other is new; the direction flag
is clear. The runtime owns neither the terms' 24 bytes nor the constant's. -/
def PushTermsPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (c : ProverAsm.Model.Bus.Leaves.Coord) (w : E)
    (pub : Nat) (ts : Array ProverAsm.Model.Bus.Leaves.Term) (k : E) (tp : BitVec 64) (cap : Nat)
    (m m' : MachineData) : Prop :=
  let r := ProverAsm.Model.Bus.Leaves.pushTerms pub w c (ts, k)
  let S' := S + 112 * c.height
  ∃ σ' tp' cap', RtPostRel rt S' σ σ' (fun p ↦ InRange (reg m .rcx) 24 p ∨ InRange (reg m .r8) 24 p ∨
      InRegions (bufBlock tp 48 cap) p) (InRegions (bufBlock tp 48 cap)) m m' ∧ m'.df = false ∧
    σ'.live.Perm (bufBlock tp' 48 cap' ++ (bufBlock tp 48 cap).foldl List.erase σ.live) ∧
    Statement.TranscriptTier.BlocksLive σ' m'.dmem (bufBlock tp' 48 cap') ∧
    Statement.TranscriptTier.Moved S' σ σ' m m' (bufBlock tp 48 cap) (bufBlock tp' 48 cap') ∧
    Statement.TranscriptTier.NotOwned σ' [(reg m .rcx, 24), (reg m .r8, 24)] ∧
    TermsAt m'.dmem (reg m .rcx) tp' r.1 ∧ UsizeAt m'.dmem (reg m .rcx) cap' ∧ BytesAt m'.dmem (reg m .r8) r.2.toBytes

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

/-- **The constants that `fill` and its lanes read**: its three pools (`.LCPI382_*`) and `F192::ONE`. -/
def leafFillRodata : List (Label × List UInt8) :=
  [(".LCPI382_0", reduceNibbles64), (".LCPI382_1", reduceNibbles ++ reduceNibbles), (".LCPI382_2", reduceNibbles), (oneLabel, wordsLE [1, 0, 0])]

/-- The columns that a source reads. -/
def srcCols : ProverAsm.Model.Bus.Leaves.Source → List Nat
  | .col i => [i]
  | .prod i j => [i, j]
  | .index => []

/-- Where `fill`'s inputs are, and how large: the block's 88 bytes, its terms, the columns' slice and words are among `inputs`, the block and
the terms not wrapping around; every row that a term reads is in its columns (else a bounds check of the Rust fails); few enough terms for
the coefficients' buffer (`capacity_overflow`); the output below 4096 slots, as the code takes the lanes' rows by the mask `4092`; `z0 + 3`
a `usize`. -/
def FillRoom (lb : ProverAsm.Model.Bus.Leaves.LeafBlock) (tp : BitVec 64) (z0 n : Nat) (cols : List (List K)) (cs : List (BitVec 64))
    (inputs : BitVec 64 → Prop) (m : MachineData) : Prop :=
  NoWrap (reg m .rdi) 88 ∧ (∀ i < 88, inputs (off (reg m .rdi) i)) ∧
    NoWrap tp (48 * lb.terms.size) ∧ (∀ i < 48 * lb.terms.size, inputs (off tp i)) ∧
    (∀ i < 16 * cols.length, inputs (off (reg m .r8) i)) ∧
    (∀ i (h : i < cols.length), ∀ t < 8 * cols[i].length, inputs (off (cs.getD i 0) t)) ∧
    lb.terms.size < 96076792050570582 ∧ z0 + 3 < 2 ^ 64 ∧ n < 4096 ∧
    ∀ t ∈ lb.terms, ∀ i ∈ srcCols t.1, ∀ z < min (lb.rows - z0) n, z0 + z < (cols.getD i []).length

/-- `fill`'s entry state: the runtime at `σ`; the block `lb` at RDI, its terms at `tp`; `z0` in RSI; the output's
slots `out` at RDX, RCX; the columns at R8, R9, their words at `cs`. The block, its terms and the columns are in the
bytes `inputs` (`FillRoom`), which are data memory, none of the runtime's, off the stack and apart from the output. The constants
`leafFillRodata` are in memory, aligned, and among `inputs` too. The caller follows the calling convention (`CallRule`). -/
def FillPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (lb : ProverAsm.Model.Bus.Leaves.LeafBlock)
    (tp : BitVec 64)
    (z0 : Nat) (out : Array (Option E)) (cols : List (List K)) (cs : List (BitVec 64))
    (inputs : BitVec 64 → Prop) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ (LeafBlockAt m.dmem (reg m .rdi) tp lb ∧ ColsAt m.dmem (reg m .r8) cs cols) ∧
    (reg m .rsi).toNat = z0 ∧ (reg m .rcx).toNat = out.size ∧ SlotsAt m.dmem (reg m .rdx) out ∧
    (reg m .r9).toNat = cols.length ∧ Regions σ m S [(reg m .rdx, 24 * out.size)] ∧
    (∀ p, inputs p → (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ scratchRet m S p ∧ ¬ InRange (reg m .rdx) (24 * out.size) p) ∧ CallRule m ∧
    (∀ t ∈ leafFillRodata, BytesAt m.dmem (addrOf t.1) t.2 ∧ NoWrap (addrOf t.1) t.2.length ∧ (addrOf t.1).toNat % Statement.tableAlign t.1 = 0 ∧
      ∀ i < t.2.length, inputs (addrOf t.1 + BitVec.ofNat 64 i)) ∧ FillRoom lb tp z0 out.size cols cs inputs m

/-- `fill`'s return: the output slice in RAX, RDX (`out.assume_init_mut()`), its slots the model's `fill`; memory
changed only in the output, the runtime's memory and the stack; the live blocks as they were (`fill_lanes` frees the
coefficients' `Vec` it allocates); the runtime given nothing (`NoGift`); the hole left alone (`HoleKept`); the direction flag clear. -/
def FillPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (lb : ProverAsm.Model.Bus.Leaves.LeafBlock)
    (z0 : Nat)
    (out : Array (Option E)) (cols : List (List K)) (m m' : MachineData) : Prop :=
  ∃ σ', RtPost rt S σ σ' (InRange (reg m .rdx) (24 * out.size)) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧
    reg m' .rax = reg m .rdx ∧ (reg m' .rdx).toNat = out.size ∧
    SlotsAt m'.dmem (reg m .rdx)
      (ProverAsm.Model.Bus.Leaves.LeafBlock.fill lb z0 out (cols.map List.toArray).toArray) ∧ HoleKept m m' ∧ m'.df = false

/-- **`fill`'s contract**: it returns as `FillPost`, or stops at a refused allocation of the coefficients' buffer. -/
def FillSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ lb tp z0 out cols cs inputs, SpecOrStopIn AllocStop (Kraken.label! fillLabel)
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

/-- `message_small`'s read-only table: `.LCPI357_0`, the reduction's nibble table twice (`G_SPILL_256`), which the code loads by 32 aligned bytes. -/
def messageSmallTables : List (Label × List UInt8) := [(".LCPI357_0", reduceNibbles ++ reduceNibbles)]

/-- The vtables of `message_small`'s three row closures (`|i| v[i]`, `|i| v[half + i]`, `|i| eqr[i]`), with the closures, which `array::try_from_fn`
calls through the `call` slot: the last three of `tableVtables`. -/
def messageSmallVtables : List (Label × Label) := tableVtables.drop 3

/-- The read-only data that `message_small` and its closures read: the table and the vtables. -/
def messageSmallRo [Kraken.Labels] : List (BitVec 64 × Nat) :=
  Statement.tableRegions messageSmallTables ++ Statement.vtableRegions (Statement.dispatchVtables messageSmallVtables)

/-- `message_small`'s entry state, with `S` bytes of stack: the calling rule; the runtime at `σ`; the result's 48 bytes at RDI;
the summand `s` at RSI, its 96 bytes not wrapping around; its state, one `F192x8` a column of its width, at RDX, RCX, not wrapping around; `eqr` at R8, R9; `half` and
`at_one` on the stack. The summand, the state, `eqr`, the table and the vtables (`messageSmallRo`) are in the bytes `inputs`, off the stack, apart from
the result and not the runtime's. Nor are the two words of the arguments on the stack, which the code reads after its allocations, and they are apart
from the result.

`half ≤ 4` and `half ≤ |eqr|` are the bounds checks of the closures, which read `v[half + i]` of a row's eight scalars and `eqr[i]` for every `i < half`.
Both callers pass the length of `eqr` as `half`: `1`, `2` or `4`. -/
def MessageSmallPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (s : ProverAsm.Model.Table.Summand)
    (state : ProverAsm.Model.Table.State) (eqr : List E) (half : Nat) (atOne : Bool)
    (inputs : BitVec 64 → Prop) (m : MachineData) : Prop :=
  let inp := fun d ↦ SummandAt d (reg m .rsi) s ∧
    (∀ c < s.width, X8At d (off (reg m .rdx) (192 * c)) (state c)) ∧ EsAt d (reg m .r8) eqr
  CallRule m ∧ RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) 48 ∧ inp m.dmem ∧
    (∀ d, (∀ p, inputs p → d.get? p = m.dmem.get? p) → inp d) ∧
    (reg m .rcx).toNat = s.width ∧ NoWrap (reg m .rdx) (192 * s.width) ∧ NoWrap (reg m .rsi) 96 ∧ (reg m .r9).toNat = eqr.length ∧ stackArg m 1 = half ∧
    half ≤ 4 ∧ half ≤ eqr.length ∧ stackArg m 2 % 256 = (if atOne then 1 else 0) ∧ Mapped m.dmem (off (rspOf m) 8) 16 ∧
    (∀ t ∈ messageSmallTables, Statement.TableDataAt m.dmem t) ∧ VtablesAt m.dmem messageSmallVtables ∧
    Regions σ m S [(reg m .rdi, 48), (off (rspOf m) 8, 16)] ∧ (∀ p, InRegions messageSmallRo p → inputs p) ∧
    ∀ p, inputs p → ¬ σ.own p ∧ ¬ scratchRet m S p ∧ ¬ InRange (reg m .rdi) 48 p

/-- `message_small`'s return: the model's `messageSmall`, its two scalars at the result; memory changed only in the
result, the runtime's memory and the stack; the live blocks as they were (its three buffers are freed); the runtime given nothing (`NoGift`); the hole left
alone; the direction flag clear. -/
def MessageSmallPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (s : ProverAsm.Model.Table.Summand)
    (state : ProverAsm.Model.Table.State) (eqr : List E) (half : Nat) (atOne : Bool) (m m' : MachineData) :
    Prop :=
  let r := ProverAsm.Model.Table.messageSmall s state eqr.toArray half atOne
  ∃ σ', RtPost rt S σ σ' (InRange (reg m .rdi) 48) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧
    EsAt m'.dmem (reg m .rdi) [r.1, r.2] ∧ HoleKept m m' ∧ m'.df = false

/-- **`message_small`'s contract**: it returns, or stops where an allocation failed. -/
def MessageSmallSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ s state eqr half atOne inputs, ProverX64V3Clmul.Shim.SpecOrAlloc (Kraken.label! messageSmallLabel)
    (MessageSmallPre rt S σ s state eqr half atOne inputs) (MessageSmallPost rt S σ s state eqr half atOne)

/-! ## `QuaternaryLayerState::leave_groups` -/

/-- The model's layer state, with its vertical kernels' groups. -/
abbrev Layer := ProverAsm.Model.Gkr.LayerState ProverAsm.Model.Gkr.Vertical.kernels

/-- A group (`[F192x8; 8]`, 1536 bytes) at `a`, if written. -/
def GroupAt (d : DataMem) (a : BitVec 64) : Option ProverAsm.Model.Gkr.Vertical.Group → Prop
  | none => Mapped d a 1536
  | some g => ∀ j : Fin 8, X8At d (off a (192 * j.val)) fun p ↦ if h : p < 8 then g j ⟨p, h⟩ else 0

/-- **The `QuaternaryLayerState` at `a`** is the model's `st`, its rows in the buffer at `vp` of `vcap` scalars. -/
def LayerAt (d : DataMem) (a vp : BitVec 64) (vcap : Nat) (st : Layer) : Prop :=
  VecEAt d a vp st.values.toList ∧ UsizeAt d a vcap ∧
    (∃ p, VecAt d (off a 24) p st.groups.size ∧
      ∀ i (h : i < st.groups.size), GroupAt d (off p (1536 * i)) st.groups[i]) ∧
    (∃ p, VecAt d (off a 72) p st.ones.length ∧ RangesAt d p st.ones) ∧ UsizeAt d (off a 96) st.logicalRows

/-- A `QuaternaryLayerState`'s buffers: `values`' (scalars, 24 bytes), `groups`' and `spare`'s (groups, 1536
bytes) capacities and pointers, and `ones`' pointer. -/
structure LayerBufs where
  vp : BitVec 64
  vcap : Nat
  gp : BitVec 64
  gcap : Nat
  sp : BitVec 64
  scap : Nat
  op : BitVec 64

/-- The heap blocks the state owns: `values`', `groups`' and `spare`'s, each unless its capacity is `0`. -/
def LayerBufs.blocks (b : LayerBufs) : List (BitVec 64 × Nat) :=
  [(b.vp, 24 * b.vcap), (b.gp, 1536 * b.gcap), (b.sp, 1536 * b.scap)].filter (0 < ·.2)

/-- The state at `a` holds the buffers `b`: the words `0`, `8` (`values`), `24`, `32` (`groups`), `48`, `56`
(`spare`) and `80` (`ones`' pointer). -/
def LayerBufs.At (d : DataMem) (a : BitVec 64) (b : LayerBufs) : Prop :=
  UsizeAt d a b.vcap ∧ UsizeAt d (off a 8) b.vp.toNat ∧ UsizeAt d (off a 24) b.gcap ∧
    UsizeAt d (off a 32) b.gp.toNat ∧ UsizeAt d (off a 48) b.scap ∧ UsizeAt d (off a 56) b.sp.toNat ∧
    UsizeAt d (off a 80) b.op.toNat

/-- The bytes of the runs of ones that the state names, if there is a run. With none, the pointer is of no block and nothing is read there. -/
def LayerBufs.onesRegion (b : LayerBufs) (st : Layer) : List (BitVec 64 × Nat) := [(b.op, 16 * st.ones.length)].filter (0 < ·.2)

/-- The constant `leave_groups` reads: `F192::ONE` (its first 16 bytes, the identity's rows). -/
def leaveGroupsRodata : List (Label × List UInt8) := [(oneLabel, wordsLE [1, 0, 0])]

/-- `leave_groups`' entry state: the runtime at `σ`; the calling rule; the
state `st` at RDI with the buffers `b`, its 104 bytes data memory, its blocks live; the groups' bytes below `2^63` (the rows' block, which
`malloc` takes unchecked); its constant in place (`TablesAt`); the constant, the state, the `ones` and the blocks
apart, off the stack, none of the runtime's (the address of an empty `ones` is not stated); the `ones` sorted, and every group the fold left unwritten covered
by them (the Rust reads only written groups, `assume_init`'s obligation): the model's layers have both
(`Model.Gkr.Vertical.sorted_ones`, `none_covered`). -/
def LeaveGroupsPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (st : Layer)
    (b : LayerBufs) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ CallRule m ∧ LayerAt m.dmem (reg m .rdi) b.vp b.vcap st ∧ b.At m.dmem (reg m .rdi) ∧
    Mapped m.dmem (reg m .rdi) 104 ∧
    (∀ x ∈ b.blocks, x ∈ σ.live) ∧ 1536 * st.groups.size < 2 ^ 63 ∧ Statement.TablesAt m S leaveGroupsRodata ∧
    Regions σ m S (Statement.tableRegions leaveGroupsRodata ++
      (reg m .rdi, 104) :: (b.onesRegion st ++ b.blocks)) ∧
    ProverAsm.Model.Gkr.Sorted st.ones ∧ ∀ i (h : i < st.groups.size), st.groups[i] = none →
      ProverAsm.Model.Gkr.Vertical.covered st.ones (16 * i) (16 * i + 16) = true

/-- `leave_groups`' return: the state is the model's `leaveGroups`, with the buffers `b'`, its blocks live. With no
groups the code returns at once, `b' = b` and the state's bytes are the same; otherwise it writes the rows in a
fresh block from `malloc`, frees `b`'s blocks and leaves `groups` and
`spare` as two empty `Vec`s (their pointers dangle at `64`) and the same `ones`. Every live block but `b`'s kept, and no new one but `b'`'s; memory changed only in the state, `b`'s blocks, the
runtime's memory and the stack; the hole left alone (`HoleKept`); the direction flag clear. The runtime does not own the state's 104 bytes: only its
old blocks may be freed, and `free` may unmap them. -/
def LeaveGroupsPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (st : Layer)
    (b : LayerBufs) (m m' : MachineData) : Prop :=
  ∃ σ' b', RtPostRel rt S σ σ' (InRegions ((reg m .rdi, 104) :: b.blocks)) (InRegions b.blocks) m m' ∧ m'.df = false ∧ HoleKept m m' ∧
    (∀ x ∈ σ.live, x ∉ b.blocks → x ∈ σ'.live) ∧ (∀ x ∈ σ'.live, x ∈ σ.live ∨ x ∈ b'.blocks) ∧ (∀ x ∈ b'.blocks, x ∈ σ'.live) ∧
    Statement.TranscriptTier.NotOwned σ' [(reg m .rdi, 104)] ∧
    LayerAt m'.dmem (reg m .rdi) b'.vp b'.vcap (ProverAsm.Model.Gkr.LayerState.leaveGroups st) ∧
    b'.At m'.dmem (reg m .rdi) ∧ b'.op = b.op ∧
    (b' = b ∧ (∀ i < 104, m'.dmem.get? (off (reg m .rdi) i) = m.dmem.get? (off (reg m .rdi) i)) ∨
      b'.gcap = 0 ∧ b'.scap = 0 ∧ b'.gp = 64 ∧ b'.sp = 64 ∧ UsizeAt m'.dmem (off (reg m .rdi) 64) 0 ∧
        (∀ i < 104, 72 ≤ i → m'.dmem.get? (off (reg m .rdi) i) = m.dmem.get? (off (reg m .rdi) i)) ∧ Fresh S σ σ' m m' b'.vp (24 * b'.vcap))

/-- **`leave_groups`' contract**. It returns, or stops at a refused
allocation of the rows (`AllocStop`); no check of the Rust fails. -/
def LeaveGroupsSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ st b, SpecOrStopIn AllocStop (Kraken.label! leaveGroupsLabel) (LeaveGroupsPre rt S σ st b)
    (LeaveGroupsPost rt S σ st b)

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

/-- **`flush`'s contract**. No panic: the block is below `hi`'s size. -/
def FlushSpec [Host] (S : Nat) : Prop :=
  ∀ eq msg, Spec (Kraken.label! flushLabel) (FlushPre S eq msg) (FlushPost S eq msg)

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
