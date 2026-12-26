module

public import ProverAsm.Contract.Bus.Equiv
public import ProverAsm.Model.Bus.Balance.Equiv
public import ProverAsm.Contract.Bus.JumpTable

/-!
# The bus balance's machine-code contract, on the model

The contracts of the bus's entry symbols in the pinned `x86v3clmul` tier whose arguments or result only the
Rust-shaped models describe, stated on them:

- `leaf::prove_balance` (`crates/prover/lean_vm_core/src/leaf.rs`, `build_leaves` and `decompose_prove` inlined)
  on the blocks, owners and spans of a layout `L` as `layout_of` and `block_owners` build them
  (`frameworkPush … ++ L.push.map tableBlock`, `ownersOf`, `tableSpans`): the transcript runs the model's
  `proveBalance` with the specification's leaves, whose moves are `busFast`'s (`proveBalance_transcript`, from the
  model's `proveBalance_eq_busFast`), and the result holds the model's `BusProof`.
- `gkr::coarsen(ones, 1) -> Vec<Range<usize>>` (the shift folded in): the model's `coarsen` by one level.

Layouts, from the pinned toolchain's `-Zprint-type-sizes` on `lean_vm_core_x86v3clmul` with the tier's flags, which
lists each type's fields by offset, the discriminants a word (2026-12-22); the variants' indices from the jump table
of `leaf::push_terms` (declaration order); `Option`'s `None` `0`, `Some` `1`:

| value | bytes | fields |
| --- | --- | --- |
| `Coord` | 32 | the variant's index (`Const`, `Col`, `Scaled`, `Prod`, `Index`, `Public`, `Sum`) in the word at `0`, then its fields from `8`: an `F64` or `usize` a word each; `Sum`'s `Vec<Coord>` at `8` |
| `Block` | 40 | `coords` (a `Vec<Coord>`) at `0`, `kappa` at `24`, `rows` at `32` |
| `ColumnClaim` | 56 | `point` (a `Vec<F192>`) at `0`, `col` at `24`, `value` at `32` |
| `BusForm` | 72 | `coeffs` at `0`, `prods` at `24`, `constant` at `48` (`Bus/Layout.lean`) |
| `BusProof` | 120 | `claims` (a `Vec<ColumnClaim>`) at `0`, `point` at `24`, `forms` (`[Vec<BusForm>; 3]`) at `48` |
| `Option<(usize, usize)>` | 24 | `0` (`None`) or `1` (`Some`) in the word at `0`, the pair at `8` and `16` |

`prove_balance`'s arguments: RDI the result; RSI, RDX the push blocks; RCX, R8 the pull blocks; R9 and the first
stack word the count blocks; then on the stack the columns (a `&[&[F64]]`), the stacked bytecode (a `&[u64]`), the
owners (`&[Vec<Option<(usize, usize)>>; 3]`), the spans' address (their count, six, is a constant the pinned code
folded in) and the `ProverState`.
-/

@[expose] public section

namespace ProverAsm.Contract.Bus.Balance

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement.Bus.X64 ProverAsm.Model.Bus.Balance

/-! ## Labels -/

/-- `leaf::prove_balance`. -/
def proveBalanceLabel : Label := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf13prove_balance"

/-- `gkr::coarsen`. -/
def coarsenLabel : Label := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkr7coarsen"

/-! ## Blocks in memory -/

mutual

/-- **The `Coord` at `a`** is `c`. -/
def CoordAt (d : DataMem) : BitVec 64 → Coord → Prop
  | a, .const v => UsizeAt d a 0 ∧ BytesAt d (off a 8) v.toBytes
  | a, .col i => UsizeAt d a 1 ∧ UsizeAt d (off a 8) i
  | a, .scaled i k => UsizeAt d a 2 ∧ UsizeAt d (off a 8) i ∧ BytesAt d (off a 16) k.toBytes
  | a, .prod i j k =>
    UsizeAt d a 3 ∧ UsizeAt d (off a 8) i ∧ UsizeAt d (off a 16) j ∧ BytesAt d (off a 24) k.toBytes
  | a, .index => UsizeAt d a 4
  | a, .publicCol s => UsizeAt d a 5 ∧ UsizeAt d (off a 8) s
  | a, .sum cs => UsizeAt d a 6 ∧ ∃ p, VecAt d (off a 8) p cs.length ∧ NoWrap p (32 * cs.length) ∧ CoordsAt d p cs

/-- The `Coord`s `cs` from `p`, 32 bytes each. -/
def CoordsAt (d : DataMem) : BitVec 64 → List Coord → Prop
  | _, [] => True
  | p, c :: cs => CoordAt d p c ∧ CoordsAt d (off p 32) cs

end

/-- **The `Block` at `a`** is `b`, its coordinates' buffer not wrapping. -/
def BlockAt (d : DataMem) (a : BitVec 64) (b : Block) : Prop :=
  (∃ p, VecAt d a p b.coords.length ∧ NoWrap p (32 * b.coords.length) ∧ CoordsAt d p b.coords) ∧
    UsizeAt d (off a 24) b.kappa ∧ UsizeAt d (off a 32) b.rows

/-- The `Block`s `bs` from `p`, 40 bytes each, not wrapping. -/
def BlocksAt (d : DataMem) (p : BitVec 64) (bs : List Block) : Prop :=
  NoWrap p (40 * bs.length) ∧ ∀ i (h : i < bs.length), BlockAt d (off p (40 * i)) bs[i]

/-- An `Option<(usize, usize)>` at `a`. -/
def OptPairAt (d : DataMem) (a : BitVec 64) : Option (Nat × Nat) → Prop
  | none => UsizeAt d a 0
  | some (x, y) => UsizeAt d a 1 ∧ UsizeAt d (off a 8) x ∧ UsizeAt d (off a 16) y

/-- The owners `os` (`[Vec<Option<(usize, usize)>>; 3]`) at `a`, their 72 bytes not wrapping. -/
def OwnersAt (d : DataMem) (a : BitVec 64) (os : List (List (Option (Nat × Nat)))) : Prop :=
  NoWrap a 72 ∧ os.length = 3 ∧ ∀ s (h : s < 3), ∃ p, VecAt d (off a (24 * s)) p (os.getD s []).length ∧
    ∀ b (hb : b < (os.getD s []).length), OptPairAt d (off p (24 * b)) (os.getD s [])[b]

/-- The pairs `ps` (`(usize, usize)`s) from `a`, 16 bytes each, not wrapping. -/
def PairsAt (d : DataMem) (a : BitVec 64) (ps : List (Nat × Nat)) : Prop :=
  NoWrap a (16 * ps.length) ∧ ∀ i (h : i < ps.length), UsizeAt d (off a (16 * i)) ps[i].1 ∧ UsizeAt d (off a (16 * i + 8)) ps[i].2

/-! ## The result in memory -/

/-- **The `ColumnClaim` at `a`** is `c`. -/
def ColumnClaimAt (d : DataMem) (a : BitVec 64) (c : ColumnClaim) : Prop :=
  (∃ p, VecEAt d a p c.point) ∧ UsizeAt d (off a 24) c.column ∧ BytesAt d (off a 32) c.value.toBytes

/-- **The `BusForm` at `a`** is `f`. -/
def BusFormAt (d : DataMem) (a : BitVec 64) (f : BusForm) : Prop :=
  (∃ p, VecEAt d a p f.coeffs.toList) ∧ (∃ p, VecAt d (off a 24) p f.prods.length ∧ ProdsAt d p f.prods) ∧
    BytesAt d (off a 48) f.constant.toBytes

/-- **The `BusProof` at `a`** is `bp`, its three sides' forms. -/
def BusProofAt (d : DataMem) (a : BitVec 64) (bp : BusProof) : Prop :=
  (∃ p, VecAt d a p bp.claims.length ∧
    ∀ i (h : i < bp.claims.length), ColumnClaimAt d (off p (56 * i)) bp.claims[i]) ∧
  (∃ p, VecEAt d (off a 24) p bp.point) ∧ bp.forms.length = 3 ∧
  ∀ s < 3, ∃ p, VecAt d (off a (48 + 24 * s)) p (bp.forms.getD s #[]).size ∧
    ∀ t (h : t < (bp.forms.getD s #[]).size), BusFormAt d (off p (72 * t)) (bp.forms.getD s #[])[t]

/-! ## `leaf::prove_balance` -/

/-- The blocks of the three sides of the layout `L`, as `layout_of` builds them. -/
def sidesOf (L : LeanVM.Protocol.Verifier.Layout) : List Block × List Block × List Block :=
  (frameworkPush L.logMemory L.logBytecode ++ L.push.map tableBlock,
    frameworkPull L.logMemory L.logBytecode ++ L.pull.map tableBlock, L.count.map tableBlock)

/-- The owners of the three sides of `L`, as `block_owners` builds them. -/
def ownersOfLayout (L : LeanVM.Protocol.Verifier.Layout) : List (List (Option (Nat × Nat))) :=
  [ownersOf 3 L.push, ownersOf 3 L.pull, ownersOf 0 L.count]

/-- `prove_balance`'s arguments: the layout; the committed columns and where their words are; the stacked
bytecode; the bytes the inputs occupy, which nothing else may; the transcript. -/
structure BalanceArgs where
  L : LeanVM.Protocol.Verifier.Layout
  cols : List (List K)
  colBufs : List (BitVec 64)
  inputs : BitVec 64 → Prop
  ps : PsArgs

/-- The instance's columns as the models index them. -/
def BalanceArgs.colsA (a : BalanceArgs) : Array (Array K) := (a.cols.map List.toArray).toArray

/-- The inputs in memory: the three sides' blocks, the columns, the stacked bytecode, the owners and the spans. -/
def BalanceArgs.InputsAt (a : BalanceArgs) (m : MachineData) (d : DataMem) : Prop :=
  BlocksAt d (reg m .rsi) (sidesOf a.L).1 ∧ (reg m .rdx).toNat = (sidesOf a.L).1.length ∧
  BlocksAt d (reg m .rcx) (sidesOf a.L).2.1 ∧ (reg m .r8).toNat = (sidesOf a.L).2.1.length ∧
  BlocksAt d (reg m .r9) (sidesOf a.L).2.2 ∧ stackArg m 1 = (sidesOf a.L).2.2.length ∧
  ColsAt d (BitVec.ofNat 64 (stackArg m 2)) a.colBufs a.cols ∧ stackArg m 3 = a.cols.length ∧
  KsAt d (BitVec.ofNat 64 (stackArg m 4)) a.L.bytecode ∧ stackArg m 5 = a.L.bytecode.length ∧
  OwnersAt d (BitVec.ofNat 64 (stackArg m 6)) (ownersOfLayout a.L) ∧
  PairsAt d (BitVec.ofNat 64 (stackArg m 7)) tableSpans

/-- At most this many table blocks on a side (`busBlocks` gives fewer: one per flush of a table). -/
def maxSideBlocks : Nat := 64

/-- The layout's sizes within the protocol's bounds: the memory's and the bytecode's log-sizes (`maxLogMem`,
`maxLogBytecode`), each table block's log-height (`Whir.maxLogStack`), the table blocks on a side
(`maxSideBlocks`). `leaf::layout` places a side's blocks in 64 bits: `kappas_bounded`. The push and pull sides pair
block for block, so their layouts have the same `μ`, and the count side sums fewer messages than the push side, so its
`μ` is at most the push side's (`check_bus_shape`). Each block's owner is a table, and a tuple's coordinates index its
slots, the weights' (`check_bus_shape`, `count_weights`): a block has at most `2 ^ busBits` coordinates. -/
def LayoutBounded (L : LeanVM.Protocol.Verifier.Layout) : Prop :=
  L.logMemory ≤ maxLogMem ∧ L.logBytecode ≤ maxLogBytecode ∧
    (∀ b ∈ L.push ++ L.pull ++ L.count, b.logRows ≤ Whir.maxLogStack) ∧
    L.push.length ≤ maxSideBlocks ∧ L.pull.length ≤ maxSideBlocks ∧ L.count.length ≤ maxSideBlocks ∧
    (layout (sidesOf L).2.1).mu = (layout (sidesOf L).1).mu ∧ (layout (sidesOf L).2.2).mu ≤ (layout (sidesOf L).1).mu ∧
    (∀ b ∈ L.push ++ L.pull ++ L.count, b.owner < tableSpans.length) ∧
    (∀ b ∈ L.push ++ L.pull ++ L.count, b.coordinates.length ≤ 2 ^ busBits)

/-- The eight stack arguments' 64 bytes above the return address, which the code reads after its calls. -/
def balanceArgs (m : MachineData) : List (BitVec 64 × Nat) := [(off (rspOf m) 8, 64)]

/-- The sides' block slices, `push`, `pull` and `count` at RSI, RCX and R9, 40 bytes a block, which `leaf::layout` reads. -/
def balanceBlocks (m : MachineData) (a : BalanceArgs) : List (BitVec 64 × Nat) :=
  [(reg m .rsi, 40 * (sidesOf a.L).1.length), (reg m .rcx, 40 * (sidesOf a.L).2.1.length),
    (reg m .r9, 40 * (sidesOf a.L).2.2.length)]

/-- `stack_offsets`' constant pools, tables of `balanceRodata`: the lanes `0, 1, 2, 3` its vector fill starts from
and the steps `4`, `8`, `12`, `16`. `stack_offsets`' contract takes them pairwise apart: `pools_pairwise_apart`. -/
def balancePools : List (Label × List UInt8) :=
  [(".LCPI1167_0", wordsLE [0, 1, 2, 3]), (".LCPI1167_1", wordsLE [4]), (".LCPI1167_2", wordsLE [8]),
    (".LCPI1167_3", wordsLE [12]), (".LCPI1167_4", wordsLE [16])]

/-- **The table blocks are the verifier's** (`busBlocks`, for some log-heights and row counts), and each reads
columns among the `n` given. `buildLayout` gives the first; the prover's 210 columns give the second. -/
def LayoutBuilt (L : LeanVM.Protocol.Verifier.Layout) (n : Nat) : Prop :=
  (∃ heights rows, LeanVM.Protocol.Verifier.busBlocks heights rows = (L.push, L.pull, L.count)) ∧
    ∀ b ∈ L.push ++ L.pull ++ L.count, LeanVM.Protocol.Verifier.globalColumnBases.getD b.owner 0 +
      (LeanVM.Protocol.Verifier.tables.getD b.owner default).width ≤ n

/-- The vtables of the jobs that `prove_balance` and its callees publish, as regions. -/
abbrev balanceVts [Kraken.Labels] : List (BitVec 64 × Nat) :=
  ProverAsm.Statement.vtableRegions
    (ProverAsm.Statement.dispatchVtables (balanceVtables ++ gkrVtables ++ mleEvalVtables ++ fillEqVtables))

/-- **No code writes the jobs' vtables during the call**: off the stack, none of the runtime's or the pool's, apart from
the regions `rw` it writes and from the workers' scratches. A dispatch reads one after the call's allocations. -/
def VtsKept [Kraken.Labels] (σ : RtState) (S : Nat) (pool wp : BitVec 64) (T : Nat) (sc : Scratches)
    (rw : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  RegionsRo σ m S rw balanceVts ∧ ProverAsm.Statement.RodataSafe σ pool wp T m.dmem balanceVts ∧
    ScratchPre T sc balanceVts

/-- `prove_balance`'s entry state, with `S` bytes of stack: the runtime at `σ`, the pool set up with the workers'
scratches `sc` (`PoolReady`), apart from the arguments (`ScratchPre`); the result's 120 bytes at RDI mapped; the inputs
in memory, in the bytes `inputs`, apart from the scratches and the pool's memory, which no write of the call may reach (the inputs' predicates
read only them); the stacked bytecode sixteen slots of `2^logBytecode` words, the first three zero; at least the
framework's five columns, and the table blocks the verifier's on them (`LayoutBuilt`); the `ProverState` at the eighth stack word (`PsPre`); no thread panicked, and the counter
apart from the regions, its constants, the round constants and the scratches (`PanicFree`); its
constants in place (`RodataPre`), `push_terms`' jump table among them (`RelJtAt`); the layout's sizes within the protocol's bounds (`LayoutBounded`); they, the counter, the round constants, the jump table and the `tls_index` none of the runtime's or the pool's
(`RodataSafe`); the vtables of the jobs it and its callees publish (`balanceVtables`, `gkrVtables`, `mleEvalVtables`,
`fillEqVtables`), which no code writes during the call (`VtsKept`),
nor the pool's threads, nor any other data the call only reads (`LateApart`); the direction flag clear and RSP `8` modulo `16` (the System V ABI's entry, which `drain` needs); the thread's `tls_index` of `IN_TASK` (`inTaskTlsIndexLabel`, offset
`0`, local-dynamic) and its `IN_TASK` at `sc.tbs 0` plus `inTaskDtpoffLabel` clear, which `prove_products_with` and
`mle_eval_par` reach through `__tls_get_addr` (producer: `prove_execution`'s entry, OPEN). The regions, the
stack arguments (`balanceArgs`, below the top of the address space), the sides' block slices (`balanceBlocks`) and
`IN_TASK`'s byte are pairwise apart, off the stack and none of the runtime's. What no code writes during the call
(the tables `balanceRodata`, `push_terms`' jump table, the round constants, which `duplex` reads, the `tls_index`) is
off the stack, none of the runtime's and apart from them, but two of these may share bytes (`RegionsRo`, as in
`CommitPre`: the linker merges equal constants, so `.LCPI332_6` and ten other tables are one object; each one's bytes
are still at its label). `stack_offsets`' pools (`balancePools`) are at multiples of 8, which with their words gives
that they are pairwise apart (`pools_pairwise_apart`), as its contract takes them. All of them are apart from the
scratches; the pool's memory and the statics a dispatch keeps apart from the regions, `IN_TASK`'s byte and the stack arguments
(`SharedApart`). The
inputs are a byte predicate, which `SharedApart`'s list of regions cannot take: they are apart from the pool's
memory and from what its threads write by their own clause (`¬ (PoolMem ∨ LateMem)`). -/
def BalancePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (a : BalanceArgs) (m : MachineData) : Prop :=
  let ps := BitVec.ofNat 64 (stackArg m 8)
  let rs := (reg m .rdi, 120) :: a.ps.regions ps
  let ts := (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1) :: ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel]
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧ Mapped m.dmem (reg m .rdi) 120 ∧
    (rspOf m).toNat + 72 ≤ 2 ^ 64 ∧ Mapped m.dmem (off (rspOf m) 8) 64 ∧
    a.InputsAt m m.dmem ∧ (∀ d, (∀ p, a.inputs p → d.get? p = m.dmem.get? p) → a.InputsAt m d) ∧
    LayoutBounded a.L ∧ a.L.bytecode.length = 2 ^ a.L.logBytecode * 2 ^ busBits ∧
    (∀ i < 3 * 2 ^ a.L.logBytecode, a.L.bytecode.getD i 0 = 0) ∧
    (5 ≤ a.cols.length ∧ LayoutBuilt a.L a.cols.length) ∧
    PsPre σ ps a.ps m.dmem ∧ RodataPre S balanceRodata rs m ∧
    VtablesAt m.dmem (balanceVtables ++ gkrVtables ++ mleEvalVtables ++ fillEqVtables) ∧
    (RegionsRo σ m S (balanceArgs m ++ rs ++ balanceBlocks m a ++
        [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)])
        (ProverAsm.Statement.tableRegions balanceRodata ++ [jumpTableRegion pushTermsJT pushTermsArms] ++
          [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)] ++
          ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel]) ∧
      (∀ t ∈ balancePools, (addrOf t.1).toNat % 8 = 0) ∧
      VtsKept σ S pool wp T sc (balanceArgs m ++ rs ++ balanceBlocks m a ++
        [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)]) m ∧
      LateApart σ T sc.tbs (ProverAsm.Statement.tableRegions balanceRodata ++
        [jumpTableRegion pushTermsJT pushTermsArms] ++
        [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)] ++
        ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ balanceVts)) ∧
    ScratchPre T sc (balanceArgs m ++ rs ++ balanceBlocks m a ++ ProverAsm.Statement.tableRegions balanceRodata ++
      [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)] ++
      [jumpTableRegion pushTermsJT pushTermsArms] ++ ts) ∧
    SharedApart σ S pool wp T cell sc (balanceArgs m ++ rs ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)]) m ∧
    PanicFree S (rs ++ ProverAsm.Statement.tableRegions balanceRodata ++
      [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)] ++ sc.regions T) m ∧
    ProverAsm.Statement.RodataSafe σ pool wp T m.dmem (ProverAsm.Statement.tableRegions balanceRodata ++ busShared ++
      [jumpTableRegion pushTermsJT pushTermsArms] ++
      ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel]) ∧
    ProverX64V3Clmul.Shim.RelJtAt m.dmem pushTermsJT pushTermsArms ∧
    Mapped m.dmem (addrOf inTaskTlsIndexLabel) 16 ∧ WordAt m.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 ∧
    WordAt m.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0 ∧
    ∀ p, a.inputs p → ¬ InRegions (balanceArgs m ++ rs ++ ts) p ∧ ¬ σ.own p ∧ ¬ InRegions (sc.regions T) p ∧
      ¬ (PoolMem pool wp T m.dmem p ∨ 2 ≤ T ∧ LateMem σ T sc.tbs p) ∧ ¬ scratchRet m S p ∧ (m.dmem.get? p).isSome

/-- `prove_balance`'s return: the transcript ran the model's `proveBalance` on the layout's blocks with the
specification's leaves, to the `BusProof` the result holds (its moves are `busFast`'s,
`proveBalance_transcript`); the transcript after it (`PsPost`); every live block but the proof's and the scratches'
lines kept; memory changed only in the result, the `ProverState` and its blocks and where code that dispatches may
write; the direction flag clear. -/
def BalancePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (a : BalanceArgs) (m m' : MachineData) : Prop :=
  let ps := BitVec.ofNat 64 (stackArg m 8)
  ∃ σ' bp sp' bytes,
    transcriptRun (proveBalance (sidesOf a.L).1 (sidesOf a.L).2.1 (sidesOf a.L).2.2 a.colsA
      a.L.bytecode.toArray (ownersOfLayout a.L) tableSpans (specLeaves a.L a.colsA)) a.ps.sponge =
        some (bp, sp', bytes) ∧ m'.df = false ∧
    FreesPost rt S σ σ' pool wp cell T sc (InRegions ((reg m .rdi, 120) :: a.ps.regions ps)) a.ps.proofBlock m m' ∧
    PsPost S σ σ' (InRegions (a.ps.proofBlock ++ sc.blocks T)) ps a.ps sp' bytes m m' ∧
    BusProofAt m'.dmem (reg m .rdi) bp

/-- **`prove_balance`'s contract**, on a pool of `T` threads, the dispatcher's block of thread-local storage at
`tb`, `SCRATCH` at its `@DTPOFF` `off`. -/
def BalanceSpec [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) : Prop :=
  ∀ σ T pool wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off → SpecOrStop (Kraken.label! proveBalanceLabel)
    (BalancePre rt S σ T pool wp cell sc a) (BalancePost rt S σ T pool wp cell sc a)

/-- **`prove_balance`'s moves are `busFast`'s**: the model's run on the layout's blocks, with the specification's
leaves, leaves the sponge and appends the bytes that `busFast`'s does. -/
theorem proveBalance_transcript (L : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K))
    (hsize : L.bytecode.length = 2 ^ L.logBytecode * 2 ^ busBits)
    (hzero : ∀ i < 3 * 2 ^ L.logBytecode, L.bytecode.getD i 0 = 0) (sp : Sponge) :
    (transcriptRun (proveBalance (sidesOf L).1 (sidesOf L).2.1 (sidesOf L).2.2 cols L.bytecode.toArray
      (ownersOfLayout L) tableSpans (specLeaves L cols)) sp).map (·.2) =
      (transcriptRun (busFast L cols) sp).map (·.2) := by
  rw [← proveBalance_eq_busFast L cols hsize hzero, transcriptRun_bind]
  simp only [sidesOf, ownersOfLayout]
  cases transcriptRun _ sp <;> simp [transcriptRun]

/-! ## `gkr::coarsen` -/

/-- `coarsen(ones, shift)`'s entry state, with `S` bytes of stack: the runtime at `σ`; the result's 24 bytes at RDI;
the runs `ones` at RSI, RDX (a region only when there is a run: an empty `Vec`'s pointer is dangling); the direction
flag clear (it calls `malloc`). The pinned code has the shift folded in, `1` (it reads no RCX). -/
def CoarsenPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (ones : List (Nat × Nat))
    (m : MachineData) : Prop :=
  m.df = false ∧ RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) 24 ∧ (reg m .rdx).toNat = ones.length ∧
    RangesAt m.dmem (reg m .rsi) ones ∧
    Regions σ m S ((reg m .rdi, 24) :: if ones.length = 0 then [] else [(reg m .rsi, 16 * ones.length)])

/-- `coarsen`'s return: at the result a `Vec<Range<usize>>` of the model's `coarsen` by one level, in a fresh heap
block; the direction flag clear. It gives the runtime nothing (`NoGift`). The live blocks after it: the entry's, and
the result's block first when its capacity is not `0` (as `Allocated` states them). -/
def CoarsenPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (ones : List (Nat × Nat))
    (m m' : MachineData) : Prop :=
  let out := ProverAsm.Model.Gkr.coarsen ones 1
  ∃ σ' p cap, m'.df = false ∧ RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧ NoGift σ σ' m ∧
    KeepsLive σ σ' ∧
    VecAt m'.dmem (reg m .rdi) p out.length ∧ RangesAt m'.dmem p out ∧ UsizeAt m'.dmem (reg m .rdi) cap ∧
    Owned S σ σ' (fun _ ↦ False) m m' p (16 * cap) ∧
    ((cap = 0 ∧ σ'.live = σ.live) ∨
      (cap ≠ 0 ∧ Handed S σ σ' (fun _ ↦ False) m m' p (16 * cap) ∧ σ'.live = (p, 16 * cap) :: σ.live))

/-- **`coarsen`'s contract.** -/
def CoarsenSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ ones, SpecOrStop (Kraken.label! coarsenLabel) (CoarsenPre rt S σ ones) (CoarsenPost rt S σ ones)

/-! ## The theorems -/

/-- The stack each entry point uses, the runtime's callees' budget, and the stack a worker thread gives a job. -/
structure Frames where
  rt : Nat
  /-- The stack a worker thread gives a job: `drain`'s contract holds at every budget from `rt` up to it
  (`RuntimeContracts`' `Sw`). -/
  worker : Nat
  balance : Nat
  coarsen : Nat
  /-- The offset of the dispatcher's `SCRATCH` in its block of thread-local storage (`@DTPOFF`). -/
  scratchOff : Nat

/-- **The x86-64 contracts of the bus balance and its model-shaped callees**, on any host placing the pinned
functions (`placed`) and under the runtime's contracts.

`prove_balance` dispatches on the thread pool (`build_leaves`' job, and its callees'), and each job calls the
runtime from below its own frame (a `drain_into_slots` trampoline calls `__tls_get_addr`), so it takes `drain`'s
contract at every budget from `F.rt` to the workers' `F.worker`, as the end statements' `RuntimeContracts` gives
it. `Contracts` at `F.rt` gives `drain`'s contract at `F.rt` only. -/
structure Theorems (placed : ∀ [Host], Prop) (F : Frames) : Prop where
  balance : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell F.scratchOff →
    (∀ S, F.rt ≤ S → S ≤ F.worker → DrainSpec rt S cell F.scratchOff) →
    BalanceSpec rt F.balance cell tb F.scratchOff
  coarsen : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell F.scratchOff → CoarsenSpec rt F.coarsen

end ProverAsm.Contract.Bus.Balance

end
