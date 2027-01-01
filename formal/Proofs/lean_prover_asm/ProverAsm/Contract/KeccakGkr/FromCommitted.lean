module

public import ProverAsm.Model.KeccakGkr.Witness.Model
public import ProverAsm.Model.KeccakGkr.Open.Commit
public import Bridge.ProverAsm.Statement.Build.X64
public import Bridge.ProverAsm.Statement.Keccak.Contracts
public import ProverX64V3Clmul.KeccakGkr.Prove.Contract

/-!
# `keccak_gkr::witness::Witness::from_committed`, x86-64 `x86v3clmul`

`Witness::from_committed(shape, instances, committed)` (`crates/prover/keccak_gkr/src/witness.rs:437`),
called by `cpu::prove_execution` at assembly line 106709 (`Witness::from_committed` of the `KECCAK`
reduction's shape, its step count and `q_keccak`'s window of the stacked witness). It rebuilds, block by
block of `512` instances, the sliced input state and the state each of the `24` rounds applies `chi` to,
into one extent (`Extent::new(0, written)`, `written = ⌈instances / 512⌉`), by a `parallel::for_each`
over the blocks (inlined: the pool's dispatch, or a direct call of the trampoline with fewer than two
blocks or threads); then the padding block, if blocks follow, into a one-block extent
(`Witness::padding`: `block_lanes_into(depth, &[], Some(slot))`, its lanes freed).

- **Arguments** (System V): RDI the result (`Witness`, 88 bytes); RSI `shape.n_log`; RDX `shape.depth`;
  RCX `instances`; R8, R9 the committed column (`&[F64]`, pointer and length).
- **Precondition** (`FromCommittedPre`): what the Rust's `assert!` checks (`instances ≤ n`,
  `committed.len() ≥ 25 n`), what `Shape::new` guarantees (`Shape.Valid`), and the extent's byte size
  below `2^63` (`Extent::new`'s `checked_mul` and `Vec`'s `isize::MAX` bound): with them no panic of the
  function's own code is reachable (decision 14 (c)): `Extent::slot`'s `assert!`, `from_extents`'
  three `assert!`s, `capacity_overflow`, the `expect` of `Extent::new`. The dispatch's own panics
  (nested `for_each`, a poisoned lock, a pool of no worker) are ruled out by `PoolReady` and
  `IN_TASK` clear. The remaining stops are allocation failures (`malloc`, `calloc` null).
- **Postcondition** (`FromCommittedPost`): the result holds the model's witness
  `Witness.fromCommitted shape instances (colBuf col) 0` (lane B's `WitnessMAt`), its extents' buffers and the
  `Vec<Extent>`'s buffer fresh heap blocks; the slots' `Vec` and the padding's lanes freed; memory changed
  only in the result and what code that dispatches may write (`DispatchPost`); the hole kept
  (`HoleKept`, decision 11: the function allocates).

The result's layout is `Witness::prove`'s (`ProverX64V3Clmul.KeccakGkr.Prove.WitnessMAt`), its bytes
`resultBytes`. The model's `fresh` is `fun _ ↦ 0`: `from_committed` writes every word of both extents (every block of
every round), so the model's words do not depend on it (a proof obligation, not a hypothesis).
-/

@[expose] public section

namespace ProverAsm.Contract.KeccakGkr

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Statement (TablesAt tableRegions vtableRegions dispatchVtables RodataSafe tlsIndexRegions)
open LeanVM.Protocol.KeccakHash (wordBytes)
open ProverAsm.Model.KeccakGkr.Witness

/-! ## Symbols and read-only data -/

/-- `<keccak_gkr::witness::Witness>::from_committed`. -/
def fromCommittedLabel : Label :=
  "_RNvMs1_NtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witnessNtB5_7Witness14from_committed"

/-- The vtable of `from_committed`'s `for_each` job (`.data.rel.ro`, assembly line 447793), whose `call`
slot holds the trampoline. -/
def fromCommittedVtableLabel : Label := ".Lanon.1c3fde9392cb6b7d548c96c127253740.19"

/-- The job's vtable with its trampoline. -/
def fromCommittedVtables : List (Label × Label) :=
  [(fromCommittedVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCNvMs1_NtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witnessNtBI_7Witness14from_committeds_0E0BK_")]

/-- `from_committed`'s own constants (assembly lines 41240 to 41256), the slots' vector loop: the lane
indices `[0, 1, 2, 3]` (`vmovdqa`, 32-byte aligned) and the words `102400`, `409600`, `819200`, `1228800`,
`16` (`vpbroadcastq`). -/
def fromCommittedPools : List (Label × List UInt8) :=
  [(".LCPI205_0", [0, 1, 2, 3].flatMap wordBytes), (".LCPI205_1", wordBytes 102400),
    (".LCPI205_2", wordBytes 409600), (".LCPI205_3", wordBytes 819200), (".LCPI205_4", wordBytes 1228800),
    (".LCPI205_5", wordBytes 16)]

/-- The trampoline's (`.LCPI206_*`) and its `lanes` closure's (`.LCPI211_*`) transpose constants. -/
def fcRodata : List (Label × List UInt8) :=
  [(".LCPI206_4", transposeMask), (".LCPI206_1", swapMask1), (".LCPI206_2", swapMask2),
    (".LCPI206_3", swapMask3), (".LCPI206_5", swapMask8)] ++
  [(".LCPI211_1", swapMask1), (".LCPI211_2", swapMask2), (".LCPI211_3", swapMask3), (".LCPI211_4", swapMask8)]

/-- The two constants of the function and of the trampoline that the code loads with `vmovdqa`, with the alignment that the pinned
assembly's `.p2align` gives them. `tableAlign` does not name them. The loaded image supplies them. -/
def fcAligns : List (Label × Nat) := [(".LCPI205_0", 32), (".LCPI206_4", 32)]

/-- Everything `from_committed` and its callees read of the read-only data: its constants, the
trampoline's and its closure's, `block_lanes_into`'s and its closure's (`blockLanesTables`), `linear`'s
`PI` and `RHO` and the round constants. -/
def fromCommittedTables : List (Label × List UInt8) :=
  fromCommittedPools ++ fcRodata ++ blockLanesTables ++ ProverAsm.Statement.Keccak.linearTables ++
    ProverAsm.Statement.Keccak.keccakFTables

/-! ## The witness in memory

`Witness` at `a` is lane B's `WitnessMAt` (`ProverX64V3Clmul/KeccakGkr/Prove/Contract.lean`,
`cody/prover-fv/b-int8-gkrfix` d1a9ffb223), which `Witness::prove`'s precondition reads: one predicate for
the layout, stated here with `R` the bytes the result's layout occupies. -/

/-- The bytes of `from_committed`'s result: the `Witness`'s 88 at `a`, the `Vec<Extent>`'s buffer (one
`Extent`, 40 bytes at `vp`), the extent's words (`2560000 · written` bytes at `ext`) and, with blocks after the
inputs, the padding's (`2560000` bytes at `pad`). -/
def resultBytes (a vp ext pad : BitVec 64) (written : Nat) (padded : Bool) (p : BitVec 64) : Prop :=
  InRange a 88 p ∨ InRange vp 40 p ∨ InRange ext (2560000 * written) p ∨
    (padded = true ∧ InRange pad 2560000 p)

/-! ## The contract -/

/-- `written`: the blocks holding an input, `⌈instances / 512⌉`. -/
def writtenOf (instances : Nat) : Nat := (instances + 511) / 512

/-- The regions of the arguments: the result's 88 bytes and the committed column. -/
def fromCommittedRegions (m : MachineData) (col : Array K) : List (BitVec 64 × Nat) :=
  [(reg m .rdi, 88), (reg m .r8, 8 * col.size)]

/-- `from_committed`'s entry state, with `S` bytes of stack, the direction flag clear, RSP `8` modulo `16`:
the runtime at `σ`, the pool set up with the workers' scratches `sc` (`PoolReady`); the shape `sh` in RSI,
RDX, valid (`Shape::new`'s: `9 ≤ n_log`, `depth` dividing `24`); `instances ≤ 2^n_log` in RCX; the committed
column `col` at R8, R9, at least `25 · 2^n_log` words (the Rust's `assert!`); the extent's `2560000` bytes a
block below `2^63` (`Extent::new`); the result's 88 bytes mapped; the read-only data (`fromCommittedTables`),
the round constants, the job's vtable; the `tls_index` at `inTaskTlsIndexLabel` (offset `0`) and `IN_TASK`
at `sc.tbs 0 + addrOf inTaskDtpoffLabel` clear (`for_each` panics when it is set). The arguments, `IN_TASK`'s
byte, the tables, the vtable and the `tls_index` off the stack, none of the runtime's, and apart, but two of
those that no code writes (the tables, the vtable, the `tls_index`) may share bytes (`RegionsRo`: the linker
merges equal constants, as `.LCPI206_4`, `.LCPI207_4` and `.LCPI209_4`, and the swap masks; each still holds
its bytes at its label); none of them a scratch's (`ScratchPre`); the panic counter apart (`PanicFree`); the
read-only data none of the runtime's or the pool's (`RodataSafe`); the pool's memory and the statics a
dispatch reads apart from what the call writes (`SharedApart`), but what no code writes (the tables, the vtable, the
`tls_index`, `ro`) may share bytes with what a worker's start only reads (`ThreadRo`), as in `OodPre`: the linker can
make one `tls_index` for the module; the workers' scratches off the stack, as `InlineDispatchPre` asks
for a dispatch inlined in the function's code; no byte of the hole data memory (`HoleUnmapped`), which a dispatch of claims that
allocate asks. -/
def FromCommittedPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (sh : Shape) (instances : Nat) (col : Array K)
    (m : MachineData) : Prop :=
  let rs := fromCommittedRegions m col ++ tableRegions fromCommittedTables ++
    vtableRegions (dispatchVtables fromCommittedVtables) ++
    [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]
  let rw := fromCommittedRegions m col ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)]
  let ro := tableRegions fromCommittedTables ++ vtableRegions (dispatchVtables fromCommittedVtables) ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel]
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧
    (reg m .rsi).toNat = sh.nLog ∧ (reg m .rdx).toNat = sh.depth ∧ sh.Valid ∧
    (reg m .rcx).toNat = instances ∧ instances ≤ sh.n ∧
    (reg m .r9).toNat = col.size ∧ KsAt m.dmem (reg m .r8) col.toList ∧ 25 * sh.n ≤ col.size ∧
    2560000 * writtenOf instances < 2 ^ 63 ∧
    Mapped m.dmem (reg m .rdi) 88 ∧ TablesAt m S fromCommittedTables ∧
    (∀ a ∈ fcAligns, (addrOf a.1).toNat % a.2 = 0) ∧
    VtablesAt m.dmem fromCommittedVtables ∧ ProverAsm.Statement.TranscriptTier.RcAt m.dmem ∧
    Mapped m.dmem (addrOf inTaskTlsIndexLabel) 16 ∧ WordAt m.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 ∧
    WordAt m.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0 ∧
    RegionsRo σ m S rw ro ∧ ScratchPre T sc rs ∧ PanicFree S (rs ++ sc.regions T) m ∧
    RodataSafe σ pool wp T m.dmem (tableRegions fromCommittedTables ++
      vtableRegions (dispatchVtables fromCommittedVtables) ++
      [(ProverAsm.Statement.TranscriptTier.panicCountAddr, 8), (ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)] ++
      tlsIndexRegions [addrOf inTaskTlsIndexLabel]) ∧
    SharedApart σ S pool wp T cell sc rs m ro ∧ (∀ p, InRegions (sc.regions T) p → ¬ scratchRet m S p) ∧
    HoleUnmapped m.dmem

/-- The heap blocks of the result: the `Vec<Extent>`'s buffer, the extent's when `written > 0`, the padding's when `padded`. -/
def resultBlocks (vp ext pad : BitVec 64) (written : Nat) (padded : Bool) : List (BitVec 64 × Nat) :=
  (vp, 40) :: ((if 0 < written then [(ext, 2560000 * written)] else []) ++ if padded then [(pad, 2560000)] else [])

/-- `from_committed`'s return: at the result the model's witness of the first `instances` instances rebuilt
from `col` (`fromCommitted`, its extent's and padding's words all written, so at `fresh = 0`); the
`Vec<Extent>`'s buffer (`40` bytes, capacity `1`), the extent's (`2560000 · written` bytes, when `written > 0`)
and the padding's (`2560000` bytes, when blocks follow) fresh heap blocks (`FreshD`: they are allocated after
a dispatch); memory changed only in the result's bytes (`resultBytes`: the slot and these blocks) and what code that
dispatches may write, the pool ready for the next dispatch (`DispatchPostAt`, no block freed that was live at the entry);
the hole kept; no other new live block than these and the workers' lines (`NewLiveIn`). -/
def FromCommittedPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (sh : Shape) (instances : Nat) (col : Array K)
    (m m' : MachineData) : Prop :=
  let W := fromCommitted sh instances (ProverAsm.Model.KeccakGkr.Witness.colBuf col) fun _ ↦ 0
  let written := writtenOf instances
  ∃ σ' lines' vp ext pad,
    DispatchPostAt rt S σ σ' pool wp cell T sc (resultBytes (reg m .rdi) vp ext pad written W.padding.isSome) m.dmem lines' m m' ∧
    HoleKept m m' ∧ NewLiveIn σ σ' T sc.lines lines' (resultBlocks vp ext pad written W.padding.isSome) ∧
    ProverX64V3Clmul.KeccakGkr.Prove.WitnessMAt
      (resultBytes (reg m .rdi) vp ext pad written W.padding.isSome) m'.dmem (reg m .rdi) W ∧
    FreshD S σ σ' T sc.lines m m' vp 40 ∧
    (0 < written → FreshD S σ σ' T sc.lines m m' ext (2560000 * written)) ∧
    (W.padding.isSome → FreshD S σ σ' T sc.lines m m' pad 2560000)

/-- **`Witness::from_committed`'s contract**, on a pool of `T` threads whose dispatcher's `WORKER_ID` is at
`cell`, its block of thread-local storage at `tb` and `SCRATCH` at its `@DTPOFF` `off`. -/
def FromCommittedSpec [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) : Prop :=
  ∀ σ T pool wp (sc : Scratches) sh instances col, sc.tbs 0 = tb → sc.off = off →
    SpecOrStop (Kraken.label! fromCommittedLabel) (FromCommittedPre rt S σ T pool wp cell sc sh instances col)
      (FromCommittedPost rt S σ T pool wp cell sc sh instances col)


end ProverAsm.Contract.KeccakGkr

end
