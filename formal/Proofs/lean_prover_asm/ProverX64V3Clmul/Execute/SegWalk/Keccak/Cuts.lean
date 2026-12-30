module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.RunIn
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Model
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Mid
public import ProverAsm.Model.Execute.CountBound
public import ProverAsm.Model.Trace.Counts
public import ProverAsm.Model.Execute.EmitM
public import ProverAsm.Model.Segments.SegEmits

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64): the cuts between its pieces

The handler's pieces meet at these cuts; each piece's obligation (`…Spec`) goes from its cut to
the next, to its error exits (`ErrAtExit`) or to a stop entry. `Spec` (`Contract.lean`) follows
from them in the code's order (the assembly, `Proof.lean`).

| piece | from | precondition | to | postcondition | model |
|---|---|---|---|---|---|
| `CellsSpec` | 4689 | `Pre` | 4950 / 9604, 9616 | `CellsDone` | `cellsE` |
| `ReadsSpec` | 4950 | `CellsDone` | 5683 / 9637 | `ReadsDone` | `keccakReadsS` |
| `InputSpec` | 5683 | `ReadsDone` | 5769 / 10485 | `Rounds` of the lanes, pushed | `keccakInputOf` |
| `RoundsSpec` | 5769 | `Rounds` of `a` | 6260 | `Rounds` of `keccakF1600 a` | `keccakF1600` |
| `BaseSpec` | 6260 | `Rounds` of the output | 6768 / 10506 | `BaseDone` | `cellAt fp out` |
| `UnplacedSpec` | 6768 | `BaseDone`, `place = none` | 8143 / 10166 | `RowPre` | `keccakWriteS` (`keccakWriteS_none`) |
| `PlacedSpec` | 6768 | `BaseDone`, `place = some c` | 8143 / 10534, 10562 | `RowPre` | `keccakWriteS` (`keccakWriteS_some`) |
| `RowSpec` | 8143 | `RowPre` | 9534 | `Next` | `row 5` |

The unplaced write's two output halves (`out_odd`, directives 6829 and 7222, both on to the loop
`.LBB520_1188`) and the placed write's residual tests (7518, 7527) are inside their pieces.

Between the pieces before `keccak_steps`' push (`Mid`): the handler's end so far (`OpEnd`); the
machine stepped from the entry (`SegStep`), the rows' tables in place, the machine on its segment
(`SegOn`, `FrameOk`), the rows' blocks apart from it (`Arith.RowsOff`); `keccak_steps` as at the
entry, its block live and apart from the machine's new blocks; the frame's words the pieces read.
From the push on (`MidL`): the step with `keccak_steps`' block among the rows' (`OpStep`, as
`Next`'s) and `keccak_steps` one element longer (`LanesStep`).

The frame's words besides `OpPre`'s and `Frame`'s: the 17 cells (`u32`s at `2240`, `CellsAt`),
the flags' bytes (`FlagsKept`: the op's bytes `1` to `4` at `1312`, its `u32` at `4` shifted by
`8`, `16`, `24` at `1076`, `1080`, `1320`), `out` (`1800`), the reads' limbs (`192`,
`LimbsAt`), the lanes (`848`, `LanesW`). Where a cut's registers carry a value, the cut says so.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (keccakFill keccakWriteE cellAt maxCells keccakOffsets keccakInputOf
  keccakReadsS keccakWriteS cellBumps Fault)
open ProverAsm.Model.Segments (SegMem segCnt)
open ProverAsm.Model.Trace (readCountsN)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff)
open ProverX64V3Clmul.Execute.SegWalk.Loop (LanesStep)

@[expose] public section

/-! ## The frame's words -/

/-- **The 17 cells** at `2240(%rsp)`, a `u32` each. -/
def CellsAt (c : OpCtx) (d : DataMem) (cells : List Nat) : Prop :=
  cells.length = 17 ∧
    ∀ i (hi : i < cells.length), WordAt d (c.R + BitVec.ofNat 64 (2240 + 4 * i)) 4 cells[i]

/-- **The flags' bytes and `out`** as the handler keeps them from the reads on, for `keccak_input`'s
flags word (directives 5684 to 5692) and the base: the op's bytes `1` to `4` (the flags' `0` to
`3`) at `1312`, its `u32` at `4` shifted by `8` at `1076` and by `16` at `1080` (the flags' bytes
`4`, `5`), by `24` at `1320` (the flags' byte `6`), `out` at `1800`. -/
structure FlagsKept (c : OpCtx) (out : Nat) (d : DataMem) : Prop where
  w1312 : WordAt d (c.R + 1312#64) 8 (opWord c 1 4)
  w1076 : WordAt d (c.R + 1076#64) 4 (opWord c 4 4 / 2 ^ 8)
  w1080 : WordAt d (c.R + 1080#64) 4 (opWord c 4 4 / 2 ^ 16)
  w1320 : WordAt d (c.R + 1320#64) 8 (opWord c 4 4 / 2 ^ 24)
  outW : WordAt d (c.R + 1800#64) 8 out

/-- **The row's 30 counts** at `2112(%rsp)`, a `u32` each: `cs`', zero past them. -/
def CntsW (c : OpCtx) (d : DataMem) (cs : List Nat) : Prop :=
  ∀ i < 30, WordAt d (c.R + BitVec.ofNat 64 (2112 + 4 * i)) 4 (cs.getD i 0)

/-- **What the row takes from the reads** on (`w`): their 17 counts, the fill (`1792`). -/
structure RowW (c : OpCtx) (d : DataMem) (w : List Nat × UInt64) : Prop where
  len : w.1.length = 17
  cnts : CntsW c d w.1
  fill : WordAt d (c.R + 1792#64) 8 w.2.toNat

/-- **What the row holds besides the pc, `fp` and the bytecode count**: the counts, the input's
fill, the placed write's fills. -/
structure RowV where
  cs : List Nat
  fill : UInt64
  pl : Vector UInt64 4

/-- **The row's words** `v` in the frame: the counts at `2112`, the fill at `1792`, the placed
write's fills at `2080`. -/
structure RowP (c : OpCtx) (d : DataMem) (v : RowV) : Prop where
  cnts : CntsW c d v.cs
  fillW : WordAt d (c.R + 1792#64) 8 v.fill.toNat
  placedW : ∀ i (hi : i < 4), WordAt d (c.R + BitVec.ofNat 64 (2080 + 8 * i)) 8 v.pl[i].toNat

/-- **The fields of `KECCAK`'s row** (`WalkMem.rowFields`): the placed write's fills, the 30 counts,
the input's fill, the pc, `fp`, the bytecode count `br`. -/
def kFields (pc fp br : Nat) (v : RowV) : List (Nat × Nat × Nat) :=
  (List.range 4).map (fun i ↦ (8 * i, 8, (v.pl[i]!).toNat)) ++
    (List.range 30).map (fun i ↦ (32 + 4 * i, 4, v.cs.getD i 0)) ++
    [(152, 8, v.fill.toNat), (160, 4, pc), (164, 4, fp), (168, 4, br)]

/-- **25 lanes `a`** at `848(%rsp)`, a `u64` each. -/
def LanesW (c : OpCtx) (d : DataMem) (a : KeccakState) : Prop :=
  ∀ i (hi : i < 25), WordAt d (c.R + BitVec.ofNat 64 (848 + 8 * i)) 8 a[i].toNat

/-- **What the pieces know of the model at the entry**: the rows' counts and the next pc `u32`s,
each cell's count with room for a step's bumps (`OpModel`'s), the own cells in the pages. -/
structure Side (c : OpCtx) : Prop where
  rows : ∀ t, c.s.seg.rows t < 2 ^ 32
  room : ProverX64V3Clmul.Execute.SegWalk.CountsFit cellBumps c.s
  pcNext : c.pc + 1 < 2 ^ 32
  /-- The segment's own cells lie in the pages (`Loop.OpPre.ownPaged`): an own cell's page bounds
  check (`.LBB520_898`, 9665) is dead. -/
  ownPaged : ∀ t, segOwn c.s.seg t = true → t < pageCells * c.n
  /-- The bytecode count the row takes. -/
  cntLt : c.cnt < 2 ^ 32

/-! ## Between the pieces -/

/-- **Between the pieces before `keccak_steps`' push**, at `m`, the machine at `s`. -/
structure Mid [Kraken.Labels] (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (s : SegMem GPow)
    (m : MachineData) : Prop extends OpEnd c (fw c) m where
  step : ∃ σ' h' tb', SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      σ' h' s tb' c.m0 m ∧ RowsAt σ' m.dmem c.R s.seg c.rs ∧
    SegOn c.rt (c.S + 8) σ' c.sa h' s c.pg c.pgt c.ga c.n c.gh tb' m ∧
    FrameOk σ' m.dmem c.R c.sa h' s c.pg c.pgt c.ga c.n c.gh tb' ∧
    (∀ l ∈ lookupLabels, OffTable tb' [(addrOf l, 16)]) ∧ RowsOff c h' s tb' ∧
    BlocksLive σ' m.dmem (hk.block lanesBytes) ∧
    ∀ b ∈ hk.block lanesBytes, ∀ r ∈ h'.blocks ++ tableNew c.tb tb', Apart b.1 b.2 r.1 r.2
  /-- The handler's entry, for chaining a piece's step (`SegStep.trans`). -/
  entry : rspOf c.m0 = c.R ∧ LiveApart c.σ c.m0.dmem ∧ BlocksLive c.σ c.m0.dmem c.h.blocks
  own : s.seg.own = c.s.seg.own
  /-- The segment's ranges are the entry's, so its reads are (`KOn.later`). -/
  ranges : SegMem.SameRanges c.s s
  rowsEq : s.seg.rows = c.s.seg.rows
  align : c.R.toNat % 16 = 0
  segW : WordAt m.dmem c.R 8 c.sa.toNat
  /-- `fp`'s word at `64` (`HintLocals.fpW`), which the base reads (6260); inside `fwOffs`'
  `(48, 24)` (the unplaced write stores there), so each piece before the base keeps it. -/
  fpW : WordAt m.dmem (c.R + 64#64) 8 c.fp
  /-- `keccak_steps` as at the entry: its 24 bytes and its block. -/
  lanes : ∀ p, InRange la 24 p ∨ InRegions (hk.block lanesBytes) p →
    m.dmem.get? p = c.m0.dmem.get? p

/-- **Between the pieces after `keccak_steps`' push of `lanes`**, at `m`, the machine at `s`:
`keccak_steps` (`hk` at the entry) now `hk'`, its block among the run's. -/
structure MidL [Kraken.Labels] (c : OpCtx) (la : BitVec 64) (hk : VecHdr)
    (ks : Array KeccakState) (lanes : KeccakState) (s : SegMem GPow) (m : MachineData) : Prop
    extends OpEnd c (fw c) m where
  step : ∃ σ' h' tb' hk', OpStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb
      (fun p ↦ c.W p ∨ InRange la 24 p) (rowBlocks c.rs ++ hk.block lanesBytes) σ' h' s tb'
      (rowBlocks c.rs ++ hk'.block lanesBytes) c.m0 m ∧ RowsAt σ' m.dmem c.R s.seg c.rs ∧
    SegOn c.rt (c.S + 8) σ' c.sa h' s c.pg c.pgt c.ga c.n c.gh tb' m ∧
    FrameOk σ' m.dmem c.R c.sa h' s c.pg c.pgt c.ga c.n c.gh tb' ∧
    (∀ l ∈ lookupLabels, OffTable tb' [(addrOf l, 16)]) ∧ RowsOff c h' s tb' ∧
    LanesStep c.m0.dmem m.dmem la hk hk' ks (ks.push lanes) ∧
    BlocksLive σ' m.dmem (hk'.block lanesBytes) ∧
    (∀ b ∈ hk'.block lanesBytes, ∀ r ∈ rowBlocks c.rs, Apart b.1 b.2 r.1 r.2) ∧
    (∀ b ∈ (la, 24) :: hk'.block lanesBytes,
      Apart b.1 b.2 (frameReg c.R).1 (frameReg c.R).2 ∧
      Apart b.1 b.2 (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 16) ∧
      (∀ r ∈ segRegions c.sa c.ga c.pgt c.n c.pg h' c.gh s.mem.g, Apart b.1 b.2 r.1 r.2) ∧
      ∀ e ∈ emptyCtrls h', Apart b.1 b.2 e 16) ∧
    OffTable tb' ((la, 24) :: hk'.block lanesBytes) ∧ NotOwned σ' [(la, 24)]
  entry : rspOf c.m0 = c.R ∧ LiveApart c.σ c.m0.dmem ∧ BlocksLive c.σ c.m0.dmem c.h.blocks
  own : s.seg.own = c.s.seg.own
  ranges : SegMem.SameRanges c.s s
  /-- The entry's own cells lie in the pages (`Side.ownPaged`). -/
  ownPaged : ∀ t, c.s.own t = true → t < pageCells * c.n
  rowsEq : s.seg.rows = c.s.seg.rows
  align : c.R.toNat % 16 = 0
  segW : WordAt m.dmem c.R 8 c.sa.toNat
  /-- The rows' bytes are the entry's (they are among the run's own blocks). -/
  rowsKept : ∀ p, InRegions (rowBlocks c.rs) p → m.dmem.get? p = c.m0.dmem.get? p

/-! ## The cuts -/

/-- **After the cells** (directive 4950, `.LBB520_887`), the machine as at the entry: the cells at
`2240`; R13 the op's bytes `1` to `4`, RBP its `u32` at `4` shifted by `8` (stored at 4951, 4952),
the shifts by `16` and `24` at `1080` and `1320`, `out` at `1800`. -/
structure CellsDone [Kraken.Labels] (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (out : Nat)
    (cells : List Nat) (m : MachineData) : Prop extends Mid c la hk c.s m where
  cellsW : CellsAt c m.dmem cells
  r13 : (reg m .r13).toNat = opWord c 1 4
  rbp : (reg m .rbp).toNat = opWord c 4 4 / 2 ^ 8
  w1080 : WordAt m.dmem (c.R + 1080#64) 4 (opWord c 4 4 / 2 ^ 16)
  w1320 : WordAt m.dmem (c.R + 1320#64) 8 (opWord c 4 4 / 2 ^ 24)
  outW : WordAt m.dmem (c.R + 1800#64) 8 out
  /-- The entry zeroes the row's counts. -/
  cnts : CntsW c m.dmem []

/-- **After the reads** (directive 5683, `.LBB520_910`), the machine at `s`: the reads' two low
limbs at `192` (`keccak_input`'s argument), the flags' bytes and `out` (`FlagsKept`). -/
structure ReadsDone [Kraken.Labels] (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (out : Nat)
    (reads : List (K × K)) (cs : List Nat) (s : SegMem GPow) (m : MachineData) : Prop
    extends Mid c la hk s m where
  len : reads.length = 17
  cntsLen : cs.length = 17
  /-- The reads' counts, for the row. -/
  cnts : CntsW c m.dmem cs
  limbs : LimbsAt m.dmem (c.R + 192#64) reads
  flagsW : FlagsKept c out m.dmem
  /-- Room for the write's counts: each cell's count one below `2^32` (the written cells are
  distinct), and the bumps' `u8` room for the write's 13 at most. -/
  fit : ProverX64V3Clmul.Execute.SegWalk.CountsFit 1 s
  nbump : s.seg.nbump + 13 < 2 ^ 8

/-- **Around the rounds** (directive 5769 with `a` the input's lanes, 6260 with `a` their
`keccak_f`), the machine at `s`, `lanes` pushed on `keccak_steps`: `a` at `848`, the flags' bytes
and `out`, the row's words `w`. -/
structure Rounds [Kraken.Labels] (c : OpCtx) (la : BitVec 64) (hk : VecHdr)
    (ks : Array KeccakState) (lanes : KeccakState) (out : Nat) (w : List Nat × UInt64)
    (s : SegMem GPow) (a : KeccakState) (m : MachineData) : Prop extends MidL c la hk ks lanes s m where
  lanesW : LanesW c m.dmem a
  /-- `fp`'s word at `64`, as `Mid.fpW`, to the base. -/
  fpW : WordAt m.dmem (c.R + 64#64) 8 c.fp
  flagsW : FlagsKept c out m.dmem
  /-- Room for the write's counts, as `ReadsDone.fit`, `ReadsDone.nbump`. -/
  fit : ProverX64V3Clmul.Execute.SegWalk.CountsFit 1 s
  nbump : s.seg.nbump + 13 < 2 ^ 8
  rowW : RowW c m.dmem w

/-- **After the base** (directive 6768, `.LBB520_1096`), `base` the output's base cell in range:
the rounds' end with the output; RCX `base`, below `MAX_CELLS` (the writes keep it as a `u32`,
directives 6769 and 7313). -/
structure BaseDone [Kraken.Labels] (c : OpCtx) (la : BitVec 64) (hk : VecHdr)
    (ks : Array KeccakState) (lanes : KeccakState) (out : Nat) (w : List Nat × UInt64)
    (s : SegMem GPow) (base : Nat) (m : MachineData) : Prop
    extends Rounds c la hk ks lanes out w s (keccakF1600 lanes) m where
  rcx : (reg m .rcx).toNat = base
  baseLt : base < maxCells

/-- **At the row** (directive 8143, `.LBB520_1370`), after the write, the machine at `s`: RBX the
segment; the row's words `v`. -/
structure RowPre [Kraken.Labels] (c : OpCtx) (la : BitVec 64) (hk : VecHdr)
    (ks : Array KeccakState) (lanes : KeccakState) (v : RowV) (s : SegMem GPow)
    (m : MachineData) : Prop
    extends MidL c la hk ks lanes s m where
  rbx : reg m .rbx = c.sa
  rowP : RowP c m.dmem v

/-! ## The pieces' obligations -/

section
variable [Host]

/-- **At one of the error exits `exits`** with the fault `f`: `ErrOut` there. -/
def ErrAtExit (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState)
    (exits : List Nat) (f : Fault) (st : MachineState) : Prop :=
  ∃ e ∈ exits, st.pc = Host.addrOf (k + e) ∧ ErrOut c (fw c) la hk ks (faultTag f) e st.data

/-- **The cells** (4689 to 4950): the 17 cells, or past `MAX_CELLS` at the first `at` (9604) or
the second (9616). -/
def CellsSpec (ρ : RunCfg) (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState) :
    Prop :=
  ∀ mo tail b8 cap out x flags, Pre c mo tail b8 cap out x flags la hk ks →
    Eventually ρ.tr
      (fun st ↦
        (st.pc = Host.addrOf (k + 4950) ∧ ∃ cells,
          cellsE c.fp (keccakOffsets mo tail b8 cap out x) = .ok cells ∧
          CellsDone c la hk out cells st.data) ∨
        (∃ f, cellsE c.fp (keccakOffsets mo tail b8 cap out x) = .error f ∧
          ErrAtExit k c la hk ks [9604, 9616] f st) ∨ ρ.Stp st)
      ⟨c.m0, Host.addrOf (k + entry)⟩

/-- **The reads** (4950 to 5683): `Segment::read` of each cell, or a top limb not zero
(`KeccakInput`, 9637). -/
def ReadsSpec (ρ : RunCfg) (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState) :
    Prop :=
  ∀ mo tail b8 cap out x flags cells m, Pre c mo tail b8 cap out x flags la hk ks → Side c →
    cellsE c.fp (keccakOffsets mo tail b8 cap out x) = .ok cells →
    CellsDone c la hk out cells m → Room ρ c.s 1 18 →
    Eventually ρ.tr
      (fun st ↦
        (st.pc = Host.addrOf (k + 5683) ∧ ∃ reads s,
          keccakReadsS cells c.s = .ok (reads, s) ∧
          ReadsDone c la hk out reads (readCountsN cells (segCnt c.s)) s st.data) ∨
        (∃ f, keccakReadsS cells c.s = .error f ∧ ErrAtExit k c la hk ks [9637] f st) ∨
        ρ.Stp st)
      ⟨m, Host.addrOf (k + 4950)⟩

/-- **The input** (5683 to 5769): `keccak_input`, its lanes pushed on `keccak_steps` and copied to
`848`; or `None` (`{closure#20}`'s `KeccakInput`, 10485). -/
def InputSpec (ρ : RunCfg) (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState) :
    Prop :=
  ∀ mo tail b8 cap out x flags reads cs s m, Pre c mo tail b8 cap out x flags la hk ks → Side c →
    ReadsDone c la hk out reads cs s m → Room ρ s 1 1 →
    Eventually ρ.tr
      (fun st ↦
        (st.pc = Host.addrOf (k + 5769) ∧ ∃ lanes, keccakInputOf flags reads = some lanes ∧
          Rounds c la hk ks lanes out (cs, (keccakFill flags reads).lane) s lanes st.data) ∨
        (keccakInputOf flags reads = none ∧ ErrAtExit k c la hk ks [10485] .keccakInput st) ∨
        ρ.Stp st)
      ⟨m, Host.addrOf (k + 5683)⟩

/-- **The rounds** (5769 to 6260): `keccak_f` of the lanes at `848`, in place. -/
def RoundsSpec (ρ : RunCfg) (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState) :
    Prop :=
  ∀ mo tail b8 cap out x flags lanes w s m, Pre c mo tail b8 cap out x flags la hk ks →
    Rounds c la hk ks lanes out w s lanes m →
    Eventually ρ.tr
      (fun st ↦ st.pc = Host.addrOf (k + 6260) ∧
        Rounds c la hk ks lanes out w s (keccakF1600 lanes) st.data)
      ⟨m, Host.addrOf (k + 5769)⟩

/-- **The base** (6260 to 6768): `fp + out` in range, or `OutOfMemory` (10506). -/
def BaseSpec (ρ : RunCfg) (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState) :
    Prop :=
  ∀ mo tail b8 cap out x flags lanes w s m, Pre c mo tail b8 cap out x flags la hk ks → Side c →
    Rounds c la hk ks lanes out w s (keccakF1600 lanes) m → Room ρ s 1 1 →
    Eventually ρ.tr
      (fun st ↦
        (st.pc = Host.addrOf (k + 6768) ∧ ∃ base, cellAt c.fp out = .ok base ∧
          BaseDone c la hk ks lanes out w s base st.data) ∨
        (∃ f, cellAt c.fp out = .error f ∧ ErrAtExit k c la hk ks [10506] f st) ∨ ρ.Stp st)
      ⟨m, Host.addrOf (k + 6260)⟩

/-- The cells a write writes. -/
def outsOf (base : Nat) (flags : KeccakFlags) : List Nat :=
  (List.range flags.written).map (base + ·)

/-- **A write** from 6768 to the row (8143), its error exits `exits`, for the flags `flags` with
`place` (`none` the unplaced, `some _` the placed): `keccakWriteS` of the output at the base, with the
placed fills its row holds (`keccakWriteE`); the row's counts the reads' then the written cells'. -/
def WriteSpec (ρ : RunCfg) (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState)
    (place : Bool) (exits : List Nat) : Prop :=
  ∀ mo tail b8 cap out x flags lanes w s base m, flags.place.isSome = place →
    Pre c mo tail b8 cap out x flags la hk ks → Side c →
    BaseDone c la hk ks lanes out w s base m → Room ρ s 4 14 →
    Eventually ρ.tr
      (fun st ↦
        (st.pc = Host.addrOf (k + 8143) ∧ ∃ pl s',
          keccakWriteE base flags (keccakF1600 lanes) s = .ok (pl, s') ∧
          RowPre c la hk ks lanes ⟨w.1 ++ readCountsN (outsOf base flags) (segCnt s), w.2, pl⟩
            s' st.data) ∨
        (∃ f, keccakWriteS base flags (keccakF1600 lanes) s = .error f ∧
          ErrAtExit k c la hk ks exits f st) ∨ ρ.Stp st)
      ⟨m, Host.addrOf (k + 6768)⟩

/-- **The unplaced write** (`put_counted` of each output cell; an output cell past `MAX_CELLS`,
10166). -/
abbrev UnplacedSpec (ρ : RunCfg) (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr)
    (ks : Array KeccakState) : Prop :=
  WriteSpec ρ k c la hk ks false [10166]

/-- **The placed write** (the cells' `Vec<u32>`, their prior words, `place_value`, `put_counted`
of each, the frees; the cells' `Err`, 10534, or 10562 after freeing their block). -/
abbrev PlacedSpec (ρ : RunCfg) (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr)
    (ks : Array KeccakState) : Prop :=
  WriteSpec ρ k c la hk ks true [10534, 10562]

/-- **The row** (8143 to 9534): `Machine::row(5)`, the `Krow` pushed to table `5`, its
fields the row's words `v` (`kFields`), the pc advanced. -/
def RowSpec (ρ : RunCfg) (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState) :
    Prop :=
  ∀ mo tail b8 cap out x flags lanes v s m, Pre c mo tail b8 cap out x flags la hk ks → Side c →
    RowPre c la hk ks lanes v s m → Room ρ s 1 1 →
    Eventually ρ.tr
      (fun st ↦ (st.pc = Host.addrOf (k + 9534) ∧
          Next c (fw c) la hk ks (ks.push lanes) (s.row 5) (c.pc + 1) c.fp
            (kFields c.pc c.fp c.cnt v) st.data) ∨
        ρ.Stp st)
      ⟨m, Host.addrOf (k + 8143)⟩

end

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak
