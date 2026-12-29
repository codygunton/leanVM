module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.State
public import ProverX64V3Clmul.Execute.WalkMem.Fields
public import ProverX64V3Clmul.Execute.WalkMem.Rows
public import ProverX64V3Clmul.Execute.WalkMem.KeccakData
public import ProverX64V3Clmul.Execute.SegWalk.OpTrans
public import ProverAsm.Model.Execute.Machine
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Runtime.Ghost.Cfg

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64): its contract

`Op::Keccak { m, tail, b8, cap, out, x, flags }` at `c.q` (`KeccakAt`, `WalkMem.keccakFields`),
from the handler's entry `.LBB520_845` (directive 4689, entry `5` of `.LJTI520_1`) under `Pre`,
against the model's `runOpS plan ks r (.keccak m tail b8 cap out x flags)` on `c.s`:

- the model's step `.ok ((r', ks'), s')`: at the back edge (directive 9534) with `Next` to `s'`,
  the lanes pushed on `keccak_steps` (`ks' = ks.push lanes`, `LanesStep`);
- the model's fault `f`: at one of the error exits (`errExits`) with `ErrOut`: the `ExecError` at
  `errOff e` and `f`'s tag;
- or a stop entry, in a callee or an allocation failure (`malloc` of the placed cells' or the
  prior words' `Vec`, of a `Krow` chunk).

What differs from the other ops' `OpNext`/`OpErrOut` (`Op.lean`):

- the handler also writes `keccak_steps`, the `Vec<Lanes>` at `la` (the loop's `1328(%rsp)`): its
  24 bytes and its block, which `grow_one` (`lanesGrowOneSym`) may swap for a new one. `Pre`
  states it (`LanesPre`), `Next` and `ErrOut` give it back (`LanesStep`: unchanged, or one more
  element), with its block among the run's (`OpStep`'s `rb`);
- the errors lie at `errOff e`, not at `192(%rsp)`: `ExecError::new` writes them where the cell's
  `Result` lies;
- the entry reads the op's fields through the dispatch's RAX and RCX, the program's ops and
  `48 pc` (`OpRegs.q`), not from the registers the dispatch loads;
- R15 `free`'s address (`r15`), which the prologue loads (directive 113) and the placed write's
  frees call through (`callq *%r15`, directives 8130, 8136, 8142).

The handler's pieces and their cuts: `Cuts.lean`. The model's step in the code's order:
`Model.lean`. The callees: `Callees.lean`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open LeanVM.Semantics
open ProverAsm.Model.Execute (runOpS Plan Run)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem (keccakFields lanesBytes)
open ProverX64V3Clmul.Execute.SegWalk.Loop (LanesStep)

@[expose] public section

/-- **The op at `c.q` is `Keccak { m, tail, b8, cap, out, x, flags }`** (`WalkMem.keccakFields`:
the flags from byte `1`, the ten offsets `u32`s from `8`). -/
def KeccakAt (c : OpCtx) (mo : Vector Nat 4) (tail b8 cap out : Nat) (x : Vector Nat 2)
    (flags : KeccakFlags) : Prop :=
  keccakFields c.m0.dmem c.q mo tail b8 cap out x flags

/-- **The frame's words the handler reads beside `OpPre`'s**, at the entry: the pending counts'
`RawVec` (`176`, the segment's `48`), the fixups' (`488`, the segment's `24`), the program (`88`),
`keccak_steps`' address `la` (`1328`), `2^60 - 1` (`1808`). -/
structure Frame (c : OpCtx) (la : BitVec 64) : Prop where
  pendW : WordAt c.m0.dmem (c.R + 176#64) 8 (c.sa + 48#64).toNat
  fixW : WordAt c.m0.dmem (c.R + 488#64) 8 (c.sa + 24#64).toNat
  progW : WordAt c.m0.dmem (c.R + 88#64) 8 c.prog
  laW : WordAt c.m0.dmem (c.R + 1328#64) 8 la.toNat
  /-- `2^60 - 1` (`1808`), `Layout::array`'s bound for 16-byte elements, which the placed write
  tests (directive 7538). -/
  capW : WordAt c.m0.dmem (c.R + 1808#64) 8 (2 ^ 60 - 1)

/-- **`keccak_steps` at the entry**: the `Vec<Lanes>` at `la` with header `hk` and the steps `ks`'
count (`VecHdrAt`), its block below `2^63` bytes (as a `RawVec` keeps it) and live; the 24 bytes
none of the runtime's and apart from its GOT slots; the header and the block apart from each other,
from the frame, the callees' stack, the segment's machine, its empty groups, the rows' blocks and
`TABLE`, and none of the read-only data. `grow_one`'s precondition (`GrowOnePreFor`) on `la`
follows. -/
structure LanesPre [Kraken.Labels] (c : OpCtx) (la : BitVec 64) (hk : VecHdr)
    (ks : Array KeccakState) : Prop where
  hdr : VecHdrAt c.m0.dmem la hk ks.size
  cap : lanesBytes * hk.cap.toNat < 2 ^ 63
  live : BlocksLive c.σ c.m0.dmem (hk.block lanesBytes)
  noWrap : NoWrap la 24
  notOwned : NotOwned c.σ [(la, 24)]
  got : GotApart la 24
  disj : Disjoint ((la, 24) :: hk.block lanesBytes)
  frame : ∀ b ∈ (la, 24) :: hk.block lanesBytes, Apart b.1 b.2 (frameReg c.R).1 (frameReg c.R).2
  stack : ∀ b ∈ (la, 24) :: hk.block lanesBytes,
    Apart b.1 b.2 (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 16)
  seg : ∀ b ∈ (la, 24) :: hk.block lanesBytes, ∀ r ∈ c.regs, Apart b.1 b.2 r.1 r.2
  empty : ∀ b ∈ (la, 24) :: hk.block lanesBytes, ∀ e ∈ emptyCtrls c.h, Apart b.1 b.2 e 16
  rows : ∀ b ∈ (la, 24) :: hk.block lanesBytes, ∀ r ∈ rowBlocks c.rs, Apart b.1 b.2 r.1 r.2
  table : OffTable c.tb ((la, 24) :: hk.block lanesBytes)
  /-- None of the bytes the read-only data the segment's calls read (`RoByte`). -/
  ro : ∀ b ∈ (la, 24) :: hk.block lanesBytes, ∀ p, InRange b.1 b.2 p → ¬ RoByte p

/-- **The handler's read-only data at the entry** (`WalkMem.KeccakConsts`: `cell_parts`' table,
the round constants, the absent cell's zero word, and its callee `place_value`'s pools,
`PlaceValueE`'s `TablesAt`), each object (`keccakRoLabels`) not wrapping,
apart from the callees' stack, and none of its bytes the runtime's, the handler's (`c.W`), the
segment's (`SegW`) or `TABLE`'s, so that every step keeps them (as `PieceCore.errConsts`). -/
def Consts [Kraken.Labels] (c : OpCtx) : Prop :=
  WalkMem.KeccakConsts c.m0.dmem ∧ ∀ o ∈ WalkMem.keccakRoLabels, NoWrap (addrOf o.1) o.2 ∧
    Apart (addrOf o.1) o.2 (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 8) ∧
    ∀ i < o.2, ¬ c.σ.own (addrOf o.1 + BitVec.ofNat 64 i) ∧
      ¬ c.W (addrOf o.1 + BitVec.ofNat 64 i) ∧
      ¬ SegW c.sa c.h c.s.seg c.pg c.n (addrOf o.1 + BitVec.ofNat 64 i) ∧
      ¬ TableMem c.tb (addrOf o.1 + BitVec.ofNat 64 i)

/-- **`KECCAK`'s precondition** at its entry `c.m0`: an op handler's (`OpPre`, with RAX plus RCX
the op's address, `OpRegs.q`); the op's fields (`KeccakAt`); R15 `free`'s address; the frame's
words (`Frame`); `keccak_steps` (`LanesPre`); the read-only data (`Consts`), off the blocks the
run writes (`constsOff`); what `ExecError::new` reads off them (`readsOff`). -/
structure Pre [Kraken.Labels] (c : OpCtx) (mo : Vector Nat 4) (tail b8 cap out : Nat)
    (x : Vector Nat 2) (flags : KeccakFlags) (la : BitVec 64) (hk : VecHdr)
    (ks : Array KeccakState) : Prop extends OpPre c where
  op : KeccakAt c mo tail b8 cap out x flags
  /-- The op's 48 bytes, which the entry loads through RAX plus RCX: mapped, not wrapping, apart
  from the frame. -/
  opMem : Mapped c.m0.dmem c.q 48 ∧ NoWrap c.q 48 ∧ Apart c.q 48 (frameReg c.R).1 (frameReg c.R).2
  r15 : reg c.m0 .r15 = (Kraken.label! "free").toBitVec
  frameW : Frame c la
  lanes : LanesPre c la hk ks
  consts : Consts c
  /-- What `ExecError::new` reads lies off `keccak_steps`' 24 bytes, the rows' blocks and
  `keccak_steps`' block, which the run before an error exit may write. -/
  readsOff : ReadsOff c.toHCtx ((la, 24) :: rowBlocks c.rs ++ hk.block lanesBytes)
  /-- The read-only data lies off `keccak_steps`' 24 bytes, the rows' blocks and `keccak_steps`'
  block, which the run before the rounds may write: the round constants are still there when the
  rounds read them. -/
  constsOff : ∀ o ∈ WalkMem.keccakRoLabels, ∀ b ∈ (la, 24) :: rowBlocks c.rs ++ hk.block lanesBytes,
    Apart (addrOf o.1) o.2 b.1 b.2

/-- The frame's ranges `(offset, bytes)` the handler writes, itself or through its callees'
results: its scratch (`24` to `472`; the rounds' state at `184` to `464`, its spills at `472`,
`504`, `784`, `1128`, `1368`), the results of `ExecError::new` (`528`, `848`, `1536`, `1936`),
`keccak_input` (`528`, 216 bytes), `place_value` (`528`), the cells' `Result`s and the copies
(`528` to `768`, `832` to `1072`), the flags and offsets (`1076`, `1312`, `1744` to `1808`),
the placed cells' `Vec<u32>` (`1396` to `1424`, `reserve`'s `RawVec` at `1400`), table `5`'s
header and count (`1424`), the error's copy (`1496` to `1736`), the placed write's iterator
(`1856` to `1904`), the input's limbs and the reads (`2080` to `2232`, `2240` to `2308`). -/
def fwOffs : List (Nat × Nat) :=
  [(24, 16), (48, 24), (96, 24), (144, 8), (160, 8), (184, 280), (472, 8), (504, 16), (528, 240),
    (784, 24), (832, 240), (1076, 8), (1128, 8), (1312, 16), (1368, 16), (1396, 28), (1424, 32),
    (1496, 240), (1744, 47), (1792, 16), (1856, 48), (1936, 104), (2080, 152), (2240, 68)]

/-- What the handler writes in its frame (`fwOffs`) and its callees' return slot. -/
def fw (c : OpCtx) : BitVec 64 → Prop := frameW c fwOffs

/-- **The error exits**, the error at `errOff e` and the registers `ErrExitRegs` names:
`.LBB520_1551` (9604) and `.LBB520_854` (9616), a cell past `MAX_CELLS` at the first or the second
`at`; after the `KeccakInput` fault's `ExecError::new` (9637, a read's top limb not zero) and after
`{closure#20}` (10485, `keccak_input`'s `Err`), both on to `.LBB520_1576`; `.LBB520_1674` (10506),
the output's base past `MAX_CELLS`; `.LBB520_1609` (10166), an unplaced output cell past it;
`.LBB520_1678` (10534), the placed cells' `Err` before their `Vec` holds a block, and
`.LBB520_1681` (10562), where `.LBB520_1679` (10546) goes after freeing that block. -/
def errExits : List Nat := [9604, 9616, 9637, 10485, 10506, 10166, 10534, 10562]

/-- **At the back edge**: the handler's end, EBP the next pc `pc'`, `124(%rsp)` the next `fp`;
the machine, the rows and `keccak_steps` stepped (`OpStep` with `keccak_steps`' block among the
rows', its 24 bytes among the handler's writes), the rows' tables in place, `keccak_steps` from
`ks` to `ks'` (`LanesStep`), its block apart from the rows'; the row pushed on table `5`, its fields
`fs` in place (`RowNew`). -/
structure Next [Kraken.Labels] (c : OpCtx) (fw : BitVec 64 → Prop) (la : BitVec 64) (hk : VecHdr)
    (ks ks' : Array KeccakState) (s' : SegMem GPow) (pc' fp' : Nat) (fs : List (Nat × Nat × Nat))
    (m : MachineData) : Prop extends OpEnd c fw m where
  pc : (reg m .rbp).toNat % 2 ^ 32 = pc'
  fp : WordAt m.dmem (c.R + 124#64) 4 fp'
  step : ∃ σ' h' tb' rs' hk', OpStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh
      c.tb (fun p ↦ c.W p ∨ InRange la 24 p) (rowBlocks c.rs ++ hk.block lanesBytes) σ' h' s' tb'
      (rowBlocks rs' ++ hk'.block lanesBytes) c.m0 m ∧ RowsAt σ' m.dmem c.R s'.seg rs' ∧
    LanesStep c.m0.dmem m.dmem la hk hk' ks ks' ∧
    (∀ b ∈ hk'.block lanesBytes, ∀ r ∈ rowBlocks rs', Apart b.1 b.2 r.1 r.2) ∧
    RowNew c.m0.dmem m.dmem c.rs rs' 5 fs

/-- **At the error exit `e`** after `ExecError::new` or `{closure#20}`: the handler's end; the
machine, the rows and `keccak_steps` stepped to some `s'` with the entry's own ranges, `ks'`, the
rows' tables in place; the error at `errOff e` (`ErrAt`) with the fault's tag `tag`, owning the new
blocks `eb`, none of them the machine's, the rows', `keccak_steps`' or `TABLE`'s new ones; the
registers the exit copies from (`ErrExitRegs`). -/
structure ErrOut [Kraken.Labels] (c : OpCtx) (fw : BitVec 64 → Prop) (la : BitVec 64) (hk : VecHdr)
    (ks : Array KeccakState) (tag e : Nat) (m : MachineData) : Prop extends OpEnd c fw m where
  err : ∃ σ' h' s' tb' rs' hk' ks' eb, OpStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n
      c.gh c.tb (fun p ↦ c.W p ∨ InRange la 24 p) (rowBlocks c.rs ++ hk.block lanesBytes) σ' h' s'
      tb' (rowBlocks rs' ++ hk'.block lanesBytes ++ eb) c.m0 m ∧
    RowsAt σ' m.dmem c.R s'.seg rs' ∧ LanesStep c.m0.dmem m.dmem la hk hk' ks ks' ∧
    (∀ b ∈ hk'.block lanesBytes, ∀ r ∈ rowBlocks rs', Apart b.1 b.2 r.1 r.2) ∧
    ErrAt m.dmem (c.R + BitVec.ofNat 64 (errOff e)) eb ∧
    WordAt m.dmem (c.R + BitVec.ofNat 64 (errOff e + 24)) 4 tag ∧
    (∀ b ∈ eb, b ∉ h'.blocks ++ rowBlocks rs' ++ hk'.block lanesBytes ++ tableNew c.tb tb') ∧
    s'.seg.own = c.s.seg.own
  regs : ErrExitRegs c e m

/-- The handler's entry, `.LBB520_845`. -/
abbrev entry : Nat := 4689

/-- **`KECCAK`'s contract**, its code placed at `k`: from the entry, the model's step at the back
edge (`Next`), its fault at an error exit (`ErrOut`), or a stop entry. -/
def Spec [Host] (ρ : RunCfg) (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (plan : Plan)
    (ks : Array KeccakState) (r : Run) (mo : Vector Nat 4) (tail b8 cap out : Nat)
    (x : Vector Nat 2) (flags : KeccakFlags) : Prop :=
  Eventually ρ.tr
    (fun st ↦
      (st.pc = Host.addrOf (k + 9534) ∧ ∃ r' ks' s' fs,
        runOpS (M := SegMem GPow) plan ks r (.keccak mo tail b8 cap out x flags) c.s =
          .ok ((r', ks'), s') ∧
        Next c (fw c) la hk ks ks' s' r'.pc r'.fp fs st.data) ∨
      (∃ e ∈ errExits, st.pc = Host.addrOf (k + e) ∧ ∃ f,
        runOpS (M := SegMem GPow) plan ks r (.keccak mo tail b8 cap out x flags) c.s = .error f ∧
        ErrOut c (fw c) la hk ks (faultTag f) e st.data) ∨ ρ.Stp st)
    ⟨c.m0, Host.addrOf (k + entry)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak
