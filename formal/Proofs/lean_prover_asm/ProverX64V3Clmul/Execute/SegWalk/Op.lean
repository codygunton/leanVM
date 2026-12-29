module

public import ProverX64V3Clmul.Execute.SegWalk.Handler

/-!
# An opcode handler of `walk::<Segment>` (x86-64): its contract's shape

An opcode handler runs from its entry (the opcode dispatch's jump table `.LJTI520_1`, from
`.LBB520_806`, directive 4470) to the loop's back edge `.LBB520_1545` (directive 9534), to its
error exit, or to a stop entry, on the segment's machine. As a hint handler's (`Handler.lean`),
its contract is stated at its own entry, over `HCtx`, `c.q` the op's address (`ops + 48 pc`).

What differs from a hint handler:

- The dispatch leaves the decoded op in registers, not in the frame: DIL its tag (byte `0`),
  R11 byte `1`, R8 the `u32` at `4`, R13, R12, R14 the words at `8`, `16`, `24`, and the
  high `u32` of the word at `8` at `48(%rsp)`; RBP `pc + 2`; RAX plus RCX the op's address
  (`OpPre`).
- The loop's locals an opcode reads (`OpLocals`): the pc (`u32` at `12`, the word at `184`), `fp`
  (`u32` at `124`), `bytecode_count[pc]` before the dispatch's increment (`816`). `64(%rsp)` holds
  `fp` at the entry (`HintLocals`) and is the handlers' scratch.
- The handler pushes its row to its table of the frame's `RowSet` (`RowsAt`: table `t` a
  `Vec<Vec<Row>>` at `1152 + 32 t`, chunks of `2^14` rows, the rows' count at `24`), whose blocks
  it may write, grow and allocate. The model records no rows (`SegMem.row` only the fixups): the
  contract states the row pushed beside it (`RowNew`).
- At the back edge (`OpEnd`), EBP is the next pc and `124(%rsp)` the next `fp`; the loop reloads
  every other register from the frame, so none is kept.
- `OpStep` is `SegStep` (`Step.lean`) with the rows' blocks: written, swapped and handed out as
  the segment's are.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem Segment)

@[expose] public section

/-! ## The rows -/

/-- The frame offsets of `RowSet`'s six tables (`XOR`, `MUL`, `SET`, `DEREF`, `JUMP`, `KECCAK`), 32
bytes each: the prologue moves the `Run`'s tables there (directives 46 to 57), each handler bumps
its table's count at `+ 24` (`XOR` 9530 at `1176`, `MUL` 9478 at `1208`, `SET` 5681 at `1240`,
`DEREF` 8539 at `1272`, `JUMP` 5152 at `1304`, `KECCAK` 8255 at `1448`; `KECCAK`'s header read at
8144 and 8216 to 8221), the write-back copies them back (10016 to 10026) and the error exit frees
their blocks (10251 to 10400). `KECCAK`'s is not after `JUMP`'s: `1312` to `1424` hold other locals
(`1312`, `1320`, read at 5686 and 6771; the fixed locals from `1328`). -/
def rowsOffs : List Nat := [1152, 1184, 1216, 1248, 1280, 1424]

/-- Table `t`'s offset in the frame (`rowsOffs`). -/
def rowsOff (t : Nat) : Nat := rowsOffs.getD t 0

/-- Table `t`'s row bytes: `Srow` 16, `Krow` 176, the others 24. -/
def rowBytes : Nat → Nat
  | 2 => 16
  | 5 => 176
  | _ => 24

/-- A chunk's rows: the handlers allocate a chunk of `2^14` rows when the count is a multiple of
it. -/
abbrev chunkRows : Nat := 16384

/-- A table of rows: the chunks' `Vec` (`outer`), each chunk's header and length, the rows'
count. -/
structure RowTable where
  outer : VecHdr
  chunks : List (VecHdr × Nat)
  count : Nat

/-- A table's blocks: the chunks' `Vec`'s, each chunk's. -/
def RowTable.blocks (t : Nat) (x : RowTable) : List Region :=
  x.outer.block 24 ++ x.chunks.flatMap fun ch ↦ ch.1.block (rowBytes t)

/-- **A table's `Vec`s are aligned**: the chunks' `Vec` is at an address that is not `0` and a multiple of 8 (its own, or `Vec::new`'s dangling one), and so is
each chunk's. The allocator gives it. -/
def RowTable.Aligned (x : RowTable) : Prop := (x.outer.ptr ≠ 0 ∧ x.outer.ptr.toNat % 8 = 0) ∧ ∀ ch ∈ x.chunks, ch.1.ptr.toNat % 8 = 0

/-- **Table `t` at `a`**: the chunks' `Vec`, each chunk a `Vec` in it of `2^14` rows' capacity,
all full but the last, the count at `24` the rows' number. -/
structure RowTableAt (d : DataMem) (a : BitVec 64) (x : RowTable) : Prop where
  outer : VecHdrAt d a x.outer x.chunks.length
  chunks : ∀ i (hi : i < x.chunks.length),
    VecHdrAt d (x.outer.ptr + BitVec.ofNat 64 (24 * i)) x.chunks[i].1 x.chunks[i].2
  count : WordAt d (a + 24#64) 8 x.count
  caps : ∀ i (hi : i < x.chunks.length), x.chunks[i].1.cap.toNat = chunkRows
  lens : ∀ i (hi : i < x.chunks.length), x.chunks[i].2 = min chunkRows (x.count - chunkRows * i)
  nChunks : x.chunks.length = (x.count + chunkRows - 1) / chunkRows
  /-- The chunks' `Vec` below `2^63` bytes, as `RawVec` keeps it. -/
  cap : 24 * x.outer.cap.toNat < 2 ^ 63

/-- **`RowTableAt`, the `Vec`s aligned** (`RowTable.Aligned`). -/
structure RowTableAl (d : DataMem) (a : BitVec 64) (x : RowTable) : Prop extends RowTableAt d a x where
  align : x.Aligned

/-- The six tables' blocks. -/
def rowBlocks (rs : Nat → RowTable) : List Region :=
  (List.range 6).flatMap fun t ↦ (rs t).blocks t

/-- **The frame's `RowSet` at RSP `R`**, the segment `g`: each table at `rowsOff t`, its count
the segment's `rows t` (the index `walk` passes to `Machine::row`), the blocks live and apart,
apart from the frame. -/
structure RowsAt (σ : RtState) (d : DataMem) (R : BitVec 64) (g : Segment) (rs : Nat → RowTable) :
    Prop where
  tables : ∀ t < 6, RowTableAl d (R + BitVec.ofNat 64 (rowsOff t)) (rs t)
  counts : ∀ t < 6, (rs t).count = g.rows t
  live : BlocksLive σ d (rowBlocks rs)
  disj : Disjoint (rowBlocks rs)
  frame : ∀ b ∈ rowBlocks rs, Apart b.1 b.2 (frameReg R).1 (frameReg R).2

/-! ## What the rows hold -/

/-- **Row `n` of table `t`**, its address: row `n mod 2^14` of chunk `n / 2^14`. -/
def rowAt (x : RowTable) (t n : Nat) : BitVec 64 :=
  (x.chunks.getD (n / chunkRows) (⟨0, 0⟩, 0)).1.ptr + BitVec.ofNat 64 (rowBytes t * (n % chunkRows))

/-- **The rows of the tables `rs` in `d` are where they were in `d'`**, the tables now `rs'`: each row
at its address, its bytes kept. -/
def RowsOld (d d' : DataMem) (rs rs' : Nat → RowTable) : Prop :=
  ∀ u < 6, ∀ n < (rs u).count, rowAt (rs' u) u n = rowAt (rs u) u n ∧
    ∀ i < rowBytes u, d'.get? (rowAt (rs u) u n + BitVec.ofNat 64 i) =
      d.get? (rowAt (rs u) u n + BitVec.ofNat 64 i)

/-- **One row pushed on table `t`**, from the tables `rs` in `d` to `rs'` in `d'`, its fields `fs`
(`(offset, bytes, value)`, as `WalkMem.rowFields`): every old row where it was, its bytes kept; the
new row the table's last, its fields in place. -/
structure RowNew (d d' : DataMem) (rs rs' : Nat → RowTable) (t : Nat)
    (fs : List (Nat × Nat × Nat)) : Prop where
  old : RowsOld d d' rs rs'
  count : ∀ u < 6, (rs' u).count = (rs u).count + if u = t then 1 else 0
  new : ∀ f ∈ fs, f.1 + f.2.1 ≤ rowBytes t ∧
    WordAt d' (rowAt (rs' t) t (rs t).count + BitVec.ofNat 64 f.1) f.2.1 f.2.2

/-- **The fields of a row that is no `KECCAK`'s** (`WalkMem.rowFields`): the pc, `fp`, the reads'
counts `cs`, the bytecode count `br`. -/
def drowFields (pc fp : Nat) (cs : List Nat) (br : Nat) : List (Nat × Nat × Nat) :=
  [(0, 4, pc), (4, 4, fp)] ++ (List.range cs.length).map (fun i ↦ (8 + 4 * i, 4, cs.getD i 0)) ++
    [(8 + 4 * cs.length, 4, br)]

/-! ## The entry -/

/-- **An opcode handler's entry**: a hint handler's (`c.q` the op's address), with
`bytecode_count[pc]` before the dispatch's increment and the rows' tables. -/
structure OpCtx extends HCtx where
  cnt : Nat
  rs : Nat → RowTable

/-- **The loop's locals an opcode reads** at RSP `R`: the pc (`u32` at `12`, word at `184`),
`fp` (`u32` at `124`), the op's count before the increment (`816`). -/
structure OpLocals (d : DataMem) (R : BitVec 64) (pc fp cnt : Nat) : Prop where
  pc32 : WordAt d (R + 12#64) 4 pc
  pc64 : WordAt d (R + 184#64) 8 pc
  fp32 : WordAt d (R + 124#64) 4 fp
  cnt : WordAt d (R + 816#64) 8 cnt

/-- The op's word of `n` bytes at offset `o`. -/
def opWord (c : OpCtx) (o n : Nat) : Nat := wordOf c.m0.dmem (c.q + BitVec.ofNat 64 o) n

/-- **The decoded op in registers**, as the dispatch leaves it. -/
structure OpRegs (c : OpCtx) : Prop where
  rdi : (reg c.m0 .rdi).toNat = opWord c 0 1
  r11 : (reg c.m0 .r11).toNat = opWord c 1 1
  r8 : (reg c.m0 .r8).toNat = opWord c 4 4
  r13 : (reg c.m0 .r13).toNat = opWord c 8 8
  r12 : (reg c.m0 .r12).toNat = opWord c 16 8
  r14 : (reg c.m0 .r14).toNat = opWord c 24 8
  hi : WordAt c.m0.dmem (c.R + 48#64) 8 (opWord c 8 8 / 2 ^ 32)
  rbp : (reg c.m0 .rbp).toNat = c.pc + 2
  /-- RAX the program's ops, RCX `48 pc` (directives 4493 to 4495): `KECCAK`'s entry reads the
  op's fields through them. -/
  q : reg c.m0 .rax + reg c.m0 .rcx = c.q

/-- **An opcode handler's precondition** at its entry `c.m0`: a hint handler's
(`HandlerPre`) but the hint, the op's registers (the handler reads the op from them, not from
memory), the loop's locals and the rows. -/
structure OpPre [Kraken.Labels] (c : OpCtx) : Prop extends HCore c.toHCtx where
  regs : OpRegs c
  opLocals : OpLocals c.m0.dmem c.R c.pc c.fp c.cnt
  rows : RowsAt c.σ c.m0.dmem c.R c.s.seg c.rs
  /-- The previous op's `Machine::row` drained the pending counts; hints bump nothing. -/
  pending : c.s.seg.pending = #[] ∧ c.s.seg.nbump = 0
  /-- The rows' blocks apart from the machine's regions, its empty groups, `TABLE`, the
  callees' stack. -/
  rowsSeg : ∀ b ∈ rowBlocks c.rs, ∀ r ∈ c.regs, Apart b.1 b.2 r.1 r.2
  rowsEmpty : ∀ b ∈ rowBlocks c.rs, ∀ e ∈ emptyCtrls c.h, Apart b.1 b.2 e 16
  rowsTable : OffTable c.tb (rowBlocks c.rs)
  rowsStack : ∀ b ∈ rowBlocks c.rs, Apart b.1 b.2 (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 16)

/-! ## The exits -/

/-- The frame's bytes a handler writes: a callee's return slot (`R - 8`) and the ranges
`(off, len)` from `R`. -/
def frameW (c : OpCtx) (l : List (Nat × Nat)) (p : BitVec 64) : Prop :=
  InRange (c.R - 8#64) 8 p ∨ ∃ q ∈ l, InRange (c.R + BitVec.ofNat 64 q.1) q.2 p

/-- A fault's tag (`enum Fault`'s order), the `u32` at the fault's `0`. -/
def faultTag : ProverAsm.Model.Execute.Fault → Nat
  | .conflict .. => 0
  | .wildPointer .. => 1
  | .notInK .. => 2
  | .notAGPower .. => 3
  | .backSolveThroughZero => 4
  | .witness .. => 5
  | .outOfMemory => 6
  | .haltOutsideMain .. => 7
  | .stepLimit => 8
  | .keccakInput => 9

/-- **The end of an opcode handler**, at `m`: RSP `R`, the direction flag clear, the frame's
bytes outside `fw` as at the entry, R15 as at the entry. -/
structure OpEnd (c : OpCtx) (fw : BitVec 64 → Prop) (m : MachineData) : Prop where
  rsp : rspOf m = c.R
  df : m.df = false
  keep : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw p →
    m.dmem.get? p = c.m0.dmem.get? p
  /-- R15 the free pointer (`On.r15`): `walk::<Segment>` writes it only in its prologue
  (directive 112) and its write-back (9971, 10027), so a handler keeps it. -/
  r15 : reg m .r15 = reg c.m0 .r15

/-- **A run on the segment's machine and the rows** from `m` to `m'`: a `SegStep` whose writes
also take the rows' blocks `rb`, which the run may swap for `rb'` as the segment's blocks. -/
structure OpStep [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sa : BitVec 64)
    (h : SegHdrs) (s : SegMem GPow) (pg : Nat → BitVec 64) (pgt ga : BitVec 64) (n : Nat)
    (gh : GPowHdr) (tb : Option GPowHdr) (W : BitVec 64 → Prop) (rb : List Region)
    (σ' : RtState) (h' : SegHdrs) (s' : SegMem GPow) (tb' : Option GPowHdr) (rb' : List Region)
    (m m' : MachineData) : Prop where
  frame : ProverX64V3Clmul.KeccakGkr.Frame rt σ σ'
    (fun p ↦ SegW sa h s.seg pg n p ∨ TableMem tb' p ∨ W p ∨ InRegions rb p)
    (fun p ↦ InRegions h.blocks p ∨ InRegions rb p) m m'
  held : SegHeld σ' m'.dmem sa h' s' pg pgt ga n gh tb'
  g : s'.mem.g = s.mem.g
  table : TableStep tb tb'
  live : LiveSwap σ σ' (h.blocks ++ rb) (h'.blocks ++ rb' ++ tableNew tb tb')
  handed : ∀ b ∈ h'.blocks ++ rb', b ∈ h.blocks ++ rb ∨
    Handed S σ σ' (fun p ↦ InRegions h.blocks p ∨ InRegions rb p) m m' b.1 b.2
  tableHanded : ∀ b ∈ tableNew tb tb',
    Handed S σ σ' (fun p ↦ InRegions h.blocks p ∨ InRegions rb p) m m' b.1 b.2
  /-- An empty table's static group is an old one (`SegStep.empty`). -/
  empty : ∀ e ∈ emptyCtrls h', e ∈ emptyCtrls h
  /-- The new rows' blocks apart from the new segment's and `TABLE`'s. -/
  apart : ∀ b ∈ rb', ∀ r ∈ h'.blocks ++ tableNew tb tb', Apart b.1 b.2 r.1 r.2
  /-- The hole stays unmapped (`SegStep.hole`). -/
  hole : HoleKept m m'

/-- **At the back edge**: the handler's end, EBP the next pc `pc'`, `124(%rsp)` the next `fp`,
the machine stepped to `s'`, the rows' tables in place, one row of fields `fs` pushed on table `t`. -/
structure OpNext [Kraken.Labels] (c : OpCtx) (fw : BitVec 64 → Prop) (s' : SegMem GPow)
    (pc' fp' t : Nat) (fs : List (Nat × Nat × Nat)) (m : MachineData) : Prop extends OpEnd c fw m where
  pc : (reg m .rbp).toNat % 2 ^ 32 = pc'
  fp : WordAt m.dmem (c.R + 124#64) 4 fp'
  step : ∃ σ' h' tb' rs', OpStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb
    c.W (rowBlocks c.rs) σ' h' s' tb' (rowBlocks rs') c.m0 m ∧ RowsAt σ' m.dmem c.R s'.seg rs' ∧
    RowNew c.m0.dmem m.dmem c.rs rs' t fs

/-- **The error's first 12 bytes from RAX and the 32-bit register `r`**: RAX the error's word at
`192(%rsp)`, `r`'s low half its `u32` at `200(%rsp)`. -/
abbrev ErrRegsR (c : OpCtx) (r : Reg64) (m : MachineData) : Prop :=
  WordAt m.dmem (c.R + 192#64) 8 (reg m .rax).toNat ∧
    WordAt m.dmem (c.R + 200#64) 4 ((reg m r).setWidth 32).toNat

/-- **The error's first 12 bytes from RAX and the frame's word at `o`**: RAX the error's word at
`192(%rsp)`, the word at `o(%rsp)` its `u32` at `200(%rsp)`. -/
abbrev ErrRegsW (c : OpCtx) (o : Nat) (m : MachineData) : Prop :=
  WordAt m.dmem (c.R + 192#64) 8 (reg m .rax).toNat ∧
    ∃ v, WordAt m.dmem (c.R + 200#64) 4 v ∧ WordAt m.dmem (c.R + BitVec.ofNat 64 o) 8 v

/-- **Where the error lies at the error exit `e`**, its offset from the loop's RSP: `848(%rsp)` at
`AllocDyn`'s `.LBB520_794` (9896, which copies it through `.LBB520_1556` from `860(%rsp)` on);
at `KECCAK`'s exits (`Keccak.errExits`), where `ExecError::new` wrote it: `528(%rsp)` at
`.LBB520_1551` (9604), after the `KeccakInput` fault's `ExecError::new` (9637), `.LBB520_1674`
(10506), `.LBB520_1678` (10534) and `.LBB520_1681` (10562), `848(%rsp)` at `.LBB520_854`
(9616), `1536(%rsp)` at `.LBB520_1609` (10166), `1936(%rsp)` after `{closure#20}` (10485);
`192(%rsp)` at every other exit. -/
def errOff : Nat → Nat
  | 9896 => 848
  | 9604 => 528
  | 9637 => 528
  | 10506 => 528
  | 10534 => 528
  | 10562 => 528
  | 9616 => 848
  | 10166 => 1536
  | 10485 => 1936
  | _ => 192

/-- **The registers an error exit `e` copies the error's first 12 bytes from**: each exit after
`ExecError::new` loads the error's word at `192(%rsp)` into RAX and its `u32` at `200(%rsp)` into
a register for the `Ok` niche's test, then copies the error to the result from them and from the
frame's `204..296`. `.LBB520_1550` (9593, `Jump`'s): RAX and EBX; `.LBB520_1555` (9660): RAX and
R12D; `.LBB520_1583` (9884): RAX and the `u32` stored at `48(%rsp)`; `.LBB520_1587` (9927): RAX and
EBP; `.LBB520_1667` (10452, `Set`'s): RAX and the `u32` stored at `64(%rsp)`; `.LBB520_1668`
(10464, `Jump`'s, through `.LBB520_1669`): RAX and R14D; `.LBB520_1567` (9716, the hints'
`FrameAddress` and `CellAddress`, through `.LBB520_1552`): RCX and EAX; `.LBB520_794` (9896,
`AllocDyn`'s, the error at `848(%rsp)`, `errOff`): RAX and R12D; `.LBB520_1602` (10079,
`WitnessHeap`'s): RAX and EDX. `KECCAK`'s (the error at `errOff e`, its first word and its `u32`
at `8` loaded by the `Ok` niche's test): `.LBB520_1551` (9604, through `.LBB520_1552`) RCX and
EAX; `.LBB520_854` (9616, through `.LBB520_1669`) RAX and R14D; `.LBB520_1609` (10166) RAX and
EBX; `.LBB520_1674` (10506) RAX and ECX; `.LBB520_1678` (10534) RBX, its words `8` to `24`
reloaded from the frame; `.LBB520_1681` (10562, where `.LBB520_1679` goes after freeing the
placed cells' block) RBX, R14, R12, R13 the words `0` to `24`, `1536(%rsp)` the 72 bytes from
`32`. The other exits copy all 104 bytes from the frame. -/
def ErrExitRegs (c : OpCtx) (e : Nat) (m : MachineData) : Prop :=
  match e with
  | 9593 => ErrRegsR c .rbx m
  | 10079 => ErrRegsR c .rdx m
  | 9660 => ErrRegsR c .r12 m
  | 9884 => ErrRegsW c 48 m
  | 9927 => ErrRegsR c .rbp m
  | 10452 => ErrRegsW c 64 m
  | 10464 => ErrRegsR c .r14 m
  | 9716 => WordAt m.dmem (c.R + 192#64) 8 (reg m .rcx).toNat ∧
      WordAt m.dmem (c.R + 200#64) 4 ((reg m .rax).setWidth 32).toNat
  | 9896 => WordAt m.dmem (c.R + 848#64) 8 (reg m .rax).toNat ∧
      WordAt m.dmem (c.R + 856#64) 4 ((reg m .r12).setWidth 32).toNat
  | 9604 => WordAt m.dmem (c.R + 528#64) 8 (reg m .rcx).toNat ∧
      WordAt m.dmem (c.R + 536#64) 4 ((reg m .rax).setWidth 32).toNat
  | 9616 => WordAt m.dmem (c.R + 848#64) 8 (reg m .rax).toNat ∧
      WordAt m.dmem (c.R + 856#64) 4 ((reg m .r14).setWidth 32).toNat
  | 10166 => WordAt m.dmem (c.R + 1536#64) 8 (reg m .rax).toNat ∧
      WordAt m.dmem (c.R + 1544#64) 4 ((reg m .rbx).setWidth 32).toNat
  | 10506 => WordAt m.dmem (c.R + 528#64) 8 (reg m .rax).toNat ∧
      WordAt m.dmem (c.R + 536#64) 4 ((reg m .rcx).setWidth 32).toNat
  | 10534 => WordAt m.dmem (c.R + 528#64) 8 (reg m .rbx).toNat
  | 10562 => WordAt m.dmem (c.R + 528#64) 8 (reg m .rbx).toNat ∧
      WordAt m.dmem (c.R + 536#64) 8 (reg m .r14).toNat ∧
      WordAt m.dmem (c.R + 544#64) 8 (reg m .r12).toNat ∧
      WordAt m.dmem (c.R + 552#64) 8 (reg m .r13).toNat ∧
      ∀ i < 72, m.dmem.get? (c.R + 1536#64 + BitVec.ofNat 64 i) =
        m.dmem.get? (c.R + 560#64 + BitVec.ofNat 64 i)
  | _ => True

/-- **At the error exit `e`** after `ExecError::new`: the handler's end; the machine stepped to
some `s'` with the entry's own ranges (an error ends the walk, which drops the machine but frees its
blocks), the rows' tables in place, the error at `192(%rsp)` (`ErrAt`) with the fault's tag `tag`,
owning the new blocks `eb`, which the step hands out as it does the rows', none of them the
machine's, the rows' or `TABLE`'s new blocks; the registers the exit copies from (`ErrExitRegs`). -/
structure OpErrOut [Kraken.Labels] (c : OpCtx) (fw : BitVec 64 → Prop) (tag : Nat) (e : Nat)
    (m : MachineData) : Prop extends OpEnd c fw m where
  err : ∃ σ' h' s' tb' rs' eb, OpStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh
      c.tb c.W (rowBlocks c.rs) σ' h' s' tb' (rowBlocks rs' ++ eb) c.m0 m ∧
    RowsAt σ' m.dmem c.R s'.seg rs' ∧ ErrAt m.dmem (c.R + 192#64) eb ∧
    WordAt m.dmem (c.R + 216#64) 4 tag ∧
    (∀ b ∈ eb, b ∉ h'.blocks ++ rowBlocks rs' ++ tableNew c.tb tb') ∧ s'.seg.own = c.s.seg.own
  regs : ErrExitRegs c e m

end

end ProverX64V3Clmul.Execute.SegWalk
