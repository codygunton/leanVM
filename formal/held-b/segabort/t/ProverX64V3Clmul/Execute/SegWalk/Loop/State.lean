module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Op
public import ProverX64V3Clmul.Execute.SegWalk.ShortNames
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Execute.WalkMem.Plan
public import ProverX64V3Clmul.Execute.WalkMem.Fields
public import ProverX64V3Clmul.Execute.WalkMem.Rows
public import ProverX64V3Clmul.Execute.SegWalk.OnStep

/-!
# `walk::<Segment>`'s loop (x86-64): the call, the loop's state, its frame

`walk::<Segment>` (`SegmentsSegment.code`) runs its loop on locals in its frame, RSP `R` (`2792`
below the entry's: six pushes, `subq $2744`) throughout; the frame's region (`frameReg R`) runs
from `R - 8`, the calls' return slot, to the entry's return address. The prologue (directives 1 to
119) takes the run's parts into the frame and the run's placeholders in (`movq $0, (%rcx)` …),
as `walk::<Mem>`'s does (`WalkMem/Handler.lean`).

- `Ctx`: what a call fixes: the kits, the entry state, the plan, its layout (`PlanHdr`, which
  `walk::<Mem>` shares: `WalkMem/Plan.lean`), the stop, the segment's pages and g-power table.
- `LS`: the loop's state: the runtime's, the model's (the segment's machine `SegMem`, the `Run`,
  the Keccak steps) and the headers that hold it (the segment's tables, `TABLE`, the taken
  streams and counts, the rows, the Keccak steps' blocks).
- `Slots`: the loop's fixed locals (`slotWords`, the stop's, the saved registers), read off the
  prologue (directives 8 to 119).
- `Held`, `On`: the objects in memory at a state of the loop, and the machine there.
- `Step`: what a piece did between two states of the loop.

The handlers' own contracts (`Handler.lean`, `Op.lean`) are stated over `HCtx`; `Ctx.hctx` is the
handler's context at a state of the loop.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Mem Run Plan RHint Op PlanWF)
open ProverAsm.Model.Segments (SegMem Segment Stop)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.WalkMem (PlanHdr PlanAt)

@[expose] public section

/-! ## The kits -/

/-- **`keccak_steps` from `d` to `d'`**, the `Vec<Lanes>` at `la` from `hk` and `ks` to `hk'` and
`ks'` (`walk::<Mem>`'s `LanesPushed`): unchanged (its 24 bytes and its block's bytes kept), or one
lane state `lanes` pushed (`keccak_steps.push`, `execute.rs:1436`): the header the new count, the
new element's 25 lanes at `200 ks.size`, the old elements' bytes carried to the (perhaps grown)
block; the block below `2^63` bytes. -/
def LanesStep (d d' : DataMem) (la : BitVec 64) (hk hk' : VecHdr) (ks ks' : Array KeccakState) :
    Prop :=
  (ks' = ks ∧ hk' = hk ∧
    ∀ p, InRange la 24 p ∨ InRegions (hk.block WalkMem.lanesBytes) p → d'.get? p = d.get? p) ∨
  ∃ lanes : KeccakState, ks' = ks.push lanes ∧ VecHdrAt d' la hk' ks'.size ∧
    WalkMem.lanesBytes * hk'.cap.toNat < 2 ^ 63 ∧
    (∀ i (hi : i < 25),
      WordAt d' (hk'.ptr + BitVec.ofNat 64 (WalkMem.lanesBytes * ks.size + 8 * i)) 8
        lanes[i].toNat) ∧
    ∀ i < WalkMem.lanesBytes * ks.size,
      d'.get? (hk'.ptr + BitVec.ofNat 64 i) = d.get? (hk.ptr + BitVec.ofNat 64 i)

/-- **What the loop keeps abstract beside `WalkKit`'s**: the Keccak steps' `Vec<Lanes>` at `la`
holding `ks` and owning the blocks `bl`, reading only its 24 bytes and the blocks; the encodings
of a hint's and an op's fields beyond their tags (`HintAt`, `OpAt`: each handler's group reads
its own), as `PlanAt` takes them. The walk's proof instantiates it with `K`. -/
structure LoopKit where
  Lanes : DataMem → BitVec 64 → Array KeccakState → List Region → Prop
  lanes_frame : ∀ d d' la ks bl, Lanes d la ks bl →
    (∀ p, (InRange la 24 p ∨ InRegions bl p) → d'.get? p = d.get? p) → Lanes d' la ks bl
  /-- The steps' `Vec` header at `la`, its length the steps'. -/
  lanes_hdr : ∀ d la ks bl, Lanes d la ks bl → ∃ h, VecHdrAt d la h ks.size
  /-- The steps' blocks are the header's, below `2^63` bytes (`grow_one`'s precondition). -/
  lanes_block : ∀ d la ks bl, Lanes d la ks bl → ∃ hk : VecHdr, VecHdrAt d la hk ks.size ∧
    bl = hk.block WalkMem.lanesBytes ∧ WalkMem.lanesBytes * hk.cap.toNat < 2 ^ 63
  /-- `KECCAK`'s step on the steps (`LanesStep`): unchanged or one lane state pushed. -/
  lanes_step : ∀ d d' la hk hk' ks ks', Lanes d la ks (hk.block WalkMem.lanesBytes) →
    VecHdrAt d la hk ks.size → LanesStep d d' la hk hk' ks ks' →
    Lanes d' la ks' (hk'.block WalkMem.lanesBytes)
  HintAt : DataMem → BitVec 64 → RHint → Prop
  OpAt : DataMem → BitVec 64 → Op → Prop
  /-- A hint's fields lie in its 40 bytes. -/
  hintAt_frame : ∀ d d' a h, HintAt d a h →
    (∀ i < 40, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) → HintAt d' a h
  /-- An op's fields lie in its 48 bytes. -/
  opAt_frame : ∀ d d' a op, OpAt d a op →
    (∀ i < 48, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) → OpAt d' a op
  /-- `FrameAddress`'s offset: the `u32` at `4`. -/
  hintAt_frameAddress : ∀ d q o, HintAt d q (.frameAddress o) → WordAt d (q + 4#64) 4 o
  /-- `Alloc`'s fields: `ptr` the `u32` at `4`, `size` the `u32` at `8`. -/
  hintAt_alloc : ∀ d q ptr size, HintAt d q (.alloc ptr size) →
    WordAt d (q + 4#64) 4 ptr ∧ WordAt d (q + 8#64) 4 size
  /-- `CellAddress`'s fields: `ptr` the `u32` at `4`, `cell` the `u32` at `8`. -/
  hintAt_cellAddress : ∀ d q ptr cell, HintAt d q (.cellAddress ptr cell) →
    WordAt d (q + 4#64) 4 ptr ∧ WordAt d (q + 8#64) 4 cell
  /-- `AllocDyn`'s fields: `ptr` the `u32` at `4`, `size` the `u32` at `8`. -/
  hintAt_allocDyn : ∀ d q ptr size, HintAt d q (.allocDyn ptr size) →
    WordAt d (q + 4#64) 4 ptr ∧ WordAt d (q + 8#64) 4 size
  /-- `AllocFrames`' fields: `ptr`, `size`, `end`, `tail` the `u32`s at `4`, `8`, `12`, `16`,
  `start_inverse`'s lane the word at `24` (`WalkMem.allocFramesFields`). -/
  hintAt_allocFrames : ∀ d q ptr size stop si tail,
    HintAt d q (.allocFrames ptr size stop si tail) →
      WalkMem.allocFramesFields d q ptr size stop si tail
  /-- `Log2Ceil`'s fields: `dst` at `4`, `nbits` at `8`, `floor` at `12`, the bits' tag and offset
  at `16` (`WalkMem.log2CeilFields`). -/
  hintAt_log2Ceil : ∀ d q bits dst nbits floor, HintAt d q (.log2Ceil bits dst nbits floor) →
    WalkMem.log2CeilFields d q bits dst nbits floor
  /-- `BitDecompose`'s fields: `value` at `4`, `nbits` at `8`, the bits' tag and offset at `12`
  (`WalkMem.bitDecomposeFields`). -/
  hintAt_bitDecompose : ∀ d q value bits nbits, HintAt d q (.bitDecompose value bits nbits) →
    WalkMem.bitDecomposeFields d q value bits nbits
  /-- `BitDecomposeExp`'s fields: as `BitDecompose`'s (`WalkMem.bitDecomposeExpFields`). -/
  hintAt_bitDecomposeExp : ∀ d q value bits nbits,
    HintAt d q (.bitDecomposeExp value bits nbits) →
    WalkMem.bitDecomposeExpFields d q value bits nbits
  /-- `DigitDecomposeExp`'s fields: `value`, `nbits`, `ndigits`, `digit_bits`, `start` the `u32`s
  at `4` to `20`, the destination at `24`, `start_cell` at `32`
  (`WalkMem.digitDecomposeExpFields`). -/
  hintAt_digitDecomposeExp : ∀ d q value dst nbits ndigits digitBits start startCell,
    HintAt d q (.digitDecomposeExp value dst nbits ndigits digitBits start startCell) →
    WalkMem.digitDecomposeExpFields d q value dst nbits ndigits digitBits start startCell
  /-- `WindowsExp`'s fields: `value`, `at`, `start`, `width`, `count` the `u32`s at `4` to `20`,
  the destination at `24` (`WalkMem.windowsExpFields`). -/
  hintAt_windowsExp : ∀ d q value dest pos start width count,
    HintAt d q (.windowsExp value dest pos start width count) →
    WalkMem.windowsExpFields d q value dest pos start width count
  /-- `Inverse`'s fields: `value` the `u32` at `4`, `dst` the `u32` at `8`. -/
  hintAt_inverse : ∀ d q value dst, HintAt d q (.inverse value dst) →
    WordAt d (q + 4#64) 4 value ∧ WordAt d (q + 8#64) 4 dst
  /-- `WitnessStack`'s fields: `base`, `len` the `u32`s at `4`, `8`. -/
  hintAt_witnessStack : ∀ d q nm base len, HintAt d q (.witnessStack nm base len) →
    WalkMem.witnessStackFields d q base len
  /-- `WitnessHeap`'s fields: `ptr`, `lo`, `len` the `u32`s at `4`, `8`, `12`. -/
  hintAt_witnessHeap : ∀ d q nm ptr lo len, HintAt d q (.witnessHeap nm ptr lo len) →
    WalkMem.witnessHeapFields d q ptr lo len
  /-- `FieldLimbs`' fields: `value`, `base`, `len` the `u32`s at `4`, `8`, `12`. -/
  hintAt_fieldLimbs : ∀ d q value base len, HintAt d q (.fieldLimbs value base len) →
    WalkMem.fieldLimbsFields d q value base len
  /-- `Xor`'s and `Mul`'s fields: `a` the `u32` at `4`, `b` and `c` the low and high `u32`s of
  the word at `8`. -/
  opAt_arith : ∀ d q op a b c, OpAt d q op → (op = .xor a b c ∨ op = .mul a b c) →
    WordAt d (q + 4#64) 4 a ∧ WordAt d (q + 8#64) 4 b ∧ WordAt d (q + 12#64) 4 c
  /-- `Set`'s fields: `o` the `u32` at `4`, `k`'s three lanes the words at `8`, `16`, `24`. -/
  opAt_set : ∀ d q o (k : E), OpAt d q (.set o k) →
    WordAt d (q + 4#64) 4 o ∧ WordAt d (q + 8#64) 8 k.c0.lane.toNat ∧
      WordAt d (q + 16#64) 8 k.c1.lane.toNat ∧ WordAt d (q + 24#64) 8 k.c2.lane.toNat
  /-- `Jump`'s fields: `oc` the `u32` at `4`, `od` and `of` the low and high `u32`s of the word
  at `8`. -/
  opAt_jump : ∀ d q oc od of, OpAt d q (.jump oc od of) →
    WordAt d (q + 4#64) 4 oc ∧ WordAt d (q + 8#64) 4 od ∧ WordAt d (q + 12#64) 4 of
  /-- `Deref`'s fields: `mode`'s byte at `1`, `o1`, `o2`, `o3` the `u32`s at `4`, `8`, `12`
  (`WalkMem.derefFields`). -/
  opAt_deref : ∀ d q o1 o2 o3 mode, OpAt d q (.deref o1 o2 o3 mode) →
    WalkMem.derefFields d q o1 o2 o3 mode
  /-- `Keccak`'s fields: the flags from byte `1`, the ten offsets the `u32`s from `8`
  (`WalkMem.keccakFields`). -/
  opAt_keccak : ∀ d q mo tail b8 cap out x flags, OpAt d q (.keccak mo tail b8 cap out x flags) →
    WalkMem.keccakFields d q mo tail b8 cap out x flags

/-! ## The call -/

/-- **A call of `walk::<Segment>`**: the kits, the runtime and the walk's stack `S`, the entry
state `m0`, the plan, its layout `ph` (`PlanAt`'s: the prologue reads `at`, the lists, the
streams' indices and the program off the plan, directives 89 to 100; the dispatch the ops off the
program), the stop; the segment's pages `pg` at `pgt` (`n` of them), its g-power table at `ga`
(header `gh`). -/
structure Ctx where
  K : WalkKit GPow
  LK : LoopKit
  rt : Runtime
  S : Nat
  m0 : MachineData
  plan : Plan
  ph : PlanHdr
  stop : Stop
  pg : Nat → BitVec 64
  pgt : BitVec 64
  ga : BitVec 64
  n : Nat
  gh : GPowHdr
  /-- Each pc's hint list's pointers, which the prologue's `at` and lists give (`ListPtrs`): the
  hints' and their streams' indices' (`streams + 4 first`). -/
  lp : Nat → BitVec 64 × BitVec 64
  /-- The plan's hints well formed, none a print hint (`SegWalkPre.planWF`). -/
  planWF : PlanWF plan

/-- The frame below the entry's RSP: six pushes and `2744` bytes. -/
abbrev walkFrame : Nat := 2792

namespace Ctx

variable (c : Ctx)

/-- RSP in the loop. -/
def R : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 walkFrame

/-- The handlers' callees' stack: the walk's, less the frame and the return slot of a call from
`R`. -/
def hS : Nat := c.S - (walkFrame + 8)

/-- The result's address (RDI at the entry). -/
def res : BitVec 64 := reg c.m0 .rdi

/-- The plan's (RSI). -/
def pl : BitVec 64 := reg c.m0 .rsi

/-- The segment's (RDX). -/
def sa : BitVec 64 := reg c.m0 .rdx

/-- The `Run`'s (RCX). -/
def ra : BitVec 64 := reg c.m0 .rcx

/-- The `Vec<Lanes>`'s (R8). -/
def la : BitVec 64 := reg c.m0 .r8

/-- The stop's (R9). -/
def stp : BitVec 64 := reg c.m0 .r9

/-- The address of the frame's byte `o`. -/
def slot (o : Nat) : BitVec 64 := c.R + BitVec.ofNat 64 o

/-- The regions the loop writes beside the objects' blocks and the segment's machine: the frame,
the result, the `Run` (its placeholders), the `Vec<Lanes>`'s header. -/
def fixedRegs : List Region :=
  [frameReg c.R, (c.res, walkResBytes), (c.ra, runBytes), (c.la, 24)]

end Ctx

/-! ## The loop's state -/

/-- **The loop's state**: the runtime's; the model's (the segment's machine `mem`, the run `r`, the
Keccak steps `ks`); the segment's tables `h`, `bounded_dlog`'s `tb`; the taken streams' `Vec` (`hs`,
entries' slices `ent`), the bytecode counts' (`hc`, `pcs` counts), the rows' tables `rs`, the
Keccak steps' blocks `lb`. -/
structure LS where
  σ : RtState
  mem : SegMem GPow
  r : Run
  ks : Array KeccakState
  h : SegHdrs
  tb : Option GPowHdr
  hs : VecHdr
  ent : Nat → BitVec 64 × Nat
  hc : VecHdr
  pcs : Nat
  rs : Nat → RowTable
  lb : List Region

/-- The blocks the loop holds beside the segment's: the taken streams' and counts', the rows', the
Keccak steps'. -/
def LS.blocks (s : LS) : List Region :=
  s.hs.block 40 ++ s.hc.block 4 ++ rowBlocks s.rs ++ s.lb

/-- The regions of a state of the loop: the fixed ones, the segment's machine's, the blocks. -/
def LS.regions (c : Ctx) (s : LS) : List Region :=
  c.fixedRegs ++ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g ++ s.blocks

/-- The handler's context at the loop's state `s` at `m`, the hint (or op) at `q` of stream `sid`. -/
def Ctx.hctx (c : Ctx) (s : LS) (q : BitVec 64) (sid : Nat) (m : MachineData) : HCtx where
  rt := c.rt
  S := c.hS
  σ := s.σ
  sa := c.sa
  h := s.h
  s := s.mem
  pg := c.pg
  pgt := c.pgt
  ga := c.ga
  n := c.n
  gh := c.gh
  tb := s.tb
  R := c.R
  q := q
  fp := s.r.fp
  prog := c.ph.program.toNat
  pc := s.r.pc
  sid := sid
  m0 := m

/-- An op handler's context at `s`, the op at `q`, its count `cnt`. -/
def Ctx.octx (c : Ctx) (s : LS) (q : BitVec 64) (cnt : Nat) (m : MachineData) : OpCtx :=
  { c.hctx s q 0 m with cnt := cnt, rs := s.rs }

/-! ## The frame's locals -/

/-- **The loop's fixed locals**, `(offset, bytes, value)` in the frame at `R` (directives 8 to
119): the `Vec<Lanes>` (`1328`), the result (`16`), the program (`88`), `ending_pc` less one
(`520`, `u32`), the taken streams' capacity, pointer and length (`1344`, `824`, `480`), the
bytecode counts' (`1336`, `1112`, `1360`), the profile's capacity (`1120`, `None`), the plan's
slices (`at` `1488`, `1480`; the lists `1472`, `1096`; the lists' streams `1848`, `1464`),
`2^60 - 1` (`1808`), the `Run` and its rows (`1824`, `1816`), the segment's cache, pending counts
and fixups (`496`, `176`, `488`), the segment (`0`). -/
def slotWords (c : Ctx) (s : LS) : List (Nat × Nat × Nat) :=
  [(1328, 8, c.la.toNat), (16, 8, c.res.toNat), (88, 8, c.ph.program.toNat),
    (520, 4, c.plan.prog.size - 1), (1344, 8, s.hs.cap.toNat), (824, 8, s.hs.ptr.toNat),
    (480, 8, s.r.streams.size), (1336, 8, s.hc.cap.toNat), (1112, 8, s.hc.ptr.toNat),
    (1360, 8, s.pcs), (1120, 8, 2 ^ 64 - 1), (1488, 8, c.ph.atp.toNat), (1480, 8, c.plan.prog.size),
    (1472, 8, c.ph.lists.toNat), (1096, 8, c.ph.nLists), (1848, 8, c.ph.streams.toNat),
    (1464, 8, c.ph.nStreams), (1808, 8, 2 ^ 60 - 1), (1824, 8, c.ra.toNat),
    (1816, 8, (c.ra + 48#64).toNat), (496, 8, (c.sa + 192#64).toNat),
    (176, 8, (c.sa + 48#64).toNat), (488, 8, (c.sa + 24#64).toNat), (0, 8, c.sa.toNat)]

/-- The stop's tag word (`enum Stop`). -/
def stopTag : Stop → Nat
  | .never => 0
  | .first => 1
  | .at .. => 2

/-- **The stop's fields in the frame** (directives 77 to 88): the tag (`1392`, `u32`), its pc
(`1088`, `u32`), pops (`1840`), stream (`1456`) and the stream's address in the taken streams
(`1832`); the fields are read for any tag, and are the stop's for `Stop::At`. -/
def StopSlots (c : Ctx) (s : LS) (d : DataMem) : Prop :=
  WordAt d (c.slot 1392) 4 (stopTag c.stop) ∧ ∃ spc sst pops : Nat,
    WordAt d (c.slot 1088) 4 spc ∧ WordAt d (c.slot 1456) 8 sst ∧ WordAt d (c.slot 1840) 8 pops ∧
    WordAt d (c.slot 1832) 8 (s.hs.ptr + BitVec.ofNat 64 (40 * sst)).toNat ∧ sst < 2 ^ 32 ∧
    ∀ p q n, c.stop = .at p q n → spc = p ∧ sst = q ∧ pops = n

/-- The entry's callee-saved registers and return address, pushed at the frame's top. -/
def SavedSlots (c : Ctx) (d : DataMem) : Prop :=
  WordAt d (c.slot 2744) 8 (reg c.m0 .rbx).toNat ∧ WordAt d (c.slot 2752) 8 (reg c.m0 .r12).toNat ∧
    WordAt d (c.slot 2760) 8 (reg c.m0 .r13).toNat ∧ WordAt d (c.slot 2768) 8 (reg c.m0 .r14).toNat ∧
    WordAt d (c.slot 2776) 8 (reg c.m0 .r15).toNat ∧ WordAt d (c.slot 2784) 8 (reg c.m0 .rbp).toNat ∧
    WordAt d (c.slot 2792) 8 (retOf c.m0).toBitVec.toNat

/-- **The loop's fixed locals hold** (`slotWords`, the stop's, the saved registers). -/
def Slots (c : Ctx) (s : LS) (d : DataMem) : Prop :=
  (∀ w ∈ slotWords c s, WordAt d (c.slot w.1) w.2.1 w.2.2) ∧ StopSlots c s d ∧ SavedSlots c d

/-- The fixed locals' offsets and sizes (`slotWords`'). -/
def slotOffs : List (Nat × Nat) :=
  [(1328, 8), (16, 8), (88, 8), (520, 4), (1344, 8), (824, 8), (480, 8), (1336, 8), (1112, 8),
    (1360, 8), (1120, 8), (1488, 8), (1480, 8), (1472, 8), (1096, 8), (1848, 8), (1464, 8),
    (1808, 8), (1824, 8), (1816, 8), (496, 8), (176, 8), (488, 8), (0, 8)]

/-- The frame bytes of the fixed locals, the stop's and the saved registers: a handler leaves
them. -/
def slotBytes (c : Ctx) (p : BitVec 64) : Prop :=
  (∃ w ∈ slotOffs, InRange (c.slot w.1) w.2 p) ∨ InRange (c.slot 1392) 4 p ∨
    InRange (c.slot 1088) 4 p ∨ InRange (c.slot 1840) 8 p ∨ InRange (c.slot 1456) 8 p ∨
    InRange (c.slot 1832) 8 p ∨ InRange (c.slot 2744) 56 p

/-- **An iteration's locals**, from the head's tests (directives 132 to 205) to the step's end: the
pc (`12`, `u32`; `184`; `136`, `u32`), `fp` zero-extended (`64`), the program (`128`), the
product's reduction constant `27` (`96`, an `xmm` spill). -/
def IterLocals (c : Ctx) (pc fp : Nat) (d : DataMem) : Prop :=
  WordAt d (c.slot 12) 4 pc ∧ WordAt d (c.slot 184) 8 pc ∧ WordAt d (c.slot 136) 4 pc ∧
    WordAt d (c.slot 64) 8 fp ∧ WordAt d (c.slot 128) 8 c.ph.program.toNat ∧
    WordAt d (c.slot 96) 8 27 ∧ WordAt d (c.slot 104) 8 0

/-- The iteration's locals' bytes. -/
def iterBytes (c : Ctx) (p : BitVec 64) : Prop :=
  InRange (c.slot 12) 4 p ∨ InRange (c.slot 184) 8 p ∨ InRange (c.slot 136) 4 p ∨
    InRange (c.slot 64) 8 p ∨ InRange (c.slot 128) 8 p ∨ InRange (c.slot 96) 8 p ∨
    InRange (c.slot 104) 8 p

/-- **The hint loop's locals** (directives 222 to 261): the hint's index `i` (`112`), the hints'
count (`792`), the hints' pointer `hp` (`472`), their streams' pointer `sp` (`512`). -/
def HintLoop (c : Ctx) (i n : Nat) (hp sp : BitVec 64) (d : DataMem) : Prop :=
  WordAt d (c.slot 112) 8 i ∧ WordAt d (c.slot 792) 8 n ∧ WordAt d (c.slot 472) 8 hp.toNat ∧
    WordAt d (c.slot 512) 8 sp.toNat

/-- The hint loop's locals' bytes. -/
def hintLoopBytes (c : Ctx) (p : BitVec 64) : Prop :=
  InRange (c.slot 112) 8 p ∨ InRange (c.slot 792) 8 p ∨ InRange (c.slot 472) 8 p ∨
    InRange (c.slot 512) 8 p

/-! ## The objects -/

/-- **The taken streams and bytecode counts**: stream `i` at `hs.ptr + 40 i` (`StreamAt`, its
entries `K.Entries`), the counts' `pcs` words (`u32`), at least one per op; each stream's name on
the shared reads (`StreamNameIn`), which `Stream::pop`'s failing paths format, its length one of the entry's (`NameFrom`). -/
def TakenAt (c : Ctx) (s : LS) (d : DataMem) : Prop :=
  s.r.streams.size ≤ s.hs.cap.toNat ∧ s.hs.cap.toNat < 2 ^ 63 ∧
    (∀ i (hi : i < s.r.streams.size),
      StreamAt d (s.hs.ptr + BitVec.ofNat 64 (40 * i)) (s.ent i) s.r.streams[i] ∧
      c.K.Entries d (s.ent i) s.r.streams[i]) ∧
    s.pcs ≤ s.hc.cap.toNat ∧ c.plan.prog.size ≤ s.pcs ∧
    (∀ i < s.pcs, WordAt d (s.hc.ptr + BitVec.ofNat 64 (4 * i)) 4 (s.r.bytecodeCount i)) ∧
    ∀ i < s.r.streams.size, StreamNameIn c.K.reads d (s.hs.ptr + BitVec.ofNat 64 (40 * i)) ∧
      NameFrom c.m0.dmem c.ra d (s.hs.ptr + BitVec.ofNat 64 (40 * i))

/-- **The pointers of `pc`'s hint list** in the plan's layout: `at[pc] = j` (one past the list's
index), the list's hints at `hp` (its word at `0`), its first stream's index `first` (at `16`), its
streams' indices from `sp = streams + 4 first`. -/
def ListPtrs (c : Ctx) (d : DataMem) (pc : Nat) (hp sp : BitVec 64) : Prop :=
  ∃ j first : Nat, WordAt d (c.ph.atp + BitVec.ofNat 64 (4 * pc)) 4 j ∧ 0 < j ∧
    WordAt d (c.ph.lists + BitVec.ofNat 64 (32 * (j - 1))) 8 hp.toNat ∧
    WordAt d (c.ph.lists + BitVec.ofNat 64 (32 * (j - 1)) + 16#64) 8 first ∧
    sp = c.ph.streams + BitVec.ofNat 64 (4 * first)

/-- **The plan's ranges the loop reads**, `(address, bytes)`: the plan's header words (`pl + 8` to
`pl + 80`), the program's ops' pointer and length (`program + 8`, 16 bytes); per op, its `at` entry
(4 bytes) and its 48 bytes; per list, its 28 bytes; per pc's list `l`, its hints (40 bytes each)
and their streams' indices (4 bytes each). -/
def PlanRange (c : Ctx) (q : BitVec 64 × Nat) : Prop :=
  q = (c.pl + 8#64, 72) ∨ q = (c.ph.program + 8#64, 16) ∨
  (∃ pc < c.plan.prog.size, q = (c.ph.atp + BitVec.ofNat 64 (4 * pc), 4) ∨
    q = (c.ph.ops + BitVec.ofNat 64 (48 * pc), 48)) ∨
  (∃ i < c.ph.nLists, q = (c.ph.lists + BitVec.ofNat 64 (32 * i), 28)) ∨
  (∃ pc < c.plan.prog.size, ∃ l, c.plan.lists pc = some l ∧ ∃ i < l.hints.length,
    q = ((c.lp pc).1 + BitVec.ofNat 64 (40 * i), 40) ∨ q = ((c.lp pc).2 + BitVec.ofNat 64 (4 * i), 4))

/-- **What the plan's hints point to**, each pc's list's hints at `lp` (the `i`th's 40 bytes at
`(lp pc).1 + 40 i`): what a hint's fields point to (`hintRefs`, `AllocArm`'s sizes) among the
shared reads `reads`, and an `AllocArm`'s fields in full (`allocArmFields`, its sizes past the 40
bytes `LoopKit.HintAt` states). -/
def RefsOk (reads : BitVec 64 → Prop) (d : DataMem) (lp : Nat → BitVec 64 × BitVec 64)
    (plan : Plan) : Prop :=
  ∀ pc < plan.prog.size, ∀ l, plan.lists pc = some l → ∀ i (hi : i < l.hints.length),
    (∀ p, WalkMem.hintRefs d ((lp pc).1 + BitVec.ofNat 64 (40 * i)) l.hints[i].1 p → reads p) ∧
    ∀ ptr sel sizes, l.hints[i].1 = .allocArm ptr sel sizes →
      WalkMem.allocArmFields d ((lp pc).1 + BitVec.ofNat 64 (40 * i)) ptr sel sizes

/-- **The program's sites** (`SitesAt`, which `ExecError::new` reads): their bytes (`sitesFoot`)
data memory none of the runtime's, of what the loop writes (its regions, `TABLE`'s memory) or of
the callees' stack. -/
def SitesOk [Kraken.Labels] (c : Ctx) (s : LS) (d : DataMem) : Prop :=
  SitesAt d (BitVec.ofNat 64 c.ph.program.toNat) ∧
    ∀ p, sitesFoot d (BitVec.ofNat 64 c.ph.program.toNat) p → ¬ s.σ.own p ∧
      ¬ InRegions (s.regions c) p ∧ ¬ TableMem s.tb p ∧
      ¬ InRange (c.R - BitVec.ofNat 64 (c.hS + 8)) (c.hS + 16) p

/-- An empty table of rows, as `RowSet::new` leaves it: the chunks' `Vec` of capacity `0`, its
dangling pointer `8`, no chunk, count `0`. -/
def emptyRowTable : RowTable := ⟨⟨0#64, 8#64⟩, [], 0⟩

/-- The regions of a state of the loop that the shared reads keep off: the fixed ones, the
segment, the page pointers, the pages, the segment's blocks and the loop's (`LS.regions` but the
g-power table and its blocks, which the shared reads hold). -/
def LS.ownRegions (c : Ctx) (s : LS) : List Region :=
  c.fixedRegs ++ (c.sa, segBytes) :: (c.pgt, 8 * c.n) :: pageRegs c.pg c.n ++ s.h.blocks ++ s.blocks

/-- **The objects hold the loop's state `s`** in `d`: the segment's machine (`SegOn`'s `held`, as
`On` states it), the frame apart from it (`FrameOk`), the lookups apart from `TABLE`; `fp`,
`next_free` (`u32` at `124`, `524`) and the step count (`1384`); the taken streams and counts, the
rows (`RowsAt`, apart from the machine's regions, its empty groups, `TABLE` and the callees'
stack), the Keccak steps (`LK.Lanes`); the run's placeholders at `ra` (the prologue's zeros); the
plan (`Shared`) and the program's sites; the blocks live, the regions pairwise apart, none the
runtime's or a GOT slot, apart from `TABLE` and the plan's reads, the blocks off the callees'
stack. -/
structure Held [Kraken.Labels] (c : Ctx) (s : LS) (d : DataMem) : Prop where
  frame : FrameOk s.σ d c.R c.sa s.h s.mem c.pg c.pgt c.ga c.n c.gh s.tb
  lookupsOff : ∀ l ∈ lookupLabels, OffTable s.tb [(addrOf l, 16)]
  fp : WordAt d (c.slot 124) 4 s.r.fp
  nextFree : WordAt d (c.slot 524) 4 s.r.nextFree
  steps : WordAt d (c.slot 1384) 8 s.r.steps
  taken : TakenAt c s d
  rows : RowsAt s.σ d c.R s.mem.seg s.rs
  rowsSeg : ∀ b ∈ rowBlocks s.rs,
    ∀ r ∈ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g, Apart b.1 b.2 r.1 r.2
  /-- The empty tables' static groups apart from the loop's fixed regions and blocks. -/
  emptyOff : ∀ e ∈ emptyCtrls s.h, ∀ r ∈ c.fixedRegs ++ s.blocks, Apart e 16 r.1 r.2
  rowsTable : OffTable s.tb (rowBlocks s.rs)
  lanes : c.LK.Lanes d c.la s.ks s.lb
  /-- The run's placeholders at `ra`, as the prologue leaves them: the taken streams' and counts'
  `Vec`s empty (directives 27 to 29, 36 to 38), the profile `None` (`-1` at `240`, directive 45),
  the `RowSet` six empty tables (directives 58 to 76). -/
  places : WordAt d c.ra 8 0 ∧ WordAt d (c.ra + 8#64) 8 8 ∧ WordAt d (c.ra + 16#64) 8 0 ∧
    WordAt d (c.ra + 24#64) 8 0 ∧ WordAt d (c.ra + 32#64) 8 4 ∧ WordAt d (c.ra + 40#64) 8 0 ∧
    (∀ t < 6, RowTableAt d (c.ra + BitVec.ofNat 64 (48 + 32 * t)) emptyRowTable) ∧
    WordAt d (c.ra + 240#64) 8 (2 ^ 64 - 1)
  shared : c.K.Shared d c.pl c.ga c.plan s.mem.mem.g
  /-- The plan at `pl` in the layout `ph`, the hints' and ops' fields by `LK`'s encodings. -/
  plan : PlanAt c.LK.HintAt c.LK.OpAt d c.pl c.ph c.plan
  /-- Each pc's hint list at the pointers `lp`. -/
  lists : ∀ pc < c.plan.prog.size, ∀ l, c.plan.lists pc = some l →
    ListPtrs c d pc (c.lp pc).1 (c.lp pc).2
  /-- The plan's ranges the loop reads: not wrapping, among the shared reads. -/
  planReads : ∀ q, PlanRange c q → NoWrap q.1 q.2 ∧ ∀ j < q.2, c.K.reads (q.1 + BitVec.ofNat 64 j)
  /-- What the hints point to, and `AllocArm`'s sizes. -/
  refs : RefsOk c.K.reads d c.lp c.plan
  sites : SitesOk c s d
  /-- The jump tables (`SegJtAt`): read-only data, none the runtime's or a GOT slot, apart from
  the loop's regions, `TABLE` and its blocks, and the callees' stack. -/
  jt : SegJtAt d ∧ ∀ r ∈ segJtRegions, NoWrap r.1 r.2 ∧ NotOwned s.σ [r] ∧ GotApart r.1 r.2 ∧
    (∀ q ∈ s.regions c, Apart r.1 r.2 q.1 q.2) ∧ OffTable s.tb [r] ∧
    Apart r.1 r.2 (c.R - 8#64 - BitVec.ofNat 64 c.hS) (c.hS + 16)
  /-- The strings `ExecError::new` reads (`ErrBytesAt`): read-only data, none the runtime's, apart
  from the loop's regions, `TABLE` and its blocks, and the callees' stack. -/
  errConsts : ErrBytesAt d ∧ ∀ r ∈ errConstRegions, NoWrap r.1 r.2 ∧ NotOwned s.σ [r] ∧
    (∀ q ∈ s.regions c, Apart r.1 r.2 q.1 q.2) ∧ OffTable s.tb [r] ∧
    Apart r.1 r.2 (c.R - 8#64 - BitVec.ofNat 64 c.hS) (c.hS + 16)
  /-- `KECCAK`'s tables (`WalkMem.KeccakConsts`), as the strings: read-only data, none the
  runtime's, apart from the loop's regions, `TABLE` and its blocks, and the callees' stack. -/
  kconsts : WalkMem.KeccakConsts d ∧ ∀ r ∈ keccakRoRegions, NoWrap r.1 r.2 ∧ NotOwned s.σ [r] ∧
    (∀ q ∈ s.regions c, Apart r.1 r.2 q.1 q.2) ∧ OffTable s.tb [r] ∧
    Apart r.1 r.2 (c.R - 8#64 - BitVec.ofNat 64 c.hS) (c.hS + 16)
  live : BlocksLive s.σ d s.blocks
  mapped : ∀ r ∈ c.fixedRegs, Mapped d r.1 r.2
  disj : Disjoint (s.regions c)
  notOwned : NotOwned s.σ (c.fixedRegs ++ s.blocks)
  got : ∀ r ∈ c.fixedRegs ++ s.blocks, GotApart r.1 r.2
  offTable : OffTable s.tb (c.fixedRegs ++ s.blocks)
  /-- The shared reads none of the loop's regions but the g-power table's (`LS.ownRegions`). -/
  reads : ∀ p, InRegions (s.ownRegions c) p → ¬ c.K.reads p
  readsOk : ∀ p, c.K.reads p → ¬ s.σ.own p ∧ (d.get? p).isSome ∧ ¬ TableMem s.tb p ∧
    ¬ InRange (c.R - BitVec.ofNat 64 (c.hS + 8)) (c.hS + 16) p
  pos : ∀ b ∈ s.blocks, 0 < b.2
  /-- The fixed regions past the frame and the loop's blocks apart from the read-only data its
  calls read (`RoByte`): what a step writes there is no constant. The static empty groups are not
  `RoByte`'s: `emptyOff` states them apart. -/
  regionsRo : ∀ r ∈ c.fixedRegs.tail ++ s.blocks, ∀ p, InRange r.1 r.2 p → ¬ SegWalk.RoByte p
  stack : ∀ r ∈ s.blocks ++ c.fixedRegs.tail,
    Apart r.1 r.2 (c.R - 8#64 - BitVec.ofNat 64 c.hS) (c.hS + 16)

/-- The rows' blocks apart from the empty tables' static groups (`Held.emptyOff`). -/
theorem Held.rowsEmpty [Kraken.Labels] {c : Ctx} {s : LS} {d : DataMem} (H : Held c s d) :
    ∀ b ∈ rowBlocks s.rs, ∀ e ∈ emptyCtrls s.h, Apart b.1 b.2 e 16 := fun b hb e he ↦ by
  have := H.emptyOff e he b (List.mem_append_right _ (by simp [LS.blocks, hb]))
  unfold Apart at this ⊢; omega

/-- The loop's blocks apart from the read-only data (`Held.regionsRo`). -/
theorem Held.blocksRo [Kraken.Labels] {c : Ctx} {s : LS} {d : DataMem} (H : Held c s d) :
    ∀ b ∈ s.blocks, ∀ p, InRange b.1 b.2 p → ¬ SegWalk.RoByte p := fun b hb ↦
  H.regionsRo b (List.mem_append_right _ hb)

/-- The fixed regions past the frame apart from the read-only data (`Held.regionsRo`). -/
theorem Held.fixedRo [Kraken.Labels] {c : Ctx} {s : LS} {d : DataMem} (H : Held c s d) :
    ∀ r ∈ c.fixedRegs.tail, ∀ p, InRange r.1 r.2 p → ¬ SegWalk.RoByte p := fun r hr ↦
  H.regionsRo r (List.mem_append_left _ hr)

/-- **At a state of the loop**: RSP `R` (16-aligned), the direction flag clear, the segment's
machine on its segment for calls with `hS` bytes of stack (and the return slot) (`SegOn`), the
objects (`Held`), the fixed locals; R15 `free`'s address, which the prologue loads (directive 113)
and the error exit calls through (`callq *%r15`). -/
structure On [Kraken.Labels] (c : Ctx) (s : LS) (m : MachineData) : Prop where
  rsp : rspOf m = c.R
  align : c.R.toNat % 16 = 0
  df : m.df = false
  on : SegOn c.rt (c.hS + 8) s.σ c.sa s.h s.mem c.pg c.pgt c.ga c.n c.gh s.tb m
  held : Held c s m.dmem
  slots : Slots c s m.dmem
  r15 : reg m .r15 = (Kraken.label! "free").toBitVec

/-- **A step of the loop** from `s` at `m` to `s'` at `m'`, handing out the error's blocks `eb`:
memory changed only in the loop's fixed regions, what a call on the segment writes, `TABLE`'s
memory and the callees' stack below the frame; the runtime owns only what it owned, what was
unmapped and the old blocks; the blocks swapped (the segment's, the loop's), each new one (and
`TABLE`'s, if built, and `eb`) handed out; the segment's machine stepped (its memory's g-power
table kept, its empty tables' static groups old ones); the taken parts' headers kept. -/
structure Step [Kraken.Labels] (c : Ctx) (s s' : LS) (eb : List Region) (m m' : MachineData) :
    Prop where
  frame : ProverX64V3Clmul.KeccakGkr.Frame c.rt s.σ s'.σ (fun p ↦ InRegions c.fixedRegs p ∨
      SegW c.sa s.h s.mem.seg c.pg c.n p ∨ TableMem s'.tb p ∨
      InRange (c.R - BitVec.ofNat 64 (c.hS + 8)) (c.hS + 8) p)
    (fun p ↦ InRegions s.h.blocks p ∨ InRegions s.blocks p) m m'
  live : LiveSwap s.σ s'.σ (s.h.blocks ++ s.blocks)
    (s'.h.blocks ++ s'.blocks ++ tableNew s.tb s'.tb ++ eb)
  handed : ∀ b ∈ s'.h.blocks ++ s'.blocks ++ tableNew s.tb s'.tb ++ eb,
    b ∈ s.h.blocks ++ s.blocks ∨
      Handed (c.hS + 8) s.σ s'.σ (fun p ↦ InRegions s.h.blocks p ∨ InRegions s.blocks p) m m' b.1 b.2
  table : TableStep s.tb s'.tb
  g : s'.mem.mem.g = s.mem.mem.g
  empty : ∀ e ∈ emptyCtrls s'.h, e ∈ emptyCtrls s.h
  taken : s'.hs = s.hs ∧ s'.ent = s.ent ∧ s'.hc = s.hc ∧ s'.pcs = s.pcs
  /-- The hole stays unmapped (`HoleKept`: the handler's `SegStep.hole`, a walk's writes to data
  memory). -/
  hole : HoleKept m m'

/-- A handler leaves the frame's locals: the fixed ones, the iteration's (`hl`: the hint loop's
too). -/
def KeepsLocals (c : Ctx) (hl : Bool) (m m' : MachineData) : Prop :=
  ∀ p, slotBytes c p ∨ iterBytes c p ∨ (hl ∧ hintLoopBytes c p) → m'.dmem.get? p = m.dmem.get? p

/-- An op handler leaves the fixed locals (the iteration's it may reuse: the loop's head writes
them again). -/
def KeepsSlots (c : Ctx) (m m' : MachineData) : Prop :=
  ∀ p, slotBytes c p → m'.dmem.get? p = m.dmem.get? p

end

public section

/-- A stream's name and where its length comes from stay where memory agrees on the stream's 40 bytes. -/
theorem names_agree {R : BitVec 64 → Prop} {d0 d d' : DataMem} {a0 a : BitVec 64} (h : StreamNameIn R d a ∧ NameFrom d0 a0 d a)
    (hag : ∀ p, InRange a 40 p → d'.get? p = d.get? p) : StreamNameIn R d' a ∧ NameFrom d0 a0 d' a :=
  ⟨h.1.agree hag, h.2.keep fun i hi ↦ hag _ (inRange_off0 (by omega))⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
