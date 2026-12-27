module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Op
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Execute.WalkMem.Plan
public import ProverX64V3Clmul.Execute.WalkMem.Fields
public import ProverX64V3Clmul.Execute.WalkMem.Rows
public import ProverX64V3Clmul.Execute.SegWalk.HeldAgree
public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverX64V3Clmul.KeccakGkr.Blocks
public import ProverX64V3Clmul.Hints.Words
public import ProverAsm.Model.Hints.Equiv
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Rt

/-!
# `walk::<Segment>`'s loop (x86-64): the call and the loop's kit

- `Ctx`: what a call fixes: the entry state, the plan and its layout;
- `LoopKit`: how a hint's and an op's fields and the lanes lie in memory;
- `OpAt`, `PlanRange`, `RefsOk`: an op, the ranges of the plan that the loop reads, and the references of a hint.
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
`ks'`: unchanged (its 24 bytes and its block's bytes kept), or one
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
  /-- Each pc's hint list's pointers, which the prologue's `at` and lists give: the
  hints' and their streams' indices' (`streams + 4 first`). -/
  lp : Nat → BitVec 64 × BitVec 64
  /-- The plan's hints well formed, none a print hint (`SegWalkPre.planWF`). -/
  planWF : PlanWF plan

namespace Ctx

variable (c : Ctx)

/-- The plan's (RSI). -/
def pl : BitVec 64 := reg c.m0 .rsi

end Ctx

/-! ## The loop's state -/

/-! ## The frame's locals -/

/-! ## The objects -/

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

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
