module

public import ProverX64V3Clmul.Execute.SegWalk.Held

/-!
# `walk::<Segment>`'s frame (x86-64)

`walk::<Segment>` keeps the loop's state in its frame: six pushes and 2744 bytes of locals below
the entry's return address, RSP `R` the frame's base in the loop (`R ≡ 0 mod 16`). A handler
piece reads its locals there (`HintLocals`) and calls the segment's functions with RSP `R - 8`.

- `HintLocals`: the locals the hint handlers read: the segment (`0(%rsp)`), `fp` (`64`, zero
  extended), the reduction's constant `27` (`96`, an `xmm` spill), the program (`128`) and the pc
  (`136`, `u32`), the cache's address (`496`).
- `FrameOk`: the frame's `2808` bytes (from `R - 8`, a callee's return slot) data memory, not
  wrapping, not the runtime's, apart from its GOT slots, from the segment's machine and from
  `TABLE`, its blocks and the constants the callees read (`HintsConsts`', `poolRegions`), and
  `walk::<Segment>`'s own (`segConsts`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem)

@[expose] public section

/-- The frame's bytes from a callee's return slot: `8`, 2744 bytes of locals, six pushes. -/
abbrev frameRegBytes : Nat := 2808

/-- The frame's region, from `R - 8`. -/
def frameReg (R : BitVec 64) : Region := (R - 8#64, frameRegBytes)

/-- **The hint loop's locals** at RSP `R`: the segment `sa`, `fp`, the constant `27`, the program
`prog`, the pc, the cache's address. -/
structure HintLocals (d : DataMem) (R sa : BitVec 64) (fp prog pc : Nat) : Prop where
  seg : WordAt d R 8 sa.toNat
  fpW : WordAt d (R + 64#64) 8 fp
  fpLt : fp < 2 ^ 32
  c27 : WordAt d (R + 96#64) 8 27 ∧ WordAt d (R + 104#64) 8 0
  progW : WordAt d (R + 128#64) 8 prog
  pcW : WordAt d (R + 136#64) 4 pc
  cache : WordAt d (R + 496#64) 8 (sa + 192#64).toNat

/-- **The frame at `R`** of a walk on the segment's machine: data memory not wrapping, none the
runtime's, apart from its GOT slots, the machine's regions and its empty groups, `TABLE` and its
blocks, the module's constants and the vtable's word. -/
structure FrameOk [Kraken.Labels] (σ : RtState) (d : DataMem) (R sa : BitVec 64) (h : SegHdrs)
    (s : SegMem GPow) (pg : Nat → BitVec 64) (pgt ga : BitVec 64) (n : Nat) (gh : GPowHdr)
    (tb : Option GPowHdr) : Prop where
  mapped : Mapped d (frameReg R).1 (frameReg R).2
  noWrap : NoWrap (frameReg R).1 (frameReg R).2
  notOwned : NotOwned σ [frameReg R]
  got : GotApart (frameReg R).1 (frameReg R).2
  seg : ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart (frameReg R).1 (frameReg R).2 r.1 r.2
  empty : ∀ c ∈ emptyCtrls h, Apart (frameReg R).1 (frameReg R).2 c 16
  table : OffTable tb [frameReg R]
  lookups : ∀ l ∈ lookupLabels, ∀ r ∈ [frameReg R], Apart (addrOf l) 16 r.1 r.2
  frob : Apart (addrOf Field.Inv.frobLabel) 6144 (frameReg R).1 (frameReg R).2
  errno : Apart errnoSlot 8 (frameReg R).1 (frameReg R).2
  vtable : Apart (addrOf vtableLabel + 32#64) 8 (frameReg R).1 (frameReg R).2
  pools : ∀ r ∈ poolRegions ++ HashTable.poolRegions cachePools,
    Apart r.1 r.2 (frameReg R).1 (frameReg R).2
  segConsts : ∀ r ∈ HashTable.poolRegions segConsts, Apart r.1 r.2 (frameReg R).1 (frameReg R).2

end

end ProverX64V3Clmul.Execute.SegWalk
