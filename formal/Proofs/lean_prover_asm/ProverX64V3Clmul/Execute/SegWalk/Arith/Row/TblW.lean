module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Contract
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Cuts

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: a table's walks

`MUL`'s and `XOR`'s drains and row pushes are the same code at other directives and frame
offsets. `TblW T` gathers table `T`'s walks (their leaves with `T`'s directives and offsets), the
checks (`drainOk`) and the leaves' writes, so that one proof covers both tables: `tblWM`,
`tblWX`.

The leaves' tests:

| test | meaning |
|---|---|
| `lenZ` | the pending counts' length `0` |
| `roomC` | the fixups not full |
| `endC` | past the last pending count |
| `chunkC` | the row's index a multiple of `2^14`: a new chunk |
| `nullC` | `malloc`'s block null |
| `fullC T` | the chunks' `Vec` not full |
| `rowRoomC` | the last chunk not full |
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.RowKit (fixupGrowOneSym)

@[expose] public section

def lenZ : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 1 64 8) (.load 1 64 8)) (.lit 0)
def roomC : SBool := (SBool.cmp .eq .W64 (.var 42) (.load 1 24 8)).not
def endC : SBool := .cmp .eq .W64 (.bin .add .W64 (.var 41) (.lit 0)) (.var 44)
def chunkC : SBool := .cmp .eq .W64 (.bin .shl .W64 (.var 45) (.lit 50)) (.lit 0)
def nullC : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 48) (.var 48)) (.lit 0)
def fullC (T : Tbl) : SBool := (SBool.cmp .eq .W64 (.load 0 (T.off + 24) 8) (.load 0 (T.off + 8) 8)).not
def rowRoomC : SBool := (SBool.cmp .eq .W64 (.load 3 16 8) (.load 3 0 8)).not

/-- `RawVec<Drow>::grow_one`, a full chunk's (never called: `wHdr`'s second leaf is excluded). -/
def drowGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5trace4DrowE8grow_oneBS_"

/-- **Table `T`'s walks**, their checks and their leaves' writes. -/
structure TblW (T : Tbl) where
  tag0 : SState
  tag1 : SState
  loop0 : SState
  loop1 : SState
  grown : SState
  body : SState
  drained0 : SState
  drained1 : SState
  mret0 : SState
  mret1 : SState
  mret2 : SState
  pushed : SState
  hdrS : SState
  hdr0 : SState
  hdr1 : SState
  row : SState
  wTag : run code jt [T.loop, T.drained] T.tag (tagCut T).S = some
    [⟨[(lenZ, true)], tag0, .at T.drained⟩, ⟨[(lenZ, false)], tag1, .at T.loop⟩]
  wLoop : run code jt [T.body, T.grown] T.loop (loopCut T).S = some
    [⟨[(roomC, true)], loop0, .at T.body⟩, ⟨[(roomC, false)], loop1, .call fixupGrowOneSym T.grown⟩]
  wGrown : run code jt [T.body] T.grown (grownCut T).S = some [⟨[], grown, .at T.body⟩]
  wBody : run code jt [T.loop, T.drained] T.body (bodyCut T).S = some
    [⟨[(endC, true)], body, .at T.drained⟩, ⟨[(endC, false)], body, .at T.loop⟩]
  wDrained : run code jt [T.mret, T.hdr] T.drained (drainedCut T).S = some
    [⟨[(chunkC, true)], drained0, .call "malloc" T.mret⟩, ⟨[(chunkC, false)], drained1, .at T.hdr⟩]
  wMret : run code jt [T.pushed, 10657] T.mret (mretCut T).S = some
    [⟨[(nullC, true)], mret0, .at 10657⟩, ⟨[(fullC T, true), (nullC, false)], mret1, .at T.pushed⟩,
      ⟨[(fullC T, false), (nullC, false)], mret2, .call chunksGrowOneSym T.pushed⟩]
  wPushed : run code jt [T.pushed + 4] T.pushed (pushedCut T).S = some
    [⟨[], pushed, .at (T.pushed + 4)⟩]
  wHdrS : run code jt [T.hdr] (T.pushed + 4) (hdrStore T).S = some [⟨[], hdrS, .at T.hdr⟩]
  wHdr : run code jt [T.row] T.hdr (hdrCut T).S = some
    [⟨[(rowRoomC, true)], hdr0, .at T.row⟩, ⟨[(rowRoomC, false)], hdr1, .call drowGrowOneSym T.row⟩]
  wRow : run code jt [9534] T.row (rowCut T).S = some [⟨[], row, .at 9534⟩]
  ok : drainOk T tag0 tag1 loop0 loop1 grown body drained0 drained1 mret1 mret2 pushed hdrS hdr0
    row = true
  mTag : tag0.mem = tagMem T ∧ tag1.mem = tagMem T
  mLoop : loop0.mem = [] ∧ loop1.mem = [⟨0, 0, 8, .retAddr⟩]
  mBody : body.mem = bodyMem T
  mDrained : drained0.mem = ⟨0, 0, 8, .retAddr⟩ :: drainedMem ∧ drained1.mem = drainedMem
  mMret : mret1.mem = [] ∧ mret2.mem = [⟨0, 0, 8, .retAddr⟩]
  mHdrS : hdrS.mem = hdrSMem T
  mRow : rowMemOk T row
  rsp : pushRsp mret0 drained1 mret1 pushed hdrS hdr0 row

/-- `MUL`'s. -/
def tblWM : TblW mulT where
  tag0 := wTagM.S0
  tag1 := wTagM.S1
  loop0 := wLoopM.S0
  loop1 := wLoopM.S1
  grown := wGrownM.S0
  body := wBodyM.S0
  drained0 := wDrainedM.S0
  drained1 := wDrainedM.S1
  mret0 := wMretM.S0
  mret1 := wMretM.S1
  mret2 := wMretM.S2
  pushed := wPushedM.S0
  hdrS := wHdrSM.S0
  hdr0 := wHdrM.S0
  hdr1 := wHdrM.S1
  row := wRowM.S0
  wTag := wTagM
  wLoop := wLoopM
  wGrown := wGrownM
  wBody := wBodyM
  wDrained := wDrainedM
  wMret := wMretM
  wPushed := wPushedM
  wHdrS := wHdrSM
  wHdr := wHdrM
  wRow := wRowM
  ok := ok_drainM
  mTag := mem_tagM
  mLoop := mem_loopM
  mBody := mem_bodyM
  mDrained := mem_drainedM
  mMret := mem_mretM
  mHdrS := mem_hdrSM
  mRow := mem_rowM
  rsp := rsp_pushM

/-- `XOR`'s. -/
def tblWX : TblW xorT where
  tag0 := wTagX.S0
  tag1 := wTagX.S1
  loop0 := wLoopX.S0
  loop1 := wLoopX.S1
  grown := wGrownX.S0
  body := wBodyX.S0
  drained0 := wDrainedX.S0
  drained1 := wDrainedX.S1
  mret0 := wMretX.S0
  mret1 := wMretX.S1
  mret2 := wMretX.S2
  pushed := wPushedX.S0
  hdrS := wHdrSX.S0
  hdr0 := wHdrX.S0
  hdr1 := wHdrX.S1
  row := wRowX.S0
  wTag := wTagX
  wLoop := wLoopX
  wGrown := wGrownX
  wBody := wBodyX
  wDrained := wDrainedX
  wMret := wMretX
  wPushed := wPushedX
  wHdrS := wHdrSX
  wHdr := wHdrX
  wRow := wRowX
  ok := ok_drainX
  mTag := mem_tagX
  mLoop := mem_loopX
  mBody := mem_bodyX
  mDrained := mem_drainedX
  mMret := mem_mretX
  mHdrS := mem_hdrSX
  mRow := mem_rowX
  rsp := rsp_pushX

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
