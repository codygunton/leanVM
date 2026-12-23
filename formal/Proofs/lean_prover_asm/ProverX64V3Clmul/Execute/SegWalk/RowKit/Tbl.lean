module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Leaf
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Contract

/-!
# An opcode handler's row (x86-64): a table's facts and walks

- `DT.Ok`: the table's facts the proofs need (its index, frame offset, row bytes, the row's offset
  in its chunk as the code forms it);
- `DW T`: the table's walks from its cuts (`RowKit.TblCuts`), their checks and their leaves' writes,
  which an instance proves by `decide +kernel` in its walks module;
- `DW.hb_*`: the born ranges' checks, read off `DW.born`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Arith.Row (fixupGrowOneSym)

@[expose] public section

/-- **The table's facts**: a table of the six, its frame offset `rowsOff t`, its rows' bytes, and
`rowOff` the row's offset `rowBytes t · n` in a chunk of length `n`. -/
structure DT.Ok (T : DT) : Prop where
  ht : T.t < 6
  hoff : T.off = rowsOff T.t
  hrb : T.rb = rowBytes T.t
  rowOff_eval : ∀ [Kraken.Labels] (E : Env) (x : Sym) (n : Nat), x.eval E = BitVec.ofNat 64 n →
    n < chunkRows → (T.rowOff x).eval E = BitVec.ofNat 64 (rowBytes T.t * n)

/-- **Table `T`'s walks** from its cuts (over `code`, the jumps `jt`), their checks and their
leaves' writes. -/
structure DW (T : DT) where
  jt : List (Nat × Nat)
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
    [⟨[(lenZ T, true)], tag0, .at T.drained⟩, ⟨[(lenZ T, false)], tag1, .at T.loop⟩]
  wLoop : run code jt [T.body, T.grown] T.loop (loopCut T).S = some
    [⟨[(roomC, true)], loop0, .at T.body⟩, ⟨[(roomC, false)], loop1, .call fixupGrowOneSym T.grown⟩]
  wGrown : run code jt [T.body] T.grown (grownCut T).S = some [⟨[], grown, .at T.body⟩]
  wBody : run code jt [T.loop, T.drained] T.body (bodyCut T).S = some
    [⟨[(endC, true)], body, .at T.drained⟩, ⟨[(endC, false)], body, .at T.loop⟩]
  wDrained : run code jt [T.mret, T.hdr] T.drained (drainedCut T).S = some
    [⟨[(chunkC, true)], drained0, .call "malloc" T.mret⟩, ⟨[(chunkC, false)], drained1, .at T.hdr⟩]
  wMret : run code jt [T.pushed, 10657] T.mret (mretCut T).S = some
    [⟨[(nullC, true)], mret0, .at 10657⟩, ⟨[(fullC T, true), (nullC, false)], mret1, .at T.pushed⟩,
      ⟨[(fullC T, false), (nullC, false)], mret2, .call T.chunksSym T.pushed⟩]
  wPushed : run code jt [T.hdrS] T.pushed (pushedCut T).S = some [⟨[], pushed, .at T.hdrS⟩]
  wHdrS : run code jt [T.hdr] T.hdrS (hdrStore T).S = some [⟨[], hdrS, .at T.hdr⟩]
  wHdr : run code jt [T.row] T.hdr (hdrCut T).S = some
    [⟨[(rowRoomC, true)], hdr0, .at T.row⟩, ⟨[(rowRoomC, false)], hdr1, .call T.rowGrowSym T.row⟩]
  wRow : run code jt [T.fin] T.row (rowCut T).S = some [⟨[], row, .at T.fin⟩]
  ok : drainOk T tag0 tag1 loop0 loop1 grown body drained0 drained1 mret1 mret2 pushed hdrS hdr0
    row = true
  born : (bornList T).all id = true
  mTag : tag0.mem = tagMem T ∧ tag1.mem = tagMem T
  mBody : body.mem = bodyMem T
  mDrained : drained0.mem = ⟨0, 0, 8, .retAddr⟩ :: drainedMem ∧ drained1.mem = drainedMem
  mHdrS : hdrS.mem = hdrSMem T
  mRow : rowMemOk T row
  rsp : pushRsp mret0 drained1 mret1 pushed hdrS hdr0 row

end

public section

namespace DW

variable {T : DT} (W : DW T)
include W

theorem born_get {b : Bool} (hb : b ∈ bornList T) : b = true := by
  simpa using List.all_eq_true.1 W.born b hb

theorem hb_tag : highBorn (tagCut T) ((tagCut T).dirty ++ limTag) = true :=
  W.born_get (by simp [bornList])
theorem hb_loop : highBorn (loopCut T) ((loopCut T).dirty ++ []) = true :=
  W.born_get (by simp [bornList])
theorem hb_grown : highBorn (grownCut T) ((grownCut T).dirty ++ []) = true :=
  W.born_get (by simp [bornList])
theorem hb_body : highBorn (bodyCut T) ((bodyCut T).dirty ++ limBody) = true :=
  W.born_get (by simp [bornList])
theorem hb_drained : highBorn (drainedCut T) ((drainedCut T).dirty ++ limDrained) = true :=
  W.born_get (by simp [bornList])
theorem hb_mret : highBorn (mretCut T) ((mretCut T).dirty ++ []) = true :=
  W.born_get (by simp [bornList])
theorem hb_pushed : highBorn (pushedCut T) ((pushedCut T).dirty ++ []) = true :=
  W.born_get (by simp [bornList])
theorem hb_hdrS : highBorn (hdrStore T) ((hdrStore T).dirty ++ limHdrS T) = true :=
  W.born_get (by simp [bornList])
theorem hb_hdr : highBorn (hdrCut T) ((hdrCut T).dirty ++ []) = true :=
  W.born_get (by simp [bornList])
theorem hb_row : highBorn (rowCut T) ((rowCut T).dirty ++ limRow T) = true :=
  W.born_get (by simp [bornList])
theorem hb_loopG :
    highBorn (loopCut T) ((loopCut T).dirty ++ [(0, 0, 8)] ++ [(1, 0, 272), (3, 0, 8)]) = true :=
  W.born_get (by simp [bornList])
theorem hb_drainedC :
    highBorn (drainedCut T) ((drainedCut T).dirty ++ (0, 0, 8) :: limDrained ++ []) = true :=
  W.born_get (by simp [bornList])
theorem hb_mretC : highBorn (mretCut T)
    ((mretCut T).dirty ++ [(0, 0, 8)] ++ [(0, T.off + 8, T.off + 24)]) = true :=
  W.born_get (by simp [bornList])

end DW

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
