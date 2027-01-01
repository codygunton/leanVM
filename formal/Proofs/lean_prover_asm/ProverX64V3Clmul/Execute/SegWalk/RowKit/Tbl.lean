module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Leaf
public import ProverX64V3Clmul.Execute.SegWalk.Callees

/-!
# An opcode handler's row (x86-64): a table's facts and walks

- `DT.Ok`: the table's facts the proofs need (its index, frame offset, row bytes, the row's offset
  in its chunk as the code forms it);
- `DW T`: the table's walks from its cuts (`RowKit.TblCuts`), their checks and their leaves' writes,
  which an instance proves by `decide +kernel` in its walks module;
- `DW.hb_*`: the born ranges' checks, read off `DW.born`;
- `DWD T`, `DWR T`: the drain's and the row's walks alone (`DW.toD`, `DW.toR`), which a table whose
  new chunk goes another way (`KECCAK`'s `push_mut`) states without the kit's `mret` to `hdr`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open ProverAsm.Runtime.X64.GrowOneCopies (fixupGrowOneSym)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints

@[expose] public section

/-- **The table's facts**: a table of the six, its frame offset `rowsOff t`, its rows' bytes, and
`rowOff` the row's offset `rowBytes t · n` in a chunk of length `n`. -/
structure DT.Ok (T : DT) : Prop where
  ht : T.t < 6
  hoff : T.off = rowsOff T.t
  hrb : T.rb = rowBytes T.t
  rowOff_eval : ∀ [Kraken.Labels] (E : Env) (x : Sym) (n : Nat), x.eval E = BitVec.ofNat 64 n →
    n < chunkRows → (T.rowOff x).eval E = BitVec.ofNat 64 (rowBytes T.t * n)
  /-- The drain's `Drain` iterator in the frame below the rows' area. -/
  hdv : T.dv + 40 ≤ 1160 := by decide
  /-- The staged bytes in the frame below the rows' area. -/
  hstg : ∀ s ∈ T.stg, s.1 + s.2.2 ≤ 1152 := by decide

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
  mFld : rowFldOk T row = true := by rfl
  noStg : T.stg = [] := by rfl

end

@[expose] public section

/-- **Table `T`'s drain's walks**, from `tagCut` to `drainedCut`, their checks and their leaves'
writes. -/
structure DWD (T : DT) where
  jt : List (Nat × Nat)
  tag0 : SState
  tag1 : SState
  loop0 : SState
  loop1 : SState
  grown : SState
  body : SState
  wTag : run code jt [T.loop, T.drained] T.tag (tagCut T).S = some
    [⟨[(lenZ T, true)], tag0, .at T.drained⟩, ⟨[(lenZ T, false)], tag1, .at T.loop⟩]
  wLoop : run code jt [T.body, T.grown] T.loop (loopCut T).S = some
    [⟨[(roomC, true)], loop0, .at T.body⟩, ⟨[(roomC, false)], loop1, .call fixupGrowOneSym T.grown⟩]
  wGrown : run code jt [T.body] T.grown (grownCut T).S = some [⟨[], grown, .at T.body⟩]
  wBody : run code jt [T.loop, T.drained] T.body (bodyCut T).S = some
    [⟨[(endC, true)], body, .at T.drained⟩, ⟨[(endC, false)], body, .at T.loop⟩]
  ok : (drainDChecks T tag0 tag1 loop0 loop1 grown body).all id = true
  born : (bornDList T).all id = true
  mTag : tag0.mem = tagMem T ∧ tag1.mem = tagMem T
  mBody : body.mem = bodyMem T

/-- **The row's push to a cut `B` after it** (`endCut`, or a place before the pc's step): its walk, its leaf's checks. -/
structure RowTo (T : DT) (B : Cut2) where
  jt : List (Nat × Nat)
  row : SState
  wRow : run code jt [B.i] T.row (rowCut T).S = some [⟨[], row, .at B.i⟩]
  rs : B.rs = rs0
  noAl : B.aliases = [] ∧ B.bounds = []
  ok : edgeOk2 [] (rowCut T) B 3 row (limRow T) = true
  cov : (low ((rowCut T).dirty ++ limRow T)).all (covered [] [] (rowCut T) B) = true
  born : highBorn (rowCut T) ((rowCut T).dirty ++ limRow T) = true
  mRow : rowMemOk T row
  mFld : rowFldOk T row = true

/-- **Table `T`'s row's walks**, from `hdrCut` to `endCut`, their checks and their leaves'
writes. -/
structure DWR (T : DT) where
  jt : List (Nat × Nat)
  hdr0 : SState
  hdr1 : SState
  row : SState
  wHdr : run code jt [T.row] T.hdr (hdrCut T).S = some
    [⟨[(rowRoomC, true)], hdr0, .at T.row⟩, ⟨[(rowRoomC, false)], hdr1, .call T.rowGrowSym T.row⟩]
  wRow : run code jt [T.fin] T.row (rowCut T).S = some [⟨[], row, .at T.fin⟩]
  ok : (rowChecks T hdr0 row).all id = true
  born : (bornRList T).all id = true
  mRow : rowMemOk T row
  rsp : hdr0.reg .rsp = some (.ptr 0 8) ∧ row.reg .rsp = some (.ptr 0 8)
  mFld : rowFldOk T row = true := by rfl

end

@[expose] public section

namespace DW

variable {T : DT}

theorem ok_parts (W : DW T) :
    (drainDChecks T W.tag0 W.tag1 W.loop0 W.loop1 W.grown W.body).all id = true ∧
      (rowChecks T W.hdr0 W.row).all id = true := by
  have h := W.ok
  simp only [drainOk, drainChecks, List.all_append, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.2⟩

theorem born_sub (W : DW T) {l : List Bool} (hl : ∀ b ∈ l, b ∈ bornList T) : l.all id = true :=
  List.all_eq_true.2 fun b hb ↦ by simpa using List.all_eq_true.1 W.born b (hl b hb)

/-- The drain's walks of the table's. -/
def toD (W : DW T) : DWD T where
  jt := W.jt
  tag0 := W.tag0
  tag1 := W.tag1
  loop0 := W.loop0
  loop1 := W.loop1
  grown := W.grown
  body := W.body
  wTag := W.wTag
  wLoop := W.wLoop
  wGrown := W.wGrown
  wBody := W.wBody
  ok := W.ok_parts.1
  born := W.born_sub fun b hb ↦ by simp only [bornDList, bornList, List.mem_cons] at hb ⊢; tauto
  mTag := W.mTag
  mBody := W.mBody

/-- The row's walks of the table's. -/
def toR (W : DW T) : DWR T where
  jt := W.jt
  hdr0 := W.hdr0
  hdr1 := W.hdr1
  row := W.row
  wHdr := W.wHdr
  wRow := W.wRow
  ok := W.ok_parts.2
  born := W.born_sub fun b hb ↦ by simp only [bornRList, bornList, List.mem_cons] at hb ⊢; tauto
  mRow := W.mRow
  rsp := ⟨W.rsp.2.2.2.2.2.1, W.rsp.2.2.2.2.2.2⟩
  mFld := W.mFld

end DW

namespace DWD

variable {T : DT} (W : DWD T)
include W

theorem born_get {b : Bool} (hb : b ∈ bornDList T) : b = true := by
  simpa using List.all_eq_true.1 W.born b hb

theorem hb_tag : highBorn (tagCut T) ((tagCut T).dirty ++ limTag T) = true :=
  W.born_get (by simp [bornDList])
theorem hb_loop : highBorn (loopCut T) ((loopCut T).dirty ++ []) = true :=
  W.born_get (by simp [bornDList])
theorem hb_grown : highBorn (grownCut T) ((grownCut T).dirty ++ []) = true :=
  W.born_get (by simp [bornDList])
theorem hb_body : highBorn (bodyCut T) ((bodyCut T).dirty ++ limBody) = true :=
  W.born_get (by simp [bornDList])
theorem hb_loopG :
    highBorn (loopCut T) ((loopCut T).dirty ++ [(0, 0, 8)] ++ [(1, 0, 272), (3, 0, 8)]) = true :=
  W.born_get (by simp [bornDList])

end DWD

namespace DWR

variable {T : DT} (W : DWR T)
include W

theorem hb_hdr : highBorn (hdrCut T) ((hdrCut T).dirty ++ []) = true := by
  simpa using List.all_eq_true.1 W.born _ (by simp [bornRList])
theorem hb_row : highBorn (rowCut T) ((rowCut T).dirty ++ limRow T) = true := by
  simpa using List.all_eq_true.1 W.born _ (by simp [bornRList])

/-- The row's push to the row's end. -/
def toRow : RowTo T (endCut T) :=
  have h := W.ok
  have h : edgeOk2 [] (rowCut T) (endCut T) 3 W.row (limRow T) = true ∧ (low ((rowCut T).dirty ++ limRow T)).all (covered [] [] (rowCut T) (endCut T)) = true := by
    simp only [rowChecks, List.all_cons, List.all_nil, id_eq, Bool.and_true, Bool.and_eq_true] at h
    exact h.2
  ⟨W.jt, W.row, W.wRow, rfl, ⟨rfl, rfl⟩, h.1, h.2, W.hb_row, W.mRow, W.mFld⟩

end DWR

/-- The drain's `Drain` iterator's ranges are frame bytes below the rows' area. -/
theorem limTag_ok {T : DT} (h : T.dv + 40 ≤ 1160) : limOk (limTag T) = true := by
  simp [limOk, limTag, h]

namespace DW

variable {T : DT} (W : DW T)
include W

theorem born_get {b : Bool} (hb : b ∈ bornList T) : b = true := by
  simpa using List.all_eq_true.1 W.born b hb

theorem hb_tag : highBorn (tagCut T) ((tagCut T).dirty ++ limTag T) = true :=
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
