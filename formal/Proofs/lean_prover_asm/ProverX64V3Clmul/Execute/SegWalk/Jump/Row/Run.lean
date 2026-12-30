module

public import ProverX64V3Clmul.Execute.SegWalk.Jump.Row.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Mid
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Run
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Entry

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64), `row(4)`: the kit's run

Table `4` is an instance of `RowKit`'s table: `jumpOk` its facts, `jumpW` its walks. From the row's
entry (4868) under `RowKit`'s piece precondition (`Mid.pre` gives it from `RowPre`'s `Mid`) the
machine `s` drains its pending counts and pushes the row:

- `row_end`: the kit's `row_run` from the entry, as its drain start (`tagCut`), to the row's end
  (5153, `endCut`, `qEnd`), or a stop entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.RowKit
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-- **Table `4`'s facts.** -/
theorem jumpOk : jumpT.Ok where
  ht := by decide
  hoff := rfl
  hrb := rfl
  rowOff_eval E x n hx _ := by
    show (mkBin .mul .W64 (n3Of x) (.lit 8)).eval E = BitVec.ofNat 64 (24 * n)
    rw [eval_mkBin]
    show BinOp.apply .mul .W64 (BinOp.apply .add .W64 (x.eval E)
      (BinOp.apply .mul .W64 (x.eval E) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8) = _
    rw [hx]
    simpa using n3_8 0 n

/-- **Table `4`'s walks.** -/
def jumpW : DW jumpT where
  jt := jt
  tag0 := wTag.S0
  tag1 := wTag.S1
  loop0 := wLoop.S0
  loop1 := wLoop.S1
  grown := wGrown.S0
  body := wBody.S0
  drained0 := wDrained.S0
  drained1 := wDrained.S1
  mret0 := wMret.S0
  mret1 := wMret.S1
  mret2 := wMret.S2
  pushed := wPushed.S0
  hdrS := wHdrS.S0
  hdr0 := wHdr.S0
  hdr1 := wHdr.S1
  row := wRow.S0
  wTag := wTag
  wLoop := wLoop
  wGrown := wGrown
  wBody := wBody
  wDrained := wDrained
  wMret := wMret
  wPushed := wPushed
  wHdrS := wHdrS
  wHdr := wHdr
  wRow := wRow
  ok := ok_drain
  born := ok_born
  mTag := mem_tag
  mBody := mem_body
  mDrained := mem_drained
  mHdrS := mem_hdrS
  mRow := mem_row
  mFld := mem_fld
  rsp := rsp_push

variable [Host] {E : RunCfg} {k : Nat} {c : OpCtx}

/-- The row's context: the piece's, table `4`, the machine `s` at the drain's start. -/
@[expose] def dc (r : RC) : DC := ⟨r, jumpT, jumpOk, r.s, rfl⟩

/-- **The row**: from the row's entry (4868) to the row's end (5153), or a stop entry. -/
theorem row_end (hp : Placed code k) (hR : E.Ok) (hF : E.Full) (hC : RowKit.Callees E jumpT c.rt c.S) {r : RC}
    (hI : HIn E r.ctx) (hc : r.c = c) (P : r.Pre) (hrl : r.s.seg.rows 4 < 2 ^ 32) :
    Eventually E.tr
      (fun st' ↦ (∃ g', (dc r).At k (endCut jumpT) (dc r).qEnd g' st') ∨ E.Stp st')
      ⟨r.m, Host.addrOf (k + 4868)⟩ := by
  subst hc
  have P' : (dc r).Pre := P
  have hA : (dc r).At k (tagCut jumpT) ((dc r).qTag k) (r.gE fun _ ↦ 0) ⟨r.m, Host.addrOf (k + 4868)⟩ :=
    RC.entry_at P.toLoc (D := jumpT.dirty) (i := jumpT.tag) (regs := []) (ws := []) (fun _ ↦ 0)
      (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
      ⟨⟨r.σ, r.h, r.tb, P.seg, trivial⟩,
        (RC.loads (k := k) (B := tagCut jumpT) (more := []) rfl (RC.gE_gh P _) P.on.held).plen⟩
  exact DC.row_run hR hF hI rfl P' hp rfl jumpW hC hrl hA

end

end ProverX64V3Clmul.Execute.SegWalk.Jump.Row
