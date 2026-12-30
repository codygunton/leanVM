module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Bumps.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Tbl
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.PushLem
public meta import ProverX64V3Clmul.Execute.SegWalk.Deref.Bumps.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `bumps`: table `3`'s walks

The walks from `derefT`'s cuts, their checks and their leaves' writes (`RowKit.DW derefT`), and
the table's facts (`RowKit.DT.Ok`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Bumps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.RowKit (DW loopCut grownCut bodyCut drainedCut mretCut
  pushedCut hdrStore hdrCut rowCut drainOk bornList tagMem bodyMem drainedMem hdrSMem rowMemOk
  pushRsp n3_8)

set_option Elab.async false

sym_walk wTag := run code jt [derefT.loop, derefT.drained] derefT.tag (RowKit.tagCut derefT).S
sym_walk wLoop := run code jt [derefT.body, derefT.grown] derefT.loop (loopCut derefT).S
sym_walk wGrown := run code jt [derefT.body] derefT.grown (grownCut derefT).S
sym_walk wBody := run code jt [derefT.loop, derefT.drained] derefT.body (bodyCut derefT).S
sym_walk wDrained := run code jt [derefT.mret, derefT.hdr] derefT.drained (drainedCut derefT).S
sym_walk wMret := run code jt [derefT.pushed, 10657] derefT.mret (mretCut derefT).S
sym_walk wPushed := run code jt [derefT.hdrS] derefT.pushed (pushedCut derefT).S
sym_walk wHdrS := run code jt [derefT.hdr] derefT.hdrS (hdrStore derefT).S
sym_walk wHdr := run code jt [derefT.row] derefT.hdr (hdrCut derefT).S
sym_walk wRow := run code jt [derefT.fin] derefT.row (rowCut derefT).S

public section

/-- The row's offset in its chunk, `24 len`. -/
theorem rowOffS_eval [Kraken.Labels] (E : Env) (x : Sym) (n : Nat)
    (hx : x.eval E = BitVec.ofNat 64 n) :
    (rowOffS x).eval E = BitVec.ofNat 64 (24 * n) := by
  show (mkBin .mul .W64 (RowKit.n3Of x) (.lit 8)).eval E = _
  rw [eval_mkBin]
  show BinOp.apply .mul .W64 (BinOp.apply .add .W64 (x.eval E)
    (BinOp.apply .mul .W64 (x.eval E) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8) = _
  rw [hx]
  simpa using n3_8 0 n

/-- **Table `3`'s facts.** -/
theorem derefOk : derefT.Ok where
  ht := by decide
  hoff := rfl
  hrb := rfl
  rowOff_eval E x n hx _ := rowOffS_eval E x n hx

theorem ok_drain : drainOk derefT wTag.S0 wTag.S1 wLoop.S0 wLoop.S1 wGrown.S0 wBody.S0
    wDrained.S0 wDrained.S1 wMret.S1 wMret.S2 wPushed.S0 wHdrS.S0 wHdr.S0 wRow.S0 = true := by
  decide +kernel

theorem ok_born : (bornList derefT).all id = true := by decide +kernel

theorem mem_tag : wTag.S0.mem = tagMem derefT ∧ wTag.S1.mem = tagMem derefT := by decide +kernel
theorem mem_body : wBody.S0.mem = bodyMem derefT := by decide +kernel
theorem mem_drained : wDrained.S0.mem = ⟨0, 0, 8, .retAddr⟩ :: drainedMem ∧
    wDrained.S1.mem = drainedMem := by decide +kernel
theorem mem_hdrS : wHdrS.S0.mem = hdrSMem derefT := by decide +kernel
theorem mem_row : rowMemOk derefT wRow.S0 := by unfold rowMemOk; decide +kernel
theorem rsp_push : pushRsp wMret.S0 wDrained.S1 wMret.S1 wPushed.S0 wHdrS.S0 wHdr.S0 wRow.S0 := by
  unfold pushRsp; decide +kernel

/-- **Table `3`'s walks.** -/
@[expose] def derefW : DW derefT where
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
  rsp := rsp_push

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Bumps
