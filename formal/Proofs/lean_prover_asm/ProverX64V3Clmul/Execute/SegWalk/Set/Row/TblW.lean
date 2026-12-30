module

public import ProverX64V3Clmul.Execute.SegWalk.Set.Row.Tbl
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Tbl
public meta import ProverX64V3Clmul.Execute.SegWalk.Set.Row.Tbl
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `Set` handler (x86-64), `row`: table `2`'s walks

The walks from `setT`'s cuts, their checks and their leaves' writes (`RowKit.DW setT`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Set.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.RowKit (DW loopCut grownCut bodyCut drainedCut mretCut
  pushedCut hdrStore hdrCut rowCut drainOk bornList tagMem bodyMem drainedMem hdrSMem rowMemOk
  pushRsp)

set_option Elab.async false

sym_walk wTag := run code jt [setT.loop, setT.drained] setT.tag (RowKit.tagCut setT).S
sym_walk wLoop := run code jt [setT.body, setT.grown] setT.loop (loopCut setT).S
sym_walk wGrown := run code jt [setT.body] setT.grown (grownCut setT).S
sym_walk wBody := run code jt [setT.loop, setT.drained] setT.body (bodyCut setT).S
sym_walk wDrained := run code jt [setT.mret, setT.hdr] setT.drained (drainedCut setT).S
sym_walk wMret := run code jt [setT.pushed, 10657] setT.mret (mretCut setT).S
sym_walk wPushed := run code jt [setT.hdrS] setT.pushed (pushedCut setT).S
sym_walk wHdrS := run code jt [setT.hdr] setT.hdrS (hdrStore setT).S
sym_walk wHdr := run code jt [setT.row] setT.hdr (hdrCut setT).S
sym_walk wRow := run code jt [setT.fin] setT.row (rowCut setT).S

public section

theorem rowOffS_eval [Kraken.Labels] (E : Env) (x : Sym) (n : Nat)
    (hx : x.eval E = BitVec.ofNat 64 n) :
    (rowOffS x).eval E = BitVec.ofNat 64 (rowBytes 2 * n) := by
  simp only [rowOffS, eval_mkBin, Sym.eval, hx]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, Sym.low, Width.bits, shiftCount, shiftMask, BitVec.setWidth_eq,
    BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, rowBytes]
  norm_num
  omega

/-- **Table `2`'s facts.** -/
theorem setOk : setT.Ok where
  ht := by decide
  hoff := by decide
  hrb := rfl
  rowOff_eval E x n hx _ := rowOffS_eval E x n hx

theorem ok_drain : drainOk setT wTag.S0 wTag.S1 wLoop.S0 wLoop.S1 wGrown.S0 wBody.S0 wDrained.S0
    wDrained.S1 wMret.S1 wMret.S2 wPushed.S0 wHdrS.S0 wHdr.S0 wRow.S0 = true := by
  decide +kernel

theorem ok_born : (bornList setT).all id = true := by decide +kernel

theorem mem_tag : wTag.S0.mem = tagMem setT ∧ wTag.S1.mem = tagMem setT := by decide +kernel
theorem mem_body : wBody.S0.mem = bodyMem setT := by decide +kernel
theorem mem_drained : wDrained.S0.mem = ⟨0, 0, 8, .retAddr⟩ :: drainedMem ∧
    wDrained.S1.mem = drainedMem := by decide +kernel
theorem mem_hdrS : wHdrS.S0.mem = hdrSMem setT := by decide +kernel
theorem mem_row : rowMemOk setT wRow.S0 := by unfold rowMemOk; decide +kernel
theorem rsp_push : pushRsp wMret.S0 wDrained.S1 wMret.S1 wPushed.S0 wHdrS.S0 wHdr.S0 wRow.S0 := by
  unfold pushRsp; decide +kernel

/-- **Table `2`'s walks.** -/
@[expose] def setW : DW setT where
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

end ProverX64V3Clmul.Execute.SegWalk.Set.Row
