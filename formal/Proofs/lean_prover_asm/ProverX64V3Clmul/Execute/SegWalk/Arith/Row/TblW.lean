module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Tbl
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.PushLem
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the tables' walks

The walks from `mulT`'s and `xorT`'s cuts, their checks and their leaves' writes
(`RowKit.DW mulT`, `RowKit.DW xorT`), and the tables' facts (`RowKit.DT.Ok`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.RowKit (DW loopCut grownCut bodyCut drainedCut mretCut
  pushedCut hdrStore hdrCut rowCut drainOk bornList tagMem bodyMem drainedMem hdrSMem rowMemOk
  pushRsp n3_8)

set_option Elab.async false

/-! ## `MUL`, table `1` -/

sym_walk wTagM := run code jt [mulT.loop, mulT.drained] mulT.tag (RowKit.tagCut mulT).S
sym_walk wLoopM := run code jt [mulT.body, mulT.grown] mulT.loop (loopCut mulT).S
sym_walk wGrownM := run code jt [mulT.body] mulT.grown (grownCut mulT).S
sym_walk wBodyM := run code jt [mulT.loop, mulT.drained] mulT.body (bodyCut mulT).S
sym_walk wDrainedM := run code jt [mulT.mret, mulT.hdr] mulT.drained (drainedCut mulT).S
sym_walk wMretM := run code jt [mulT.pushed, 10657] mulT.mret (mretCut mulT).S
sym_walk wPushedM := run code jt [mulT.hdrS] mulT.pushed (pushedCut mulT).S
sym_walk wHdrSM := run code jt [mulT.hdr] mulT.hdrS (hdrStore mulT).S
sym_walk wHdrM := run code jt [mulT.row] mulT.hdr (hdrCut mulT).S
sym_walk wRowM := run code jt [mulT.fin] mulT.row (rowCut mulT).S


/-! ## `XOR`, table `0` -/

sym_walk wTagX := run code jt [xorT.loop, xorT.drained] xorT.tag (RowKit.tagCut xorT).S
sym_walk wLoopX := run code jt [xorT.body, xorT.grown] xorT.loop (loopCut xorT).S
sym_walk wGrownX := run code jt [xorT.body] xorT.grown (grownCut xorT).S
sym_walk wBodyX := run code jt [xorT.loop, xorT.drained] xorT.body (bodyCut xorT).S
sym_walk wDrainedX := run code jt [xorT.mret, xorT.hdr] xorT.drained (drainedCut xorT).S
sym_walk wMretX := run code jt [xorT.pushed, 10657] xorT.mret (mretCut xorT).S
sym_walk wPushedX := run code jt [xorT.hdrS] xorT.pushed (pushedCut xorT).S
sym_walk wHdrSX := run code jt [xorT.hdr] xorT.hdrS (hdrStore xorT).S
sym_walk wHdrX := run code jt [xorT.row] xorT.hdr (hdrCut xorT).S
sym_walk wRowX := run code jt [xorT.fin] xorT.row (rowCut xorT).S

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

/-- **Table `1`'s facts.** -/
theorem mulOk : mulT.Ok where
  ht := by decide
  hoff := rfl
  hrb := rfl
  rowOff_eval E x n hx _ := rowOffS_eval E x n hx

theorem ok_drainM : drainOk mulT wTagM.S0 wTagM.S1 wLoopM.S0 wLoopM.S1 wGrownM.S0 wBodyM.S0 wDrainedM.S0
    wDrainedM.S1 wMretM.S1 wMretM.S2 wPushedM.S0 wHdrSM.S0 wHdrM.S0 wRowM.S0 = true := by
  decide +kernel

theorem ok_bornM : (bornList mulT).all id = true := by decide +kernel

theorem mem_tagM : wTagM.S0.mem = tagMem mulT ∧ wTagM.S1.mem = tagMem mulT := by decide +kernel
theorem mem_bodyM : wBodyM.S0.mem = bodyMem mulT := by decide +kernel
theorem mem_drainedM : wDrainedM.S0.mem = ⟨0, 0, 8, .retAddr⟩ :: drainedMem ∧
    wDrainedM.S1.mem = drainedMem := by decide +kernel
theorem mem_hdrSM : wHdrSM.S0.mem = hdrSMem mulT := by decide +kernel
theorem mem_rowM : rowMemOk mulT wRowM.S0 := by unfold rowMemOk; decide +kernel
theorem rsp_pushM : pushRsp wMretM.S0 wDrainedM.S1 wMretM.S1 wPushedM.S0 wHdrSM.S0 wHdrM.S0 wRowM.S0 := by
  unfold pushRsp; decide +kernel

/-- **Table `1`'s walks** (`MUL`). -/
@[expose] def mulW : DW mulT where
  jt := jt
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
  born := ok_bornM
  mTag := mem_tagM
  mBody := mem_bodyM
  mDrained := mem_drainedM
  mHdrS := mem_hdrSM
  mRow := mem_rowM
  rsp := rsp_pushM


/-- **Table `0`'s facts.** -/
theorem xorOk : xorT.Ok where
  ht := by decide
  hoff := rfl
  hrb := rfl
  rowOff_eval E x n hx _ := rowOffS_eval E x n hx

theorem ok_drainX : drainOk xorT wTagX.S0 wTagX.S1 wLoopX.S0 wLoopX.S1 wGrownX.S0 wBodyX.S0 wDrainedX.S0
    wDrainedX.S1 wMretX.S1 wMretX.S2 wPushedX.S0 wHdrSX.S0 wHdrX.S0 wRowX.S0 = true := by
  decide +kernel

theorem ok_bornX : (bornList xorT).all id = true := by decide +kernel

theorem mem_tagX : wTagX.S0.mem = tagMem xorT ∧ wTagX.S1.mem = tagMem xorT := by decide +kernel
theorem mem_bodyX : wBodyX.S0.mem = bodyMem xorT := by decide +kernel
theorem mem_drainedX : wDrainedX.S0.mem = ⟨0, 0, 8, .retAddr⟩ :: drainedMem ∧
    wDrainedX.S1.mem = drainedMem := by decide +kernel
theorem mem_hdrSX : wHdrSX.S0.mem = hdrSMem xorT := by decide +kernel
theorem mem_rowX : rowMemOk xorT wRowX.S0 := by unfold rowMemOk; decide +kernel
theorem rsp_pushX : pushRsp wMretX.S0 wDrainedX.S1 wMretX.S1 wPushedX.S0 wHdrSX.S0 wHdrX.S0 wRowX.S0 := by
  unfold pushRsp; decide +kernel

/-- **Table `0`'s walks** (`XOR`). -/
@[expose] def xorW : DW xorT where
  jt := jt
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
  born := ok_bornX
  mTag := mem_tagX
  mBody := mem_bodyX
  mDrained := mem_drainedX
  mHdrS := mem_hdrSX
  mRow := mem_rowX
  rsp := rsp_pushX

/-- **The op's table's facts.** -/
theorem tblOk : ∀ b, (tblOf b).Ok
  | true => xorOk
  | false => mulOk

/-- **The op's table's walks.** -/
@[expose] def tblW : (b : Bool) → DW (tblOf b)
  | true => xorW
  | false => mulW

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
