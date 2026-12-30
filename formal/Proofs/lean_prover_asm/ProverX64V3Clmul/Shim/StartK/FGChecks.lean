module

public import ProverX64V3Clmul.Shim.StartK.GroupsCuts
public import ProverX64V3Clmul.Shim.StartK.Kit
public import ProverX64V3Clmul.Shim.StartK.Copy12
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.StartK.GroupsCuts
import Elf.X64.Sym.Cfg.DecideFast

/-!
# `start`'s phases F and G: the walks and their leaves' checks

The walks between the cuts of `Shim/StartK/GroupsCuts.lean` from `group` on (but `head4` and `tw`,
`Shim/StartK/Run.lean`'s), and each live leaf's checks: an edge's (`edgeOk2`, `limOk`, `covered`) or a
call's (`callOk2`, its arguments' registers), with its ghosts' substitution `σ…` written out. A
walk's states reduce in the kernel only in the module that runs it, so every check on them is here.

Five leaves copy a `vec_with` result's 12 bytes at `28(%rsp)` with a 4-byte and an 8-byte move: the
`Vec`'s pointer and length then lie across writes no single word check reads. Their checks are at the
cut without those two words (`dropW`); `Shim/StartK/Copy12.lean` gives the words from the bytes.
`vwE`'s call leaf's copy, read as the column's fields before `extend_trusted`, is `cpVwE1`'s.
-/

namespace ProverX64V3Clmul.Shim.StartK

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

set_option Elab.async false

@[expose] public section

sym_walk wGroup := run code jt cutsFG group.i group.S
sym_walk wVw4 := run code jt cutsFG vw4.i vw4.S
sym_walk wHint := run code jt cutsFG hint.i hint.S
sym_walk wDh := run code jt cutsFG dh.i dh.S
sym_walk wPushed := run code jt cutsFG pushed.i pushed.S
sym_walk wIns := run code jt cutsFG ins.i ins.S
sym_walk wDropt := run code jt cutsFG dropt.i dropt.S
sym_walk wVwOp := run code jt cutsFG vwOp.i vwOp.S
sym_walk wStreams := run code jt cutsFG streams.i streams.S
sym_walk wName5 := run code jt cutsFG name5.i name5.S
sym_walk wSo := run code jt cutsFG so.i so.S
sym_walk wVwS := run code jt cutsFG vwS.i vwS.S
sym_walk wSVec := run code jt cutsFG sVec.i sVec.S
sym_walk wEntry5 := run code jt cutsFG entry5.i entry5.S
sym_walk wVwE := run code jt cutsFG vwE.i vwE.S
sym_walk wExt := run code jt cutsFG ext.i ext.S
sym_walk wPushE := run code jt cutsFG pushE.i pushE.S
sym_walk wPushW5 := run code jt cutsFG pushW5.i pushW5.S
sym_walk wErr639 := run code jt cutsFG err639.i err639.S
sym_walk wL91 := run code jt cutsFG l91.i l91.S
sym_walk wDhErr := run code jt cutsFG dhErr.i dhErr.S
sym_walk wDropS := run code jt cutsFG dropS.i dropS.S
sym_walk wFreeName := run code jt cutsFG freeName.i freeName.S

/-- `B` without its frame words at the offsets `offs`. -/
def dropW (B : Cut2) (offs : List Nat) : Cut2 :=
  { B with words := B.words.filter fun w ↦ !(w.r == 0 && offs.contains w.off) }

/-- `hint` without the list's pointer and length (the copy at `vw4`). -/
def hint4 : Cut2 := dropW hint [344, 352]

/-- `tail` without the witness's pointer and length (the copy at `vwOp`). -/
def tailOp : Cut2 := dropW tail [256, 264]

/-- `streams` without the witness's pointer and length (the copy at `vwOp`). -/
def streamsOp : Cut2 := dropW streams [256, 264]

/-- `sVec` without the stream's pointer and length (the copy at `vwS`). -/
def sVecS : Cut2 := dropW sVec [280, 288]

/-! The 12-byte copies' writes (`copyAt`, `Shim/StartK/Copy12.lean`). -/

theorem cpVw42 : copyAt wVw4.S2 344 70 71 = true := by decide +kernel
theorem cpVwOp1 : copyAt wVwOp.S1 256 70 71 = true := by decide +kernel
theorem cpVwOp2 : copyAt wVwOp.S2 256 70 71 = true := by decide +kernel
theorem cpVwS1 : copyAt wVwS.S1 280 70 71 = true := by decide +kernel
theorem cpVwE1 : copyAt wVwE.S1 368 70 71 = true := by decide +kernel

/-- `VwE`'s call leaf `S1` writes ghost `69`, the entry's capacity, at `352(%rsp)`. -/
theorem cpVwE1c : ∀ i < 8, findWrite 0 (360 + i) wVwE.S1.mem = some (.var 69, i) := by
  decide +kernel

/-- The stream's element `(String, Vec<Vec<F192>>)` as a leaf copies it to `16(%rsp)`: byte `t` of
the name's words (ghosts `89` to `91`) and the stream's (`95` to `97`), the middle word of the
stream's moved as two halves. -/
def elemPiece (t : Nat) : Sym × Nat :=
  if t / 8 = 4 then
    (if t % 8 < 4 then (.un (.bytes 0 4) .W64 (.var 96), t % 8)
      else (.un (.bytes 4 4) .W64 (.var 96), t % 8 - 4))
  else (.var ([89, 90, 91, 95, 96, 97].getD (t / 8) 0), t % 8)

/-- `PushE`'s call leaf `S1` copies the stream's element to `16(%rsp)`. -/
theorem cpPushE1 : ∀ t < 48, findWrite 0 (24 + t) wPushE.S1.mem = some (elemPiece t) := by
  decide +kernel

/-- `Group`'s leaf `S0` at `l91`. -/
def σGroup0_l91 : List (Nat × Sym) := [(43, .var 43)]

theorem ckGroup0_l91 : edgeOk2 σGroup0_l91 group l91 6 wGroup.S0 [] = true ∧
    limOk group [] = true ∧ (group.dirty ++ []).all (covered σGroup0_l91 [] group l91) = true := by
  decide +kernel

/-- `Group`'s leaf `S1` at `head4`. -/
def σGroup1_head4 : List (Nat × Sym) := [(60, .var 50), (61, .var 51), (31, .var 31)]

theorem ckGroup1_head4 : edgeOk2 σGroup1_head4 group head4 6 wGroup.S1 [] = true ∧
    limOk group [] = true ∧ (group.dirty ++ []).all (covered σGroup1_head4 [] group head4) = true := by
  decide +kernel

/-- `Vw4`'s leaf `S0` at `errMap`. -/
def σVw40_errMap : List (Nat × Sym) := [(29, .un (.bytes 0 4) .W64 (.var 70))]

theorem ckVw40_errMap : edgeOk2 σVw40_errMap vw4 errMap 6 wVw4.S0 [] = true ∧
    limOk vw4 [] = true ∧ (vw4.dirty ++ []).all (covered σVw40_errMap [] vw4 errMap) = true := by
  decide +kernel

/-- `Vw4`'s leaf `S2` at `hint`. -/
def σVw42_hint : List (Nat × Sym) := [(60, .var 60), (61, .var 61), (31, .var 31), (62, .var 62), (72, .var 61), (73, .bin .mul .W64 (.var 68) (.lit 88)), (74, .var 69), (77, .bin .mul .W64 (.var 68) (.lit 88)), (75, .var 70), (76, .var 71)]

theorem ckVw42_hint : edgeOk2 σVw42_hint vw4 hint4 6 wVw4.S2 [(0, 344, 348), (0, 336, 344), (0, 348, 356), (0, 356, 360), (0, 216, 224)] = true ∧
    limOk vw4 [(0, 344, 348), (0, 336, 344), (0, 348, 356), (0, 356, 360), (0, 216, 224)] = true ∧ (vw4.dirty ++ [(0, 344, 348), (0, 336, 344), (0, 348, 356), (0, 356, 360), (0, 216, 224)]).all (covered σVw42_hint [] vw4 hint4) = true := by
  decide +kernel

/-- `Dh`'s leaf `S0` at `dhErr`. -/
def σDh0_dhErr : List (Nat × Sym) := [(29, .bin .shr .W64 (.var 78) (.lit 32))]

theorem ckDh0_dhErr : edgeOk2 σDh0_dhErr dh dhErr 6 wDh.S0 [] = true ∧
    limOk dh [] = true ∧ (dh.dirty ++ []).all (covered σDh0_dhErr [] dh dhErr) = true := by
  decide +kernel

/-- `Pushed`'s leaf `S0` at `hint`. -/
def σPushed0_hint : List (Nat × Sym) := [(60, .var 60), (61, .var 61), (31, .var 31), (62, .var 62), (72, .bin .add .W64 (.lit 88) (.var 72)), (73, .bin .add .W64 (.lit 18446744073709551528) (.var 73))]

theorem ckPushed0_hint : edgeOk2 σPushed0_hint pushed hint 6 wPushed.S0 [] = true ∧
    limOk pushed [] = true ∧ (pushed.dirty ++ []).all (covered σPushed0_hint [] pushed hint) = true := by
  decide +kernel

/-- `Dropt`'s leaf `S0` at `head4`. -/
def σDropt0_head4 : List (Nat × Sym) := [(60, .var 60), (61, .var 61), (31, .var 31)]

theorem ckDropt0_head4 : edgeOk2 σDropt0_head4 dropt head4 6 wDropt.S0 [] = true ∧
    limOk dropt [] = true ∧ (dropt.dirty ++ []).all (covered σDropt0_head4 [] dropt head4) = true := by
  decide +kernel

/-- `Dropt`'s leaf `S1` at `l91`. -/
def σDropt1_l91 : List (Nat × Sym) := [(43, .var 43)]

theorem ckDropt1_l91 : edgeOk2 σDropt1_l91 dropt l91 6 wDropt.S1 [] = true ∧
    limOk dropt [] = true ∧ (dropt.dirty ++ []).all (covered σDropt1_l91 [] dropt l91) = true := by
  decide +kernel

/-- `VwOp`'s leaf `S0` at `errMap`. -/
def σVwOp0_errMap : List (Nat × Sym) := [(29, .un (.bytes 0 4) .W64 (.var 70))]

theorem ckVwOp0_errMap : edgeOk2 σVwOp0_errMap vwOp errMap 6 wVwOp.S0 [] = true ∧
    limOk vwOp [] = true ∧ (vwOp.dirty ++ []).all (covered σVwOp0_errMap [] vwOp errMap) = true := by
  decide +kernel

/-- `VwOp`'s leaf `S1` at `tail`. -/
def σVwOp1_tail : List (Nat × Sym) := [(52, .var 69), (53, .var 70), (54, .var 71)]

theorem ckVwOp1_tail : edgeOk2 σVwOp1_tail vwOp tailOp 6 wVwOp.S1 [(0, 256, 260), (0, 248, 256), (0, 260, 268), (0, 268, 272)] = true ∧
    limOk vwOp [(0, 256, 260), (0, 248, 256), (0, 260, 268), (0, 268, 272)] = true ∧ (vwOp.dirty ++ [(0, 256, 260), (0, 248, 256), (0, 260, 268), (0, 268, 272)]).all (covered σVwOp1_tail [] vwOp tailOp) = true := by
  decide +kernel

/-- `VwOp`'s leaf `S2` at `streams`. -/
def σVwOp2_streams : List (Nat × Sym) := [(84, .var 36), (52, .var 69), (85, .bin .add .W64 (.var 36) (.bin .shl .W64 (.var 37) (.lit 4))), (53, .var 70), (54, .var 71)]

theorem ckVwOp2_streams : edgeOk2 σVwOp2_streams vwOp streamsOp 6 wVwOp.S2 [(0, 136, 144), (0, 256, 260), (0, 248, 256), (0, 260, 268), (0, 268, 272)] = true ∧
    limOk vwOp [(0, 136, 144), (0, 256, 260), (0, 248, 256), (0, 260, 268), (0, 268, 272)] = true ∧ (vwOp.dirty ++ [(0, 136, 144), (0, 256, 260), (0, 248, 256), (0, 260, 268), (0, 268, 272)]).all (covered σVwOp2_streams [] vwOp streamsOp) = true := by
  decide +kernel

/-- `Streams`'s leaf `S0` at `errWit`. -/
def σStreams0_errWit : List (Nat × Sym) := [(29, .lit 1)]

theorem ckStreams0_errWit : edgeOk2 σStreams0_errWit streams errWit 6 wStreams.S0 [] = true ∧
    limOk streams [] = true ∧ (streams.dirty ++ []).all (covered σStreams0_errWit [] streams errWit) = true := by
  decide +kernel

/-- `Streams`'s leaf `S1` at `name5`. -/
def σStreams1_name5 : List (Nat × Sym) :=
  [(86, .load 6 0 8), (88, .bin .add .W64 (.var 31) (.bin .shl .W64 (.load 6 0 8) (.lit 4)))]

theorem ckStreams1_name5 : edgeOk2 σStreams1_name5 streams name5 7 wStreams.S1 [] = true ∧
    limOk streams [] = true ∧ (streams.dirty ++ []).all (covered σStreams1_name5 [] streams name5) = true := by
  decide +kernel

/-- `So`'s leaf `S0` at `errWit`. -/
def σSo0_errWit : List (Nat × Sym) := [(29, .un (.bytes 0 4) .W64 (.var 90))]

theorem ckSo0_errWit : edgeOk2 σSo0_errWit so errWit 6 wSo.S0 [(0, 216, 224)] = true ∧
    limOk so [(0, 216, 224)] = true ∧ (so.dirty ++ [(0, 216, 224)]).all (covered σSo0_errWit [] so errWit) = true := by
  decide +kernel

/-- `So`'s leaf `S1` at `freeName`. -/
def σSo1_freeName : List (Nat × Sym) := [(29, .lit 1), (89, .var 89), (90, .var 90)]

theorem ckSo1_freeName : edgeOk2 σSo1_freeName so freeName 6 wSo.S1 [(0, 320, 328), (0, 72, 80), (0, 216, 224)] = true ∧
    limOk so [(0, 320, 328), (0, 72, 80), (0, 216, 224)] = true ∧ (so.dirty ++ [(0, 320, 328), (0, 72, 80), (0, 216, 224)]).all (covered σSo1_freeName [] so freeName) = true := by
  decide +kernel

/-- `So`'s leaf `S1` at `errWit`. -/
def σSo1_errWit : List (Nat × Sym) := [(29, .lit 1)]

theorem ckSo1_errWit : edgeOk2 σSo1_errWit so errWit 6 wSo.S1 [(0, 320, 328), (0, 72, 80), (0, 216, 224)] = true ∧
    limOk so [(0, 320, 328), (0, 72, 80), (0, 216, 224)] = true ∧ (so.dirty ++ [(0, 320, 328), (0, 72, 80), (0, 216, 224)]).all (covered σSo1_errWit [] so errWit) = true := by
  decide +kernel

/-- `VwS`'s leaf `S0` at `err639`. -/
def σVwS0_err639 : List (Nat × Sym) := [(29, .un (.bytes 0 4) .W64 (.var 70))]

theorem ckVwS0_err639 : edgeOk2 σVwS0_err639 vwS err639 6 wVwS.S0 [] = true ∧
    limOk vwS [] = true ∧ (vwS.dirty ++ []).all (covered σVwS0_err639 [] vwS err639) = true := by
  decide +kernel

/-- `VwS`'s leaf `S1` at `sVec`. -/
def σVwS1_sVec : List (Nat × Sym) := [(87, .var 87), (95, .var 69), (96, .var 70), (97, .var 71)]

theorem ckVwS1_sVec : edgeOk2 σVwS1_sVec vwS sVecS 6 wVwS.S1 [(0, 280, 284), (0, 272, 280), (0, 284, 292), (0, 292, 296)] = true ∧
    limOk vwS [(0, 280, 284), (0, 272, 280), (0, 284, 292), (0, 292, 296)] = true ∧ (vwS.dirty ++ [(0, 280, 284), (0, 272, 280), (0, 284, 292), (0, 292, 296)]).all (covered σVwS1_sVec [] vwS sVecS) = true := by
  decide +kernel

/-- `SVec`'s leaf `S1` at `entry5`. -/
def σSVec1_entry5 : List (Nat × Sym) := [(87, .var 87), (92, .lit 0), (40, .var 40), (94, .var 38)]

theorem ckSVec1_entry5 : edgeOk2 σSVec1_entry5 sVec entry5 6 wSVec.S1 [] = true ∧
    limOk sVec [] = true ∧ (sVec.dirty ++ []).all (covered σSVec1_entry5 [] sVec entry5) = true := by
  decide +kernel

/-- `Entry5`'s leaf `S0` at `dropS`. -/
def σEntry50_dropS : List (Nat × Sym) := [(29, .lit 1), (41, .bin .sub .W64 (.var 41) (.load 6 0 8))]

theorem ckEntry50_dropS : edgeOk2 σEntry50_dropS entry5 dropS 6 wEntry5.S0 [(0, 328, 336)] = true ∧
    limOk entry5 [(0, 328, 336)] = true ∧ (entry5.dirty ++ [(0, 328, 336)]).all (covered σEntry50_dropS [] entry5 dropS) = true := by
  decide +kernel

/-- `VwE`'s leaf `S0` at `dropS`. -/
def σVwE0_dropS : List (Nat × Sym) := [(29, .un (.bytes 0 4) .W64 (.var 70))]

theorem ckVwE0_dropS : edgeOk2 σVwE0_dropS vwE dropS 6 wVwE.S0 [] = true ∧
    limOk vwE [] = true ∧ (vwE.dirty ++ []).all (covered σVwE0_dropS [] vwE dropS) = true := by
  decide +kernel

/-- `PushE`'s leaf `S0` at `entry5`. -/
def σPushE0_entry5 : List (Nat × Sym) := [(87, .var 87), (92, .bin .add .W64 (.lit 8) (.var 92)), (40, .var 40), (94, .bin .add .W64 (.var 38) (.bin .add .W64 (.lit 8) (.var 92)))]

theorem ckPushE0_entry5 : edgeOk2 σPushE0_entry5 pushE entry5 6 wPushE.S0 [] = true ∧
    limOk pushE [] = true ∧ (pushE.dirty ++ []).all (covered σPushE0_entry5 [] pushE entry5) = true := by
  decide +kernel

/-- `PushW5`'s leaf `S0` at `streams`. -/
def σPushW50_streams : List (Nat × Sym) := [(84, .bin .add .W64 (.lit 16) (.var 84)), (38, .bin .add .W64 (.var 38) (.bin .mul .W64 (.var 87) (.lit 8)))]

theorem ckPushW50_streams : edgeOk2 σPushW50_streams pushW5 streams 6 wPushW5.S0 [(0, 128, 136), (0, 184, 192)] = true ∧
    limOk pushW5 [(0, 128, 136), (0, 184, 192)] = true ∧ (pushW5.dirty ++ [(0, 128, 136), (0, 184, 192)]).all (covered σPushW50_streams [] pushW5 streams) = true := by
  decide +kernel

/-- `PushW5`'s leaf `S0` at `tail`. -/
def σPushW50_tail : List (Nat × Sym) := []

theorem ckPushW50_tail : edgeOk2 σPushW50_tail pushW5 tail 6 wPushW5.S0 [(0, 128, 136), (0, 184, 192)] = true ∧
    limOk pushW5 [(0, 128, 136), (0, 184, 192)] = true ∧ (pushW5.dirty ++ [(0, 128, 136), (0, 184, 192)]).all (covered σPushW50_tail [] pushW5 tail) = true := by
  decide +kernel

/-- `Err639`'s leaf `S0` at `errWit`. -/
def σErr6390_errWit : List (Nat × Sym) := [(29, .var 29)]

theorem ckErr6390_errWit : edgeOk2 σErr6390_errWit err639 errWit 6 wErr639.S0 [] = true ∧
    limOk err639 [] = true ∧ (err639.dirty ++ []).all (covered σErr6390_errWit [] err639 errWit) = true := by
  decide +kernel

/-- `Err639`'s leaf `S0` at `freeName`. -/
def σErr6390_freeName : List (Nat × Sym) := [(29, .var 29)]

theorem ckErr6390_freeName : edgeOk2 σErr6390_freeName err639 freeName 6 wErr639.S0 [] = true ∧
    limOk err639 [] = true ∧ (err639.dirty ++ []).all (covered σErr6390_freeName [] err639 freeName) = true := by
  decide +kernel

/-- `L91`'s leaf `S0` at `errMap`. -/
def σL910_errMap : List (Nat × Sym) := [(29, .lit 1)]

theorem ckL910_errMap : edgeOk2 σL910_errMap l91 errMap 6 wL91.S0 [] = true ∧
    limOk l91 [] = true ∧ (l91.dirty ++ []).all (covered σL910_errMap [] l91 errMap) = true := by
  decide +kernel

/-- `Hint`'s call leaf `S0`, back at `dh`. -/
def σHint0_dh : List (Nat × Sym) := [(60, .var 60), (61, .var 61), (31, .var 31), (62, .var 62), (72, .var 72), (73, .var 73)]

theorem ckHint0_dh : callOk2 σHint0_dh [] [(0, 24, 78), (0, 32, 79), (0, 40, 80), (0, 48, 81), (0, 56, 82), (0, 392, 42), (0, 400, 43)] hint dh 6 wHint.S0 [(0, 0, 8)] [(0, 24, 64), (0, 392, 408)] [] = true ∧
    limOk hint [(0, 0, 8)] = true ∧
    (hint.dirty ++ [(0, 0, 8)] ++ [(0, 24, 64), (0, 392, 408)]).all (covered σHint0_dh (exOf [] [(0, 24, 78), (0, 32, 79), (0, 40, 80), (0, 48, 81), (0, 56, 82), (0, 392, 42), (0, 400, 43)]) hint dh) = true ∧
    wHint.S0.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wHint.S0.reg .rdi = some (.ptr 0 (24 : Nat)) ∧ wHint.S0.reg .rsi = some (.var 72) ∧ wHint.S0.reg .rdx = some (.var 31) ∧ wHint.S0.reg .rcx = some (.var 32) ∧ wHint.S0.reg .r8 = some (.ptr 0 (392 : Nat)) := by
  decide +kernel

/-- `Dh`'s call leaf `S1`, back at `pushed`. -/
def σDh1_pushed : List (Nat × Sym) := [(60, .var 60), (61, .var 61), (31, .var 31), (62, .var 62), (72, .var 72), (73, .var 73)]

theorem ckDh1_pushed : callOk2 σDh1_pushed [] [(0, 336, 74), (0, 344, 75), (0, 352, 76)] dh pushed 6 wDh.S1 [(0, 0, 8), (0, 888, 896), (0, 920, 928), (0, 912, 920), (0, 904, 912), (0, 896, 904)] [(0, 336, 360)] [] = true ∧
    limOk dh [(0, 0, 8), (0, 888, 896), (0, 920, 928), (0, 912, 920), (0, 904, 912), (0, 896, 904)] = true ∧
    (dh.dirty ++ [(0, 0, 8), (0, 888, 896), (0, 920, 928), (0, 912, 920), (0, 904, 912), (0, 896, 904)] ++ [(0, 336, 360)]).all (covered σDh1_pushed (exOf [] [(0, 336, 74), (0, 344, 75), (0, 352, 76)]) dh pushed) = true ∧
    wDh.S1.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wDh.S1.reg .rdi = some (.ptr 0 (336 : Nat)) ∧ wDh.S1.reg .rsi = some (.ptr 0 (888 : Nat)) := by
  decide +kernel


/-- `Dh`'s call leaf `S1` copies the hint's five words (ghosts `78` to `82`) to `880(%rsp)`. -/
theorem cpDh1 : ∀ k < 5, ∀ i < 8,
    findWrite 0 (888 + 8 * k + i) wDh.S1.mem = some (.var (78 + k), i) := by
  decide +kernel

/-- `Pushed`'s call leaf `S1`, back at `ins`. -/
def σPushed1_ins : List (Nat × Sym) := [(60, .var 60), (61, .var 61), (31, .var 31)]

theorem ckPushed1_ins : callOk2 σPushed1_ins [] [(0, 24, 83), (0, 616, 44), (0, 624, 45), (0, 632, 46), (0, 640, 47)] pushed ins 6 wPushed.S1 [(0, 0, 8)] [(0, 24, 48), (0, 616, 648)] [] = true ∧
    limOk pushed [(0, 0, 8)] = true ∧
    (pushed.dirty ++ [(0, 0, 8)] ++ [(0, 24, 48), (0, 616, 648)]).all (covered σPushed1_ins (exOf [] [(0, 24, 83), (0, 616, 44), (0, 624, 45), (0, 632, 46), (0, 640, 47)]) pushed ins) = true ∧
    wPushed.S1.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wPushed.S1.reg .rdi = some (.ptr 0 (24 : Nat)) ∧ wPushed.S1.reg .rsi = some (.ptr 0 (616 : Nat)) ∧ wPushed.S1.reg .rdx = some (.un .trunc .W32 (.var 62)) ∧ wPushed.S1.reg .rcx = some (.ptr 0 (336 : Nat)) := by
  decide +kernel

/-- `Ins`'s call leaf `S0`, back at `dropt`. -/
def σIns0_dropt : List (Nat × Sym) := [(60, .var 60), (61, .bin .add .W64 (.var 77) (.var 61)), (31, .var 31)]

theorem ckIns0_dropt : callOk2 σIns0_dropt [] [] ins dropt 6 wIns.S0 [(0, 0, 8)] [] [] = true ∧
    limOk ins [(0, 0, 8)] = true ∧
    (ins.dirty ++ [(0, 0, 8)] ++ []).all (covered σIns0_dropt (exOf [] []) ins dropt) = true ∧
    wIns.S0.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wIns.S0.reg .rdi = some (.ptr 0 (24 : Nat)) := by
  decide +kernel

/-- `Name5`'s call leaf `S0`, back at `so`. -/
def σName50_so : List (Nat × Sym) := [(87, .load 6 8 8)]

theorem ckName50_so : callOk2 σName50_so [] [(0, 24, 89), (0, 32, 90), (0, 40, 91)] name5 so 6 wName5.S0 [(0, 0, 8)] [(0, 24, 48)] [] = true ∧
    limOk name5 [(0, 0, 8)] = true ∧
    (name5.dirty ++ [(0, 0, 8)] ++ [(0, 24, 48)]).all (covered σName50_so (exOf [] [(0, 24, 89), (0, 32, 90), (0, 40, 91)]) name5 so) = true ∧
    wName5.S0.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wName5.S0.reg .rdi = some (.ptr 0 (24 : Nat)) ∧ wName5.S0.reg .rsi = some (.load 7 0 8) ∧ wName5.S0.reg .rdx = some (.load 7 8 8) := by
  decide +kernel

/-- `So`'s call leaf `S2`, back at `vwS`. -/
def σSo2_vwS : List (Nat × Sym) := [(87, .var 87), (39, .bin .sub .W64 (.var 39) (.var 87)), (89, .var 89), (90, .var 90), (91, .var 91)]

theorem ckSo2_vwS : callOk2 σSo2_vwS [] [(0, 24, 69), (0, 32, 70), (0, 40, 71)] so vwS 6 wSo.S2 [(0, 0, 8), (0, 192, 200), (0, 320, 328), (0, 72, 80), (0, 216, 224)] [(0, 24, 48)] [] = true ∧
    limOk so [(0, 0, 8), (0, 192, 200), (0, 320, 328), (0, 72, 80), (0, 216, 224)] = true ∧
    (so.dirty ++ [(0, 0, 8), (0, 192, 200), (0, 320, 328), (0, 72, 80), (0, 216, 224)] ++ [(0, 24, 48)]).all (covered σSo2_vwS (exOf [] [(0, 24, 69), (0, 32, 70), (0, 40, 71)]) so vwS) = true ∧
    wSo.S2.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wSo.S2.reg .rdi = some (.ptr 0 (24 : Nat)) ∧ wSo.S2.reg .rsi = some (.var 87) := by
  decide +kernel

/-- `SVec`'s call leaf `S0`, back at `pushW5`. -/
def σSVec0_pushW5 : List (Nat × Sym) := [(87, .var 87)]

theorem ckSVec0_pushW5 : callOk2 σSVec0_pushW5 [] [(0, 248, 52), (0, 256, 53), (0, 264, 54)] sVec pushW5 6 wSVec.S0 [(0, 0, 8), (0, 40, 48), (0, 32, 40), (0, 24, 32), (0, 60, 64), (0, 56, 60), (0, 48, 56), (0, 64, 72)] [(0, 248, 272)] [] = true ∧
    limOk sVec [(0, 0, 8), (0, 40, 48), (0, 32, 40), (0, 24, 32), (0, 60, 64), (0, 56, 60), (0, 48, 56), (0, 64, 72)] = true ∧
    (sVec.dirty ++ [(0, 0, 8), (0, 40, 48), (0, 32, 40), (0, 24, 32), (0, 60, 64), (0, 56, 60), (0, 48, 56), (0, 64, 72)] ++ [(0, 248, 272)]).all (covered σSVec0_pushW5 (exOf [] [(0, 248, 52), (0, 256, 53), (0, 264, 54)]) sVec pushW5) = true ∧
    wSVec.S0.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wSVec.S0.reg .rdi = some (.ptr 0 (248 : Nat)) ∧ wSVec.S0.reg .rsi = some (.ptr 0 (24 : Nat)) := by
  decide +kernel

/-- `SVec`'s call leaf `S0` copies the stream's element to `16(%rsp)`. -/
theorem cpSVec0 : ∀ t < 48, findWrite 0 (24 + t) wSVec.S0.mem = some (elemPiece t) := by
  decide +kernel

/-- `Entry5`'s call leaf `S1`, back at `vwE`. -/
def σEntry51_vwE : List (Nat × Sym) := [(87, .var 87), (92, .var 92), (40, .var 40), (98, .load 6 0 8), (41, .bin .sub .W64 (.var 41) (.load 6 0 8))]

theorem ckEntry51_vwE : callOk2 σEntry51_vwE [] [(0, 24, 69), (0, 32, 70), (0, 40, 71)] entry5 vwE 6 wEntry5.S1 [(0, 0, 8), (0, 328, 336)] [(0, 24, 48)] [] = true ∧
    limOk entry5 [(0, 0, 8), (0, 328, 336)] = true ∧
    (entry5.dirty ++ [(0, 0, 8), (0, 328, 336)] ++ [(0, 24, 48)]).all (covered σEntry51_vwE (exOf [] [(0, 24, 69), (0, 32, 70), (0, 40, 71)]) entry5 vwE) = true ∧
    wEntry5.S1.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wEntry5.S1.reg .rdi = some (.ptr 0 (24 : Nat)) ∧ wEntry5.S1.reg .rsi = some (.load 6 0 8) := by
  decide +kernel

/-- `VwE`'s call leaf `S1`, back at `ext`. -/
def σVwE1_ext : List (Nat × Sym) := [(87, .var 87), (92, .var 92), (40, .bin .add .W64 (.var 40) (.bin .mul .W64 (.bin .add .W64 (.var 98) (.bin .mul .W64 (.var 98) (.lit 2))) (.lit 8)))]

theorem ckVwE1_ext : callOk2 σVwE1_ext [] [(0, 360, 69), (0, 368, 70), (0, 376, 99)] vwE ext 6 wVwE.S1 [(0, 0, 8), (0, 176, 184), (0, 368, 372), (0, 360, 368), (0, 372, 380), (0, 380, 384)] [(0, 360, 384)] [] = true ∧
    limOk vwE [(0, 0, 8), (0, 176, 184), (0, 368, 372), (0, 360, 368), (0, 372, 380), (0, 380, 384)] = true ∧
    (vwE.dirty ++ [(0, 0, 8), (0, 176, 184), (0, 368, 372), (0, 360, 368), (0, 372, 380), (0, 380, 384)] ++ [(0, 360, 384)]).all (covered σVwE1_ext (exOf [] [(0, 360, 69), (0, 368, 70), (0, 376, 99)]) vwE ext) = true ∧
    wVwE.S1.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wVwE.S1.reg .rdi = some (.ptr 0 (360 : Nat)) ∧ wVwE.S1.reg .rsi = some (.var 40) ∧ wVwE.S1.reg .rdx = some (.bin .add .W64 (.var 40) (.bin .mul .W64 (.bin .add .W64 (.var 98) (.bin .mul .W64 (.var 98) (.lit 2))) (.lit 8))) := by
  decide +kernel

/-- `Ext`'s call leaf `S0`, back at `pushE`. -/
def σExt0_pushE : List (Nat × Sym) := [(87, .var 87), (92, .var 92)]

theorem ckExt0_pushE : callOk2 σExt0_pushE [] [(0, 272, 95), (0, 280, 96), (0, 288, 97)] ext pushE 6 wExt.S0 [(0, 0, 8)] [(0, 272, 296)] [] = true ∧
    limOk ext [(0, 0, 8)] = true ∧
    (ext.dirty ++ [(0, 0, 8)] ++ [(0, 272, 296)]).all (covered σExt0_pushE (exOf [] [(0, 272, 95), (0, 280, 96), (0, 288, 97)]) ext pushE) = true ∧
    wExt.S0.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wExt.S0.reg .rdi = some (.ptr 0 (272 : Nat)) ∧ wExt.S0.reg .rsi = some (.ptr 0 (360 : Nat)) := by
  decide +kernel

/-- `PushE`'s call leaf `S1`, back at `pushW5`. -/
def σPushE1_pushW5 : List (Nat × Sym) := [(87, .var 87)]

theorem ckPushE1_pushW5 : callOk2 σPushE1_pushW5 [] [(0, 248, 52), (0, 256, 53), (0, 264, 54)] pushE pushW5 6 wPushE.S1 [(0, 0, 8), (0, 40, 48), (0, 32, 40), (0, 24, 32), (0, 60, 64), (0, 56, 60), (0, 48, 56), (0, 64, 72)] [(0, 248, 272)] [] = true ∧
    limOk pushE [(0, 0, 8), (0, 40, 48), (0, 32, 40), (0, 24, 32), (0, 60, 64), (0, 56, 60), (0, 48, 56), (0, 64, 72)] = true ∧
    (pushE.dirty ++ [(0, 0, 8), (0, 40, 48), (0, 32, 40), (0, 24, 32), (0, 60, 64), (0, 56, 60), (0, 48, 56), (0, 64, 72)] ++ [(0, 248, 272)]).all (covered σPushE1_pushW5 (exOf [] [(0, 248, 52), (0, 256, 53), (0, 264, 54)]) pushE pushW5) = true ∧
    wPushE.S1.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wPushE.S1.reg .rdi = some (.ptr 0 (248 : Nat)) ∧ wPushE.S1.reg .rsi = some (.ptr 0 (24 : Nat)) := by
  decide +kernel

/-- `L91`'s call leaf `S1`, back at `vwOp`. -/
def σL911_vwOp : List (Nat × Sym) := []

theorem ckL911_vwOp : callOk2 σL911_vwOp [] [(0, 24, 69), (0, 32, 70), (0, 40, 71)] l91 vwOp 6 wL91.S1 [(0, 0, 8)] [(0, 24, 48)] [] = true ∧
    limOk l91 [(0, 0, 8)] = true ∧
    (l91.dirty ++ [(0, 0, 8)] ++ [(0, 24, 48)]).all (covered σL911_vwOp (exOf [] [(0, 24, 69), (0, 32, 70), (0, 40, 71)]) l91 vwOp) = true ∧
    wL91.S1.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wL91.S1.reg .rdi = some (.ptr 0 (24 : Nat)) ∧ wL91.S1.reg .rsi = some (.var 37) := by
  decide +kernel

/-- `DhErr`'s call leaf `S0`, back at `errMap`. -/
def σDhErr0_errMap : List (Nat × Sym) := [(29, .var 29)]

theorem ckDhErr0_errMap : callOk2 σDhErr0_errMap [] [] dhErr errMap 6 wDhErr.S0 [(0, 0, 8)] [] [] = true ∧
    limOk dhErr [(0, 0, 8)] = true ∧
    (dhErr.dirty ++ [(0, 0, 8)] ++ []).all (covered σDhErr0_errMap (exOf [] []) dhErr errMap) = true ∧
    wDhErr.S0.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wDhErr.S0.reg .rdi = some (.ptr 0 (336 : Nat)) := by
  decide +kernel

/-- `DropS`'s call leaf `S0`, back at `err639`. -/
def σDropS0_err639 : List (Nat × Sym) := [(29, .var 29)]

theorem ckDropS0_err639 : callOk2 σDropS0_err639 [] [] dropS err639 6 wDropS.S0 [(0, 0, 8)] [] [] = true ∧
    limOk dropS [(0, 0, 8)] = true ∧
    (dropS.dirty ++ [(0, 0, 8)] ++ []).all (covered σDropS0_err639 (exOf [] []) dropS err639) = true ∧
    wDropS.S0.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wDropS.S0.reg .rdi = some (.ptr 0 (272 : Nat)) := by
  decide +kernel

/-- `FreeName`'s call leaf `S0`, back at `errWit`. -/
def σFreeName0_errWit : List (Nat × Sym) := [(29, .var 29)]

theorem ckFreeName0_errWit : callOk2 σFreeName0_errWit [] [] freeName errWit 6 wFreeName.S0 [(0, 0, 8)] [] [] = true ∧
    limOk freeName [(0, 0, 8)] = true ∧
    (freeName.dirty ++ [(0, 0, 8)] ++ []).all (covered σFreeName0_errWit (exOf [] []) freeName errWit) = true ∧
    wFreeName.S0.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wFreeName.S0.reg .rdi = some (.var 90) := by
  decide +kernel

end

end ProverX64V3Clmul.Shim.StartK
