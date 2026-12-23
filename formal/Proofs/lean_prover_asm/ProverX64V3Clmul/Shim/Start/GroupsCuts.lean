module

public import ProverX64V3Clmul.Shim.Start.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.Start.Cuts

/-!
# `start`'s phases F and G: the inner cuts and their walks

Directives of `ProverX64V3Clmul.Prove.LeanvmProverPinStart.code` (`Shim/Start/Cuts.lean`).
Ghosts `60` to `99` are these phases'.
-/

namespace ProverX64V3Clmul.Shim.Start

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

set_option Elab.async false

@[expose] public section

/-- The words of phase F's cuts: the names, the instructions, the streams' words, the hint map. -/
def fW : List Write := namesW ++ opsW ++ streamsW ++ mapW

/-- The list's `Vec<RHint>` at `328(%rsp)`. -/
def listW (a b c : Nat) : List Write := [slotW 328 (.var a), slotW 336 (.var b), slotW 344 (.var c)]

/-- **The head of the lists' loop** (`.LBB19_83`, 341): RBX the records left, R12 the first of
them (region 6), R14 the names' buffer. -/
def head4 : Cut2 :=
  mk 341 [(.rbx, .var 60), (.r12, .var 61), (.r14, .var 31)] (fW ++ armsW) [(61, 88)]
    (aliases := [(.var 61, 6, 0)]) (ro := [6])

/-- **The run's count** (`.LBB19_84`, 350): R13 the run's `pc`, RCX `88` times the records
left, RAX their count, RDX `88 j`, RBP `j`; record `j` in region 6. -/
def tw : Cut2 :=
  mk 350 [(.rbx, .var 60), (.r12, .var 61), (.r14, .var 31), (.r13, .var 62), (.rcx, .var 63),
      (.rax, .var 64), (.rdx, .var 65), (.rbp, .var 66)] (fW ++ armsW) [(67, 88)]
    (aliases := [(.bin .add .W64 (.var 61) (.var 65), 6, 0)]) (ro := [6]) (ret := 365)

/-- After `vec_with::<RHint>` (365): RBX the records past the run, RBP the run's count. -/
def vw4 : Cut2 :=
  mk 365 [(.rbx, .var 60), (.r12, .var 61), (.r14, .var 31), (.r13, .var 62), (.rbp, .var 68)]
    (fW ++ armsW ++ [slotW 16 (.var 69), slotW 24 (.var 70), slotW 32 (.var 71)]) (ret := 412)

/-- **The head of the run's loop** (`.LBB19_139`, 383): R15 the record (region 6), RBP `88`
times the records left of the run; the list, `88` times the run's count at `208(%rsp)`. -/
def hint : Cut2 :=
  mk 383 [(.rbx, .var 60), (.r12, .var 61), (.r14, .var 31), (.r13, .var 62), (.r15, .var 72),
      (.rbp, .var 73)]
    (fW ++ armsW ++ listW 74 75 76 ++ [slotW 208 (.var 77)]) [(72, 88)] (ro := [6]) (ret := 390)

/-- After `decode_hint` (390): its result's five words at `16(%rsp)`. -/
def dh : Cut2 :=
  mk 390 [(.rbx, .var 60), (.r12, .var 61), (.r14, .var 31), (.r13, .var 62), (.r15, .var 72),
      (.rbp, .var 73)]
    (fW ++ armsW ++ listW 74 75 76 ++ [slotW 208 (.var 77), slotW 16 (.var 78), slotW 24 (.var 79),
      slotW 32 (.var 80), slotW 40 (.var 81), slotW 48 (.var 82)]) (ret := 403)

/-- After `push_mut` (403). -/
def pushed : Cut2 :=
  mk 403 [(.rbx, .var 60), (.r12, .var 61), (.r14, .var 31), (.r13, .var 62), (.r15, .var 72),
      (.rbp, .var 73)]
    (fW ++ armsW ++ listW 74 75 76 ++ [slotW 208 (.var 77)]) (ret := 412)

/-- After `insert` (412): its result's word at `16(%rsp)`. -/
def ins : Cut2 :=
  mk 412 [(.rbx, .var 60), (.r12, .var 61), (.r14, .var 31)]
    (fW ++ armsW ++ [slotW 208 (.var 77), slotW 16 (.var 83)]) (ret := 415)

/-- After the drop of `insert`'s `None` (415). -/
def dropt : Cut2 := mk 415 [(.rbx, .var 60), (.r12, .var 61), (.r14, .var 31)] (fW ++ armsW)

/-- After the witness's `vec_with` (426). -/
def vwOp : Cut2 :=
  mk 426 [] (fW ++ [slotW 16 (.var 69), slotW 24 (.var 70), slotW 32 (.var 71)])

/-- The words of phase G's cuts: the names, the instructions, the hint map, the witness, the
counts left. -/
def gW : List Write :=
  namesW ++ opsW ++ mapW ++ witW ++ [slotW 312 (.var 39), slotW 320 (.var 41)]

/-- The streams' words: the record (`120(%rsp)`) and the end (`128(%rsp)`), the value counts' and
values' pointers. -/
def sW : List Write :=
  [slotW 120 (.var 84), slotW 128 (.var 85), slotW 176 (.var 38), slotW 168 (.var 40)]

/-- **The head of the streams' loop** (`.LBB19_95`, 443): RBX `28(%rsp)`; the record in region 6,
its name's index and entry count read there. -/
def streams : Cut2 :=
  mk 443 [(.rbx, .ptr 0 (slot 28))] (gW ++ sW) [(84, 16)] (aliases := [(.var 84, 6, 0)]) (ro := [6])

/-- **The name's index in range** (448): RAX the index; the name's `&str` in region 7. -/
def name5 : Cut2 :=
  mk 448 [(.rbx, .ptr 0 (slot 28)), (.rax, .var 86)]
    (gW ++ sW) [(84, 16), (88, 16)]
    (aliases := [(.var 84, 6, 0), (.bin .add .W64 (.var 31) (.bin .shl .W64 (.var 86) (.lit 4)), 7, 0)])
    (ro := [6, 7]) (ret := 456)

/-- After `string_of` (456): R13 the entry count. -/
def so : Cut2 :=
  mk 456 [(.rbx, .ptr 0 (slot 28)), (.r13, .var 87)]
    (gW ++ sW ++ [slotW 16 (.var 89), slotW 24 (.var 90), slotW 32 (.var 91)]) (ret := 469)

/-- The name's `String` saved: capacity at `208(%rsp)`, buffer at `64(%rsp)`, length at
`184(%rsp)`. -/
def nameW : List Write := [slotW 208 (.var 89), slotW 64 (.var 90), slotW 184 (.var 91)]

/-- After the stream's `vec_with` (469). -/
def vwS : Cut2 :=
  mk 469 [(.rbx, .ptr 0 (slot 28)), (.r13, .var 87)]
    (gW ++ sW ++ nameW ++ [slotW 16 (.var 69), slotW 24 (.var 70), slotW 32 (.var 71)]) (ret := 535)

/-- The stream's `Vec<Vec<F192>>` at `264(%rsp)`. -/
def streamW (a b c : Nat) : List Write := [slotW 264 (.var a), slotW 272 (.var b), slotW 280 (.var c)]

/-- **The head of the entries' loop** (`.LBB19_111`, 484): RBP `8 j`, R14 the values left; the
value count in region 6. -/
def entry5 : Cut2 :=
  mk 484 [(.rbx, .ptr 0 (slot 28)), (.r13, .var 87), (.rbp, .var 92), (.r14, .var 40)]
    (gW ++ sW ++ nameW ++ streamW 95 96 97) [(94, 8)]
    (aliases := [(.bin .add .W64 (.var 38) (.var 92), 6, 0)]) (ro := [6]) (ret := 492)

/-- After the entry's `vec_with` (492): R12 the value count. -/
def vwE : Cut2 :=
  mk 492 [(.rbx, .ptr 0 (slot 28)), (.r13, .var 87), (.rbp, .var 92), (.r14, .var 40),
      (.r12, .var 98)]
    (gW ++ sW ++ nameW ++ streamW 95 96 97 ++ [slotW 16 (.var 69), slotW 24 (.var 70),
      slotW 32 (.var 71)]) (ret := 509)

/-- The entry's `Vec<F192>` at `352(%rsp)`. -/
def entW (a b c : Nat) : List Write := [slotW 352 (.var a), slotW 360 (.var b), slotW 368 (.var c)]

/-- After `extend_trusted` (509). -/
def ext : Cut2 :=
  mk 509 [(.rbx, .ptr 0 (slot 28)), (.r13, .var 87), (.rbp, .var 92)]
    (gW ++ sW ++ nameW ++ streamW 95 96 97 ++ entW 69 70 99) (ret := 512)

/-- After the entry's `push_mut` (512). -/
def pushE : Cut2 :=
  mk 512 [(.rbx, .ptr 0 (slot 28)), (.r13, .var 87), (.rbp, .var 92)]
    (gW ++ sW ++ nameW ++ streamW 95 96 97) (ret := 535)

/-- After the stream's `push_mut` (535): R13 the entry count. -/
def pushW5 : Cut2 := mk 535 [(.rbx, .ptr 0 (slot 28)), (.r13, .var 87)] (gW ++ sW)

/-- After the stream's drop on a failure (639): R15 the status. -/
def err639 : Cut2 := mk 639 [(.r15, .var 29)] (gW ++ nameW)

/-- **No hint record left** (`.LBB19_91`, 418): R14 the arm sizes left; the witness's `vec_with`
returns to `426`. -/
def l91 : Cut2 := mk 418 [(.r14, .var 43)] fW (ret := 426)

/-- `decode_hint`'s failure (568): R15 the status; the list's drop returns to `570`. -/
def dhErr : Cut2 := mk 568 [(.r15, .var 29)] (fW ++ listW 74 75 76) (ret := 570)

/-- A stream's failure (`.LBB19_113`, 636): R15 the status; the stream's drop returns to `639`. -/
def dropS : Cut2 := mk 636 [(.r15, .var 29)] (gW ++ nameW ++ streamW 95 96 97) (ret := 639)

/-- A failure with the name's `String` (`.LBB19_107`, 642): R15 the status; `free` returns to
`645`. -/
def freeName : Cut2 := mk 642 [(.r15, .var 29)] (gW ++ nameW) (ret := 645)

/-- The cuts of the walks. -/
def cutsFG : List Nat :=
  [341, 350, 365, 383, 390, 403, 412, 415, 418, 426, 443, 448, 456, 469, 484, 492, 509, 512, 535,
    543, 568, 570, 636, 639, 642, 645, 744]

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


end

end ProverX64V3Clmul.Shim.Start
