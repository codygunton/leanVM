module

public import ProverX64V3Clmul.Ntt.GatheredRun.SrcOutWalks
public meta import ProverX64V3Clmul.Ntt.GatheredRun.SrcOutWalks
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0
public meta import Elf.X64.Sym.WalkCmd
import all ProverX64V3Clmul.Ntt.GatheredRun.SrcOutWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.SrcWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.BlockWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.StreamWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.CopyWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure, for replicas: the walks of a task

With the tag 0 a task's blocks each hold their own rows. The code goes over the window's blocks, the last one first
(178 to 457). For each block it gathers the task's rows from the window into the scratch, transforms them there, and
writes them back.

- `wRStart`: from the jump through the table (178) to the last block. `wRNext`: from a block's end (189) to the next
  block, or to the task's end (160).
- `wRHead`: from a block's head (196) to the division of the scratch's words by a row's words. `wRGo64`, `wRGo32`: from
  the division to the loop that gathers the rows (245).
- `wRRow`, `wRRowBack`: a turn of that loop, to its call of `memcpy` and from its return.
- `wRCall`: from 262 to the call of `run_layers`. `wRRet`: from its return to the copies.
- `outR`, `plainR`: the streamed copy and the copy with `memcpy`, as those for a source in place. `code_outR`,
  `code_plainR`: their walks.

Region `0` is the frame, region `1` the pass. In `wRHead` region `2` is the window's record and region `3` the word with
the window's address. In `wRRowBack` region `2` is that word. Around the call region `0` starts 48 bytes lower.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

/-- The jumps of a task's loop over its blocks, each with its target. -/
def jtR : List (Nat × Nat) :=
  [(184, 160), (187, 196), (195, 160), (200, 1550), (215, 225), (222, 233), (223, 262), (232, 262), (256, 245),
    (284, 305), (286, 1532), (289, 1558), (295, 343), (302, 189), (303, 351), (309, 1554), (313, 322), (320, 189),
    (321, 330), (329, 189), (334, 1562), (338, 394), (342, 398), (350, 189), (387, 374), (392, 364), (393, 189),
    (404, 411), (409, 406), (410, 189), (446, 437), (456, 431), (457, 189)]

/-- The cuts of this loop. -/
def cutsR : List Nat :=
  [160, 189, 196, 218, 228, 245, 262, 298, 305, 316, 325, 341, 346, 364, 374, 388, 397, 406, 431, 1532, 1550, 1554,
    1558, 1562]

/-- The cuts after a write-back's call of `memcpy`: the head of the loop over a row's pieces too. -/
def cutsQ : List Nat := 437 :: cutsR

/-- The state after a call of `memcpy` in the gathering. -/
def sBackR : SState :=
  initRo [1, 2] [520, 193, 8] [(.rsp, .ptr 0 8)] [] [] [(.load 0 32 8, 1, 0), (.load 0 200 8, 2, 0)]

/-- The state at the return of `run_layers`, the frame from 48 bytes below. -/
def sRetR : SState := initRo [0, 1] [568, 193] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)]

/-- The state at the copy with `memcpy`. -/
def sPassR : SState := initRo [1] [520, 193] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)]

sym_walk wRStart := run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 178 sLoop

sym_walk wRNext := run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 189 sSaved

sym_walk wRHead := run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 196 sLoop

sym_walk wRGo64 := run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 219 sSaved

sym_walk wRGo32 := run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 229 sSaved

sym_walk wRRow := run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 245 sLineC

sym_walk wRRowBack := run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 253 sBackR

sym_walk wRCall := run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 262 sOther

sym_walk wRRet := run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 281 sRetR

sym_walk wRSa := run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 299 sRowB

sym_walk wRSb := run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 347 sRowB

sym_walk wRSh := run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 364 sRowB

sym_walk wRSl := run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 374 sLine

sym_walk wRSt := run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 388 (initRo [] [])

sym_walk wRPa := run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 305 sPassR

sym_walk wRPb := run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 317 sSaved

sym_walk wRPc := run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 326 sSaved

sym_walk wRPd := run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 342 sSaved

sym_walk wRPe := run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 398 sSaved

sym_walk wRPh := run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 431 sLineC

sym_walk wRPr := run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsQ 443 sRowB

/-! ## The values -/

/-- The scratch's words in whole rows. -/
def leftR : Sym := .bin .sub .W64 (.reg .r12) (.reg .rdx)

/-- The window's row at which a block's rows start, `b` the block. -/
def placeR (b : Sym) : Sym :=
  .bin .sub .W64 (.bin .add .W64 (.load 0 64 8) (.bin .mul .W64 (.load 0 24 8) b)) (.load 0 48 8)

/-- The block of a call of `run_layers`, the frame from 48 bytes below. -/
def blkR : Sym := .bin .sub .W64 (.load 0 160 8) (.lit 1)

/-! ## The leaves -/

/-- The slots that a block's head writes. -/
def headSlotsR : List (Nat × Sym) := [(24, .load 1 128 8), (40, .load 2 16 8), (48, .load 2 24 8)]

/-- The registers at the division of the scratch's words, `ax` the dividend. -/
def headRegsR (ax : Sym) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rax, ax), (.rdx, .lit 0), (.rcx, .reg .rcx), (.r14, rowS), (.r13, .load 3 0 8),
    (.rbx, .load 1 136 8), (.r12, .load 0 104 8)]

/-- The registers at the first row to gather: R15 is its address, RBX the rows' stride in bytes. -/
def goRegsR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r12, leftR), (.r14, .reg .r14), (.r13, .load 0 72 8),
    (.r15, .bin .add .W64 (.reg .r13) (.bin .mul .W64 (.bin .mul .W64 (placeR (.reg .rcx)) (.load 0 40 8)) (.lit 8))),
    (.rbx, .bin .shl .W64 (.bin .mul .W64 (.reg .rbx) (.reg .r14)) (.lit 3))]

/-- The registers at the call of `run_layers`. -/
def callRegsR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.r15, .ptr 1 0), (.rbx, .reg .rbx), (.r14, .reg .r14), (.r13, .reg .r13), (.rdi, .load 0 216 8),
    (.rsi, .load 0 120 8), (.rdx, .load 0 152 8), (.rcx, .lit 0), (.r9, .bin .add .W64 (.load 1 80 8) (.load 1 88 8))]

/-- The slots that the way to the call writes: the arguments, and the block in the frame. -/
def callSlotsR : List (Nat × Sym) :=
  [(8, .load 1 144 8), (16, .load 1 80 8), (24, .load 1 80 8), (32, blkR), (40, .lit 0), (160, blkR)]

/-- The registers after `run_layers`: R14 is the rows' stride in words. -/
def retRegsR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 56), (.r14, .bin .mul .W64 (.reg .r14) (.reg .rbx)), (.r13, .reg .r13), (.r15, .ptr 1 0)]

/-- **The streamed copy.** -/
def outR : StreamOut := ⟨72, 299, 347, 364, 374, 388, jtR, cutsR, 189, .r14, .r12, .r13,
  .bin .add .W64 (.reg .r13) (.bin .mul .W64 (.bin .mul .W64 (placeR (.load 0 112 8)) (.load 0 40 8)) (.lit 8))⟩

/-- **The copy with `memcpy`.** -/
def plainR : PlainOut := ⟨104, 72, .rbx, 305, 316, 325, 341, 397, 406, 431, 443, 437, jtR, cutsR, cutsQ, 189,
  .r12, .r14, .r14, [],
  .bin .add .W64 (.reg .r13) (.bin .mul .W64 (.bin .mul .W64 (.load 0 40 8) (placeR (.load 0 88 8))) (.lit 8)), sPassR⟩

end

public section

theorem wRStart_run : ∃ S0 S1, run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 178 sLoop =
      some [⟨[(cNoLeft, true)], S0, .at 160⟩, ⟨[(cNoLeft, false)], S1, .at 196⟩] ∧
    slotsOk 520 [] [(160, .load 1 112 8), (112, .load 1 120 8)] S1 = true ∧
    regsOk [(.rsp, .ptr 0 8), (.r15, .ptr 1 0), (.rcx, .bin .add .W64 (.load 1 120 8) (.lit 18446744073709551615))]
      S1 = true :=
  ⟨_, _, wRStart, by decide +kernel⟩

theorem wRNext_run : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 189 sSaved =
      some [⟨[(cOutW, true)], S, .at 160⟩, ⟨[(cOutW, false)], S, .at 196⟩] ∧
    ProverX64V3Clmul.Trace.writesIn [] S = true ∧
    regsOk [(.rsp, .ptr 0 8), (.r15, .load 0 32 8), (.rcx, .bin .sub .W64 (.load 0 88 8) (.lit 1))] S = true :=
  ⟨_, wRNext, by decide +kernel⟩

theorem wRHead_run : ∃ S0 S1 S2, run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 196 sLoop =
      some [⟨[(cNoRowW, true)], S0, .at 1550⟩,
        ⟨[(cThinO (.load 0 104 8) rowS, true), (cNoRowW, false)], S1, .at 228⟩,
        ⟨[(cThinO (.load 0 104 8) rowS, false), (cNoRowW, false)], S2, .at 218⟩] ∧
    (slotsOk 520 [] headSlotsR S1 = true ∧ regsOk (headRegsR (.un .trunc .W32 (.load 0 104 8))) S1 = true) ∧
    slotsOk 520 [] headSlotsR S2 = true ∧ regsOk (headRegsR (.load 0 104 8)) S2 = true :=
  ⟨_, _, _, wRHead, by decide +kernel⟩

theorem wRGo64_run : ∃ S0 S1, run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 219 sSaved =
      some [⟨[(cAtMostO (.reg .r14) leftR, true)], S0, .at 245⟩, ⟨[(cAtMostO (.reg .r14) leftR, false)], S1, .at 262⟩] ∧
    slotsOk 520 [] [(88, .reg .rcx)] S0 = true ∧ regsOk goRegsR S0 = true :=
  ⟨_, _, wRGo64, by decide +kernel⟩

theorem wRGo32_run : ∃ S0 S1, run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 229 sSaved =
      some [⟨[(cAboveO .r14 leftR, true)], S0, .at 262⟩, ⟨[(cAboveO .r14 leftR, false)], S1, .at 245⟩] ∧
    slotsOk 520 [] [(88, .reg .rcx)] S1 = true ∧ regsOk goRegsR S1 = true :=
  ⟨_, _, wRGo32, by decide +kernel⟩

theorem wRRow_run : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 245 sLineC =
      some [⟨[], S, .callAt (.load 1 0 8) 253⟩] ∧
    slotsOk 520 [(0, 8)] [] S = true ∧
    regsOk [(.rsp, .ptr 0 0), (.r12, .bin .sub .W64 (.reg .r12) (.reg .r14)), (.rdi, .reg .r13), (.rsi, .reg .r15),
      (.rdx, .bin .mul .W64 (.reg .r14) (.lit 8)), (.rbp, .bin .mul .W64 (.reg .r14) (.lit 8)), (.r14, .reg .r14),
      (.r13, .reg .r13), (.r15, .reg .r15), (.rbx, .reg .rbx)] S = true :=
  ⟨_, wRRow, by decide +kernel⟩

theorem wRRowBack_run : ∃ S0 S1, run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 253 sBackR =
      some [⟨[(cAtMostO (.reg .r14) (.reg .r12), true)], S0, .at 245⟩,
        ⟨[(cAtMostO (.reg .r14) (.reg .r12), false)], S1, .at 262⟩] ∧
    (ProverX64V3Clmul.Trace.writesIn [] S0 = true ∧
      regsOk [(.rsp, .ptr 0 8), (.r15, .bin .add .W64 (.reg .rbx) (.reg .r15)),
        (.r13, .bin .add .W64 (.reg .rbp) (.reg .r13)), (.r12, .reg .r12), (.r14, .reg .r14), (.rbx, .reg .rbx)]
        S0 = true) ∧
    ProverX64V3Clmul.Trace.writesIn [] S1 = true ∧
    regsOk [(.rsp, .ptr 0 8), (.r13, .load 2 0 8), (.r15, .load 0 32 8), (.r14, .load 1 96 8), (.rbx, .load 1 136 8)]
      S1 = true :=
  ⟨_, _, wRRowBack, by decide +kernel⟩

theorem wRCall_run : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 262 sOther =
      some [⟨[], S, .call layersL 281⟩] ∧
    slotsOk 568 [(0, 8)] callSlotsR S = true ∧ regsOk callRegsR S = true :=
  ⟨_, wRCall, by decide +kernel⟩

theorem wRRet_run : ∃ S0 S1 S2 S3 S4, run ProverX64V3Clmul.Ntt.RunClosure0.code jtR cutsR 281 sRetR =
      some [⟨[(cPlainW, true)], S0, .at 305⟩, ⟨[(cOffW 240, true), (cPlainW, false)], S1, .at 1532⟩,
        ⟨[(cNoLinesW, true), (cOffW 240, false), (cPlainW, false)], S2, .at 1558⟩,
        ⟨[(cSmallW 232, true), (cNoLinesW, false), (cOffW 240, false), (cPlainW, false)], S3, .at 346⟩,
        ⟨[(cSmallW 232, false), (cNoLinesW, false), (cOffW 240, false), (cPlainW, false)], S4, .at 298⟩] ∧
    (S0.mem = [] ∧ regsOk retRegsR S0 = true) ∧
    (S3.mem = [] ∧ regsOk ((.rax, .un .trunc .W32 (.load 0 232 8)) :: (.rdx, .lit 0) :: (.rcx, linesW) ::
      (.rsi, .load 0 232 8) :: retRegsR) S3 = true) ∧
    S4.mem = [] ∧ regsOk ((.rax, .load 0 232 8) :: (.rdx, .lit 0) :: (.rcx, linesW) :: (.rsi, .load 0 232 8) ::
      retRegsR) S4 = true :=
  ⟨_, _, _, _, _, wRRet, by decide +kernel⟩

/-! ## The copies -/

theorem code_outR : StreamOutCode outR where
  keeps := by decide
  way := by
    intro i hi
    simp only [outR, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨_, _, wRSa, by decide +kernel⟩
    · exact ⟨_, _, wRSb, by decide +kernel⟩
  row := ⟨_, wRSh, by decide +kernel⟩
  line := ⟨_, wRSl, by decide +kernel⟩
  tail := ⟨_, wRSt, by decide +kernel⟩

theorem code_plainR : PlainOutCode plainR where
  keeps := by decide
  slots := by decide
  start := ⟨_, _, _, wRPa, by decide +kernel⟩
  way := by
    intro i hi
    simp only [plainR, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨_, _, _, _, wRPb, by decide +kernel⟩
    · exact ⟨_, _, _, _, wRPc, by decide +kernel⟩
  enter := by
    intro i hi
    simp only [plainR, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨_, _, wRPd, by decide +kernel⟩
    · exact ⟨_, _, wRPe, by decide +kernel⟩
  row := ⟨_, wRPh, by decide +kernel⟩
  back := ⟨_, _, wRPr, by decide +kernel⟩
  div := by decide +kernel

/-- The divisions of a task's blocks. -/
theorem code_divR : ProverX64V3Clmul.Ntt.RunClosure0.code[218]? = some (divDir .W64 .r14) ∧
    ProverX64V3Clmul.Ntt.RunClosure0.code[228]? = some (divDir .W32 .r14) ∧
    ProverX64V3Clmul.Ntt.RunClosure0.code[298]? = some (divDir .W64 .rcx) ∧
    ProverX64V3Clmul.Ntt.RunClosure0.code[346]? = some (divDir .W32 .rcx) := by
  decide +kernel

end

end ProverX64V3Clmul.Ntt.GatheredRun
