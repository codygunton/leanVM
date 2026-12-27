module

public import ProverX64V3Clmul.Ntt.GatheredRun.SrcWalks
public meta import ProverX64V3Clmul.Ntt.GatheredRun.SrcWalks
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Div
import all ProverX64V3Clmul.Ntt.GatheredRun.SrcWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.BlockWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.StreamWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.CopyWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure, for a source in the window: the walks of its four copies to the window

After `run_layers` a task writes a group's rows to the window. The code has four copies: from the stage or from the
scratch, streamed or with `memcpy`. All end at 522.

`StreamOut` and `PlainOut` name what differs between the two of a kind. `StreamOutCode` and `PlainOutCode` state the
walks that the proofs take.

- A streamed copy starts after the division of the group's lines by the lines of a row. It has a loop over rows and a
  loop over the lines of a row.
- A copy with `memcpy` starts after `run_layers`' return. It divides the group's words by a row's words, and a row's
  words by a piece's words. For these sources a piece is a row, so a row has one call.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

/-- The jumps of the four copies, each with its target. -/
def jtO : List (Nat × Nat) :=
  [(587, 522), (588, 722), (632, 522), (633, 768), (639, 1554), (644, 672), (651, 522), (652, 680), (659, 1554),
    (663, 693), (670, 522), (671, 701), (679, 522), (684, 1562), (688, 806), (692, 810), (700, 522), (705, 1562),
    (709, 870), (713, 874), (721, 522), (753, 740), (758, 730), (759, 522), (767, 522), (799, 786), (804, 776),
    (805, 522), (815, 822), (820, 817), (821, 522), (857, 848), (868, 841), (869, 522), (879, 886), (884, 881),
    (885, 522), (921, 912), (932, 905), (933, 522)]

/-- The cuts of the four copies: the ends, the divisions, the panics, the heads of the loops. -/
def cutsO : List Nat :=
  [522, 647, 666, 675, 691, 696, 712, 730, 740, 754, 776, 786, 800, 809, 817, 841, 873, 881, 905, 1554, 1562]

/-- The cuts after a call of `memcpy`: the head of the loop over a row's pieces too. -/
def cutsP : List Nat := 848 :: 912 :: cutsO

/-- **What differs between the two streamed copies**: the frame's slot of the group's address, the directives after the
64-bit and the 32-bit division, the heads of the loops over rows and lines, the end of a row. -/
structure StreamOut where
  os : Nat
  q64 : Nat
  q32 : Nat
  head : Nat
  line : Nat
  tail : Nat

/-- The streamed copy from the stage. -/
def outS : StreamOut := ⟨56, 584, 718, 730, 740, 754⟩

/-- The streamed copy from the scratch. -/
def outT : StreamOut := ⟨72, 629, 764, 776, 786, 800⟩

/-- **What differs between the two copies with `memcpy`**: the slots of the group's words and address, the register of
the row's address in the window, the start, the divisions of the group and of a row (64 and 32 bits), the dead loop, the
head of a row, the return of `memcpy`, the head of the loop over pieces. -/
structure PlainOut where
  on : Nat
  os : Nat
  dR : Reg64
  start : Nat
  a64 : Nat
  a32 : Nat
  b64 : Nat
  b32 : Nat
  dead : Nat
  head : Nat
  ret : Nat
  more : Nat

/-- The copy from the stage with `memcpy`. -/
def plainS : PlainOut := ⟨80, 56, .rax, 635, 647, 675, 691, 809, 817, 841, 854, 848⟩

/-- The copy from the scratch with `memcpy`. -/
def plainT : PlainOut := ⟨104, 72, .rcx, 654, 666, 696, 712, 873, 881, 905, 918, 912⟩

sym_walk wOSa := run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO 584 sRowB

sym_walk wOSb := run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO 718 sRowB

sym_walk wOSh := run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO 730 sRowB

sym_walk wOSl := run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO 740 sLine

sym_walk wOSt := run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO 754 (initRo [] [])

sym_walk wOTa := run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO 629 sRowB

sym_walk wOTb := run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO 764 sRowB

sym_walk wOTh := run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO 776 sRowB

sym_walk wOTl := run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO 786 sLine

sym_walk wOTt := run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO 800 (initRo [] [])

sym_walk wPSa := run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO 635 sSaved

sym_walk wPSb := run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO 648 sSaved

sym_walk wPSc := run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO 676 sSaved

sym_walk wPSd := run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO 692 sSaved

sym_walk wPSe := run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO 810 sSaved

sym_walk wPSh := run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO 841 sLineC

sym_walk wPSr := run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsP 854 sRowB

sym_walk wPTa := run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO 654 sSaved

sym_walk wPTb := run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO 667 sSaved

sym_walk wPTc := run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO 697 sSaved

sym_walk wPTd := run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO 713 sSaved

sym_walk wPTe := run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO 874 sSaved

sym_walk wPTh := run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO 905 sLineC

sym_walk wPTr := run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsP 918 sRowB

/-! ## The conditions -/

/-- The register `a` is above the value `b`. -/
def cAboveO (a : Reg64) (b : Sym) : SBool := .and (.not (.cmp .ult .W64 (.reg a) b)) (.not (.cmp .eq .W64 (.reg a) b))

/-- The value `a` is at most the value `b`. -/
def cAtMostO (a b : Sym) : SBool := .or (.cmp .ult .W64 a b) (.cmp .eq .W64 a b)

/-- The value `a` is 0. -/
def cZeroO (a : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)

/-- Both values are below `2 ^ 32`. -/
def cThinO (a b : Sym) : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 a b) (.lit 32)) (.lit 0)

/-- A line is not the row's last. -/
def cLineO : SBool := .not (.cmp .eq .W64 (.ptr 1 64) (.reg .r8))

/-! ## The values -/

/-- The group's lines in whole rows. -/
def leftO : Sym := .bin .sub .W64 (.reg .rsi) (.reg .rdx)

/-- A row's words, and a piece's words. -/
def widthO : Sym := .load 1 144 8
def pieceO : Sym := .load 1 176 8

/-- The group's words in whole rows. -/
def leftP : Sym := .bin .sub .W64 (.reg .rcx) (.reg .rdx)

/-- The window's word at which the block's rows start, by a row's words. -/
def placeP : Sym :=
  .bin .sub .W64 (.bin .add .W64 (.load 0 64 8) (.bin .mul .W64 (.reg .r13) (.load 0 88 8))) (.load 0 48 8)

/-- The address of the block's first row in the window. -/
def dstP : Sym := .bin .add .W64 (.load 0 24 8) (.bin .mul .W64 (.bin .mul .W64 (.load 0 40 8) placeP) (.lit 8))

/-- The group's words after a row. -/
def rowLeftP : Sym := .bin .sub .W64 (.load 0 24 8) (.load 0 128 8)

/-! ## The leaves -/

/-- The registers at the first row of a streamed copy. -/
def streamRegs (c : StreamOut) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rax, leftO), (.rcx, .reg .rcx),
    (.rdx, .bin .add .W64 (.load 0 24 8) (.bin .mul .W64 (.reg .r14) (.lit 8))),
    (.rsi, .bin .shl .W64 (.reg .rcx) (.lit 6)), (.rdi, .lit 0), (.r8, .load 0 c.os 8), (.rbx, .reg .rbx),
    (.r12, .reg .r12)]

/-- The registers at the first line of a row. -/
def streamRowRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r9, .reg .r8), (.r8, .bin .add .W64 (.reg .rsi) (.reg .r8)),
    (.r10, .bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .mul .W64 (.reg .rdi) (.reg .rbx)) (.lit 8))),
    (.r13, .reg .rbx), (.r11, .lit 0), (.r15, .load 0 32 8), (.rax, .reg .rax), (.rcx, .reg .rcx), (.rdx, .reg .rdx),
    (.rsi, .reg .rsi), (.rdi, .reg .rdi), (.r12, .reg .r12)]

/-- The registers after a row. -/
def streamEndRegs : List (Reg64 × Sym) :=
  [(.rsp, .reg .rsp), (.rax, leftS), (.rdi, .bin .add .W64 (.reg .rdi) (.lit 1)), (.rbx, .reg .r13), (.r8, .reg .r8),
    (.rcx, .reg .rcx), (.rdx, .reg .rdx), (.rsi, .reg .rsi), (.r12, .reg .r12)]

/-- The registers at the division of the group's words, `ax` the dividend. -/
def groupRegs (c : PlainOut) (ax : Sym) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rax, ax), (.rdx, .lit 0), (.rsi, widthO), (.rcx, .load 0 c.on 8), (.rbx, .reg .rbx),
    (.r13, .reg .r13)]

/-- The registers at the division of a row's words, `ax` the dividend. -/
def pieceRegs (ax : Sym) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rax, ax), (.rdx, .lit 0), (.rsi, .reg .rsi), (.rdi, leftP), (.r14, pieceO), (.rbx, .reg .rbx),
    (.r13, .reg .r13)]

/-- The slots that the way to a copy writes: a row's words in whole pieces, a row's bytes, the rows' stride in bytes, a
row's words. -/
def plainSlots : List (Nat × Sym) :=
  [(96, leftO), (120, .bin .mul .W64 (.reg .rsi) (.lit 8)), (136, .bin .shl .W64 (.reg .rbx) (.lit 3)),
    (128, .reg .rsi)]

/-- The registers at the first row of a copy with `memcpy`. -/
def plainRegs (c : PlainOut) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (c.dR, dstP), (.rdi, .reg .rdi), (.r14, .reg .r14), (.r15, .bin .mul .W64 (.reg .r14) (.lit 8)),
    (.r13, .load 0 c.os 8)]

/-- The registers at a row's call of `memcpy`. -/
def rowRegsP (c : PlainOut) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.rdi, .reg c.dR), (.rsi, .reg .r13), (.rdx, .reg .r15),
    (.r12, .bin .sub .W64 (.load 0 96 8) (.reg .r14)), (.r14, .reg .r14), (.r15, .reg .r15)]

/-- The registers after a row. -/
def endRegsP (c : PlainOut) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rdi, rowLeftP), (c.dR, .bin .add .W64 (.load 0 136 8) (.load 0 40 8)),
    (.r13, .bin .add .W64 (.load 0 120 8) (.load 0 48 8)), (.r12, .load 0 168 8), (.r14, .reg .r14),
    (.r15, .reg .r15)]

/-- **What the proofs take of a streamed copy's code.** -/
structure StreamOutCode (c : StreamOut) : Prop where
  way : ∀ i ∈ [c.q64, c.q32], ∃ S0 S1, run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO i sRowB =
      some [⟨[(cAboveO .rcx leftO, true)], S0, .at 522⟩, ⟨[(cAboveO .rcx leftO, false)], S1, .at c.head⟩] ∧
    ProverX64V3Clmul.Trace.writesIn [] S1 = true ∧ regsOk (streamRegs c) S1 = true
  row : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO c.head sRowB = some [⟨[], S, .at c.line⟩] ∧
    ProverX64V3Clmul.Trace.writesIn [] S = true ∧ regsOk streamRowRegs S = true
  line : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO c.line sLine =
      some [⟨[(cLineO, true)], S, .at c.line⟩, ⟨[(cLineO, false)], S, .at c.tail⟩] ∧ lineOk S = true
  tail : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO c.tail (initRo [] []) =
      some [⟨[(cAtMostO (.reg .rcx) leftS, true)], S, .at c.head⟩,
        ⟨[(cAtMostO (.reg .rcx) leftS, false)], S, .at 522⟩] ∧
    ProverX64V3Clmul.Trace.writesIn [] S = true ∧ regsOk streamEndRegs S = true

/-- **What the proofs take of a copy with `memcpy`.** -/
structure PlainOutCode (c : PlainOut) : Prop where
  dest : c.dR = .rax ∨ c.dR = .rcx
  start : ∃ S0 S1 S2, run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO c.start sSaved =
      some [⟨[(cZeroO widthO, true)], S0, .at 1554⟩,
        ⟨[(cThinO (.load 0 c.on 8) widthO, true), (cZeroO widthO, false)], S1, .at c.a32⟩,
        ⟨[(cThinO (.load 0 c.on 8) widthO, false), (cZeroO widthO, false)], S2, .at c.a64⟩] ∧
    (S1.mem = [] ∧ regsOk (groupRegs c (.un .trunc .W32 (.load 0 c.on 8))) S1 = true) ∧
    S2.mem = [] ∧ regsOk (groupRegs c (.load 0 c.on 8)) S2 = true
  way : ∀ i ∈ [c.a64, c.a32], ∃ S0 S1 S2 S3, run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO (i + 1) sSaved =
      some [⟨[(cAboveO .rsi leftP, true)], S0, .at 522⟩,
        ⟨[(cZeroO pieceO, true), (cAboveO .rsi leftP, false)], S1, .at 1562⟩,
        ⟨[(cThinO (.reg .rsi) pieceO, true), (cZeroO pieceO, false), (cAboveO .rsi leftP, false)], S2, .at c.b32⟩,
        ⟨[(cThinO (.reg .rsi) pieceO, false), (cZeroO pieceO, false), (cAboveO .rsi leftP, false)], S3,
          .at c.b64⟩] ∧
    (S2.mem = [] ∧ regsOk (pieceRegs (.un .trunc .W32 (.reg .rsi))) S2 = true) ∧
    S3.mem = [] ∧ regsOk (pieceRegs (.reg .rsi)) S3 = true
  enter : ∀ i ∈ [c.b64, c.b32], ∃ S0 S1, run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO (i + 1) sSaved =
      some [⟨[(cAtMostO (.reg .r14) leftO, true)], S0, .at c.head⟩,
        ⟨[(cAtMostO (.reg .r14) leftO, false)], S1, .at c.dead⟩] ∧
    slotsOk 520 [] plainSlots S0 = true ∧ regsOk (plainRegs c) S0 = true
  row : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO c.head sLineC =
      some [⟨[], S, .callAt (.load 1 0 8) c.ret⟩] ∧
    slotsOk 520 [(0, 8)] [(24, .reg .rdi), (48, .reg .r13), (40, .reg c.dR)] S = true ∧ regsOk (rowRegsP c) S = true
  back : ∃ S0 S1, run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsP c.ret sRowB =
      some [⟨[(cAtMostO (.reg .r14) (.reg .r12), true)], S0, .at c.more⟩,
        ⟨[(cAtMostO (.load 0 128 8) rowLeftP, true), (cAtMostO (.reg .r14) (.reg .r12), false)], S1, .at c.head⟩,
        ⟨[(cAtMostO (.load 0 128 8) rowLeftP, false), (cAtMostO (.reg .r14) (.reg .r12), false)], S1, .at 522⟩] ∧
    ProverX64V3Clmul.Trace.writesIn [] S1 = true ∧ regsOk (endRegsP c) S1 = true
  div : ProverX64V3Clmul.Ntt.RunClosure0.code[c.a64]? = some (divDir .W64 .rsi) ∧
    ProverX64V3Clmul.Ntt.RunClosure0.code[c.a32]? = some (divDir .W32 .rsi) ∧
    ProverX64V3Clmul.Ntt.RunClosure0.code[c.b64]? = some (divDir .W64 .r14) ∧
    ProverX64V3Clmul.Ntt.RunClosure0.code[c.b32]? = some (divDir .W32 .r14)

end

public section

theorem code_outS : StreamOutCode outS where
  way := by
    intro i hi
    simp only [outS, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨_, _, wOSa, by decide +kernel⟩
    · exact ⟨_, _, wOSb, by decide +kernel⟩
  row := ⟨_, wOSh, by decide +kernel⟩
  line := ⟨_, wOSl, by decide +kernel⟩
  tail := ⟨_, wOSt, by decide +kernel⟩

theorem code_outT : StreamOutCode outT where
  way := by
    intro i hi
    simp only [outT, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨_, _, wOTa, by decide +kernel⟩
    · exact ⟨_, _, wOTb, by decide +kernel⟩
  row := ⟨_, wOTh, by decide +kernel⟩
  line := ⟨_, wOTl, by decide +kernel⟩
  tail := ⟨_, wOTt, by decide +kernel⟩

theorem code_plainS : PlainOutCode plainS where
  dest := .inl rfl
  start := ⟨_, _, _, wPSa, by decide +kernel⟩
  way := by
    intro i hi
    simp only [plainS, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨_, _, _, _, wPSb, by decide +kernel⟩
    · exact ⟨_, _, _, _, wPSc, by decide +kernel⟩
  enter := by
    intro i hi
    simp only [plainS, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨_, _, wPSd, by decide +kernel⟩
    · exact ⟨_, _, wPSe, by decide +kernel⟩
  row := ⟨_, wPSh, by decide +kernel⟩
  back := ⟨_, _, wPSr, by decide +kernel⟩
  div := by decide +kernel

theorem code_plainT : PlainOutCode plainT where
  dest := .inr rfl
  start := ⟨_, _, _, wPTa, by decide +kernel⟩
  way := by
    intro i hi
    simp only [plainT, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨_, _, _, _, wPTb, by decide +kernel⟩
    · exact ⟨_, _, _, _, wPTc, by decide +kernel⟩
  enter := by
    intro i hi
    simp only [plainT, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨_, _, wPTd, by decide +kernel⟩
    · exact ⟨_, _, wPTe, by decide +kernel⟩
  row := ⟨_, wPTh, by decide +kernel⟩
  back := ⟨_, _, wPTr, by decide +kernel⟩
  div := by decide +kernel

/-- The divisions of the group's lines before a streamed copy. -/
theorem code_divO : ProverX64V3Clmul.Ntt.RunClosure0.code[583]? = some (divDir .W64 .rcx) ∧
    ProverX64V3Clmul.Ntt.RunClosure0.code[717]? = some (divDir .W32 .rcx) ∧
    ProverX64V3Clmul.Ntt.RunClosure0.code[628]? = some (divDir .W64 .rcx) ∧
    ProverX64V3Clmul.Ntt.RunClosure0.code[763]? = some (divDir .W32 .rcx) := by
  decide +kernel

end

end ProverX64V3Clmul.Ntt.GatheredRun
