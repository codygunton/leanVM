module

public import ProverAsm.Bus.X64.Products.Two.LoopCuts
public import ProverAsm.Bus.X64.Products.Two.Odd.Arith
public import ProverAsm.Bus.X64.Products.Closure.KitAbs

/-!
# The odd last row of a first message: the templates

`first`: 4094, from where the code finds the pair, its factors' places and that no bounds check fails, to the row's loads (4178). From there on the templates have the regions `regs8` (`mkO`), and the arithmetic's values as ghosts:
`body`, the first of them, has the accumulators, which are zero, as the ghosts `accAt`.

| ghosts | |
|---|---|
| 18 to 24 | the addresses of the regions: the row, its low factor, its high factor, `.LCPI384_5`, `.LCPI384_7`, `.LCPI384_4`, `.LCPI384_8` |
| 26 | RBP |
| 27, 28 | the address of the low factors, and three times the index of the pair's |
| 29, 33, 34 | the address of the high factors, the index of the pair's, and their number |
| 30 to 32 | the pair, its first scalar, the number of the scalars |
| 35 | the number of the low factors' bits |
| 36, 38 | the pair after this one; the next pair with another high factor |
| 39 | the word at 480 |
| 40 | one |
| 41 to 52 | the message gathered so far |
| 53 to 76 | the accumulators |
-/

namespace ProverAsm.Bus.X64.Products.Two.Odd

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit
open ProverAsm.Bus.X64.Products.Two.LoopW
open ProverAsm.Field.Lanes (tab0 tab1)
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Rms (RD)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **The odd last row** of the tree `t`. Ghosts: 20 the scalars, 21 the low factors' bits, 22 the full pairs, 23 the scalars' address, 24 and 25 the address and the number of the low factors, 26 the mask of their index. -/
def first (t : Nat) : Cut2 where
  i := 4094
  ret := 8980
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 20), (.r14, .var 21)]
  words := [fw 1416 (.var 22), fw 96 (.ptr 0 ((1808 + 104 * t + 8 : Nat) : Int)), fw (1808 + 104 * t + 8) (.var 23), fw 280 (.var 24), fw 288 (.var 25), fw 456 (.var 26)]
  bounds := frameBounds [(96, 16), (224, 16), (304, 16), (336, 16), (464, 16), (512, 16), (1440, 32), (2464, 32), (2496, 32), (2528, 32)]

/-- The next pair with another high factor, the end of the row's pair, the low factor's index, the low scalars' bits of a test. -/
def blockS : Sym := .bin .shl .W64 (.bin .add .W64 (.bin .shr .W64 (.var 22) (.var 21)) (.lit 1)) (.var 21)
@[inherit_doc blockS] def nextS : Sym := .bin .add .W64 (.var 22) (.lit 1)
@[inherit_doc blockS] def stopS : Sym := .ite (.cmp .ult .W64 blockS nextS) blockS nextS
@[inherit_doc blockS] def idxS : Sym := .bin .and .W64 (.un .not .W64 (.var 26)) (.var 22)
@[inherit_doc blockS] def evenS : SBool := .cmp .eq .W8 (.bin .and .W8 (.var 20) (.lit 4)) (.lit 0)

/-- The row's first scalar. -/
def scalarS : Sym := .bin .mul .W64 (.var 22) (.lit 8)

/-- The words of the frame that are zero before the row's loads, as the code clears them. -/
def zeroOffs : List Nat := [40, 48, 224, 232, 96, 104, 336, 344, 304, 312, 512, 520, 464, 472, 1440, 1448, 32, 80, 56, 328, 576, 352] ++ (List.range 12).map (2464 + 8 * ·)

/-- The ranges of the frame that the code writes before the row's loads. -/
def rowL : List (Nat × Nat) :=
  [(32, 64), (80, 88), (96, 112), (216, 240), (296, 320), (328, 360), (384, 392), (408, 416), (424, 432), (440, 456), (464, 480), (512, 528), (576, 584), (1440, 1472), (2464, 2560)]

/-- What the walk from `first` gives: no odd row; five bounds checks that do not fail; the row's loads. -/
def wFirst : List Want :=
  let no (a b : Sym) : Want := { dead := true, conds := [(.not (.cmp .ult .W64 a b), true), (evenS, false)] }
  [{ stop := some (.at 4824), conds := [(evenS, true)], regs := Split.SpC.both ++ [(.r14, .var 21)] }, { dead := true, conds := [(.cmp .eq .W64 nextS (.lit 0), true)] }, no (.var 22) stopS, no idxS (.var 25), no scalarS (.var 20), no (.bin .add .W64 scalarS (.lit 1)) (.var 20),
    no (.bin .add .W64 scalarS (.lit 2)) (.var 20), no (.bin .add .W64 scalarS (.lit 3)) (.var 20),
    { stop := some (.at 4178), conds := [(evenS, false)], wr := rowL
      regs := Split.SpC.both ++ [(.rax, .bin .add .W64 idxS (.bin .mul .W64 idxS (.lit 2))), (.rcx, .var 24), (.r10, scalarS), (.r11, .bin .add .W64 (.bin .add .W64 (.lit 88) (.var 23)) (.bin .shl .W64 (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 22) (.lit 2))) (.lit 6))),
        (.r14, .lit 0), (.r15, .lit 0)]
      words := [(448, .bin .shr .W64 (.var 22) (.var 21)), (296, stopS), (424, nextS), (440, blockS), (216, .var 20), (384, .var 22)] ++ zeroOffs.map fun o ↦ (o, .lit 0) }]

/-- The regions of the arithmetic's templates. -/
def regs8 : List (Nat × Nat) := [(17, frameSize), (18, 96), (19, 24), (20, 24), (21, 32), (22, 32), (23, 32), (24, 8)]

/-- The constants' words: the table of the reduction, and ones. -/
def constW : List Write :=
  [⟨4, 0, 8, .lit tab0⟩, ⟨4, 8, 8, .lit tab1⟩, ⟨4, 16, 8, .lit tab0⟩, ⟨4, 24, 8, .lit tab1⟩, ⟨5, 0, 8, .lit 0⟩, ⟨5, 8, 8, .lit 0⟩, ⟨5, 16, 8, .var 40⟩, ⟨5, 24, 8, .lit 0⟩, ⟨6, 0, 8, .lit 0⟩, ⟨6, 8, 8, .lit 0⟩, ⟨6, 16, 8, .var 40⟩,
    ⟨6, 24, 8, .lit 0⟩, ⟨7, 0, 8, .var 40⟩]

/-- The words of the frame that the arithmetic reads and does not change. -/
def keepW : List Write :=
  [fw 432 (.var 29), fw 448 (.var 33), fw 376 (.var 34), fw 272 (.var 35), fw 296 (.var 36), fw 424 (.var 36), fw 440 (.var 38), fw 216 (.var 32), fw 384 (.var 30), fw 480 (.var 39)] ++ accW 41 ++
    (List.range 12).map fun j ↦ fw (2464 + 8 * j) (.lit 0)

/-- The places of the two factors. -/
def factorAl : List (Sym × Nat × Int) :=
  [(.bin .add .W64 (.var 27) (.bin .mul .W64 (.var 28) (.lit 8)), 2, 0), (.bin .add .W64 (.var 29) (.bin .mul .W64 (.bin .add .W64 (.var 33) (.bin .mul .W64 (.var 33) (.lit 2))) (.lit 8)), 3, 0)]

/-- A lane that the code puts together from its two halves. -/
def jo (x : Sym) : Sym := .bin .or .W64 (.un .trunc .W32 x) (.bin .shl .W64 (.bin .shr .W64 x (.lit 32)) (.lit 32))

/-- **A template of the arithmetic.** -/
def mkO (i : Nat) (rs : List (Reg64 × Sym)) (vr : List (RegMm × List Sym)) (ws : List Write) : Cut2 where
  i := i
  ret := 8980
  rs := regs8
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 26)] ++ rs
  vregs := vr
  words := constW ++ keepW ++ ws
  labels := [(".LCPI384_5", 4), (".LCPI384_7", 5), (".LCPI384_4", 6), (".LCPI384_8", 7)]
  ro := [1, 2, 3, 4, 5, 6, 7]
  aliases := factorAl
  bounds := [alignFact 4 32, alignFact 5 32] ++ frameBounds [(96, 16), (224, 16), (608, 16), (128, 32), (160, 32), (1088, 32), (1120, 32), (1152, 32), (2208, 32), (2464, 32), (2496, 32), (2528, 32)]

/-- The words of the accumulators at the start, as the code spills them; the ghosts 53 on. -/
def accOffs : List Nat := [40, 48, 224, 232, 96, 104, 336, 344, 304, 312, 512, 520, 464, 472, 1440, 1448, 32, 80, 56, 328, 576, 352]

/-- **The accumulators' ghosts**: each with its accumulator, its coefficient, and whether it is the high word. -/
def accAt : List (Nat × Nat × Nat × Nat) :=
  [(53, 1, 2, 1), (54, 1, 2, 0), (55, 0, 2, 0), (56, 0, 2, 1), (57, 0, 0, 1), (58, 0, 1, 1), (59, 0, 0, 0), (60, 0, 1, 0), (61, 2, 0, 0), (62, 2, 1, 0), (63, 1, 0, 1), (64, 1, 1, 1), (65, 1, 0, 0), (66, 1, 1, 0), (67, 2, 0, 1),
    (68, 2, 1, 1), (69, 2, 2, 0), (70, 2, 2, 1), (71, 3, 0, 0), (72, 3, 0, 1), (73, 3, 1, 0), (74, 3, 1, 1), (75, 3, 2, 0), (76, 3, 2, 1)]

/-- **The row's loads** (4178): the accumulators' ghosts are all zero. -/
def body : Cut2 := mkO 4178 [(.rcx, .var 27), (.rax, .var 28), (.r11, .ptr 1 88), (.r10, .var 31), (.r14, .var 53), (.r15, .var 54)] [] (accOffs.zipIdx.map fun o ↦ fw o.1 (.var (55 + o.2)))

/-- **The row is summed** (4617): the accumulators are in other places, and R13 has its value again. -/
def summed : Cut2 := mkO 4617 [(.rax, .var 39), (.r13, .lit 576460752303423488)]
  [(.mm4, [.var 56, .var 53]), (.mm7, [.var 61, .var 62]), (.mm8, [.var 63, .var 64]), (.mm9, [.var 69, .var 70, .var 71, .var 72]), (.mm10, [.var 73, .var 74, .var 75, .var 76]), (.mm11, [.var 55, .var 54]), (.mm12, [.var 65, .var 66]),
    (.mm14, [.var 67, .var 68])]
  [fw 96 (.var 59), fw 104 (.var 60), fw 224 (.var 57), fw 232 (.var 58)]

end

public section

theorem first_ok : ∀ t < 3, walkOk code jumpTargets [4178, 4824] (first t) wFirst = true ∧ stays wr wFirst = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Two.Odd
