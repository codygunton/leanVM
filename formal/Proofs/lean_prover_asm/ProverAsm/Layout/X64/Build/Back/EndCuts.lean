module

public import ProverAsm.Layout.X64.Build.Back.Cuts

/-!
# The build's end (S6), 2581 to 2656 (x86-64): its cuts

`c2581`: after the bytecode counters. The windows' block goes back first, so the cuts from there on (`cutF`) have S3's
regions but the windows'
(`rsF`). Then the `Witness` is written at `1824(%rsp)` (`wWit`), `g_powers`' buffer goes back, the execution's 296
bytes
move to `480(%rsp)`, and its pages, their `Vec`'s buffer and the unconstrained reads' buffer go back.

Ghosts: 264 to 268 the moved execution's words `0`, `8`, `16`, `32`, `40` (the pages' capacity, buffer and length, the
reads' capacity and buffer), 271 `mem_used`, 272 the page's index, 273 the place of its address.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.Disp

@[expose] public section

/-- The program (its start value's ghost, `r12`'s). -/
def progS : Sym := .var Reg64.r12.idx

/-- **After the bytecode counters** (2581), `IN_TASK` as `t` says. -/
def c2581 (t : Nat) : Cut2 := cutK 2581 [(.rbp, progS), (.r12, .ptr rD 0)] t (ret := 2586)

/-- The regions without the windows'. -/
def rsF : List (Nat × Nat) := rsE.take 23

/-- The words without the windows' address, `IN_TASK` as `t` says. -/
def wF (t : Nat) : List Write := (cutK 2586 [] t).words.filter fun w ↦ decide (w.r < 23) && !(w.r == 0 && w.off == 88)

/-- A cut after the windows' `free`. -/
def cutF (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) : Cut2 :=
  toT { laterC S3.c1856 i ((.rsp, .ptr 0 8) :: regs) ret with rs := rsF, words := words }

/-- `c2581` without the windows' region: their address is ghost 173. -/
def c2581F (t : Nat) : Cut2 := cutF 2581 [(.rbp, progS), (.r12, .ptr rD 0)] (wF t ++ [⟨0, 88, 8, .var 173⟩]) (ret :=
    2586)

/-- Word `i` of the `Layout`: ghost `30 + i`, but the placements' number, that `split_stack` compared with 210. -/
def layW (i : Nat) : Sym := if i = 11 then .lit 210 else .var (30 + i)

/-- **The `Witness`** at `1824(%rsp)`: `q`'s `Vec`, the output words', the input words', the `Layout`, the memory's
log,
the rows' log, the depth, the steps. -/
def wWit : List Write :=
  [⟨0, 1832, 8, .var 94⟩, ⟨0, 1840, 8, .var 95⟩, ⟨0, 1848, 8, .var 94⟩, ⟨0, 1856, 8, .lit 36⟩, ⟨0, 1864, 8, .ptr rD 0⟩,
      ⟨0, 1872, 8, .lit 36⟩,
    ⟨0, 1880, 8, .lit 27⟩, ⟨0, 1888, 8, .ptr (rD + 1) 0⟩, ⟨0, 1896, 8, .lit 27⟩] ++
    ((List.range 26).map fun i ↦ ⟨0, 1904 + 8 * i, 8, layW i⟩) ++
    [⟨0, 2112, 8, .var 100⟩, ⟨0, 2120, 8, .var 214⟩, ⟨0, 2128, 8, .lit 12⟩, ⟨0, 2136, 8, .var 29⟩]

/-- **After the windows' `free`** (2586). -/
def c2586 : Cut2 := cutF 2586 [(.rbp, progS), (.r12, .ptr rD 0)] (wF 0) (ret := 2624)

/-- **After `g_powers`' buffer's `free`** (2624). -/
def c2624 : Cut2 := cutF 2624 [(.rbp, progS)] (wF 0 ++ wWit) (ret := 2632)

/-- The words after the execution's move. -/
def wG : List Write :=
  ((wF 0 ++ wWit).filter fun w ↦ !(w.r == 0 && (w.off == 456 || (decide (488 ≤ w.off) && decide (w.off < 784))))) ++
    [⟨0, 456, 8, .var 271⟩, ⟨0, 488, 8, .var 264⟩, ⟨0, 496, 8, .var 265⟩, ⟨0, 504, 8, .var 266⟩, ⟨0, 520, 8, .var 267⟩,
    ⟨0, 528, 8, .var 268⟩]

/-- **After the `memcpy`** (2632). -/
def c2632 : Cut2 := cutF 2632 [(.rbp, progS)] wG (ret := 2650)

/-- The pages' loop's registers. -/
def regsPg : List (Reg64 × Sym) := [(.rbp, progS), (.rbx, .var 265), (.r12, .label "free"), (.r14, .var 266),
    (.r15, .var 272)]

/-- The place of page `272`'s address. -/
def pgS : Sym := .bin .add .W64 (.var 265) (.bin .mul .W64 (.var 272) (.lit 8))

/-- **The pages' loop's head** (`.LBB325_430`, 2639): the page's address is region 23. -/
def c2639 : Cut2 :=
  let C := cutF 2639 regsPg wG (ret := 2643)
  toT { C with rs := rsF ++ [(273, 8)], aliases := C.aliases ++ [(pgS, 23, 0)], ro := C.ro ++ [23] }

/-- **After a page's `free`** (2643): R15 the next page's index. -/
def c2643 : Cut2 := cutF 2643 regsPg wG (ret := 2650)

/-- **After the pages' `Vec`'s `free`** (2650). -/
def c2650 : Cut2 := cutF 2650 [(.rbp, progS)] wG (ret := 2655)

/-- **After the unconstrained reads' `free`** (2655). -/
def c2655 : Cut2 := cutF 2655 [(.rbp, progS)] wG

/-- **The fragment's stop** (2656). -/
def c2656 : Cut2 := cutF 2656 [(.rbp, progS)] wG

/-- S6's cuts' directives. -/
def cutsF : List Nat := [2586, 2624, 2632, 2639, 2643, 2650, 2655, 2656] ++ stopSites

/-- The moved execution's words, as ghosts. -/
def resEx : List (Nat × Nat × Nat) := [(0, 488, 264), (0, 496, 265), (0, 504, 266), (0, 520, 267), (0, 528, 268)]

/-- The next page's place at the loop's head from the index `i`. -/
def pgAt (i : Sym) : Sym := .bin .add .W64 (.var 265) (.bin .mul .W64 i (.lit 8))

/-- The callees' return slot. -/
def limZ : List (Nat × Nat × Nat) := [(0, 0, 8)]

/-- S6's targets. -/
def tgtF : Nat → Option Tgt
  | 2586 => some { e := { B := c2586, call := some "free" } }
  | 2624 => some { e := { B := c2624, call := some "free" } }
  | 2632 => some { e := { B := c2632, call := some "memcpy", resM := resEx, clim := [(0, 488, 784)] } }
  | 2639 => some { e := { B := c2639, extra := fun S ↦ [(273, pgAt ((S.reg .r15).getD (.lit 0)))] }, na :=
      [(pgS, 23, 0)] }
  | 2643 => some { e := { B := c2643, call := some "free" } }
  | 2650 => some { e := { B := c2650, call := some "free" } }
  | 2655 => some { e := { B := c2655, call := some "free" } }
  | 2656 => some { e := { B := c2656 } }
  | _ => none

end

end ProverAsm.Layout.X64.Build.Back
