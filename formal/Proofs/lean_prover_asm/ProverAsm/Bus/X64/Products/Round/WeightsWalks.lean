module

public import ProverAsm.Bus.X64.Products.Split.Cfg
import ProverAsm.Heavy

/-!
# The next message's weights: the walks

From directive 5433 the code builds `SplitEq::new` of the point's coordinates from `r + 2` on. Its calls and its loop are `Split.roundC` (5453 to 6237). `start` is the walk to the first call, `last` the one from the return
of the second. At 6251 the `SplitEq` is at 1728.
-/

namespace ProverAsm.Bus.X64.Products.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit
open ProverAsm.Bus.X64.Products.Split (lowS)
open ProverAsm.Bus.X64.Products.Split.SpC (both)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

namespace Weights

@[expose] public section

/-- The start: RBX is the round (ghost 20); the length of the point is ghost 21, its address ghost 22. -/
def start : Cut2 where
  i := 5433
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 20)]
  words := [fw 504 (.var 21), fw 496 (.var 22)]
  ret := 5454

/-- The number of the coordinates that are left. -/
def leftS : Sym := .bin .sub .W64 (.var 21) (.bin .add .W64 (.lit 2) (.var 20))

/-- The address of the first of them. -/
def fromS : Sym :=
  .bin .add .W64 (.var 22) (.bin .shl .W64 (.bin .add .W64 (.bin .add .W64 (.lit 2) (.var 20)) (.bin .mul .W64 (.bin .add .W64 (.lit 2) (.var 20)) (.lit 2))) (.lit 3))

/-- The bounds check fails: fewer than `r + 2` coordinates. -/
def lessC : SBool := .cmp .ult .W64 (.var 21) (.bin .add .W64 (.lit 2) (.var 20))

def wStart : List Want :=
  [{ dead := true, conds := [(lessC, true)] },
    { call := true, stop := some (.call ProverX64V3Clmul.Field.MultilinearEqTable.entryLabel 5454)
      regs := [(.rdi, .ptr 0 ((1472 + 8 : Nat) : Int)), (.rsi, fromS), (.rdx, lowS leftS), (.r12, fromS), (.r14, leftS), (.r15, lowS leftS)] ++ both }]

/-- The ranges of the frame that the code from 5433 to 6251 writes. -/
def wr : List (Nat × Nat) := (1728, 1808) :: ProverAsm.Bus.X64.Products.Split.roundC.wr

/-- After the second `eq_table`: ghost 20 the capacity of the low factors, 21 the block for them eight at a time, 22 the number of the low coordinates, 23 the low factors' address, 24 their number, 25 that of their groups of
eight, 26 to 28 the `Vec` of the high ones. -/
def last : Cut2 where
  i := 6237
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 20), (.r14, .var 21), (.r15, .var 22), (.rbx, .var 23)]
  words := [fw 224 (.var 24), fw 128 (.var 25), fw 672 (.var 26), fw 680 (.var 27), fw 688 (.var 28)]

def wLast : List Want :=
  [{ stop := some (.at 6251), regs := both, wr := [(1728, 1808)]
     words := [(1728, .var 20), (1736, .var 23), (1744, .var 24), (1752, .var 26), (1760, .var 27), (1768, .var 28), (1776, .var 25), (1784, .var 21), (1792, .var 25), (1800, .var 22)] }]

end

public section

theorem start_ok : walkOk code jumpTargets [9091] start wStart = true ∧ stays wr wStart = true := by decide +kernel

theorem last_ok : walkOk code jumpTargets [6251] last wLast = true ∧ stays wr wLast = true := by decide +kernel

end

end Weights

end ProverAsm.Bus.X64.Products.Round
