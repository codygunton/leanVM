module

public import ProverAsm.Bus.X64.Products.Split.Cfg
import ProverAsm.Heavy

/-!
# A step of two levels: the weights of the first messages, the walks

From directive 2773 the code builds `SplitEq::new` of the point's coordinates but the first. Its calls and its loop are `Split.firstC` (2791 to 3155). `start` is the walk to the first call, `last` the one from the return
of the second to the head of the loop over the three trees (3207).
-/

namespace ProverAsm.Bus.X64.Products.Two.EqW

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit
open ProverAsm.Bus.X64.Products.Split (lowS firstC)
open ProverAsm.Bus.X64.Products.Split.SpC (both)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- The start: the length of the point is ghost 20, its address ghost 21. -/
def start : Cut2 where
  i := 2773
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 504 (.var 20), fw 496 (.var 21)]
  ret := 2792

/-- The number of the coordinates that are left. -/
def leftS : Sym := .bin .sub .W64 (.var 20) (.lit 1)

/-- No coordinate. -/
def noneC : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 20) (.var 20)) (.lit 0)

def wStart : List Want :=
  [{ dead := true, conds := [(noneC, true)] },
    { call := true, stop := some (.call ProverX64V3Clmul.Field.MultilinearEqTable.entryLabel 2792), wr := [(272, 280)], words := [(272, lowS leftS)]
      regs := [(.rdi, .ptr 0 ((1472 + 8 : Nat) : Int)), (.rsi, .bin .add .W64 (.var 21) (.lit 24)), (.rdx, lowS leftS), (.r12, .var 21), (.rbx, leftS)] ++ both }]

/-- The ranges of the frame that the code from 2773 to 3207 writes. -/
def wr : List (Nat × Nat) := [(1216, 1296), (1344, 1368), (376, 384), (432, 440), (456, 464)] ++ firstC.wr

/-- After the second `eq_table`: ghost 20 the capacity of the low factors, 21 the block for them eight at a time, 22 the number of the low coordinates, 23 the low factors' address, 24 their number, 25 that of their groups of
eight, 26 to 28 the `Vec` of the high ones. -/
def last : Cut2 where
  i := 3155
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 20), (.r14, .var 22), (.r15, .var 21)]
  words := [fw 280 (.var 23), fw 288 (.var 24), fw 128 (.var 25), fw 672 (.var 26), fw 680 (.var 27), fw 688 (.var 28)]

/-- The number of the low coordinates, as the shifts take it, and the mask of the bits above it. -/
def bitsS : Sym := .bin .and .W32 (.var 22) (.lit 63)
@[inherit_doc bitsS] def maskS : Sym := .bin .shl .W64 (.lit 18446744073709551615) bitsS

def wLast : List Want :=
  [{ stop := some (.at 3207), regs := [(.rcx, .ptr 0 ((1344 + 8 : Nat) : Int)), (.rdx, .lit 0), (.r14, bitsS)] ++ both, wr := wr
     words := [(1216, .var 20), (1224, .var 23), (1232, .var 24), (1240, .var 26), (1248, .var 27), (1256, .var 28), (1264, .var 25), (1272, .var 21), (1280, .var 25), (1288, .var 22), (280, .var 23), (288, .var 24), (432, .var 27), (376, .var 28),
       (272, bitsS), (456, maskS), (1344, .ptr 0 ((1808 + 8 : Nat) : Int)), (1352, .ptr 0 ((1912 + 8 : Nat) : Int)), (1360, .ptr 0 ((2016 + 8 : Nat) : Int))] }]

end

public section

theorem start_ok : walkOk code jumpTargets [8918] start wStart = true ∧ stays wr wStart = true := by decide +kernel

theorem last_ok : walkOk code jumpTargets [3207] last wLast = true ∧ stays wr wLast = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Two.EqW
