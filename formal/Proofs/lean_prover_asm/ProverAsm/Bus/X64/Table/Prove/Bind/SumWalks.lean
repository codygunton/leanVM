module

public import ProverAsm.Bus.X64.Table.Prove.Bind.FewTerms
public import ProverAsm.Bus.X64.Table.Jobs.TailTabs
public meta import ProverAsm.Bus.X64.Table.Prove.Bind.Weights
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
public meta import ProverAsm.Field.F192Lanes
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The loop that binds the challenge: the message from the accumulators (4489 to 4560)

Each coefficient of the two accumulators is the sum of two 128-bit lanes of a register, or of the frame's words from 96. `sum_terms`: the walk leaves their reductions, and the constant is added to the first one.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)
open ProverAsm.Field.Lanes (tab0 tab1)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Bus.X64.Table.Fold (redW)

set_option Elab.async false

@[expose] public section

/-- **After the slots are freed.** Region 1 is the table's record, region 2 the constant of the reduction. Ghosts: 20 the tables' end, 22 the state's new length, 23 its old one, 24 to 26 the form's constant, 27 to 30
the words of the endpoint's highest coefficient, 31 to 38 those of the two others, 39 to 50 those of the slope's three. -/
def sumT : Cut2 where
  i := 4489
  rs := [(17, 3848), (19, 224), (21, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .ptr 1 0), (.r12, .var 20)]
  words := [fw 160 (.var 22), ⟨1, 168, 8, .var 23⟩, ⟨1, 128, 8, .var 24⟩, ⟨1, 136, 8, .var 25⟩, ⟨1, 144, 8, .var 26⟩, fw 96 (.var 27), fw 104 (.var 28), fw 112 (.var 29), fw 120 (.var 30),
    ⟨2, 0, 8, .lit tab0⟩, ⟨2, 8, 8, .lit tab1⟩]
  labels := [(".LCPI336_5", 2)]
  bounds := frameBounds [(96, 32), (1152, 16)] ++ [alignFact 2 16]
  vregs := [(.mm7, [.var 31, .var 32, .var 33, .var 34]), (.mm2, [.var 35, .var 36, .var 37, .var 38]), (.mm3, [.var 39, .var 40, .var 41, .var 42]), (.mm4, [.var 43, .var 44, .var 45, .var 46]),
    (.mm5, [.var 47, .var 48, .var 49, .var 50])]
  ro := [2]

sym_walk wSum := run code jumpTargets [4560] sumT.i sumT.S

/-- The names of the ghosts: word `t` of coefficient `q` is `4 q + t`, the slope's from `12` on; the constant's limbs are `24` to `26`. -/
def sumE2 : List (Sym × List Term) :=
  (List.range 4).flatMap (fun t ↦ [(.var (31 + t), nms [t]), (.var (35 + t), nms [4 + t]), (.var (27 + t), nms [8 + t]), (.var (39 + t), nms [12 + t]), (.var (43 + t), nms [16 + t]), (.var (47 + t), nms [20 + t])]) ++
    (List.range 3).map fun q ↦ (.var (24 + q), nms [24 + q])

/-- The reduced coefficient whose words are named from `n`. -/
def sumR (n : Nat) : List Term := redW fun h ↦ nms [n + h.toNat, n + 2 + h.toNat]

end

public section

theorem sum_terms : ((List.range 3).all fun q ↦ hasTerms sumT wSum.S1 sumE2 0 (1152 + 8 * q + 8) (addT (sumR (4 * q)) (nms [24 + q])) && hasTerms sumT wSum.S1 sumE2 0 (1176 + 8 * q + 8) (sumR (12 + 4 * q))) = true := by
  decide +kernel

end

#guard_axioms sum_terms

end ProverAsm.Bus.X64.Table.Prove.Bind
