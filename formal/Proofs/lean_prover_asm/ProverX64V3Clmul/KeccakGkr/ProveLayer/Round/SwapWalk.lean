module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.EndWalk
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.EndWalk
import ProverAsm.Heavy

/-!
# The quad's operands for the next round, the walk (x86-64)

`toSW`: from `.L568` (`6060`), where a pass's values are in registers, to `.L570` (`6363`): the table's halves change places, and the quad's elements and sums go to the frame as products' operands.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option Elab.async false

@[expose] public section

/-- The word is the sum of the limbs `p`. -/
def isX (at_ : List (Sym × List Nat)) (p : List Nat) (s : Sym) : Bool := match nfA (leavesE at_) 200 s with
  | some l => decide (addT l (plainT p) = [])
  | none => false

/-- The sum of the elements `xs` is written as a product's operands. -/
def karIs (S : SState) (at_ : List (Sym × List Nat)) (xs : List Nat) (lo mid cr : Nat) : Bool :=
  wordIs S lo (isX at_ (limbs xs 0)) && wordIs S (lo + 8) (isX at_ (limbs xs 1)) && wordIs S mid (isX at_ (limbs xs 2)) && wordIs S (mid + 8) (isX at_ (limbs xs 0 ++ limbs xs 1)) &&
    wordIs S cr (isX at_ (limbs xs 0 ++ limbs xs 2)) && wordIs S (cr + 8) (isX at_ (limbs xs 1 ++ limbs xs 2))

/-- The element `x` is written. -/
def eltIs (S : SState) (at_ : List (Sym × List Nat)) (x lo hi : Nat) : Bool :=
  wordIs S lo (isX at_ [3 * x]) && wordIs S (lo + 8) (isX at_ [3 * x + 1]) && wordIs S hi (isX at_ [3 * x + 2])

/-- The pass's six values: `f0`, `f1`, `q01`, `q02`, `q13`, `q0123`. -/
def swL : List (Sym × List Nat) :=
  [(.vreg .mm0 0, [0]), (.vreg .mm0 1, [1]), (.reg .rbx, [2]), (.vreg .mm1 0, [3]), (.vreg .mm1 1, [4]), (fL 672, [5]), (.vreg .mm2 0, [6]), (.vreg .mm2 1, [7]), (fL 448, [8]),
    (.vreg .mm3 0, [9]), (.vreg .mm3 1, [10]), (.reg .r13, [11]), (.vreg .mm4 0, [12]), (.vreg .mm4 1, [13]), (.reg .r12, [14]), (.vreg .mm5 0, [15]), (.vreg .mm5 1, [16]), (.reg .r9, [17])]

/-- At `6363`. -/
def toSW : To where
  stop := .at 6363
  regs := [(.r12, .ptr 0 (.ofNat 1696)), (.r13, .reg .r13), (.r14, .reg .rsi), (.r15, .reg .r15)]
  words := [(0, 1000, fL 656), (0, 600, fL 848), (0, 672, .reg .rax), (0, 864, .reg .rcx), (0, 48, .bin .shr .W64 (.reg .r11) (.lit 1))]
  fr := [(48, 56), (248, 272), (432, 440), (448, 464), (480, 496), (600, 608), (624, 640), (656, 680), (800, 816), (832, 848), (864, 872), (880, 896), (912, 928), (944, 960), (992, 1008), (1056, 1088), (1232, 1240), (1408, 1424), (1488, 1504), (1840, 1856), (1888, 1904)]
  more S := eltIs S swL 0 608 1216 && eltIs S swL 3 896 416 && karIs S swL [0, 1, 2] 1472 432 464 && karIs S swL [2] 928 240 1824 && karIs S swL [3, 4, 5] 1392 1056 1872 &&
    karIs S swL [5] 864 816 1040 && laneIs S .mm11 0 (· = .lit gSpillLo) && laneIs S .mm11 1 (· = .lit gSpillHi)

end

public section

theorem swRun : ∃ lv, run code jumpTargets [6363] 6060 (arS [] [] [] [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5]) = some lv ∧ lv.all (fun lf ↦ [toSW].any (·.ok lf)) = true := ranOk_get (by heavy_decide)

end

#guard_axioms swRun

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
