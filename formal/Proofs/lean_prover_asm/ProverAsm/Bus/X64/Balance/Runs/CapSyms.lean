module

public import ProverAsm.Bus.X64.Balance.Runs.LevelSyms
import ProverAsm.Heavy

/-!
# The captures of the leaves' job in `leaf::prove_balance` (directives 2431 to 2457): the walk

`capA`, `capB`: the templates of its start and of its end. `cap_walk`: its one leaf.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Contract.Bus.Rows
open ProverAsm.Whir.Rec.Kit

@[expose] public section

/-- The ghosts `18 + 3 k + l`: the address of the buffer of level `k` of side `l`; `27`: R12. -/
def capA : Cut2 := levTmpl 2431 [(.r12, .var 27)] ((List.range 3).flatMap fun k ↦ (List.range 3).map fun l ↦ Whir.Rec.Kit.fw (levOff k + 24 * l + 8) (.var (18 + (3 * k + l)))) 0

/-- Word `i` of the table: most are put together of their two halves. -/
def capV (i : Nat) : Sym := if i ∈ [18, 23, 26] then .var i else .bin .or .W64 (.un .trunc .W32 (.var i)) (.bin .shl .W64 (.bin .shr .W64 (.var i) (.lit 32)) (.lit 32))

/-- The start of the dispatch. -/
def capB : Cut2 := levTmpl 2457 [(.r12, .var 27)] (((List.range 3).flatMap fun k ↦ (List.range 3).map fun l ↦ Whir.Rec.Kit.fw (1136 + 24 * k + 8 * l) (capV (18 + (3 * k + l)))) ++
  [Whir.Rec.Kit.fw 2080 (.ptr 0 (272 + 8 : Nat)), Whir.Rec.Kit.fw 272 (.ptr 0 (848 + 8 : Nat)), Whir.Rec.Kit.fw 280 (.ptr 0 (816 + 8 : Nat)), Whir.Rec.Kit.fw 288 (.ptr 0 (872 + 8 : Nat)), Whir.Rec.Kit.fw 296 (.ptr 0 (1136 + 8 : Nat))]) 0

def capLim : List (Nat × Nat × Nat) := [(0, 1144, 1216), (0, 280, 312), (0, 2088, 2096)]

/-- The one leaf. -/
def capLf (lf : Leaf) : Bool := edgeTo capA capB 28 lf && lf.S.reg .rsp == some (.ptr 0 8) && writesWithin lf.S capLim

end

public section

theorem cap_walk : (match run balanceCode [] [2457] capA.i capA.S with | some lv => lv.all capLf | none => false) = true := by decide +kernel

theorem capV_eval [Kraken.Labels] {env : Env} {i : Nat} : (capV i).eval env = env.vars i := by
  have key : ∀ x : BitVec 64, BinOp.apply .or .W64 (UnOp.apply .trunc .W32 x) (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 x (BitVec.ofNat 64 32)) (BitVec.ofNat 64 32)) = x := fun x ↦ by
    have h1 : UnOp.apply .trunc .W32 x = (x.setWidth 32).setWidth 64 := by simp [UnOp.apply, ext, low, Width.bits]
    have h2 : ∀ y : BitVec 64, BinOp.apply .shr .W64 y (BitVec.ofNat 64 32) = y >>> 32 := fun y ↦ by simp [BinOp.apply, ext, low, Width.bits, shiftCount, shiftMask]
    have h3 : ∀ y : BitVec 64, BinOp.apply .shl .W64 y (BitVec.ofNat 64 32) = y <<< 32 := fun y ↦ by simp [BinOp.apply, ext, low, Width.bits, shiftCount, shiftMask]
    have h4 : ∀ y z : BitVec 64, BinOp.apply .or .W64 y z = y ||| z := fun y z ↦ by simp [BinOp.apply, ext, low, Width.bits]
    rw [h1, h2, h3, h4]
    refine BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h : i < 32
    · simp [h, hi]
    · simp [h, hi, show 32 + (i - 32) = i by omega]
  unfold capV
  split
  · simp only [Sym.eval]
  · simp only [Sym.eval]
    exact key _

end

end ProverAsm.Bus.X64.Balance.CutState
