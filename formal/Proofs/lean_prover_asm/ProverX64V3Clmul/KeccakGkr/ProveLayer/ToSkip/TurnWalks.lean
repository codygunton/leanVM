module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.HeadWalks
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.FieldWalks
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Basis
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Powers
public meta import ProverAsm.Model.KeccakGkr.Layer.Model
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# The walks of a skip round's three sums (x86-64)

From `2983` to the call of `bind` before `3195`, in round `i < 4`: one walk for each turn `b < 2 ^ (3 - i)` of the loop at `2997` (`oktt`), which adds the products of `eq`'s element `b` by three ternary sums.
The elements of a turn have the variables from `100` on: `eq`'s, the three sums', the three sums so far.

- `lims`, `Went.lims`: registers whose words are limbs of sums of products.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.FieldE (F192)
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Model.KeccakGkr.Layer (ternary)
open Round (It)

set_option Elab.async false

@[expose] public section

/-- The names of `n` elements' limbs: the variables from `100` on. -/
def atV (n : Nat) : List (Sym × List Nat) := (List.range (3 * n)).map fun j ↦ (.var (100 + j), [j])

/-- Two words of each register in `vs`, one of each in `rs`, are the given limbs. -/
def lims (at_ : List (Sym × List Nat)) (vs : List (RegMm × (List It × Nat) × List It × Nat)) (rs : List (Reg64 × List It × Nat)) (S : SState) : Bool :=
  vs.all (fun p ↦ match S.vreg p.1 with
    | some [a, b] => decide (p.2.1.2 < 3) && decide (p.2.2.2 < 3) && Round.isLimb at_ p.2.1.1 p.2.1.2 a && Round.isLimb at_ p.2.2.1 p.2.2.2 b
    | _ => false) && rs.all fun p ↦ match S.reg p.1 with
    | some a => decide (p.2.2 < 3) && Round.isLimb at_ p.2.1 p.2.2 a
    | none => false

/-- To the loop: `eq`'s table has `2 ^ (3 - i)` elements. -/
def thS (i : Nat) : SState := withB [] (withV [] (vS [] [] [(.rsp, .ptr 0 16)] [⟨0, 5344, 8, .lit (2 ^ (3 - i))⟩]))
def toTh (i : Nat) : To where
  stop := .at 2997
  regs := same [.rbx, .r15] ++ [(.rdx, lS 5336), (.rcx, .bin .add .W64 (lS 5336) (.lit (24 * 2 ^ (3 - i)))), (.rax, .lit 0), (.rsi, .lit 0)]
  words := [(0, 48, lS 5336)]
  fr := [(48, 56)]
  more := nrm [] [(.mm0, [.lit 0, .lit 0]), (.mm1, [.lit 0, .lit 0]), (.mm2, [.lit 0, .lit 0]), (.mm3, [.lit 0, .lit 0])]

/-- The turn `b` of round `i`: `eq` at region `1`, the ternary sums at region `2`, the reduction's table at region `3`. -/
def ttS (i b : Nat) : SState := withB [alignFact 3 16] (withV [(.mm0, [.var 118, .var 119]), (.mm1, [.var 112, .var 113]), (.mm2, [.var 115, .var 116]), (.mm3, [.var 120, .var 117])]
  (vS [24 * 2 ^ (3 - i), 24 * 3 ^ (4 - i), 16] [1, 2, 3] [(.rsp, .ptr 0 16), (.rsi, .lit b), (.rdx, .ptr 1 (24 * b)), (.rcx, .ptr 1 (24 * 2 ^ (3 - i))), (.rbx, .ptr 2 0), (.rax, .var 114)]
    ([⟨0, 328, 8, .lit (3 ^ (4 - i))⟩, ⟨3, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨3, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩] ++ (List.range 3).map (fun j ↦ ⟨1, 24 * b + 8 * j, 8, .var (100 + j)⟩) ++
      (List.range 9).map fun j ↦ ⟨2, 72 * ternary b + 8 * j, 8, .var (103 + j)⟩) [] [(.label ".LCPI228_3", 3, 0)]))
/-- The three sums after the turn. -/
def t0I : List It := [.m [0] [1], .s [4]]
def t1I : List It := [.m [0] [2], .s [5]]
def t2I : List It := [.m [0] [3], .s [6]]
def toTt (i b : Nat) : To where
  stop := .at (if b + 1 = 2 ^ (3 - i) then 3163 else 2997)
  regs := same [.r15] ++ [(.rbx, .ptr 2 0), (.rsi, .lit (b + 1)), (.rdx, .ptr 1 (24 * (b + 1))), (.rcx, .ptr 1 (24 * 2 ^ (3 - i)))]
  more := lims (atV 7) [(.mm1, (t0I, 0), t0I, 1), (.mm2, (t1I, 0), t1I, 1), (.mm3, (t2I, 2), t1I, 2), (.mm0, (t2I, 0), t2I, 1)] [(.rax, t0I, 2)]

/-- A word joined from its halves. -/
def joS (h : Sym) : Sym := .bin .or .W64 (.un .trunc .W32 h) (.bin .shl .W64 (.bin .shr .W64 h (.lit 32)) (.lit 32))
/-- From the loop's end to `bind`: the sums are the elements `4`, `5`, `6`. -/
def tzS : SState := withB [] (withV [(.mm0, [.var 118, .var 119]), (.mm1, [.var 112, .var 113]), (.mm2, [.var 115, .var 116]), (.mm3, [.var 120, .var 117])] (vS [] [] [(.rsp, .ptr 0 16), (.rax, .var 114)] []))
/-- The words of the three coefficients. -/
def tzW : List (Nat × Sym) := [(11472, .var 112), (11480, joS (.var 113)), (11488, .var 114), (11496, xS (xS (.var 115) (.var 112)) (.var 118)), (11504, xS (xS (.var 116) (.var 113)) (.var 119)),
  (11512, xS (xS (.var 114) (.var 120)) (.var 117)), (11520, .var 118), (11528, .var 119), (11536, .var 120)]
def toTz : To where
  stop := .at 3188
  regs := same [.rbx, .r15]
  words := tzW.map fun p ↦ (0, p.1, p.2)
  fr := [(11472, 11544)]
def toTc : To where
  stop := .call Layer.Bind.bindLabel 3195
  rsp := 8
  regs := same [.rbx, .r15] ++ [(.rdi, .ptr 0 49872), (.rsi, lS 608), (.rdx, .ptr 0 11472), (.rcx, .ptr 0 1904), (.r8, .ptr 0 1448)]

end

public section
sym_walk ktz := run Rows.layerCode jumpTargets [3188] 3163 tzS
sym_walk ktc := run Rows.layerCode jumpTargets [] 3188 peS

theorem okth : ((List.range 4).all fun i ↦ walkOk [2997] 2983 (thS i) [] [toTh i]) = true := by heavy_decide
theorem oktt : ((List.range 4).all fun i ↦ (List.range (2 ^ (3 - i))).all fun b ↦ walkOk [2997, 3163] 2997 (ttS i b) [] [toTt i b]) = true := by heavy_decide
theorem oktz : ∃ lv, run Rows.layerCode jumpTargets [3188] 3163 tzS = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toTz].any (·.ok lf)) = true := ⟨_, ktz, by heavy_decide⟩
theorem oktc : ∃ lv, run Rows.layerCode jumpTargets [] 3188 peS = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toTc].any (·.ok lf)) = true := ⟨_, ktc, by heavy_decide⟩
theorem call3194 : (3194, some Layer.Bind.bindLabel) ∈ callsIn Rows.layerCode 0 Rows.layerCode.length := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.oktt
