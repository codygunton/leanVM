module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Basis
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Basis
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Powers
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# The walks of `PowerField::new` (x86-64)

From `1661` to `2036`: the power `s^192`, its polynomial by the 24 tables (`oktp`), a walk for each bit of the long division (`okdv`), the copies to the field's place.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option Elab.async false

@[expose] public section

/-- The start of the loop for `s^192`. -/
def sqS : SState := withB [frAl, alignFact 1 16] (withV [] (vS [16, 4] [1, 2] [(.rsp, .ptr 0 16)] redW [] redA))
def toSq : To where
  stop := .at 1671
  regs := [(.rbx, .lit 1), (.rcx, .lit 0), (.rax, .lit 0), (.rdx, .lit 192)]
  more := nrm [] [(.mm0, [.lit 1]), (.mm6, tabS), (.mm7, [lS 48, lS 56]), (.mm8, [lS 80, lS 88]), (.mm9, [lS 176, lS 184])]

/-- The product by `s` in the loop for `s^192`. -/
def M3 : PM where
  i := 1671
  inR := [(.rbx, 0), (.rcx, 1), (.rax, 2)]
  inV := [(.mm0, 0, 1)]
  s0 := .mm7
  s1 := .mm8
  s2 := .mm9
  tab := .mm6
  xr := [.rsp, .rbp, .rdx, .r12, .r13, .r14, .r15]
  xv := []
  outs := [([], 1714)]
  outR := [(.rbx, 0), (.rcx, 1), (.rax, 2)]
  outV := [(.mm0, 0, 1)]

/-- The element in the variables from `0`, the point in those from `3`. -/
def sqV : List (RegMm × List Sym) := [(.mm0, [.var 0, .var 1]), (.mm6, tabS), (.mm7, [.var 3, .var 4]), (.mm8, [.var 5, xV 3 4]), (.mm9, [xV 3 5, xV 4 5])]
/-- The loop's end, `n` more rounds. -/
def sqD (n : Nat) : SState := withB [] (withV sqV (vS [] [] [(.rsp, .ptr 0 16), (.rdx, .lit (n + 1))] []))
def toSqD (n : Nat) : To where
  stop := .at (if n = 0 then 1716 else 1671)
  regs := same [.rbx, .rcx, .rax] ++ [(.rdx, .lit n)]
  more := nrm [] sqV

/-- The register of a limb, its byte `j`, three times it. -/
def tpR (j : Nat) : Sym := .reg (if j < 8 then .rbx else if j < 16 then .rcx else .rax)
def tpZ (j : Nat) : Sym :=
  if j % 8 = 0 then .un (.zext .W8) .W32 (tpR j)
  else if j % 8 = 1 then .un (.zext .W8) .W32 (.un (.bytes 1 1) .W64 (tpR j))
  else if j % 8 = 2 then .un (.zext .W8) .W32 (.bin .shr .W32 (.un .trunc .W32 (tpR j)) (.lit 16))
  else if j % 8 = 3 then .bin .shr .W32 (.un .trunc .W32 (tpR j)) (.lit 24)
  else if j % 8 = 7 then .bin .shr .W64 (tpR j) (.lit 56)
  else .un (.zext .W8) .W32 (.bin .shr .W64 (tpR j) (.lit (8 * (j % 8))))
def tpI (j : Nat) : Sym := .bin .add .W64 (tpZ j) (.bin .mul .W64 (tpZ j) (.lit 2))
def tpS : SState := withB (alignFactAt 0 11472 32 :: frAl :: (List.range 24).map fun j ↦ (tpI j, 766)) (withV [] (vS [147456] [1] [(.rsp, .ptr 0 16)] [⟨0, 112, 8, .ptr 1 0⟩] []))

/-- Word `t` of table `j`'s entry; the code's sums of them. -/
def tpL (t j : Nat) : Sym := .loadx 1 (6144 * j + 8 * t) (.bin .mul .W64 (tpI j) (.lit 8)) 8
def tp3 (t j : Nat) : Sym := xS (tpL t (j + 16)) (xS (tpL t (j + 8)) (tpL t j))
def tp12 (t j : Nat) : Sym := xS (xS (tp3 t (j + 4)) (tp3 t j)) (xS (tp3 t (j + 6)) (tp3 t (j + 2)))
def tpX (t : Nat) : Sym := xS (tp12 t 0) (tp12 t 1)
def toTp : To where
  stop := .at 1993
  regs := [(.rcx, .lit 385), (.rax, .lit 1), (.r15, lS 576), (.r13, lS 336)]
  words := ((List.range 3).map fun j ↦ (0, 5328 + 8 * j, .lit 0)) ++ (List.range 7).map fun j ↦ (0, 11472 + 8 * j, .lit (if j = 6 then 1 else 0))
  fr := [(5328, 5352), (11472, 11528)]
  more := nrm [(.r14, tpX 0), (.r12, tpX 1), (.rbx, tpX 2)] [(.mm0, [tpX 0, tpX 1])]

/-- The division at bit `b`. -/
def dvS (b : Nat) : SState := withB [] (withV [(.mm0, [.reg .r14, .reg .r12])] (vS [] [] [(.rsp, .ptr 0 16), (.rcx, .lit (b + 1)), (.rax, .lit 1)] []))
def dvC (b : Nat) : SBool := .not (.cmp .bit .W64 (lS (11472 + 8 * (b / 64))) (.lit (b % 64)))
def dvG (b : Nat) (C : Bool) : To where
  stop := .at (if b = 192 then 2016 else 1993)
  regs := same [.rbx, .r12, .r13, .r14, .r15] ++ [(.rcx, .lit b), (.rax, .lit 1)]
  conds := [(dvC b, C)]
  more := nrm [] [(.mm0, [.reg .r14, .reg .r12])]
/-- A word of the modulus to the left, one to the right. -/
def shL (r : Reg64) (b : Nat) : Sym := .bin .shl .W64 (.reg r) (.lit (b % 64))
def shR (r : Reg64) (b : Nat) : Sym := .bin .shr .W64 (.reg r) (.lit (256 - b % 64))
/-- The dividend's words that a step that subtracts writes. -/
def dvW (b : Nat) : List (Nat × Sym) :=
  let q := b / 64 - 3; let o := fun j ↦ 11472 + 8 * (q + j); let u := xS (.lit (2 ^ (b % 64))) (lS (o 3))
  if b % 64 = 0 then [(o 0, xS (.reg .r14) (lS (o 0))), (o 1, xS (.reg .r12) (lS (o 1))), (o 2, xS (lS (o 2)) (.reg .rbx)), (o 3, u)]
  else [(o 0, xS (shL .r14 b) (lS (o 0))), (o 1, xS (xS (shL .r12 b) (shR .r14 b)) (lS (o 1))), (o 2, xS (xS (shL .rbx b) (shR .r12 b)) (lS (o 2))), (o 3, xS (shR .rbx b) u)]
def dvT (b : Nat) : To := { dvG b false with
  words := (dvW b).map (fun p ↦ (0, p.1, p.2)) ++ if b < 384 then [(0, 5328 + 8 * (b / 64 - 3), .bin .or .W64 (lS (5328 + 8 * (b / 64 - 3))) (.lit (2 ^ (b % 64))))] else []
  fr := (11472 + 8 * (b / 64 - 3), 11504 + 8 * (b / 64 - 3)) :: if b < 384 then [(5328 + 8 * (b / 64 - 3), 5336 + 8 * (b / 64 - 3))] else [] }
def dvTs (b : Nat) : List To := [dvG b true, dvT b]

def toPe : To where
  stop := .call PolyEvalNew.entryLabel 2021
  rsp := 8
  regs := same [.rbx, .r12, .r13, .r14, .r15] ++ [(.rdi, .ptr 0 49872), (.rsi, .ptr 0 3024), (.rdx, .lit 24)]
def toField : To where
  stop := .at 2036
  regs := same [.r13, .r15]
  words := [(0, 1568, .lit 24), (0, 1576, lS 112), (0, 1584, .lit 24), (0, 1592, lS 49872), (0, 1600, lS 49880), (0, 1608, lS 49888), (0, 1616, .reg .r14), (0, 1624, .reg .r12), (0, 1632, .reg .rbx), (0, 1640, lS 5328), (0, 1648, lS 5336), (0, 1656, lS 5344)]
  fr := [(1568, 1664)]
def peS : SState := vS [] [] [(.rsp, .ptr 0 16)] []
def fldS : SState := withB [frAl] (withV [] (vS [] [] [(.rsp, .ptr 0 16)] []))

end

public section

sym_walk ksq := run Rows.layerCode jumpTargets [1671] 1661 sqS
sym_walk kM3 := run Rows.layerCode jumpTargets [1714] M3.head.i M3.head.S
sym_walk ktp := run Rows.layerCode jumpTargets [1993] 1716 tpS
sym_walk kpe := run Rows.layerCode jumpTargets [] 2016 peS
sym_walk kfld := run Rows.layerCode jumpTargets [2036] 2021 fldS

theorem oksq : ∃ lv, run Rows.layerCode jumpTargets [1671] 1661 sqS = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toSq].any (·.ok lf)) = true := ⟨_, ksq, by heavy_decide⟩
theorem oksqD : ((List.range 192).all fun n ↦ walkOk [1671, 1716] 1714 (sqD n) [] [toSqD n]) = true := by heavy_decide
theorem oktp : ∃ lv, run Rows.layerCode jumpTargets [1993] 1716 tpS = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toTp].any (·.ok lf)) = true := ⟨_, ktp, by heavy_decide⟩
theorem okdv : ((List.range 193).all fun n ↦ walkOk [1993, 2016] 1993 (dvS (192 + n)) [] (dvTs (192 + n))) = true := by heavy_decide
theorem okpe : ∃ lv, run Rows.layerCode jumpTargets [] 2016 peS = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toPe].any (·.ok lf)) = true := ⟨_, kpe, by heavy_decide⟩
theorem okfld : ∃ lv, run Rows.layerCode jumpTargets [2036] 2021 fldS = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toField].any (·.ok lf)) = true := ⟨_, kfld, by heavy_decide⟩

/-- The checks of the product. -/
theorem M3_ok [Kraken.Labels] : M3.Ok Rows.layerCode jumpTargets [1714] :=
  ⟨rfl, rfl, by decide, M3.head, _, [], .nil, kM3, by heavy_decide⟩

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.M3_ok
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.okdv
