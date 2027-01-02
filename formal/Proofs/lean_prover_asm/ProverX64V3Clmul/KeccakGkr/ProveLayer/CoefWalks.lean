module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Limb
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Limb
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# `prove_layer`: the walks of the product polynomial's coefficients (x86-64)

Directives `970` to `1093`: for each of the `47` coefficients, the sum over the `32` packs of the pack's weight and the pack's coefficient. The elements: `0`, `1` the factors, `2` the sum so far, `3` the first weight.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option Elab.async false

@[expose] public section

def xV (a b : Nat) : Sym := .bin .xor .W64 (.var a) (.var b)

/-- The reduction's table. -/
def tabS : List Sym := [.lit ProverAsm.Field.Lanes.tab0, .lit ProverAsm.Field.Lanes.tab1]

/-- The registers of the element whose limbs are the variables from `n` on, and the table. -/
def fxS (n : Nat) : List (RegMm × List Sym) := [(.mm0, [.var n, .var (n + 1)]), (.mm1, [.var (n + 2), xV n (n + 1)]), (.mm2, [xV n (n + 2), xV (n + 1) (n + 2)]), (.mm12, tabS)]

/-- The three words of an element of region `r`, from the variable `n` on. -/
def e3 (r n : Nat) : List Write := [⟨r, 0, 8, .var n⟩, ⟨r, 8, 8, .var (n + 1)⟩, ⟨r, 16, 8, .var (n + 2)⟩]

/-- The index of a coefficient, three times. -/
def i3 : Sym := .bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rcx) (.lit 2))

def cf0 : SState := withB [alignFact 2 16] (withV [] (vS [24, 16] [1, 2] [(.rsp, .ptr 0 16)] (⟨0, 616, 8, .var 1⟩ :: e3 1 100 ++ [⟨2, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨2, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩]) []
  [(.label ".LCPI228_3", 2, 0), (.reg .r14, 1, 0)]))
def toCf0 : To where
  stop := .at 983
  regs := same [.r14, .r15] ++ [(.rax, .bin .add .W64 (.lit 1144) (.var 1)), (.rcx, .lit 0)]
  more := nrm [] [(.mm0, [.var 100, .var 101]), (.mm1, [.var 102, xV 101 100]), (.mm2, [xV 102 100, xV 102 101]), (.mm12, tabS)]

/-- The registers that a coefficient keeps. -/
def cfR : List Reg64 := [.rax, .rcx, .r14, .r15]

/-- The first product, to the terms of its words. -/
def cf1 : SState := withB [] (withV (fxS 100) (vS [24] [1] [(.rsp, .ptr 0 16)] (⟨0, 616, 8, .var 1⟩ :: e3 1 103) [] [(.bin .add .W64 (.var 1) (.bin .mul .W64 i3 (.lit 8)), 1, 0)]))
def cf1o : List (Nat × RegMm) := [(200, .mm4), (202, .mm6), (204, .mm7)]
def cf1v : List (RegMm × List Sym) := (.mm3, [.var 103, .var 104]) :: (.mm5, [xV 105 103, xV 105 104]) :: fxS 100
def cf2 : SState := withB [] (withV ((.mm4, [.var 200, .var 201]) :: (.mm6, [.var 202, .var 203]) :: (.mm7, [.var 204, .var 205]) :: cf1v)
  (vS [24] [1] [(.rsp, .ptr 0 16), (.rdi, .var 105)] (e3 1 103) [] [(.bin .add .W64 (.reg .r10) (.bin .mul .W64 (.reg .rdx) (.lit 8)), 1, 0)]))
def cf2o : List (Nat × RegMm) := [(206, .mm3), (208, .mm5)]
def cf3 : SState := withB [] (withV ((.mm3, [.var 206, .var 207]) :: (.mm5, [.var 208, .var 209]) :: fxS 100) (vS [] [] [(.rsp, .ptr 0 16)] [] [] []))

/-- The next product: the factors in the regions `1` and `2`, the sum in `xmm3` and RSI. -/
def cf4 : SState := withB [] (withV ((.mm3, [.var 106, .var 107]) :: fxS 109) (vS [24, 24] [1, 2] [(.rsp, .ptr 0 16)] (e3 1 100 ++ e3 2 103) [] [(.bin .add .W64 (.reg .r14) (.reg .rdi), 1, 16), (.reg .r8, 2, 16)]))
def cf4o : List (Nat × RegMm) := [(200, .mm4), (202, .mm5), (204, .mm6)]
def cf5 : SState := withB [] (withV ((.mm3, [.var 106, .var 107]) :: (.mm4, [.var 200, .var 201]) :: (.mm5, [.var 202, .var 203]) :: (.mm6, [.var 204, .var 205]) :: fxS 109) (vS [] [] [(.rsp, .ptr 0 16), (.rsi, .var 108)] [] [] []))

/-- The store of coefficient `c`. -/
def cf6 (c : Nat) : SState := withB [] (withV ((.mm3, [.var 106, .var 107]) :: fxS 109) (vS [] [] [(.rsp, .ptr 0 16), (.rsi, .var 108), (.rcx, .lit c), (.rdx, .lit (3 * c))] [] [] []))
def toCf6 (c : Nat) : To where
  stop := .at (if c = 46 then 1093 else 983)
  regs := same [.r14, .r15] ++ [(.rax, .bin .add .W64 (.lit 24) (.reg .rax)), (.rcx, .lit (c + 1))]
  words := [(0, 11472 + 24 * c, .var 106), (0, 11480 + 24 * c, .var 107), (0, 11488 + 24 * c, .var 108)]
  fr := [(11472 + 24 * c, 11496 + 24 * c)]
  more := nrm [] (fxS 109)

end

public section

sym_walk kcf0 := run Rows.layerCode jumpTargets [983] 970 cf0
sym_walk kcf1 := run Rows.layerCode jumpTargets [996] 983 cf1
sym_walk kcf2 := run Rows.layerCode jumpTargets [1019] 996 cf2
sym_walk kcf3 := run Rows.layerCode jumpTargets [1030] 1019 cf3
sym_walk kcf4 := run Rows.layerCode jumpTargets [1061] 1030 cf4
sym_walk kcf5 := run Rows.layerCode jumpTargets [1030, 1087] 1061 cf5

/-- The terms of the words at `996`, `1019`, `1061`. -/
def T996 : Tab := tabOf [] cf1o kcf1.S0
def T1019 : Tab := tabOf T996 cf2o kcf2.S0
def T1061 : Tab := tabOf [] cf4o kcf4.S0

@[expose] def toCf1 : To where
  stop := .at 996
  regs := same cfR ++ [(.rdi, .var 105), (.r10, .var 1), (.rdx, i3)]
  more := pm cf1v [] cf1o T996 [] [] []
@[expose] def toCf2 : To where
  stop := .at 1019
  regs := same (.rdx :: cfR)
  more := pm (fxS 100) T996 cf2o T1019 [] [] [.rsi]
@[expose] def toCf3 : To where
  stop := .at 1030
  regs := same (.rsi :: .rdx :: cfR) ++ [(.rdi, .lit 40), (.r8, .reg .rax)]
  more := pm (fxS 100) T1019 [] [] [] [.mm3] []
@[expose] def toCf4 : To where
  stop := .at 1061
  regs := same (.rsi :: .rdi :: .r8 :: .rdx :: cfR)
  more := pm ((.mm3, [.var 106, .var 107]) :: fxS 109) [] cf4o T1061 [] [] []
@[expose] def toCf5 (j : Nat) (b : Bool) : To where
  stop := .at j
  regs := same (.rdx :: cfR) ++ [(.rdi, .bin .add .W64 (.lit 24) (.reg .rdi)), (.r8, .bin .add .W64 (.lit 1128) (.reg .r8))]
  conds := [(.not (.cmp .eq .W64 (.bin .add .W64 (.lit 24) (.reg .rdi)) (.lit 784)), b)]
  more := pm (fxS 109) T1061 [] [] [2] [.mm3] [.rsi]

theorem okcf0 : ∃ lv, run Rows.layerCode jumpTargets [983] 970 cf0 = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toCf0].any (·.ok lf)) = true := ⟨_, kcf0, by heavy_decide⟩
theorem okcf1 : ∃ lv, run Rows.layerCode jumpTargets [996] 983 cf1 = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toCf1].any (·.ok lf)) = true := ⟨_, kcf1, by heavy_decide⟩
theorem okcf2 : ∃ lv, run Rows.layerCode jumpTargets [1019] 996 cf2 = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toCf2].any (·.ok lf)) = true := ⟨_, kcf2, by heavy_decide⟩
theorem okcf3 : ∃ lv, run Rows.layerCode jumpTargets [1030] 1019 cf3 = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toCf3].any (·.ok lf)) = true := ⟨_, kcf3, by heavy_decide⟩
theorem okcf4 : ∃ lv, run Rows.layerCode jumpTargets [1061] 1030 cf4 = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toCf4].any (·.ok lf)) = true := ⟨_, kcf4, by heavy_decide⟩
theorem okcf5 : ∃ lv, run Rows.layerCode jumpTargets [1030, 1087] 1061 cf5 = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toCf5 1030 true, toCf5 1087 false].any (·.ok lf)) = true := ⟨_, kcf5, by heavy_decide⟩

theorem okcf6 : (List.range 47).all (fun c ↦ match run Rows.layerCode jumpTargets [983, 1093] 1087 (cf6 c) with
    | some lv => lv.all fun lf ↦ deadLf [] lf || [toCf6 c].any (·.ok lf)
    | none => false) = true := by decide +kernel

theorem okcf6' {c : Nat} (hc : c < 47) : ∃ lv, run Rows.layerCode jumpTargets [983, 1093] 1087 (cf6 c) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toCf6 c].any (·.ok lf)) = true := by
  have h := List.all_eq_true.mp okcf6 c (List.mem_range.mpr hc)
  split at h
  · next lv e => exact ⟨lv, e, h⟩
  · cases h

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
