module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.FieldWalks
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.FieldWalks
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Basis
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Powers
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# The walks of the weights in the power basis (x86-64)

From `2253` to `2309`: one walk for each weight, its 24 lookups unrolled (`okpb`); from `2331` to `2425` the same for the groups' weights (`okgb`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer

set_option Elab.async false

@[expose] public section

/-- Byte `j` of the element at region `2`, three times it; word `t` of table `j`'s entry, and the sum of the first `n`. -/
def ebZ (j : Nat) : Sym := .un (.zext .W8) .W32 (.bin .shr .W64 (.load 2 (8 * (j / 8)) 8) (.lit (8 * (j % 8))))
def ebI (j : Nat) : Sym := .bin .add .W64 (ebZ j) (.bin .mul .W64 (ebZ j) (.lit 2))
def ebL (t j : Nat) : Sym := .loadx 1 (6144 * j + 8 * t) (.bin .mul .W64 (ebI j) (.lit 8)) 8
def ebS (t : Nat) : Nat → Sym
  | 0 => .lit 0
  | j + 1 => .bin .xor .W64 (ebS t j) (ebL t j)
def ebB : List (Sym × Nat) := (List.range 24).map fun j ↦ (ebI j, 766)
/-- The address of element `r` of the array at `p`. -/
def elA (p : Sym) (r : Reg64) : Sym := .bin .add .W64 p (.bin .mul .W64 (.bin .add .W64 (.reg r) (.bin .mul .W64 (.reg r) (.lit 2))) (.lit 8))

def toPa : To where
  stop := .at 2274
  regs := same [.r13, .r15] ++ [(.rsi, .lit 0), (.rax, .ptr 1 16), (.rcx, .lit 24), (.rdx, .lit 147456)]
  words := [(0, 360, .reg .rax)]
  fr := [(360, 368)]
def paS : SState := withB [] (withV [] (vS [147456] [1] [(.rsp, .ptr 0 16)] [⟨0, 1576, 8, .ptr 1 0⟩, ⟨0, 1584, 8, .lit 24⟩]))
/-- Weight `rsi`. -/
def pbS : SState := withB (frAl :: ebB) (withV [] (vS [147456, 24, 24] [1, 2] [(.rsp, .ptr 0 16), (.rax, .ptr 1 16), (.rcx, .lit 24), (.rdx, .lit 147456)] [⟨0, 360, 8, .var 0⟩, ⟨0, 1088, 8, .var 1⟩] [] [(elA (.var 0) .rsi, 3, 0), (elA (.var 1) .rsi, 2, 0)]))

def pbC : SBool := .cmp .eq .W64 (.bin .add .W64 (.reg .rsi) (.lit 1)) (.reg .r13)
/-- The next weight, or the end. -/
def toPb (C : Bool) : To where
  stop := .at (if C then 2309 else 2274)
  regs := same [.r13, .r15] ++ [(.rsi, .bin .add .W64 (.reg .rsi) (.lit 1)), (.rax, .ptr 1 16), (.rcx, .lit 24), (.rdx, .lit 147456)]
  words := (List.range 3).map fun t ↦ (3, 8 * t, ebS t 24)
  fr := [(11472, 11496)]
  hp := [(3, [(0, 24)])]
  conds := [(pbC, C)]

def toEq : To where
  stop := .call Field.MultilinearEqTable.entryLabel 2321
  rsp := 8
  regs := same [.r13] ++ [(.rdi, .ptr 0 49872), (.rsi, .reg .r15), (.rdx, .bin .add .W64 (lS 168) (.lit 18446744073709551612))]
  words := [(0, 2000, lS 1432), (0, 2008, lS 1440), (0, 2016, lS 1008)]
  fr := [(2000, 2024)]
def gaD : List (SBool × Bool) := [(.cmp .eq .W64 (.bin .and .W64 (lS 49888) (lS 49888)) (.lit 0), true)]
def toGa : To where
  stop := .call "malloc" 2329
  rsp := 8
  regs := [(.rbx, lS 49880), (.r12, lS 49888), (.rdi, .bin .add .W64 (.bin .mul .W64 (lS 49888) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (lS 49888) (.lit 8)) (.lit 2)))]
def toGi : To where
  stop := .at 2341
  regs := same [.rbx, .r12] ++ [(.r15, .reg .rax), (.rdx, .lit 0), (.rax, .ptr 1 16), (.rcx, .lit 147456)]
/-- Weight `rdx` of the groups. -/
def gbS : SState := withB (frAl :: ebB) (withV [] (vS [147456, 24, 24] [1, 2] [(.rsp, .ptr 0 16), (.rax, .ptr 1 16), (.rcx, .lit 147456)] [] [] [(elA (.reg .r15) .rdx, 3, 0), (elA (.reg .rbx) .rdx, 2, 0)]))
def gbC : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.reg .rdx) (.lit 1)) (.reg .r12))
def toGb (C : Bool) : To where
  stop := .at (if C then 2341 else 2376)
  regs := same [.rbx, .r12, .r15] ++ [(.rdx, .bin .add .W64 (.reg .rdx) (.lit 1)), (.rax, .ptr 1 16), (.rcx, .lit 147456)]
  words := (List.range 3).map fun t ↦ (3, 8 * t, ebS t 24)
  fr := [(11472, 11496)]
  hp := [(3, [(0, 24)])]
  conds := [(gbC, C)]
def gfD : List (SBool × Bool) := [(.cmp .eq .W64 (lS 49872) (.lit 0), true)]
def toGf : To where
  stop := .call "free" 2425
  rsp := 8
  regs := [(.rdi, .reg .rbx), (.r13, lS 336), (.r14, .ptr 0 49872)]
  words := [(0, 2448, .reg .r12), (0, 2456, .reg .r15), (0, 2464, .reg .r12)]
  fr := [(2448, 2472)]

end

public section
sym_walk kpa := run Rows.layerCode jumpTargets [2274, 10543] 2253 paS
sym_walk kpb := run Rows.layerCode jumpTargets [2274, 2309] 2274 pbS
sym_walk kprf := run Rows.layerCode jumpTargets [] 2253 rf51
sym_walk keq := run Rows.layerCode jumpTargets [] 2309 peS
sym_walk kga := run Rows.layerCode jumpTargets [2379] 2321 (libS "malloc")
sym_walk kgrf := run Rows.layerCode jumpTargets [] 2329 rf51
sym_walk kgi := run Rows.layerCode jumpTargets [2341, 10548] 2329 paS
sym_walk kgb := run Rows.layerCode jumpTargets [2341, 2376] 2341 gbS
sym_walk kgf := run Rows.layerCode jumpTargets [2425] 2376 (libS "free")

theorem okpa : ∃ lv, run Rows.layerCode jumpTargets [2274, 10543] 2253 paS = some lv ∧ lv.all (fun lf ↦ deadLf nullD lf || [toPa].any (·.ok lf)) = true := ⟨_, kpa, by heavy_decide⟩
theorem okpb : ∃ lv, run Rows.layerCode jumpTargets [2274, 2309] 2274 pbS = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toPb true, toPb false].any (·.ok lf)) = true := ⟨_, kpb, by heavy_decide⟩
theorem okprf : ∃ lv, run Rows.layerCode jumpTargets [] 2253 rf51 = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr 10546 8].any (·.ok lf)) = true := ⟨_, kprf, by heavy_decide⟩
theorem okeq : ∃ lv, run Rows.layerCode jumpTargets [] 2309 peS = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toEq].any (·.ok lf)) = true := ⟨_, keq, by heavy_decide⟩
theorem okga : ∃ lv, run Rows.layerCode jumpTargets [2379] 2321 (libS "malloc") = some lv ∧ lv.all (fun lf ↦ deadLf gaD lf || [toGa].any (·.ok lf)) = true := ⟨_, kga, by heavy_decide⟩
theorem okgrf : ∃ lv, run Rows.layerCode jumpTargets [] 2329 rf51 = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr 10551 8].any (·.ok lf)) = true := ⟨_, kgrf, by heavy_decide⟩
theorem okgi : ∃ lv, run Rows.layerCode jumpTargets [2341, 10548] 2329 paS = some lv ∧ lv.all (fun lf ↦ deadLf nullD lf || [toGi].any (·.ok lf)) = true := ⟨_, kgi, by heavy_decide⟩
theorem okgb : ∃ lv, run Rows.layerCode jumpTargets [2341, 2376] 2341 gbS = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toGb true, toGb false].any (·.ok lf)) = true := ⟨_, kgb, by heavy_decide⟩
theorem okgf : ∃ lv, run Rows.layerCode jumpTargets [2425] 2376 (libS "free") = some lv ∧ lv.all (fun lf ↦ deadLf gfD lf || [toGf].any (·.ok lf)) = true := ⟨_, kgf, by heavy_decide⟩
theorem call2252 : (2252, some "malloc@GOTPCREL") ∈ callsIn Rows.layerCode 0 Rows.layerCode.length := by decide +kernel
theorem call2320 : (2320, some Field.MultilinearEqTable.entryLabel) ∈ callsIn Rows.layerCode 0 Rows.layerCode.length := by decide +kernel
theorem call2328 : (2328, some "malloc@GOTPCREL") ∈ callsIn Rows.layerCode 0 Rows.layerCode.length := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.okgb
