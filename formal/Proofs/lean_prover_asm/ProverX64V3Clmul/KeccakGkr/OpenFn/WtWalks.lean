module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.SlotTerms
public import ProverX64V3Clmul.KeccakGkr.OpenFn.SlotWalks
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.SlotTerms
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.SlotWalks
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
import ProverAsm.Heavy

/-!
# `open`: the walks of the slots' weights (x86-64)

Directives `2497` to `2748`: a new block gets, for each of the `4096` entries, `x * i + (y * γ) * (γ * b + c)`: `x`, `y` the two weights at the steps' point, `i`, `c`, `b` the entries of the inputs' weights and of the
instance's two tables.

The names, three limbs each: `0` to `2` are `x`, `y`, `γ`; `3`, `4`, `5` are `i`, `b`, `c`; `6` is `y * γ`, `7` is `γ * b + c`. The words `24`, `25` are the first limbs of `x * i`, and `26`, `27` its last coefficient, not reduced.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverX64V3Clmul.KeccakGkr.OpenOpen (jumpTargets)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Runtime (wroteAt)

set_option Elab.async false

@[expose] public section

/-! ## Symbolic words of the elements `x`, `y`, `γ` -/

def xrS (a b : Nat) : Sym := .bin .xor .W64 (.var a) (.var b)
def mlS (o : BinOp) (a b : Nat) : Sym := .bin o .W64 (.var a) (.var b)

/-- The vector registers that the loop keeps: the mixes of `x` and of `γ`, and the reduction's table. -/
def swV : List (RegMm × List Sym) := [(.mm2, [xrS 102 100, xrS 102 101]), (.mm3, [.var 102, xrS 101 100]), (.mm4, [.var 106, .var 107]), (.mm5, [xrS 108 106, xrS 108 107]), (.mm6, [.var 108, xrS 107 106]), (.mm8, tabS)]

/-- The words that the loop reads: mixes of `y`, and sums of products for `y * γ`. -/
def swM : List (Nat × Sym) := [(560, .bin .xor .W64 (mlS .clmul 105 108) (mlS .clmul 104 107)), (568, .bin .xor .W64 (mlS .clmulhi 105 108) (mlS .clmulhi 104 107)), (64, .var 105), (72, xrS 104 103), (480, mlS .clmul 103 106), (488, mlS .clmulhi 103 106),
  (32, xrS 105 103), (40, xrS 105 104), (80, .var 100), (88, .var 101)]

def swW : List Write := swM.map fun p ↦ ⟨0, p.1, 8, p.2⟩

/-- The register `r` has words of the terms `ts`. -/
def vT (r : RegMm) (ts : List (List Term)) (S : SState) : Bool := match S.vreg r with
  | some [a, b] => match ts with
    | [t, t'] => hasL t a && hasL t' b
    | _ => false
  | _ => false
def rT (r : Reg64) (t : List Term) (S : SState) : Bool := match S.reg r with
  | some s => hasL t s
  | none => false

/-! ## The start -/

def swA : SState := vS [] [] [(.rsp, .ptr 0 16)] [⟨0, 688, 8, .lit 4096⟩]
/-- To `__rust_alloc` of the weights. -/
def toSwA : To where
  stop := .call rustAllocLabel 2507
  rsp := 8
  regs := same [.rbx, .r13, .r15] ++ [(.rdi, .lit 98304), (.rsi, .lit 8), (.r12, .lit 4096)]

/-- An element in the frame, its first words at `a`, its last at `b`. -/
def e3f (a b n : Nat) : List Write := [fwV a n, fwV (a + 8) (n + 1), fwV b (n + 2)]
def swB : SState := withB [frAl, alignFact 1 16] (withV [] (vS [16] [1] [(.rsp, .ptr 0 16), (.r12, .lit 4096), (.r15, .lit 4096)]
  ([⟨1, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨1, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩, fwV 680 0] ++ e3f 80 184 100 ++ e3f 256 584 103 ++ e3f 752 768 106) [] [(.label ".LCPI227_0", 1, 0)]))
def toSwB : To where
  stop := .at 2560
  regs := same [.rax, .r13] ++ [(.rcx, .lit 16), (.rdi, .var 0), (.rsi, .lit 0), (.r12, .lit 4096), (.r15, .lit 4096)]
  words := (swM.take 8).map fun p ↦ (0, p.1, p.2)
  fr := [(32, 48), (64, 80), (480, 496), (560, 576)]
  more := fun S ↦ nrm [] swV S && rT .r8 (redT [1] [2] 2) S
/-- The block is not null. -/
def swBd : List (SBool × Bool) := [(.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0), true)]

/-! ## One entry -/

/-- `y * γ`; the inputs' entry is region `1`. -/
def swC : SState := withB [frAl] (withV swV (vS [24] [1] [(.rsp, .ptr 0 16), (.r12, .lit 4096), (.r15, .lit 4096)] (⟨0, 664, 8, .lit 4096⟩ :: swW ++ e3o 1 0 109) [] [(.bin .add .W64 (.reg .rdi) (.reg .rcx), 1, 16)]))
def toSwC : To where
  stop := .at 2584
  regs := same [.rax, .rcx, .rdi, .rsi, .r13, .r8] ++ [(.rbp, .lit 4096), (.r9, .var 111)]
  more := fun S ↦ nrm [] ((.mm11, [.var 109, .var 110]) :: swV) S && vT .mm12 [redT [1] [2] 0, redT [1] [2] 1] S
/-- No index is `4096`. -/
def swCd : List (SBool × Bool) := [(.cmp .eq .W64 (.lit 4096) (.reg .rsi), true)]

/-- `x * i` and `γ * b + c`; the instance's entries are the regions `1` and `2`. -/
def swD : SState := withB [frAl] (withV ((.mm12, [.var 118, .var 119]) :: (.mm11, [.var 109, .var 110]) :: swV) (vS [24, 24] [1, 2] [(.rsp, .ptr 0 16), (.r9, .var 111)] (swW ++ e3o 1 0 112 ++ e3o 2 0 115 ++ [fwV 144 1, fwV 56 2]) []
  [(.bin .add .W64 (.var 1) (.reg .rcx), 1, 16), (.bin .add .W64 (.var 2) (.reg .rcx), 2, 16)]))
def toSwD : To where
  stop := .at 2659
  regs := same [.rax, .rcx, .rdi, .rsi, .r13, .r8, .rbp]
  more := fun S ↦ nrm [] ((.mm12, [.var 118, .var 119]) :: swV) S && vT .mm0 [limT [2] [4] [5] 0, limT [2] [4] [5] 1] S && rT .r11 (limT [2] [4] [5] 2) S && vT .mm11 [redT [0] [3] 0, redT [0] [3] 1] S &&
    vT .mm10 [coefT false [0] [3] 2, coefT true [0] [3] 2] S

/-- The terms of the new entry's limb `k`. -/
def swT (k : Nat) : List Term := redT [6] [7] k ++ if k < 2 then [(0, .v (24 + k))] else rdT 13

/-- The leaf wrote the new entry in region `1`. -/
def swOut (S : SState) : Bool := (List.range 3).all fun k ↦ match S.mem.find? (fun w ↦ decide (w.r = 1 ∧ w.off = 8 * k)) with
  | some w => decide (8 * k + 8 ≤ szOf S 1) && wroteAt 1 (8 * k) 8 w.v S.mem && hasL (swT k) w.v
  | none => false

/-- The product and the sum; the new entry is region `1`. -/
def swE : SState := withB [frAl] (withV ((.mm12, [.var 118, .var 119]) :: (.mm0, [.var 121, .var 122]) :: (.mm11, [.var 124, .var 125]) :: (.mm10, [.var 126, .var 127]) :: swV)
  (vS [24] [] [(.rsp, .ptr 0 16), (.rbp, .lit 4096), (.r11, .var 123), (.r8, .var 120), (.r13, .lit 4096)] [⟨0, 408, 8, .lit 4096⟩, fwV 376 0, fwV 24 1] [] [(.bin .add .W64 (.reg .rax) (.reg .rcx), 1, 16)]))
def sw1 : Sym := .bin .add .W64 (.reg .rsi) (.lit 1)
def toSwE : To where
  stop := .at 2560
  regs := same [.rax, .rdi] ++ [(.rcx, .bin .add .W64 (.lit 24) (.reg .rcx)), (.rsi, sw1), (.r13, .lit 4096), (.r12, .lit 4096), (.r15, .lit 4096), (.r8, .var 120)]
  hp := [(1, [(0, 24)])]
  conds := [(.not (.cmp .eq .W64 (.lit 4096) sw1), true)]
  more := fun S ↦ nrm [] swV S && swOut S
/-- The last entry: on to the rounds, whose point is empty. -/
def toSwF : To where
  stop := .at 2748
  regs := same [.rax] ++ [(.rcx, .lit 4096), (.r12, .lit 4096), (.r13, .lit 4096), (.r14, .var 1)]
  words := [(0, 104, .lit 0), (0, 112, .lit 8), (0, 120, .lit 0), (0, 408, .bin .add .W64 (.var 0) (.lit 8))]
  fr := [(104, 128), (408, 416)]
  hp := [(1, [(0, 24)])]
  conds := [(.not (.cmp .eq .W64 (.lit 4096) sw1), false)]
  more := swOut

end

public section

sym_walk kswB := run openCode jumpTargets [2560, 3791] 2507 swB
sym_walk kswC := run openCode jumpTargets [2584, 3763, 3766] 2560 swC
sym_walk kswD := run openCode jumpTargets [2659] 2584 swD
sym_walk kswE := run openCode jumpTargets [2560, 2748] 2659 swE

theorem okswA : walkOk [2736] 2497 swA [] [toSwA] = true := by decide +kernel
theorem okswErr : walkOk [] 2507 (vS [] [] ((.rsp, .ptr 0 16) :: (.rax, .lit 0) :: []) []) [] [toErr 3795 8] = true := by decide +kernel
theorem okswB : ∃ lv, run openCode jumpTargets [2560, 3791] 2507 swB = some lv ∧ lv.all (fun lf ↦ deadLf swBd lf || [toSwB].any (·.ok lf)) = true := ⟨_, kswB, by heavy_decide⟩
theorem okswC : ∃ lv, run openCode jumpTargets [2584, 3763, 3766] 2560 swC = some lv ∧ lv.all (fun lf ↦ deadLf swCd lf || [toSwC].any (·.ok lf)) = true := ⟨_, kswC, by heavy_decide⟩
theorem okswD : ∃ lv, run openCode jumpTargets [2659] 2584 swD = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toSwD].any (·.ok lf)) = true := ⟨_, kswD, by heavy_decide⟩
theorem okswE : ∃ lv, run openCode jumpTargets [2560, 2748] 2659 swE = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toSwE, toSwF].any (·.ok lf)) = true := ⟨_, kswE, by heavy_decide⟩
theorem call2506 : (2506, some rustAllocLabel) ∈ callsIn openCode 0 openCode.length := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.OpenFn
