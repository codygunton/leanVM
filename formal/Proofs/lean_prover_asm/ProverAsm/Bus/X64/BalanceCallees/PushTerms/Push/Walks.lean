module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push.Cuts
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push.Mul
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafPushTerms

/-!
# `leaf::push_terms`' walks and their edges

Each cut's walk (`w<cut>`) and the checks of its leaves at the next cuts (`edgeOk2`, `callOk2`, `exitOk`,
`covered`), and the words the leaves write (`*_w`), here because the leaves' states are this module's
definitions.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafPushTerms

set_option Elab.async false

sym_walk wEntry := run code jumpTargets cuts entry.i entry.S
sym_walk wConst := run code jumpTargets cuts aConst.i aConst.S
sym_walk wIndex := run code jumpTargets cuts aIndex.i aIndex.S
sym_walk wScaled := run code jumpTargets cuts aScaled.i aScaled.S
sym_walk wProd := run code jumpTargets cuts aProd.i aProd.S
sym_walk wCol := run code jumpTargets cuts aCol.i aCol.S
sym_walk wPub := run code jumpTargets cuts aPub.i aPub.S
sym_walk wSum := run code jumpTargets cuts aSum.i aSum.S
sym_walk wDone := run code jumpTargets cuts done.i done.S
sym_walk wHead := run code jumpTargets cuts sumHead.i sumHead.S
sym_walk wNext := run code jumpTargets cuts sumNext.i sumNext.S

@[expose] public section

/-! ## The ghosts the edges give -/

/-- Into the `Sum` loop: the bytes of the children (`32 len`) and the first child. -/
def σSH : List (Nat × Sym) := [(20, .bin .shl .W64 (.load 4 24 8) (.lit 5)), (21, .load 4 16 8)]

/-- After a child: the next one. -/
def σHN : List (Nat × Sym) := [(21, .bin .add .W64 (.var 21) (.lit 32))]

/-- Back to the head: the bytes left, 32 fewer. -/
def σNH : List (Nat × Sym) := [(20, .bin .add .W64 (.lit 18446744073709551584) (.var 20))]

/-- The frame below the return address. -/
def frameLim : List (Nat × Nat × Nat) := [(0, 0, 112)]

/-! ## The leaves' checks -/

theorem entry_const : edgeOk2 [] entry aConst 4 wEntry.S0 frameLim = true := by decide +kernel
theorem entry_col : edgeOk2 [] entry aCol 4 wEntry.S0 frameLim = true := by decide +kernel
theorem entry_scaled : edgeOk2 [] entry aScaled 4 wEntry.S0 frameLim = true := by decide +kernel
theorem entry_prod : edgeOk2 [] entry aProd 4 wEntry.S0 frameLim = true := by decide +kernel
theorem entry_index : edgeOk2 [] entry aIndex 4 wEntry.S0 frameLim = true := by decide +kernel
theorem entry_pub : edgeOk2 [] entry aPub 4 wEntry.S0 frameLim = true := by decide +kernel
theorem entry_sum : edgeOk2 [] entry aSum 4 wEntry.S0 frameLim = true := by decide +kernel
/-- The arms. -/
def arms : List Cut2 := [aConst, aCol, aScaled, aProd, aIndex, aPub, aSum]

theorem entry_cov : arms.all (fun A => (entry.dirty ++ frameLim).all (covered [] [] entry A)) = true := by
  decide +kernel

theorem index_done : callOk2 [] [] [] aIndex done 2 wIndex.S0 frameLim [] [] = true := by decide +kernel
theorem col_done : callOk2 [] [] [] aCol done 2 wCol.S0 frameLim [] [] = true := by decide +kernel
theorem pub_done : callOk2 [] [] [] aPub done 2 wPub.S0 frameLim [] [] = true := by decide +kernel
theorem scaled_done : callOk2 [] [] [] aScaled done 2 wScaled.S0 frameLim [] [] = true := by decide +kernel
theorem prod_done : callOk2 [] [] [] aProd done 2 wProd.S0 frameLim [] [] = true := by decide +kernel
theorem arm_cov_call : [aCol, aScaled, aProd, aIndex, aPub].all
    (fun A => (A.dirty ++ frameLim ++ []).all (covered [] (exOf [] []) A done)) = true := by
  decide +kernel

theorem const_done : edgeOk2 [] aConst done 2 wConst.S0 (frameLim ++ [(2, 0, 24)]) = true := by decide +kernel
theorem const_cov : (aConst.dirty ++ (frameLim ++ [(2, 0, 24)])).all (covered [] [] aConst done) = true := by
  decide +kernel

theorem sum_done : edgeOk2 [] aSum done 2 wSum.S0 [] = true := by decide +kernel
theorem sum_head : edgeOk2 σSH aSum sumHead 3 wSum.S1 [] = true := by decide +kernel
theorem sum_cov_done : (aSum.dirty ++ []).all (covered [] [] aSum done) = true := by decide +kernel
theorem sum_cov_head : (aSum.dirty ++ []).all (covered σSH [] aSum sumHead) = true := by decide +kernel

theorem head_next : callOk2 σHN [] [] sumHead sumNext 3 wHead.S0 [(0, 0, 8)] [(2, 0, 24)] [] = true := by
  decide +kernel
theorem head_cov : (sumHead.dirty ++ [(0, 0, 8)] ++ [(2, 0, 24)]).all (covered σHN (exOf [] []) sumHead sumNext) =
    true := by decide +kernel

theorem next_head : edgeOk2 σNH sumNext sumHead 3 wNext.S0 [] = true := by decide +kernel
theorem next_done : edgeOk2 [] sumNext done 2 wNext.S0 [] = true := by decide +kernel
theorem next_cov_head : (sumNext.dirty ++ []).all (covered σNH [] sumNext sumHead) = true := by decide +kernel
theorem next_cov_done : (sumNext.dirty ++ []).all (covered [] [] sumNext done) = true := by decide +kernel

theorem done_exit : exitOk 112 done.toCut wDone.S0 (.var 16) [] = true := by decide +kernel

/-! ## The leaves' words and registers -/

/-- `w`'s limb `l`. -/
def wl (l : Nat) : Sym := .load 1 (8 * l) 8

/-- The words of a term at the call to `add_term`: its tag, fields and coefficient's limbs `f`. -/
abbrev TermW (S : SState) (tag : Nat) (fs : List (Nat × Sym)) (f : Nat → Sym) : Prop :=
  (∀ t < 8, findWrite 0 (16 + t) S.mem = some (.lit tag, t)) ∧
  (∀ q ∈ fs, ∀ t < 8, findWrite 0 (q.1 + t) S.mem = some (q.2, t)) ∧
  ∀ l < 3, ∀ t < 8, findWrite 0 (40 + 8 * l + t) S.mem = some (f l, t)

theorem index_w : TermW wIndex.S0 2 [] wl := by decide +kernel
theorem col_w : TermW wCol.S0 0 [(24, .load 4 8 8)] wl := by decide +kernel
theorem pub_w : TermW wPub.S0 0 [(24, .bin .add .W64 (.load 4 8 8) (.var Reg64.rdx.idx))] wl := by decide +kernel
theorem scaled_w : TermW wScaled.S0 0 [(24, .load 4 8 8)]
    (fun l => if l = 2 then limbS (wl 2) (.load 4 16 8) else limbV (wl 0) (wl 1) (.load 4 16 8) l (wl l)) := by
  decide +kernel
theorem prod_w : TermW wProd.S0 1 [(24, .load 4 8 8), (32, .load 4 16 8)]
    (fun l => if l = 2 then limbS (wl 2) (.load 4 24 8) else limbV (wl 0) (wl 1) (.load 4 24 8) l (wl l)) := by
  decide +kernel

/-- `Const`'s writes: the constant's limbs plus `w · v`. -/
theorem const_w : ∀ l < 3, ∀ t < 8, findWrite 2 (8 * l + t) wConst.S0.mem =
    some (if l = 2 then limbSk (wl 2) (.load 4 8 8) (.load 2 16 8)
      else limbVk (wl 0) (wl 1) (.load 4 8 8) l (wl l) (.load 2 (8 * l) 8), t) := by
  decide +kernel

/-- RSP and RDI, RSI at the calls to `add_term`. -/
abbrev CallRegs (S : SState) : Prop :=
  S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (.var Reg64.rcx.idx) ∧ S.reg .rsi = some (.ptr 0 16)

theorem index_regs : CallRegs wIndex.S0 := by decide +kernel
theorem col_regs : CallRegs wCol.S0 := by decide +kernel
theorem pub_regs : CallRegs wPub.S0 := by decide +kernel
theorem scaled_regs : CallRegs wScaled.S0 := by decide +kernel
theorem prod_regs : CallRegs wProd.S0 := by decide +kernel

/-- The registers at the recursive call. -/
theorem head_regs : wHead.S0.reg .rsp = some (.ptr 0 0) ∧ wHead.S0.reg .rdi = some (.var 21) ∧
    wHead.S0.reg .rsi = some (.ptr 1 0) ∧ wHead.S0.reg .rdx = some (.var Reg64.rdx.idx) ∧
    wHead.S0.reg .rcx = some (.var Reg64.rcx.idx) ∧ wHead.S0.reg .r8 = some (.ptr 2 0) := by
  decide +kernel

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push
