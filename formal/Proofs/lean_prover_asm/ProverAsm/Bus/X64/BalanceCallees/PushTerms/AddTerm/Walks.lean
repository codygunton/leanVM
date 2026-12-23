module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm.Cuts
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafAddTerm

/-!
# `leaf::add_term`'s walks and their edges

Each cut's walk (`w<cut>`) and the checks of its leaves at the next cuts (`edgeOk2`, `callOk2`,
`exitOk`, `covered`), here because the leaves' states are this module's definitions.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafAddTerm

set_option Elab.async false

sym_walk wEntry := run code jumpTargets cuts entry.i entry.S
sym_walk wI := run code jumpTargets cuts li.i li.S
sym_walk wP := run code jumpTargets cuts lp.i lp.S
sym_walk wC := run code jumpTargets cuts lc.i lc.S
sym_walk wPush := run code jumpTargets cuts push.i push.S
sym_walk wGrown := run code jumpTargets cuts grown.i grown.S
sym_walk wSlot := run code jumpTargets cuts slot.i slot.S
sym_walk wFound := run code jumpTargets cuts found.i found.S
sym_walk wZl := run code jumpTargets cuts zl.i zl.S
sym_walk wZe := run code jumpTargets cuts ze.i ze.S

@[expose] public section

/-! ## The ghosts the edges give -/

/-- The `Vec`'s words, read at the entry. -/
def σVec : List (Nat × Sym) := [(18, .load 1 8 8), (19, .load 1 16 8), (20, .load 1 0 8)]

/-- To `push` from the entry: the `Vec`'s words and the coefficient's limbs. -/
def σEP : List (Nat × Sym) :=
  σVec ++ [(21, .load 2 24 8), (22, .load 2 32 8), (23, .load 2 40 8)]

/-- `48 · len`, as the entry forms it. -/
def r9S : Sym :=
  .bin .add .W64 (.bin .shl .W64 (.load 1 16 8) (.lit 4))
    (.bin .mul .W64 (.bin .shl .W64 (.load 1 16 8) (.lit 4)) (.lit 2))

/-- Into a loop: the coefficient's limbs, the first element, `48 · len`, the fields `fs`. -/
def σLoop (fs : List (Nat × Sym)) : List (Nat × Sym) :=
  σVec ++ [(21, .load 2 24 8), (22, .load 2 32 8), (23, .load 2 40 8), (26, .lit 0), (27, .lit 0),
    (28, .load 1 8 8), (29, r9S)] ++ fs

def σI : List (Nat × Sym) := σLoop []
def σP : List (Nat × Sym) := σLoop [(24, .load 2 8 8), (25, .load 2 16 8)]
def σC : List (Nat × Sym) := σLoop [(24, .load 2 8 8)]

/-- A loop's next element. -/
def σNext : List (Nat × Sym) :=
  [(26, .bin .add .W64 (.var 26) (.lit 1)), (27, .bin .add .W64 (.lit 48) (.var 27)),
    (28, .bin .add .W64 (.var 18) (.bin .add .W64 (.lit 48) (.var 27)))]

/-- The slot, from `push`. -/
def σSlot : List (Nat × Sym) := [(32, .bin .add .W64 (.var 18) (times48 (.var 19)))]

/-- The slot, from `grown`: the new buffer and capacity. -/
def σGrownSlot : List (Nat × Sym) :=
  [(18, .var 31), (20, .var 30), (32, .bin .add .W64 (.var 31) (times48 (.var 19)))]

/-- The last element, at `zl`. -/
def σLast : List (Nat × Sym) := [(33, lastA)]

/-! ## The leaves' checks -/

def frameLim : List (Nat × Nat × Nat) := [(0, 0, 32)]

theorem entry_push : edgeOk2 σEP entry push 3 wEntry.S0 frameLim = true := by decide +kernel
theorem entry_li : edgeOk2 σI entry li 3 wEntry.S4 frameLim = true := by decide +kernel
theorem entry_lp : edgeOk2 σP entry lp 3 wEntry.S2 frameLim = true := by decide +kernel
theorem entry_lc : edgeOk2 σC entry lc 3 wEntry.S1 frameLim = true := by decide +kernel
theorem entry_cov_push : (entry.dirty ++ frameLim).all (covered σEP [] entry push) = true := by
  decide +kernel
theorem entry_cov_li : (entry.dirty ++ frameLim).all (covered σI [] entry li) = true := by decide +kernel
theorem entry_cov_lp : (entry.dirty ++ frameLim).all (covered σP [] entry lp) = true := by decide +kernel
theorem entry_cov_lc : (entry.dirty ++ frameLim).all (covered σC [] entry lc) = true := by decide +kernel

theorem li_found : edgeOk2 [] li found 4 wI.S0 [] = true := by decide +kernel
theorem li_back : edgeOk2 σNext li li 3 wI.S1 [] = true := by decide +kernel
theorem li_push : edgeOk2 [] li push 3 wI.S1 [] = true := by decide +kernel
theorem lp_found : edgeOk2 [] lp found 4 wP.S1 [] = true := by decide +kernel
theorem lp_back : edgeOk2 σNext lp lp 3 wP.S0 [] = true := by decide +kernel
theorem lp_push : edgeOk2 [] lp push 3 wP.S0 [] = true := by decide +kernel
theorem lc_found : edgeOk2 [] lc found 4 wC.S1 [] = true := by decide +kernel
theorem lc_back : edgeOk2 σNext lc lc 3 wC.S0 [] = true := by decide +kernel
theorem lc_push : edgeOk2 [] lc push 3 wC.S0 [] = true := by decide +kernel
theorem li_cov_found : (li.dirty ++ []).all (covered [] [] li found) = true := by decide +kernel
theorem li_cov_back : (li.dirty ++ []).all (covered σNext [] li li) = true := by decide +kernel
theorem li_cov_push : (li.dirty ++ []).all (covered [] [] li push) = true := by decide +kernel
theorem lp_cov_found : (lp.dirty ++ []).all (covered [] [] lp found) = true := by decide +kernel
theorem lp_cov_back : (lp.dirty ++ []).all (covered σNext [] lp lp) = true := by decide +kernel
theorem lp_cov_push : (lp.dirty ++ []).all (covered [] [] lp push) = true := by decide +kernel
theorem lc_cov_found : (lc.dirty ++ []).all (covered [] [] lc found) = true := by decide +kernel
theorem lc_cov_back : (lc.dirty ++ []).all (covered σNext [] lc lc) = true := by decide +kernel
theorem lc_cov_push : (lc.dirty ++ []).all (covered [] [] lc push) = true := by decide +kernel
theorem push_cov_slot : (push.dirty ++ []).all (covered σSlot [] push slot) = true := by decide +kernel
theorem push_cov_grown :
    (push.dirty ++ [(0, 0, 8)] ++ [(1, 0, 16)]).all (covered [] (exOf [] [(1, 0, 30), (1, 8, 31)]) push grown) =
      true := by decide +kernel
theorem grown_cov_slot : (grown.dirty ++ []).all (covered σGrownSlot [] grown slot) = true := by decide +kernel
theorem found_cov_zl : (found.dirty ++ [(3, 24, 48)]).all (covered σLast [] found zl) = true := by decide +kernel
theorem found_cov_ze : (found.dirty ++ [(3, 24, 48)]).all (covered [] [] found ze) = true := by decide +kernel

theorem push_slot : edgeOk2 σSlot push slot 3 wPush.S1 [] = true := by decide +kernel
theorem push_grown :
    callOk2 [] [] [(1, 0, 30), (1, 8, 31)] push grown 3 wPush.S0 [(0, 0, 8)] [(1, 0, 16)] [] = true := by
  decide +kernel
theorem grown_slot : edgeOk2 σGrownSlot grown slot 3 wGrown.S0 [] = true := by decide +kernel
theorem found_zl : edgeOk2 σLast found zl 4 wFound.S1 [(3, 24, 48)] = true := by decide +kernel
theorem found_ze : edgeOk2 [] found ze 4 wFound.S1 [(3, 24, 48)] = true := by decide +kernel
theorem found_exit : exitOk 32 found.toCut wFound.S0 (.var 16) [(3, 24, 48)] = true := by decide +kernel
theorem slot_exit : exitOk 32 slot.toCut wSlot.S0 (.var 16) [(3, 0, 48), (1, 16, 24)] = true := by
  decide +kernel
theorem zl_exit : exitOk 32 zl.toCut wZl.S0 (.var 16) [(3, 0, 48), (1, 16, 24)] = true := by decide +kernel
theorem ze_exit : exitOk 32 ze.toCut wZe.S0 (.var 16) [(3, 0, 48), (1, 16, 24)] = true := by decide +kernel

/-! ## The exits' writes -/

/-- `found`'s return: the coefficient's limbs summed into element `j`'s (region 3). -/
theorem found_w :
    (∀ t < 8, findWrite 3 (24 + t) wFound.S0.mem = some (.bin .xor .W64 (.var 21) (.load 3 24 8), t)) ∧
      (∀ t < 8, findWrite 3 (32 + t) wFound.S0.mem = some (.bin .xor .W64 (.var 22) (.load 3 32 8), t)) ∧
      ∀ t < 8, findWrite 3 (40 + t) wFound.S0.mem = some (.bin .xor .W64 (.load 3 40 8) (.var 23), t) := by
  decide +kernel

/-- RSP and RDI at `grow_one`'s call. -/
theorem push_call_regs : wPush.S0.reg .rsp = some (.ptr 0 0) ∧ wPush.S0.reg .rdi = some (.ptr 1 0) := by
  decide +kernel

/-- `slot`'s return: the term copied (region 2 to 3), the length one more. -/
theorem slot_w : (∀ w < 6, ∀ t < 8, findWrite 3 (8 * w + t) wSlot.S0.mem = some (.load 2 (8 * w) 8, t)) ∧
    ∀ t < 8, findWrite 1 (16 + t) wSlot.S0.mem = some (.bin .add .W64 (.var 19) (.lit 1), t) := by
  decide +kernel

/-- `zl`'s return: the last element copied over element `j` (region 4 to 3), the length one less. -/
theorem zl_w : (∀ w < 6, ∀ t < 8, findWrite 3 (8 * w + t) wZl.S0.mem = some (.load 4 (8 * w) 8, t)) ∧
    ∀ t < 8, findWrite 1 (16 + t) wZl.S0.mem = some (.bin .sub .W64 (.var 19) (.lit 1), t) := by
  decide +kernel

/-- `ze`'s return: the length one less. -/
theorem ze_w : ∀ t < 8, findWrite 1 (16 + t) wZe.S0.mem = some (.bin .sub .W64 (.var 19) (.lit 1), t) := by
  decide +kernel

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm
