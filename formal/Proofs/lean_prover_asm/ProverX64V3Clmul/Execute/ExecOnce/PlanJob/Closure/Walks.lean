module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Cuts
public meta import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanClosure0
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `Plan::new::{closure#0}` (x86-64): the walks from the cuts (`Closure.Cuts`)

Each walk's leaves, the substitutions of the edges to the next cuts (`σ…`) and their checks
(`ok_…`). The leaves the proofs discharge as dead (`back` not null, `slice_index_fail`, the
capacity overflow, the free's size `-49`) have no check.

The size hints: a hints' iterator's count `(end - cur) / 40` (`cntT`, the code's `>> 3` and
multiplication by `5⁻¹`), the first capacity `max (count, 3) + 1` (`cap1T`), the grown capacity
`max (cap + count + 1, 2 cap)` (`maxT`, at least `4`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.ExecutePlanClosure0 (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- The ranges a leaf writes: the frame. -/
def lim0 : List (Nat × Nat × Nat) := dirtyRs

/-- And a window's first `n` bytes. -/
def limW (n : Nat) : List (Nat × Nat × Nat) := dirtyRs ++ [(6, 0, n)]

/-- `next`'s objects in the frame with the first iterator: the flag, the names' `Vec`, the
iterator and the `FastMap`. -/
def clim1 : List (Nat × Nat × Nat) := [(0, 15, 16), (0, 48, 72), (0, 96, 200)]

/-- With the second iterator. -/
def clim2 : List (Nat × Nat × Nat) := [(0, 15, 16), (0, 48, 72), (0, 168, 272)]

/-! ### A task's start -/

/-- Into the task: the captures' address and its second word's, `stop`, `start`. -/
def σTask0 : List (Nat × Sym) :=
  [(22, .load 1 0 8), (23, .bin .add .W64 (.load 1 0 8) (.lit 8)), (32, .var Reg64.rdx.idx),
    (33, .var Reg64.rsi.idx)]

/-- The output's and the lists' `Vec`'s addresses. -/
def σCaps : List (Nat × Sym) := [(24, .load 6 0 8), (25, .load 7 0 8)]

/-- The lists' `Vec`, its words' addresses, the slots. -/
def σLists : List (Nat × Sym) :=
  [(28, .load 9 0 8), (29, .load 8 0 8), (26, .bin .add .W64 (.load 9 0 8) (.lit 8)),
    (27, .bin .add .W64 (.load 9 0 8) (.lit 16))]

/-! ### Phase one -/

/-- A hints' iterator's count from its cursor's word at frame offset `o`: `(end - cur) / 40`. -/
def cntT (o : Nat) : Sym :=
  .bin .mul .W64 (.bin .shr .W64 (.bin .sub .W64 (.load 0 (o + 8) 8) (.load 0 o 8)) (.lit 3)) inv5S

/-- The lists' end. -/
def σIter : List (Nat × Sym) := [(30, hiS)]

/-- Into the size hint, the front null. -/
def σHint1a : List (Nat × Sym) := [(52, .lit 0), (53, .lit 0)]

/-- Into the size hint, the front not null. -/
def σHint1b : List (Nat × Sym) := [(52, cntT 136), (53, .lit 0)]

/-- The size hint's lower bound. -/
def loT : Sym := .bin .add .W64 (.var 52) (.var 53)

/-- The first capacity less one: `max (lower bound, 3)`. -/
def cap1T : Sym := .ite (.cmp .ult .W64 loT (.lit 4)) (.lit 3) loT

/-- Into `malloc`. -/
def σMal : List (Nat × Sym) := [(40, cap1T), (41, .bin .add .W64 (.bin .mul .W64 cap1T (.lit 4)) (.lit 4))]

/-- The flag as the code reads it. -/
def flagT : Sym := .un (.zext .W8) .W32 (.load 0 15 1)

/-- To the task's end from phase one: no ids. -/
def σEnd1 : List (Nat × Sym) := [(44, .lit 0), (49, flagT), (48, slotS)]

/-- To the task's end from phase two. -/
def σEnd2 : List (Nat × Sym) := [(49, flagT), (48, slotS)]

/-- Into phase two. -/
def σFirst : List (Nat × Sym) := [(43, .ptr 6 0), (44, .bin .add .W64 (.var 40) (.lit 1)), (45, .lit 1)]

/-! ### Phase two -/

/-- Into the store. -/
def σStore : List (Nat × Sym) := [(46, storeS), (51, .var 35)]

/-- Past the store. -/
def σStored : List (Nat × Sym) := [(45, .bin .add .W64 (.var 45) (.lit 1))]

/-- The growth's lower bound plus one, the front null. -/
def σHint0 : List (Nat × Sym) := [(50, .lit 1)]

/-- The front not null. -/
def σHint1 : List (Nat × Sym) := [(50, .bin .add .W64 (cntT 240) (.lit 1))]

/-- `cap + count + 1`, `2 cap`, their maximum. -/
def sumT : Sym := .bin .add .W64 (.var 44) (.var 50)
def dblT : Sym := .bin .add .W64 (.var 44) (.var 44)
def maxT : Sym :=
  .ite (.and (.not (.cmp .ult .W64 sumT dblT)) (.not (.cmp .eq .W64 sumT dblT))) sumT dblT

/-- Past the capacity's check, the new capacity at least 5. -/
def σGrow0 : List (Nat × Sym) := [(54, maxT)]

/-- The new capacity `4`. -/
def σGrow1 : List (Nat × Sym) := [(54, .lit 4)]

/-- Into `realloc`: the new capacity and its bytes. -/
def σRealloc : List (Nat × Sym) := [(44, .var 54), (41, .bin .mul .W64 (.var 54) (.lit 4))]

/-- After `realloc`, into the store. -/
def σGrown : List (Nat × Sym) :=
  [(43, .var 47), (46, .bin .add .W64 (.var 47) (.bin .mul .W64 (.var 45) (.lit 4))), (51, numS)]

/-! ### The task's end -/

/-- The next task, the captures' second word's address. -/
def σNextTask : List (Nat × Sym) :=
  [(23, .bin .add .W64 (.var 22) (.lit 8)), (33, .bin .add .W64 (.var 33) (.lit 1))]

end

sym_walk wEnt := run code jumpTargets cuts entry.i entry.S
sym_walk wTask := run code jumpTargets cuts task.i task.S
sym_walk wCaps := run code jumpTargets cuts caps.i caps.S
sym_walk wLists := run code jumpTargets cuts lists.i lists.S
sym_walk wIter := run code jumpTargets cuts iter.i iter.S
sym_walk wNext1 := run code jumpTargets cuts next1.i next1.S
sym_walk wHint1 := run code jumpTargets cuts hint1.i hint1.S
sym_walk wMal := run code jumpTargets cuts mal.i mal.S
sym_walk wFirst := run code jumpTargets cuts first.i first.S
sym_walk wLoop := run code jumpTargets cuts loop.i loop.S
sym_walk wNext2 := run code jumpTargets cuts next2.i next2.S
sym_walk wStore := run code jumpTargets cuts store.i store.S
sym_walk wHint2 := run code jumpTargets cuts hint2.i hint2.S
sym_walk wGrow := run code jumpTargets cuts grow.i grow.S
sym_walk wGrown := run code jumpTargets cuts grown.i grown.S
sym_walk wFreed := run code jumpTargets cuts freed.i freed.S

/-! ## The walks' leaves at the next cut -/

public section

theorem ok_entry :
    edgeOk2 σTask0 entry task 6 wEnt.S1 lim0 = true ∧
    (entry.dirty ++ lim0).all (covered σTask0 [] entry task) = true := by
  decide +kernel

theorem ok_task :
    edgeOk2 σCaps task caps 8 wTask.S0 lim0 = true ∧
    (task.dirty ++ lim0).all (covered σCaps [] task caps) = true := by
  decide +kernel

theorem ok_caps :
    edgeOk2 σLists caps lists 6 wCaps.S0 lim0 = true ∧
    (caps.dirty ++ lim0).all (covered σLists [] caps lists) = true := by
  decide +kernel

theorem ok_lists :
    edgeOk2 σIter lists iter 6 wLists.S1 lim0 = true ∧
    (lists.dirty ++ lim0).all (covered σIter [] lists iter) = true := by
  decide +kernel

theorem ok_iter :
    callOk2 [] [(.rax, 34), (.rdx, 35)] [] iter next1 6 wIter.S0 lim0 clim1 [] = true ∧
    (iter.dirty ++ lim0 ++ clim1).all (covered [] (exOf [(.rax, 34), (.rdx, 35)] []) iter next1) =
      true := by
  decide +kernel

theorem ok_next1 :
    edgeOk2 σEnd1 next1 freed 6 wNext1.S0 lim0 = true ∧
    (next1.dirty ++ lim0).all (covered σEnd1 [] next1 freed) = true ∧
    callOk2 σEnd1 [] [] next1 freed 6 wNext1.S2 lim0 [] [] = true ∧
    (next1.dirty ++ lim0).all (covered σEnd1 [] next1 freed) = true ∧
    edgeOk2 σHint1a next1 hint1 6 wNext1.S4 lim0 = true ∧
    (next1.dirty ++ lim0).all (covered σHint1a [] next1 hint1) = true ∧
    edgeOk2 σHint1b next1 hint1 6 wNext1.S5 lim0 = true ∧
    (next1.dirty ++ lim0).all (covered σHint1b [] next1 hint1) = true := by
  decide +kernel

theorem ok_hint1 :
    callOk2 σMal [(.rax, 39)] [] hint1 mal 6 wHint1.S0 lim0 [] [] = true ∧
    (hint1.dirty ++ lim0).all (covered σMal (exOf [(.rax, 39)] []) hint1 mal) = true := by
  decide +kernel

theorem ok_mal :
    edgeOk2 [] mal first 6 wMal.S1 lim0 = true ∧
    (mal.dirty ++ lim0).all (covered [] [] mal first) = true := by
  decide +kernel

theorem ok_first :
    edgeOk2 σFirst first loop 6 wFirst.S0 (limW 4) = true ∧
    (first.dirty ++ lim0).all (covered σFirst [] first loop) = true := by
  decide +kernel

theorem ok_loop :
    callOk2 [] [(.rax, 34), (.rdx, 35)] [] loop next2 6 wLoop.S0 lim0 clim2 [] = true ∧
    (loop.dirty ++ lim0 ++ clim2).all (covered [] (exOf [(.rax, 34), (.rdx, 35)] []) loop next2) =
      true := by
  decide +kernel

theorem ok_next2 :
    edgeOk2 σEnd2 next2 freed 6 wNext2.S0 lim0 = true ∧
    (next2.dirty ++ lim0).all (covered σEnd2 [] next2 freed) = true ∧
    callOk2 σEnd2 [] [] next2 freed 6 wNext2.S2 lim0 [] [] = true ∧
    (next2.dirty ++ lim0).all (covered σEnd2 [] next2 freed) = true ∧
    edgeOk2 σStore next2 store 6 wNext2.S3 lim0 = true ∧
    (next2.dirty ++ lim0).all (covered σStore [] next2 store) = true ∧
    edgeOk2 σHint0 next2 hint2 6 wNext2.S5 lim0 = true ∧
    (next2.dirty ++ lim0).all (covered σHint0 [] next2 hint2) = true ∧
    edgeOk2 σHint1 next2 hint2 6 wNext2.S6 lim0 = true ∧
    (next2.dirty ++ lim0).all (covered σHint1 [] next2 hint2) = true := by
  decide +kernel

theorem ok_store :
    edgeOk2 σStored store loop 6 wStore.S0 (limW 4) = true ∧
    (store.dirty ++ lim0).all (covered σStored [] store loop) = true := by
  decide +kernel

theorem ok_hint2 :
    edgeOk2 σGrow0 hint2 grow 6 wHint2.S1 lim0 = true ∧
    (hint2.dirty ++ lim0).all (covered σGrow0 [] hint2 grow) = true ∧
    edgeOk2 σGrow1 hint2 grow 6 wHint2.S3 lim0 = true ∧
    (hint2.dirty ++ lim0).all (covered σGrow1 [] hint2 grow) = true := by
  decide +kernel

theorem ok_grow :
    callOk2 σRealloc [(.rax, 47)] [] grow grown 6 wGrow.S0 lim0 [] [] = true ∧
    (grow.dirty ++ lim0).all (covered σRealloc (exOf [(.rax, 47)] []) grow grown) = true := by
  decide +kernel

theorem ok_grown :
    edgeOk2 σGrown grown store 6 wGrown.S0 lim0 = true ∧
    (grown.dirty ++ lim0).all (covered σGrown [] grown store) = true := by
  decide +kernel

theorem ok_freed :
    edgeOk2 σNextTask freed task 6 wFreed.S0 (limW 56) = true ∧
    (dirtyRs ++ lim0).all (covered σNextTask [] freed task) = true := by
  decide +kernel

theorem ok_exit :
    exitOk frameSize entry.toCut wEnt.S0 (.var 16) lim0 = true ∧
    exitOk frameSize freed.toCut wFreed.S1 (.var 16) (limW 56) = true := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure
