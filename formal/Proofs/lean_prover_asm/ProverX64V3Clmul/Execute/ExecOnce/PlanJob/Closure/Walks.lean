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

Each walk's leaves, the substitutions of the edges to the next cuts (`σ…`) and their checks (`ok_…`), the calls' registers (`call_…`), the
writes (`mem_…`). The leaves that the proofs show dead (`back` not null, `slice_index_fail`, the capacity's overflow, the free's size `-49`)
have no check.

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

/-- What `next` writes in the frame with the first iterator: its return slot, the flag, the names' `Vec`, the iterator and the `FastMap`. -/
def clim1 : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 15, 16), (0, 48, 72), (0, 96, 200)]

/-- With the second iterator. -/
def clim2 : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 15, 16), (0, 48, 72), (0, 168, 272)]

/-- The return slot of a call. -/
def limR : List (Nat × Nat × Nat) := [(0, 0, 8)]

/-- The first iterator's words. -/
def limI : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 96, 168)]

/-- The slots' word. -/
def limS : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 80, 88)]

/-- The ids' pointer and length. -/
def limP : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 16, 32)]

/-- And the second iterator, and an id. -/
def limF : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 16, 32), (0, 200, 272), (6, 0, 4)]

/-- The ids' length and an id. -/
def limT : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 16, 32), (6, 0, 4)]

/-- A slot. -/
def limO : List (Nat × Nat × Nat) := [(0, 0, 8), (6, 0, 56)]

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

/-- The lists' end and pointer. -/
def σIter : List (Nat × Sym) := [(30, hiS), (31, .load 6 0 8)]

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
def σEnd1 : List (Nat × Sym) := [(44, .lit 0), (49, flagT)]

/-- To the task's end from phase two. -/
def σEnd2 : List (Nat × Sym) := [(49, flagT)]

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

/-- `cap + count + 1`. -/
def sumT : Sym := .bin .add .W64 (.var 44) (.var 50)
/-- `2 cap`. -/
def dblT : Sym := .bin .add .W64 (.var 44) (.var 44)
/-- Their maximum. -/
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

/-- Into the slot: its address, the names' length. -/
def σSlot : List (Nat × Sym) := [(48, slotS), (36, .load 0 216 8)]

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
sym_walk wSlot := run code jumpTargets cuts slot.i slot.S

/-! ## The walks' leaves at the next cut -/

public section

theorem ok_entry : edgeOk2 σTask0 entry task 6 wEnt.S1 lim0 = true := by decide +kernel
theorem ok_task : edgeOk2 σCaps task caps 6 wTask.S0 limR = true := by decide +kernel
theorem ok_caps : edgeOk2 σLists caps lists 6 wCaps.S0 lim0 = true := by decide +kernel
theorem ok_lists : edgeOk2 σIter lists iter 6 wLists.S1 limR = true := by decide +kernel
theorem ok_iter : callOk2 [] [(.rax, 34), (.rdx, 35)] [] iter next1 6 wIter.S0 limI clim1 [] = true := by decide +kernel
theorem ok_next1 : edgeOk2 σEnd1 next1 freed 6 wNext1.S0 lim0 = true ∧ callOk2 σEnd1 [] [] next1 freed 6 wNext1.S2 lim0 limR [] = true ∧
    edgeOk2 σHint1a next1 hint1 6 wNext1.S4 limS = true ∧ edgeOk2 σHint1b next1 hint1 6 wNext1.S5 limS = true := by decide +kernel
theorem ok_hint1 : callOk2 σMal [(.rax, 39)] [] hint1 mal 6 wHint1.S0 limR limR [] = true := by decide +kernel
theorem ok_mal : edgeOk2 [] mal first 6 wMal.S1 limR = true := by decide +kernel
theorem ok_first : edgeOk2 σFirst first loop 6 wFirst.S0 limF = true := by decide +kernel
theorem ok_loop : callOk2 [] [(.rax, 34), (.rdx, 35)] [] loop next2 6 wLoop.S0 limR clim2 [] = true := by decide +kernel
theorem ok_next2 : edgeOk2 σEnd2 next2 freed 6 wNext2.S0 lim0 = true ∧ callOk2 σEnd2 [] [] next2 freed 6 wNext2.S2 lim0 limR [] = true ∧
    edgeOk2 σStore next2 store 6 wNext2.S3 limR = true ∧ edgeOk2 σHint0 next2 hint2 6 wNext2.S5 limR = true ∧
    edgeOk2 σHint1 next2 hint2 6 wNext2.S6 limR = true := by decide +kernel
theorem ok_store : edgeOk2 σStored store loop 6 wStore.S0 limT = true := by decide +kernel
theorem ok_hint2 : edgeOk2 σGrow0 hint2 grow 6 wHint2.S1 limR = true ∧ edgeOk2 σGrow1 hint2 grow 6 wHint2.S3 limR = true := by decide +kernel
theorem ok_grow : callOk2 σRealloc [(.rax, 47)] [] grow grown 6 wGrow.S0 limR limR [] = true := by decide +kernel
theorem ok_grown : edgeOk2 σGrown grown store 6 wGrown.S0 limP = true := by decide +kernel
theorem ok_freed : edgeOk2 σSlot freed slot 6 wFreed.S0 limR = true := by decide +kernel
theorem ok_slot : edgeOk2 σNextTask slot task 6 wSlot.S0 limO = true := by decide +kernel
theorem ok_exit : exitOk frameSize entry.toCut wEnt.S0 (.var 16) lim0 = true ∧ exitOk frameSize slot.toCut wSlot.S1 (.var 16) limO = true := by
  decide +kernel

end

/-! ## The calls' registers, the writes -/

public section

theorem call_iter : wIter.S0.reg .rsp = some (.ptr 0 0) ∧ wIter.S0.reg .rdi = some (.ptr 0 96) := by decide +kernel
theorem call_loop : wLoop.S0.reg .rsp = some (.ptr 0 0) ∧ wLoop.S0.reg .rdi = some (.ptr 0 200) := by decide +kernel
theorem call_hint1 : wHint1.S0.reg .rsp = some (.ptr 0 0) ∧
    wHint1.S0.reg .rdi = some (.bin .add .W64 (.bin .mul .W64 cap1T (.lit 4)) (.lit 4)) := by decide +kernel
theorem call_grow : wGrow.S0.reg .rsp = some (.ptr 0 0) ∧ wGrow.S0.reg .rdi = some (.var 43) ∧
    wGrow.S0.reg .rsi = some (.bin .mul .W64 (.var 54) (.lit 4)) := by decide +kernel

/-- `24 mask` rounded down to 16. -/
@[expose] def alignT : Sym := .bin .and .W64 (.bin .add .W64 (.bin .mul .W64 (.load 0 176 8) (.lit 8))
  (.bin .mul .W64 (.bin .mul .W64 (.load 0 176 8) (.lit 8)) (.lit 2))) (.lit 18446744073709551600)

/-- The table's block. -/
@[expose] def blockT : Sym := .bin .add .W64 (.lit 18446744073709551584) (.bin .sub .W64 (.load 0 168 8) alignT)

theorem call_free : (wNext1.S2.reg .rsp = some (.ptr 0 0) ∧ wNext1.S2.reg .rdi = some blockT) ∧
    wNext2.S2.reg .rsp = some (.ptr 0 0) ∧ wNext2.S2.reg .rdi = some blockT := by decide +kernel

/-- The writes of an iterator at the frame's offset `o`, from the words `v`. -/
@[expose] def wordsAt (o : Nat) (v : List Sym) (m : List Write) : Bool :=
  (List.range v.length).all fun i ↦ (List.range 8).all fun l ↦ decide (findWrite 0 (o + 8 * i + l) m = v[i]?.map (·, l))

theorem mem_iter : wordsAt 96 [.ptr 0 168, .ptr 0 48, .ptr 0 15, .bin .add .W64 (.var 31) (.bin .shl .W64 (.bin .shl .W64 (.var 33) (.lit 10)) (.lit 5)),
    .bin .add .W64 (.var 31) (.bin .shl .W64 (.var 30) (.lit 5)), .lit 0] wIter.S0.mem = true ∧ wordsAt 152 [.lit 0] wIter.S0.mem = true := by
  decide +kernel

theorem mem_first : wordsAt 200 ((List.range 9).map fun i ↦ .load 0 (96 + 8 * i) 8) wFirst.S0.mem = true ∧
    ∀ l < 4, findWrite 6 (0 + l) wFirst.S0.mem = some (numS, l) := by
  decide +kernel

theorem mem_store : ∀ l < 4, findWrite 6 (0 + l) wStore.S0.mem = some (.un .trunc .W32 (.var 51), l) := by decide +kernel

theorem mem_end : (∀ S ∈ [wNext1.S0, wNext1.S2], wordsAt 200 [.load 0 48 8, .load 0 56 8, .load 0 64 8] S.mem = true ∧
      wordsAt 16 [.lit 4, .lit 0] S.mem = true) ∧ ∀ S ∈ [wNext2.S0, wNext2.S2],
    wordsAt 200 [.load 0 48 8, .load 0 56 8, .load 0 64 8] S.mem = true ∧ writesWithin S [(0, 0, 8), (0, 200, 224)] = true := by
  decide +kernel

theorem mem_slot : ∀ S ∈ [wSlot.S0, wSlot.S1], writesWithin S limO = true ∧ (∀ l < 8, findWrite 6 (0 + l) S.mem = some (.load 0 200 8, l) ∧
    findWrite 6 (8 + l) S.mem = some (.load 0 208 8, l) ∧ findWrite 6 (16 + l) S.mem = some (.var 36, l) ∧
    findWrite 6 (24 + l) S.mem = some (.var 44, l) ∧ findWrite 6 (32 + l) S.mem = some (.load 0 16 8, l) ∧
    findWrite 6 (40 + l) S.mem = some (.load 0 24 8, l)) ∧ ∀ l < 1, findWrite 6 (48 + l) S.mem = some (.un .trunc .W8 (.var 49), l) := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure
