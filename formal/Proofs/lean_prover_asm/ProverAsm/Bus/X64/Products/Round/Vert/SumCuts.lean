module

public import ProverAsm.Bus.X64.Products.Round.Vert.ParCuts
public import ProverAsm.Bus.X64.Products.Kit.TaskWalk
public import ProverAsm.Bus.X64.Products.Facts

/-!
# The vertical fold on more threads: the dispatch and the sum over the slots, their code

| template | directive | from there |
|---|---|---|
| `enter` | 8007 | `IN_TASK` is set; one thread runs the trampoline, more go to the site |
| `ran` | 8130 | the claims ran: `IN_TASK` is cleared |
| `zeros` | 8133 | the sums start at zero |
| `skip`, `add` | 8184 | a slot that is empty, a slot that is not |
| `done` | 8344 | the slots are freed |
-/

namespace ProverAsm.Bus.X64.Products.Vert.ParW

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Bus.X64.Products.Kit
open ProverAsm.Bus.X64.Products.Build (staysB)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- Ghosts: 30 and 31 the counts of the threads, 24 the number of the tasks. Region 1 is `IN_TASK`, 2 `TOPOLOGY`. -/
def enter : Cut2 where
  i := 8007
  rs := [(17, frameSize), (18, 1), (19, 20)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 1 0), (.r14, .var 24)]
  words := [⟨2, 0, 8, .var 30⟩, ⟨2, 8, 8, .var 31⟩, ⟨2, 16, 4, .lit 0⟩]
  labels := [(topologyLabel, 2)]
  ro := [2]
  ret := 8130

/-- Region 1 is `IN_TASK`. -/
def ran : Cut2 where
  i := 8130
  rs := [(17, frameSize), (18, 1)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 72 (.ptr 1 0)]

def zeros : Cut2 where
  i := 8133
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 128 (.var 32), fw 160 (.var 30), fw 224 (.var 31)]

/-- Ghosts: 20 the slot's offset, 21 the end, 22 the slots, 23 the tag. Region 1: the slot. -/
def skip : Cut2 where
  i := 8184
  rs := [(17, frameSize), (18, 384)]
  regs := [(.rsp, .ptr 0 8), (.rcx, .var 20), (.rax, .var 21), (.r13, .var 22)]
  words := [⟨1, 0, 8, .lit 0⟩]
  aliases := [(.bin .add .W64 (.var 22) (.var 20), 1, 0)]
  ro := [1]

/-- As `skip`; 30 + `w` the slot's word `w`, 70 + `w` the sum's. -/
def add : Cut2 where
  i := 8184
  rs := [(17, frameSize), (18, 384)]
  regs := [(.rsp, .ptr 0 8), (.rcx, .var 20), (.rax, .var 21), (.r13, .var 22)]
  words := ((List.range 36).map fun w ↦ fw (msgO w) (.var (70 + w))) ++ ⟨1, 0, 8, .lit 1⟩ :: (List.range 36).map fun w ↦ ⟨1, 8 + 8 * w, 8, .var (30 + w)⟩
  aliases := [(.bin .add .W64 (.var 22) (.var 20), 1, 0)]
  ro := [1]
  bounds := frameBounds [(128, 16)]

/-- Region 1 is the GOT slot of `free`; ghosts: 22 the slots, 32 the number of the threads. -/
def done : Cut2 where
  i := 8344
  rs := [(17, frameSize), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 22)]
  words := [fw 96 (.var 32), ⟨1, 0, 8, .label "free"⟩]
  labels := [(gotLabel "free", 1)]
  ro := [1]
  ret := 8350

/-! ## What the walks give -/

def fewT : SBool := .or (.cmp .ult .W64 thr (.lit 1)) (.cmp .eq .W64 thr (.lit 1))

def wEnter : List Want :=
  let w : Want := { wrR := [(1, 0, 1)] }
  let two : SBool := .cmp .ult .W64 (.var 24) (.lit 2)
  [{ w with dead := true, conds := [(two, true)] }, { w with dead := true, conds := [(zero (.var 24), true)] },
    { w with call := true, stop := some (.call (trampoline 0) 8130), conds := [(fewT, true)], regs := [(.rdi, .ptr 0 ((1680 + 8 : Nat) : Int)), (.rsi, .lit 0), (.rdx, .var 24), (.rbp, .reg .rbp), (.r13, .reg .r13)] },
    { w with stop := some (.at 8018), conds := [(fewT, false)], regs := [(.r14, .var 24), (.rbp, .reg .rbp), (.r13, .reg .r13)] }]

def wRan : List Want := [{ stop := some (.at 8133), regs := [(.rbp, .reg .rbp), (.r13, .reg .r13)], wrR := [(1, 0, 1)] }]

/-- 384 times a count. -/
def x384 (v : Nat) : Sym := .bin .shl .W64 (.bin .add .W64 (.var v) (.bin .mul .W64 (.var v) (.lit 2))) (.lit 7)

def wZeros : List Want :=
  [{ dead := true, conds := [(.cmp .eq .W64 (.var 32) (.lit 0), true)] },
    { stop := some (.at 8184), regs := [(.rax, .bin .add .W64 (x384 31) (x384 30)), (.rcx, .lit 0), (.rbp, .reg .rbp), (.r13, .reg .r13)], wr := wrM, words := (List.range 36).map fun w ↦ (msgO w, .lit 0) }]

def nextO : Sym := .bin .add .W64 (.lit 384) (.var 20)

def wTurn (w : Want) : List Want :=
  let w : Want := { w with regs := [(.rcx, nextO), (.rax, .var 21), (.r13, .var 22), (.rbp, .reg .rbp)] }
  let c : SBool := .cmp .eq .W64 (.var 21) nextO
  [{ w with stop := some (.at 8344), conds := [(c, true)] }, { w with stop := some (.at 8184), conds := [(c, false)] }]

def wAdd : Want := { wr := (128, 144) :: wrM, words := (List.range 36).map fun w ↦ (msgO w, .bin .xor .W64 (.var (70 + w)) (.var (30 + w))) }

def wDone : List Want :=
  [{ dead := true, conds := [(.cmp .eq .W64 (.var 32) (.lit 0), true)] }, { call := true, stop := some (.call "free" 8350), regs := [(.rdi, .var 22), (.rbp, .reg .rbp)] }]

end

public section

theorem enter_ok : walkOk code jumpTargets [8018, 8130] enter wEnter = true ∧ setsByte code jumpTargets [8018, 8130] enter 1 = true := by decide +kernel
theorem ran_ok : walkOk code jumpTargets [8133] ran wRan = true ∧ setsByte code jumpTargets [8133] ran 0 = true := by decide +kernel
theorem zeros_ok : walkOk code jumpTargets [8184, 8307] zeros wZeros = true ∧ staysB wrV wZeros = true := by decide +kernel
theorem skip_ok : walkOk code jumpTargets [8184, 8344] skip (wTurn {}) = true ∧ staysB wrV (wTurn {}) = true := by decide +kernel
theorem add_ok : walkOk code jumpTargets [8184, 8344] add (wTurn wAdd) = true ∧ staysB wrV (wTurn wAdd) = true := by decide +kernel
theorem done_ok : walkOk code jumpTargets [8350] done wDone = true ∧ staysB wrV wDone = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Vert.ParW
