module

public import ProverAsm.Bus.X64.Products.Round.Vert.SerCuts
public import ProverAsm.Bus.X64.Products.Two.ParCuts

/-!
# The vertical fold on more threads: the slots, their code

| template | directive | from there |
|---|---|---|
| `par` | 7685 | the block for a slot of 384 bytes for each thread is asked for |
| `given` | 7714 | `posix_memalign` returned |
| `zero4`, `zeroR`, `zero1` | 7971, 7982, 7989 | the tags of four slots, the rest, one slot |
| `job` | 7994 | the job's words are written, and `IN_TASK` is clear |
-/

namespace ProverAsm.Bus.X64.Products.Vert.ParW

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Bus.X64.Products.Kit
open ProverAsm.Bus.X64.Products.Build (staysB)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- Ghosts: 30 and 31 the counts of the threads. Region 1 is `TOPOLOGY`, 2 the GOT slot of `posix_memalign`. -/
def par : Cut2 where
  i := 7685
  rs := [(17, frameSize), (18, 20), (19, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := [⟨1, 0, 8, .var 30⟩, ⟨1, 8, 8, .var 31⟩, ⟨1, 16, 4, .lit 0⟩, ⟨2, 0, 8, .label "posix_memalign"⟩]
  labels := [(topologyLabel, 1), (gotLabel "posix_memalign", 2)]
  ro := [1, 2]
  ret := 7714

/-- Ghosts: 20 the block, 21 the answer, 32 the number of the threads. -/
def given : Cut2 where
  i := 7714
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 21), (.r12, .lit 128), (.r14, .var 22)]
  words := [fw 672 (.var 20), fw 128 (.var 32), fw 160 (.var 30), fw 224 (.var 31)]
  ret := 8952

/-- Ghosts: 20 the slots done, 21 the end, 22 the rest, 23 the block, 24 the number of the tasks. Region 1: four slots. -/
def zero4 : Cut2 where
  i := 7971
  rs := [(17, frameSize), (18, 1536)]
  regs := [(.rsp, .ptr 0 8), (.rsi, .ptr 1 0), (.rcx, .var 20), (.rdx, .var 21), (.rax, .var 22), (.r13, .var 23), (.r14, .var 24)]
  words := []

def zeroR : Cut2 where
  i := 7982
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rcx, .var 20), (.rax, .var 22), (.r13, .var 23), (.r14, .var 24)]
  words := []

/-- Ghosts: 20 the first slot of the rest, 21 the offset, 22 the bytes of the rest. Region 1: the slot. -/
def zero1 : Cut2 where
  i := 7989
  rs := [(17, frameSize), (18, 384)]
  regs := [(.rsp, .ptr 0 8), (.rcx, .var 20), (.rdx, .var 21), (.rax, .var 22), (.r13, .var 23), (.r14, .var 24)]
  words := []
  aliases := [(.bin .add .W64 (.var 20) (.var 21), 1, 0)]

/-- Region 1 is `IN_TASK`. -/
def job : Cut2 where
  i := 7994
  rs := [(17, frameSize), (18, 1)]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 23), (.r14, .var 24)]
  words := [fw 128 (.var 32), fw 72 (.ptr 1 0), ⟨1, 0, 1, .lit 0⟩]
  ro := [1]

/-! ## What the walks give -/

/-- The number of the threads, and the bytes of their slots. -/
def thr : Sym := .bin .add .W64 (.var 31) (.var 30)
@[inherit_doc thr] def sizeS : Sym := .bin .add .W64 (.bin .shl .W64 thr (.lit 7)) (.bin .mul .W64 (.bin .shl .W64 thr (.lit 7)) (.lit 2))

def manyC : SBool := .and (.not (.cmp .ult .W64 thr (.lit 24019198012642645))) (.not (.cmp .eq .W64 thr (.lit 24019198012642645)))

def wPar : List Want :=
  [{ dead := true, conds := [(manyC, true)] }, { dead := true, conds := [(zero sizeS, true)] },
    { call := true, stop := some (.call "posix_memalign" 7714), regs := [(.rbp, .reg .rbp), (.rdi, .ptr 0 ((672 + 8 : Nat) : Int)), (.rsi, .lit 128), (.rdx, sizeS), (.r12, .lit 128), (.r14, .reg .r14)]
      wr := [(128, 136), (160, 168), (224, 232), (672, 680), (2448, 2464)], words := [(672, .lit 0), (128, thr), (160, .var 30), (224, .var 31), (2448, .ptr 0 ((2128 + 8 : Nat) : Int))] }]

def errC : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.var 21) (.var 21)) (.lit 0))

/-- At least four threads. -/
def fourC : SBool := .not (.cmp .ult .W64 (.bin .sub .W64 (.bin .add .W64 (.var 30) (.var 31)) (.lit 1)) (.lit 3))

/-- The registers that the clearing of the tags leaves. -/
def slotR : List (Reg64 × Sym) := [(.rbp, .reg .rbp), (.r14, .var 24), (.r13, .var 23)]

def wGiven : List Want :=
  let e (c : SBool) : Want := { call := true, stop := some (.call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" 8952), conds := [(c, true)], regs := [(.rbp, .reg .rbp), (.rdi, .lit 128)], wr := [(96, 104)] }
  let w : Want := { wr := [(96, 104)], words := [(96, .var 32)], regs := [(.rbp, .reg .rbp), (.r13, .var 20), (.r14, .var 22)] }
  [e errC, e (zero (.var 20)), { dead := true, conds := [(.cmp .eq .W64 (.var 32) (.lit 0), true)] },
    { w with stop := some (.at 7971), conds := [(fourC, true), (errC, false), (zero (.var 20), false)], regs := [(.rax, .bin .and .W32 (.var 32) (.lit 3)), (.rcx, .lit 0), (.rdx, .bin .and .W64 (.var 32) (.lit 36028797018963964)), (.rsi, .var 20)] ++ w.regs },
    { w with stop := some (.at 7982), conds := [(fourC, false), (errC, false), (zero (.var 20), false)], regs := [(.rax, .bin .and .W32 (.var 32) (.lit 3)), (.rcx, .lit 0)] ++ w.regs }]

def nextS : Sym := .bin .add .W64 (.lit 4) (.var 20)

def wZero4 : List Want :=
  let w : Want := { wrR := [(1, 0, 8), (1, 384, 392), (1, 768, 776), (1, 1152, 1160)], wordsR := [(1, 0, .lit 0), (1, 384, .lit 0), (1, 768, .lit 0), (1, 1152, .lit 0)], regs := [(.rax, .var 22), (.rcx, nextS)] ++ slotR }
  let c : SBool := .not (.cmp .eq .W64 (.var 21) nextS)
  [{ w with stop := some (.at 7971), conds := [(c, true)], regs := [(.rdx, .var 21), (.rsi, .ptr 1 1536)] ++ w.regs }, { w with stop := some (.at 7994), conds := [(zero (.var 22), true), (c, false)] },
    { w with stop := some (.at 7982), conds := [(zero (.var 22), false), (c, false)] }]

def wZeroR : List Want :=
  let e : Sym := .bin .shl .W32 (.var 22) (.lit 7)
  [{ stop := some (.at 7989), regs := [(.rax, .bin .add .W64 e (.bin .mul .W64 e (.lit 2))), (.rcx, .bin .add .W64 (.var 23) (.bin .shl .W64 (.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 20) (.lit 2))) (.lit 7))), (.rdx, .lit 0)] ++ slotR }]

def wZero1 : List Want :=
  let w : Want := { wrR := [(1, 0, 8)], wordsR := [(1, 0, .lit 0)], regs := slotR }
  let n : Sym := .bin .add .W64 (.lit 384) (.var 21)
  let c : SBool := .not (.cmp .eq .W64 (.var 22) n)
  [{ w with stop := some (.at 7989), conds := [(c, true)], regs := [(.rax, .var 22), (.rcx, .var 20), (.rdx, n)] ++ w.regs }, { w with stop := some (.at 7994), conds := [(c, false)] }]

def wJob : List Want :=
  [{ stop := some (.at 8007), regs := (.rax, .ptr 1 0) :: slotR, wr := [(672, 696), (1680, 1696)]
     words := [(672, .var 23), (680, .lit 1), (688, .var 32), (1680, .ptr 0 ((672 + 8 : Nat) : Int)), (1688, .ptr 0 ((2448 + 8 : Nat) : Int))] }]

end

public section

theorem par_ok : walkOk code jumpTargets [7941, 8945] par wPar = true ∧ staysB wrV wPar = true := by decide +kernel
theorem given_ok : walkOk code jumpTargets [7971, 7982, 7994] given wGiven = true ∧ staysB wrV wGiven = true := by decide +kernel
theorem zero4_ok : walkOk code jumpTargets [7971, 7982, 7994] zero4 wZero4 = true ∧ staysB wrV wZero4 = true := by decide +kernel
theorem zeroR_ok : walkOk code jumpTargets [7989] zeroR wZeroR = true ∧ staysB wrV wZeroR = true := by decide +kernel
theorem zero1_ok : walkOk code jumpTargets [7989, 7994] zero1 wZero1 = true ∧ staysB wrV wZero1 = true := by decide +kernel
theorem job_ok : walkOk code jumpTargets [8007, 9234] job wJob = true ∧ staysB wrV wJob = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Vert.ParW
