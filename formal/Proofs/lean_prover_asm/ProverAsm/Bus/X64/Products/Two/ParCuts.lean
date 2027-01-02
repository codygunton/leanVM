module

public import ProverAsm.Bus.X64.Products.Two.LoopCuts
import ProverAsm.Heavy

/-!
# What the walks of the parallel path give

The leaves of the cuts of `LoopCuts` from `par` on, and the checks of their walks. `IN_TASK` is set and cleared by `enter` and `ran`: these two are for walks that do not keep that byte, so their `Want`s are not for `Path.walk`.
-/

namespace ProverAsm.Bus.X64.Products.Two.LoopW

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)
open ProverAsm.Bus.X64.Products.Split.SpC (both)

set_option Elab.async false

@[expose] public section

/-- RBP, RBX and R12 to R14 stay. -/
def five : List (Reg64 × Sym) := three ++ [(.rbx, .reg .rbx), (.r12, .reg .r12)]

/-- The number of the threads, and 128 of it. -/
def thr : Sym := .bin .add .W64 (.var 30) (.var 31)
@[inherit_doc thr] def thr7 : Sym := .bin .shl .W64 thr (.lit 7)

/-- `a > b`, as the code tests it, as the low byte of a word. -/
def over (a : Sym) (b : Nat) : Sym := .bin .merge .W8 (.lit b) (.ite (.and (.not (.cmp .ult .W64 a (.lit b))) (.not (.cmp .eq .W64 a (.lit b)))) (.lit 1) (.lit 0))

/-- The size overflows. -/
def ovfC : SBool := .not (.cmp .eq .W8 (.bin .or .W8 (over thr7 9223372036854775680) (over thr 144115188075855871)) (.lit 0))

def wPar : List Want :=
  [{ dead := true, stop := some (.at 8753), conds := [(ovfC, true)] }, { dead := true, stop := some (.at 3457), conds := [(zeroS thr7, true), (ovfC, false)] },
    { call := true, stop := some (.call "posix_memalign" 3267), regs := [(.rdi, .ptr 0 ((1472 + 8 : Nat) : Int)), (.rsi, .lit 128), (.rdx, thr7), (.rbx, .var 31), (.r14, thr), (.r12, .reg .r12)] ++ both
      wr := [(128, 136), (1472, 1480), (2128, 2144)], words := [(128, .var 30), (2128, .ptr 0 ((1728 + 8 : Nat) : Int)), (1472, .lit 0)] }]

/-- `posix_memalign` gave an error. -/
def errC : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.var 21) (.var 21)) (.lit 0))

/-- The quotient and the rest of the count by four. -/
def quotS : Sym := .bin .and .W64 (.var 32) (.lit 144115188075855868)
@[inherit_doc quotS] def restS : Sym := .bin .and .W32 (.un .trunc .W32 (.var 32)) (.lit 3)

/-- At least four threads. -/
def fourC : SBool := .not (.cmp .ult .W64 (.bin .sub .W64 (.bin .add .W64 (.var 31) (.var 30)) (.lit 1)) (.lit 3))

def wGiven : List Want :=
  let e (c : SBool) : Want := { call := true, stop := some (.call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" 8757), conds := [(c, true)], regs := (.rdi, .lit 128) :: both, wr := [(96, 104)] }
  let w : Want := { wr := [(96, 104)], words := [(96, .var 32)], regs := [(.r8, .var 20), (.rbx, .var 31), (.r14, .var 32), (.r12, .reg .r12)] ++ both }
  [e errC, e (zeroS (.var 20)), { dead := true, stop := some (.at 3512), conds := [(zeroS (.var 32), true)] },
    { w with stop := some (.at 3491), conds := [(fourC, true), (errC, false), (zeroS (.var 20), false)], regs := [(.rax, restS), (.rcx, .lit 0), (.rdx, quotS), (.rsi, .bin .add .W64 (.var 20) (.lit 384))] ++ w.regs },
    { w with stop := some (.at 3503), conds := [(fourC, false), (errC, false), (zeroS (.var 20), false)], regs := [(.rax, restS), (.rcx, .lit 0)] ++ w.regs }]

/-- The next slot after this turn. -/
def nextS : Sym := .bin .add .W64 (.lit 4) (.var 20)

def wZero4 : List Want :=
  let w : Want := { wrR := [(1, 0, 8), (1, 128, 136), (1, 256, 264), (1, 384, 392)], wordsR := [(1, 0, .lit 0), (1, 128, .lit 0), (1, 256, .lit 0), (1, 384, .lit 0)], regs := [(.r8, .var 23), (.rax, .var 22), (.rcx, nextS)] ++ five }
  let c : SBool := .not (.cmp .eq .W64 (.var 21) nextS)
  [{ w with stop := some (.at 3491), conds := [(c, true)], regs := [(.rdx, .var 21), (.rsi, .ptr 1 896)] ++ w.regs }, { w with stop := some (.at 3512), conds := [(zeroS (.var 22), true), (c, false)] },
    { w with stop := some (.at 3503), conds := [(zeroS (.var 22), false), (c, false)] }]

def wZeroR : List Want :=
  [{ stop := some (.at 3508), regs := [(.rax, .bin .shl .W32 (.var 22) (.lit 7)), (.rcx, .bin .add .W64 (.var 23) (.bin .shl .W64 (.var 20) (.lit 7))), (.rdx, .lit 0), (.r8, .var 23)] ++ five }]

def wZero1 : List Want :=
  let w : Want := { wrR := [(1, 0, 8)], wordsR := [(1, 0, .lit 0)], regs := (.r8, .var 23) :: five }
  let n : Sym := .bin .sub .W64 (.var 21) (.lit 18446744073709551488)
  let c : SBool := .not (.cmp .eq .W64 (.var 22) n)
  [{ w with stop := some (.at 3508), conds := [(c, true)], regs := [(.rax, .var 22), (.rcx, .var 20), (.rdx, n)] ++ w.regs }, { w with stop := some (.at 3512), conds := [(c, false)] }]

def wJob : List Want :=
  [{ stop := some (.at 3524), regs := [(.rax, .ptr 1 0), (.r14, .var 32), (.rbx, .reg .rbx), (.r12, .reg .r12)] ++ both, wr := [(224, 232), (992, 1008), (1472, 1496)]
     words := [(224, .var 23), (992, .ptr 0 ((1472 + 8 : Nat) : Int)), (1000, .ptr 0 ((2128 + 8 : Nat) : Int)), (1472, .var 23), (1480, .lit 1), (1488, .var 32)] }]

def wEnter : List Want :=
  let w : Want := { wrR := [(1, 0, 1)] }
  let one : SBool := .or (.cmp .ult .W64 (.bin .add .W64 (.var 31) (.var 30)) (.lit 1)) (.cmp .eq .W64 (.bin .add .W64 (.var 31) (.var 30)) (.lit 1))
  let two : SBool := .cmp .ult .W64 (.var 33) (.lit 2)
  [{ w with dead := true, conds := [(two, true)] }, { w with dead := true, conds := [(zeroS (.var 33), true)] },
    { w with
      call := true, stop := some (.call (trampoline 3) 3651), conds := [(one, true)], regs := [(.rdi, .ptr 0 ((992 + 8 : Nat) : Int)), (.rsi, .lit 0), (.rdx, .var 33), (.r12, .var 33), (.rbx, .reg .rbx)] ++ three },
    { w with stop := some (.at 3535), conds := [(one, false)], regs := [(.r12, .var 33), (.rbx, .reg .rbx)] ++ three }]

/-- Word `i` of the sum so far: a register, or the word at 160 (`i = 4`) or 128 (`i = 9`). -/
def accRegs : List (Nat × Reg64) := [(0, .rbx), (1, .r10), (2, .rdi), (3, .r15), (5, .r11), (6, .r9), (7, .r14), (8, .rdx), (10, .r8), (11, .rsi)]

def wRan : List Want :=
  [{ dead := true, conds := [(zeroS (.var 32), true)] },
    { stop := some (.at 3679), regs := [(.rcx, .bin .add .W64 (.bin .shl .W64 (.var 31) (.lit 7)) (.bin .shl .W64 (.var 30) (.lit 7))), (.r12, .lit 0)] ++ both ++ accRegs.map fun x ↦ (x.2, .lit 0)
      wr := [(128, 136), (160, 168)], words := [(128, .lit 0), (160, .lit 0)], wrR := [(1, 0, 1)] }]

/-- The word `v` as the code joins it from its halves. -/
def joinW (v : Sym) : Sym := .bin .or .W64 (.un .trunc .W32 v) (.bin .shl .W64 (.bin .shr .W64 v (.lit 32)) (.lit 32))

/-- The next turn's word `i` of the sum. -/
def sumS (i : Nat) : Sym := .bin .xor .W64 (if i ∈ [5, 6, 8, 9] then .var (22 + i) else joinW (.var (22 + i))) (.var (34 + i))

def wSum : List Want :=
  let n : Sym := .bin .sub .W64 (.var 20) (.lit 18446744073709551488)
  let last : SBool := .cmp .eq .W64 (.var 21) n
  let none' : SBool := .not (.cmp .eq .W64 (.var 46) (.lit 1))
  let w (i : Nat) (l : Bool) : Want := { stop := some (.at i), conds := [(last, l), (none', true)], regs := (.r12, n) :: (.rcx, .var 21) :: both ++ accRegs.map fun x ↦ (x.2, .var (34 + x.1)) }
  let v (i : Nat) (l : Bool) : Want :=
    { stop := some (.at i), conds := [(last, l), (none', false)], regs := (.r12, n) :: (.rcx, .var 21) :: both ++ accRegs.map fun x ↦ (x.2, sumS x.1), wr := [(128, 136), (160, 168)], words := [(160, sumS 4), (128, sumS 9)] }
  [w 3747 true, w 3679 false, v 3747 true, v 3679 false]

def wGather : List Want :=
  [{ dead := true, stop := some (.at 3192), conds := [(.cmp .eq .W64 (.var 20) (.lit 0), true)] },
    { call := true, stop := some (.call "free" 3776), regs := (.rdi, .var 47) :: both, wr := [(1088, 1184)], words := accV fun i ↦ .var (34 + i) }]

end

public section

theorem par_ok : walkOk code jumpTargets [3457, 4891, 8753] par wPar = true ∧ stays wr wPar = true := by decide +kernel

theorem given_ok : walkOk code jumpTargets [3491, 3503, 3512] given wGiven = true ∧ stays wr wGiven = true := by decide +kernel

theorem zero4_ok : walkOk code jumpTargets [3491, 3503, 3512] zero4 wZero4 = true ∧ stays wr wZero4 = true := by decide +kernel

theorem zeroR_ok : walkOk code jumpTargets [3508] zeroR wZeroR = true ∧ stays wr wZeroR = true := by decide +kernel

theorem zero1_ok : walkOk code jumpTargets [3508, 3512] zero1 wZero1 = true ∧ stays wr wZero1 = true := by decide +kernel

theorem job_ok : walkOk code jumpTargets [3524] job wJob = true ∧ stays wr wJob = true := by decide +kernel

theorem enter_ok : walkOk code jumpTargets [3535, 3651, 4898] enter wEnter = true := by decide +kernel

theorem ran_ok : walkOk code jumpTargets [3679, 3734] ran wRan = true := by decide +kernel

theorem sum_ok : walkOk code jumpTargets [3679, 3747] sum wSum = true ∧ stays wr wSum = true := by decide +kernel

theorem gather_ok : walkOk code jumpTargets [3192] gather wGather = true ∧ stays wr wGather = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Two.LoopW
