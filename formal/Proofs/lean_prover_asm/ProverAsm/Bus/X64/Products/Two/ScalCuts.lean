module

public import ProverAsm.Bus.X64.Products.Two.LoopCuts

/-!
# The first message of a tree of less than 1024 rows, by rows: the code up to the odd last row

| template | directive | from there |
|---|---|---|
| `start t` | 3271 | the call of `coarsen` |
| `topo` | 3283 | the division of the full pairs by 16 times the threads, in 32 or 64 bits |
| `quot` | 3298, 3344 | the rows of a window |
| `pairs` | 3365 | the division for the number of the windows |
| `count` | 3373, 3418 | the window's environment, and the loop over the windows, unless there is none |
| `win`, `winRet` | 3438, 3444 | a turn of the loop |

From 16384 scalars on the code dispatches the windows (3377 to 4093); that needs more than 1023 rows.
-/

namespace ProverAsm.Bus.X64.Products.Two.ScalW

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit
open ProverAsm.Bus.X64.Products.Two.LoopW
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **The scalar path** of the tree `t`. Ghosts: 20 the number of the stored scalars, 21 and 22 the runs of ones. -/
def start (t : Nat) : Cut2 where
  i := 3271
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rcx, .ptr 0 ((1808 + 104 * t + 8 : Nat) : Int))]
  words := [fw (1808 + 104 * t + 16) (.var 20), fw (1808 + 104 * t + 80) (.var 21), fw (1808 + 104 * t + 88) (.var 22)]
  ret := 3283

/-- **The runs are coarsened**: region 1 is `TOPOLOGY`. Ghosts: 20 the scalars, 21 the full pairs. -/
def topo : Cut2 where
  i := 3283
  rs := [(17, frameSize), (18, 20)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 20), (.r15, .var 21)]
  words := topoR 1
  labels := [(ProverAsm.Runtime.topologyLabel, 1)]
  ro := [1]
  ret := 9174

/-- **The full pairs are divided** by 16 times the threads: ghost 22 is the quotient, 23 the remainder. -/
def quot (i : Nat) : Cut2 where
  i := i
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 20), (.r15, .var 21), (.rax, .var 22), (.rdx, .var 23)]
  words := []

/-- **The rows of a window** are ghost 24. -/
def pairs : Cut2 where
  i := 3365
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 20), (.r15, .var 21), (.r12, .var 24)]
  words := []

/-- The words of the window's environment: the addresses of the rows of a window, of the full pairs, of the coarsened runs, of the `SplitEq` and of the tree's state's address. -/
def envS : List Sym := [.ptr 0 656, .ptr 0 1424, .ptr 0 1000, .ptr 0 1224, .ptr 0 2320]

/-- **The number of the windows is there**: ghost 22; 24 is the rows of a window, 25 the pairs and a window less one. -/
def count (i : Nat) : Cut2 where
  i := i
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 20), (.rax, .var 22), (.r12, .var 24), (.rcx, .var 25)]
  words := [fw 1728 (.ptr 0 656), fw 1736 (.ptr 0 1424), fw 1744 (.ptr 0 1000), fw 1752 (.ptr 0 1224), fw 1760 (.ptr 0 2320)]
  bounds := frameBounds [(1088, 32), (1120, 32), (1152, 32), (2336, 32)]

/-- **The head of the loop over the windows**: ghost 20 is the window. -/
def win : Cut2 where
  i := 3438
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.r15, .var 20)]
  words := []
  ret := 3444

/-- **The window's message is at 1472**, as the ghosts from 22 on; the gathered one is those from 34 on. Ghost 20 is the window, 21 the number of the windows. -/
def winRet : Cut2 where
  i := 3444
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.r15, .var 20), (.r12, .var 21)]
  words := resW 22 ++ accW 34
  bounds := frameBounds [(1088, 32), (1120, 32), (1152, 32), (1472, 32)]

/-! ## What the walks give -/

/-- RBP, R13 and R14 stay, and RBX is `b`. -/
def four (b : Sym) : List (Reg64 × Sym) := three ++ [(.rbx, b)]

def wStart (t : Nat) : List Want :=
  [{ call := true, stop := some (.call ProverAsm.Contract.Bus.Balance.coarsenLabel 3283), wr := [(96, 104), (1416, 1424), (2312, 2320)]
     regs := [(.rdi, .ptr 0 ((992 + 8 : Nat) : Int)), (.rsi, .var 21), (.rdx, .var 22), (.rbx, .var 20), (.r15, .bin .shr .W64 (.var 20) (.lit 3))] ++ three
     words := [(96, .ptr 0 ((1808 + 104 * t + 8 : Nat) : Int)), (2312, .ptr 0 ((1808 + 104 * t + 8 : Nat) : Int)), (1416, .bin .shr .W64 (.var 20) (.lit 3))] }]

/-- 16 times the threads. -/
def unitS : Sym := .bin .shl .W64 (.bin .add .W64 (.var 31) (.var 30)) (.lit 4)

/-- Whether the full pairs and `unitS` have 32 bits. -/
def lowS : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.var 21) unitS) (.lit 32)) (.lit 0)

def wTopo : List Want :=
  [{ dead := true, conds := [(.cmp .eq .W64 unitS (.lit 0), true)] },
    { stop := some (.at 3343), conds := [(lowS, true)], regs := [(.rax, .un .trunc .W32 (.var 21)), (.rcx, unitS), (.rdx, .lit 0), (.r15, .var 21)] ++ four (.var 20) },
    { stop := some (.at 3297), conds := [(lowS, false)], regs := [(.rax, .var 21), (.rcx, unitS), (.rdx, .lit 0), (.r15, .var 21)] ++ four (.var 20) }]

/-- The rows of a window, from the quotient `q`: one more if there is a remainder, and 64 to 1024. -/
def ceilS (q : Sym) : Sym := .bin .sub .W64 (.bin .sub .W64 q (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.var 23) (.lit 1)) (.lit 1) (.lit 0))
@[inherit_doc ceilS] def atLeastS (q : Sym) : Sym := .ite (.cmp .ult .W64 (ceilS q) (.lit 65)) (.lit 64) (ceilS q)
@[inherit_doc ceilS] def rowsS (q : Sym) : Sym := .ite (.not (.cmp .ult .W64 (atLeastS q) (.lit 1024))) (.lit 1024) (atLeastS q)

def wQuot (q : Sym) : List Want :=
  [{ stop := some (.at 3365), wr := [(648, 656), (1728, 1768)], regs := [(.r12, rowsS q), (.r15, .var 21)] ++ four (.var 20), words := (648, rowsS q) :: (List.range 5).map fun j ↦ (1728 + 8 * j, envS.getD j (.lit 0)) }]

/-- The pairs and a window less one. -/
def sumS : Sym := .bin .sub .W64 (.bin .add .W64 (.var 21) (.var 24)) (.lit 1)

def wPairs : List Want :=
  let c : SBool := .cmp .eq .W64 (.bin .shr .W64 sumS (.lit 32)) (.lit 0)
  [{ stop := some (.at 3417), conds := [(c, true)], regs := [(.rax, .un .trunc .W32 sumS), (.rcx, sumS), (.rdx, .lit 0), (.r12, .var 24)] ++ four (.var 20) },
    { stop := some (.at 3372), conds := [(c, false)], regs := [(.rax, sumS), (.rcx, sumS), (.rdx, .lit 0), (.r12, .var 24)] ++ four (.var 20) }]

/-- The words before the loop: the gathered message zero, and the closure's five references. -/
def countW : List (Nat × Sym) := accV (fun _ ↦ .lit 0) ++ (List.range 5).map fun j ↦ (2336 + 8 * j, envS.getD j (.lit 0))

def wCount : List Want :=
  let few : SBool := .or (.cmp .ult .W64 (.var 20) (.lit 16383)) (.cmp .eq .W64 (.var 20) (.lit 16383))
  let none' : SBool := .and (.not (.cmp .ult .W64 (.var 24) (.var 25))) (.not (.cmp .eq .W64 (.var 24) (.var 25)))
  let w : Want := { wr := [(128, 136), (1088, 1184), (2336, 2376)], words := countW }
  [{ dead := true, conds := [(few, false)] }, { dead := true, conds := [(.and (.not (.cmp .ult .W64 (.var 20) (.lit 16383))) (.not (.cmp .eq .W64 (.var 20) (.lit 16383))), true)] }, { w with stop := some (.at 4094), conds := [(none', true)], regs := four (.var 20) }, { w with stop := some (.at 3438), conds := [(none', false)], regs := [(.r12, .var 22), (.r15, .lit 0)] ++ four (.var 20) }]

def wWin : List Want :=
  [{ call := true, stop := some (.call rmsLabel 3444), regs := [(.rdi, .ptr 0 ((1472 + 8 : Nat) : Int)), (.rsi, .ptr 0 ((2336 + 8 : Nat) : Int)), (.rdx, .var 20), (.r15, .var 20), (.r12, .reg .r12)] ++ four (.reg .rbx) }]

def wWinRet : List Want :=
  let n : Sym := .bin .add .W64 (.var 20) (.lit 1)
  let w : Want := { wr := [(1088, 1184)], words := accV fun i ↦ .bin .xor .W64 (.var (34 + i)) (.var (22 + i)) }
  [{ w with stop := some (.at 3438), conds := [(.not (.cmp .eq .W64 (.var 21) n), true)], regs := [(.r15, n), (.r12, .var 21)] ++ four (.reg .rbx) }, { w with stop := some (.at 4094), conds := [(.not (.cmp .eq .W64 (.var 21) n), false)], regs := four (.reg .rbx) }]

end

public section

theorem start_ok : ∀ t < 3, walkOk code jumpTargets [3283] (start t) (wStart t) = true ∧ stays wr (wStart t) = true := by decide +kernel

theorem topo_ok : walkOk code jumpTargets [3297, 3343] topo wTopo = true ∧ stays wr wTopo = true := by decide +kernel

theorem quot_ok : walkOk code jumpTargets [3365] (quot 3298) (wQuot (.var 22)) = true ∧ stays wr (wQuot (.var 22)) = true := by decide +kernel

theorem quot32_ok : walkOk code jumpTargets [3365] (quot 3344) (wQuot (.un .trunc .W32 (.var 22))) = true ∧ stays wr (wQuot (.un .trunc .W32 (.var 22))) = true := by decide +kernel

theorem pairs_ok : walkOk code jumpTargets [3372, 3417] pairs wPairs = true ∧ stays wr wPairs = true := by decide +kernel

theorem count_ok : walkOk code jumpTargets [3377, 3438, 4094] (count 3373) wCount = true ∧ stays wr wCount = true := by decide +kernel

theorem count32_ok : walkOk code jumpTargets [3377, 3438, 4094] (count 3418) wCount = true ∧ stays wr wCount = true := by decide +kernel

/-- The words of `countW`, each from its index. -/
theorem countW_get {P : Nat × Sym → Prop} (h : AllOf P countW) : (∀ j < 12, P (accOff.getD j 0, .lit 0)) ∧ ∀ j < 5, P (2336 + 8 * j, envS.getD j (.lit 0)) :=
  ⟨fun j hj ↦ mem_of_allOf h (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)), fun j hj ↦ mem_of_allOf h (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))⟩

theorem win_ok : walkOk code jumpTargets [3438, 4094] win wWin = true ∧ stays wr wWin = true := by decide +kernel

theorem winRet_ok : walkOk code jumpTargets [3438, 4094] winRet wWinRet = true ∧ stays wr wWinRet = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Two.ScalW
