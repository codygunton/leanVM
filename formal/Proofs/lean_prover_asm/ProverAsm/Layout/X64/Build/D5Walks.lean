module

public import ProverAsm.Layout.X64.Build.D4Walks
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Div
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.D4Walks
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The bytecode counters' dispatch (S5 and D5): their walks and edge checks

`leafD5Ok` (`leafGen` over S5's and D5's cuts, the `div`s at 2404, 2409, 2439, 2445, 2706 and 2715) checks every
leaf of a walk: from S5's start `c6` to the first `div`, then on from the state each leaves (`afterDiv5`) to the
width (`cW5`), from there to the second `div` and on to the dispatch's start `cT5`; from `cT5` the inline closure
(`cI5`, to its `div`, then on to the slots' cuts `cJ5a`, `cJ5b`) or the dispatch (`cS5`, `cJ5`, the wake loop),
each to S6's start `c7`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-- D5's calls: `drain` (RDI the `Pool`), the futex wake through `syscall`. -/
def callD5 (A : Cut2) (l : Label) (r : Nat) (S : SState) : Bool :=
  if l == ProverAsm.Runtime.drainLabel && r == 2508 then
    S.reg .rdi == some (.var 83) && callGen [] [(rPool, 0, 256)] A cJ5 S
  else if l == "syscall" && r == 2789 then
    S.reg .rdi == some (.lit 202) && S.reg .rdx == some (.lit 129) && callGen [] [] A cWF5 S
  else false

/-- S5's and D5's `div`s. -/
def divs5 : List Nat := [2404, 2409, 2439, 2445, 2706, 2715]

/-- **A leaf of a walk of S5 or D5 from `A`**, a stop only at a panic (`stopPanic`). -/
def leafD5Ok (A : Cut2) (lf : Leaf) : Bool := leafGen cutD5 callD5 divs5 A lf && stopPanic (panicsD5 A) lf

/-- The state a `div` leaves: RAX and RDX the ghosts 250 and 251, the flags unknown. -/
def afterDiv5 (S : SState) : SState :=
  ((S.setReg .rax (some (.var 250))).setReg .rdx (some (.var 251))).setFlags unknownFlags

sym_walk wk6 := run code jt cutsD5 c6.i c6.S
sym_walk_shared wk6q := run code jt cutsD5 2405 (afterDiv5 wk6.S2)
sym_walk_shared wk6l := run code jt cutsD5 2410 (afterDiv5 wk6.S1)
sym_walk wkW5 := run code jt cutsD5 cW5.i cW5.S
sym_walk_shared wkW5q := run code jt cutsD5 2440 (afterDiv5 wkW5.S1)
sym_walk_shared wkW5l := run code jt cutsD5 2446 (afterDiv5 wkW5.S0)
sym_walk wkI5 := run code jt cutsD5 cI5.i cI5.S
sym_walk_shared wkI5q := run code jt cutsD5 2707 (afterDiv5 wkI5.S2)
sym_walk_shared wkI5l := run code jt cutsD5 2716 (afterDiv5 wkI5.S1)
sym_walk_shared wkT5 := run code jt cutsD5 cT5.i cT5.S
sym_walk_shared wkS5 := run code jt cutsD5 cS5.i cS5.S
sym_walk_shared wkJ5 := run code jt cutsD5 cJ5.i cJ5.S
sym_walk_shared wkWH5 := run code jt cutsD5 cWH5.i cWH5.S
sym_walk_shared wkWP5 := run code jt cutsD5 cWP5.i cWP5.S
sym_walk_shared wkWF5 := run code jt cutsD5 cWF5.i cWF5.S
sym_walk_shared wkJ5a := run code jt cutsD5 cJ5a.i cJ5a.S
sym_walk_shared wkJ5b := run code jt cutsD5 cJ5b.i cJ5b.S

/-! ## The edge checks, each in the module of its walk -/

theorem wkT5_ok : leavesOk (run code jt cutsD5 cT5.i cT5.S) (leafD5Ok cT5) = true := by
  decide +kernel

theorem wkS5_ok : leavesOk (run code jt cutsD5 cS5.i cS5.S) (leafD5Ok cS5) = true := by
  decide +kernel

theorem wkJ5_ok : leavesOk (run code jt cutsD5 cJ5.i cJ5.S) (leafD5Ok cJ5) = true := by
  decide +kernel

theorem wkWH5_ok : leavesOk (run code jt cutsD5 cWH5.i cWH5.S) (leafD5Ok cWH5) = true := by
  decide +kernel

theorem wkWP5_ok : leavesOk (run code jt cutsD5 cWP5.i cWP5.S) (leafD5Ok cWP5) = true := by
  decide +kernel

theorem wkWF5_ok : leavesOk (run code jt cutsD5 cWF5.i cWF5.S) (leafD5Ok cWF5) = true := by
  decide +kernel

theorem wkJ5a_ok : leavesOk (run code jt cutsD5 cJ5a.i cJ5a.S) (leafD5Ok cJ5a) = true := by
  decide +kernel

theorem wkJ5b_ok : leavesOk (run code jt cutsD5 cJ5b.i cJ5b.S) (leafD5Ok cJ5b) = true := by
  decide +kernel

theorem wk6_ok : leavesOk (run code jt cutsD5 c6.i c6.S) (leafD5Ok c6) = true := by
  decide +kernel

theorem wk6q_ok : leavesOk (run code jt cutsD5 2405 (afterDiv5 wk6.S2)) (leafD5Ok c6) = true := by
  decide +kernel

theorem wk6l_ok : leavesOk (run code jt cutsD5 2410 (afterDiv5 wk6.S1)) (leafD5Ok c6) = true := by
  decide +kernel

theorem wkW5_ok : leavesOk (run code jt cutsD5 cW5.i cW5.S) (leafD5Ok cW5) = true := by
  decide +kernel

theorem wkW5q_ok : leavesOk (run code jt cutsD5 2440 (afterDiv5 wkW5.S1)) (leafD5Ok cW5) = true := by
  decide +kernel

theorem wkW5l_ok : leavesOk (run code jt cutsD5 2446 (afterDiv5 wkW5.S0)) (leafD5Ok cW5) = true := by
  decide +kernel

theorem wkI5_ok : leavesOk (run code jt cutsD5 cI5.i cI5.S) (leafD5Ok cI5) = true := by
  decide +kernel

theorem wkI5q_ok : leavesOk (run code jt cutsD5 2707 (afterDiv5 wkI5.S2)) (leafD5Ok cI5) = true := by
  decide +kernel

theorem wkI5l_ok : leavesOk (run code jt cutsD5 2716 (afterDiv5 wkI5.S1)) (leafD5Ok cI5) = true := by
  decide +kernel

/-! ## S5's leaves, states and `div`s, each in the module of its walk -/

/-- `num_threads() * 32`, the first `div`'s divisor (RCX at 2404 and 2409). -/
def divS5 : Sym := .bin .shl .W64 (.bin .add .W64 (.var 85) (.var 84)) (.lit 5)

/-- Window `4`'s length, `72(%r15)` (RBX from 2384). -/
def lenS5 : Sym := .load rWin 72 8

/-- `len + w - 1`, the second `div`'s dividend (RBP from 2432). -/
def dvdW5 : Sym := .bin .sub .W64 (.bin .add .W64 (.var 245) (.var 246)) (.lit 1)

/-- `max(len, 1)`, `len` window `4`'s length. -/
def len1S5 : Sym := .bin .add .W64 lenS5 (.ite (.cmp .ult .W64 lenS5 (.lit 1)) (.lit 1) (.lit 0))

/-- `max(⌈len / 32 T⌉, 64)`, `⌈len / 32 T⌉` from the first `div`'s quotient and remainder (`tasksI5`). -/
def capS5 : Sym := .ite (SBool.not (.cmp .ult .W64 tasksI5 (.lit 65))) tasksI5 (.lit 64)

/-- The chunk width `min(max(len, 1), max(⌈len / 32 T⌉, 64))` as the code computes it (R15 at 2421). -/
def widthS5 : Sym := .ite (SBool.not (.cmp .ult .W64 len1S5 capS5)) capS5 len1S5

/-- `x` zero. -/
def eqZ (x : Sym) : SBool := .cmp .eq .W64 x (.lit 0)

/-- `(x | y) >> 32` zero: the 32-bit `div`'s test. -/
def small5 (x y : Sym) : SBool := eqZ (.bin .shr .W64 (.bin .or .W64 x y) (.lit 32))

theorem wk6_eq : run code jt cutsD5 c6.i c6.S = some [⟨[(eqZ divS5, true)], wk6.S0, .at 7827⟩,
    ⟨[(small5 lenS5 divS5, true), (eqZ divS5, false)], wk6.S1, .stuck 2409⟩,
    ⟨[(small5 lenS5 divS5, false), (eqZ divS5, false)], wk6.S2, .stuck 2404⟩] := wk6

theorem wk6_div : wk6.S1.reg .rax = some (.un .trunc .W32 lenS5) ∧ wk6.S1.reg .rdx = some (.lit 0) ∧
    wk6.S1.reg .rcx = some divS5 ∧ wk6.S2.reg .rax = some lenS5 ∧ wk6.S2.reg .rdx = some (.lit 0) ∧
    wk6.S2.reg .rcx = some divS5 := by
  decide +kernel

theorem wk6q_eq : run code jt cutsD5 2405 (afterDiv5 wk6.S2) = some [⟨[], wk6q.S0, .at 2431⟩] := wk6q

theorem wk6l_eq : run code jt cutsD5 2410 (afterDiv5 wk6.S1) = some [⟨[], wk6l.S0, .at 2431⟩] := wk6l

/-- The width's ghosts at the edge to `cW5`: window `4`'s buffer and length, the width. -/
def σW5Ok (σ : List (Nat × Sym)) : Bool :=
  decide (σ.lookup 244 = some (.load rWin 64 8)) && decide (σ.lookup 245 = some lenS5) &&
    decide (σ.lookup 246 = some widthS5) && σ.all fun q => 244 ≤ q.1 && q.1 ≤ 246

theorem wk6q_σ : σW5Ok (σE c6 cW5 wk6q.S0) = true := by decide +kernel

theorem wk6l_σ : σW5Ok (σE c6 cW5 wk6l.S0) = true := by decide +kernel

theorem wkW5_eq : run code jt cutsD5 cW5.i cW5.S = some [⟨[(small5 dvdW5 (.var 246), true)], wkW5.S0, .stuck 2445⟩,
    ⟨[(small5 dvdW5 (.var 246), false)], wkW5.S1, .stuck 2439⟩] := wkW5

theorem wkW5_div : wkW5.S0.reg .rax = some (.un .trunc .W32 dvdW5) ∧ wkW5.S0.reg .rdx = some (.lit 0) ∧
    wkW5.S0.reg .r15 = some (.var 246) ∧ wkW5.S1.reg .rax = some dvdW5 ∧ wkW5.S1.reg .rdx = some (.lit 0) ∧
    wkW5.S1.reg .r15 = some (.var 246) := by
  decide +kernel

theorem wkW5q_eq : run code jt cutsD5 2440 (afterDiv5 wkW5.S1) = some [⟨[], wkW5q.S0, .at 2447⟩] := wkW5q

theorem wkW5l_eq : run code jt cutsD5 2446 (afterDiv5 wkW5.S0) = some [⟨[], wkW5l.S0, .at 2447⟩] := wkW5l

/-- The tasks' ghosts at the edge to `cT5`: the tasks `t`, `len + w - 1`, the width's ghosts kept. -/
def σT5Ok (t : Sym) (σ : List (Nat × Sym)) : Bool :=
  decide (σ.lookup 247 = some t) && decide (σ.lookup 248 = some dvdW5) && decide (σ.lookup 244 = some (.var 244)) &&
    decide (σ.lookup 245 = some (.var 245)) && decide (σ.lookup 246 = some (.var 246)) &&
    σ.all fun q => 244 ≤ q.1 && q.1 ≤ 248

theorem wkW5q_σ : σT5Ok (.var 250) (σE cW5 cT5 wkW5q.S0) = true := by decide +kernel

theorem wkW5l_σ : σT5Ok (.un .trunc .W32 (.var 250)) (σE cW5 cT5 wkW5l.S0) = true := by decide +kernel

/-- S5's `div`s: by RCX at 2404 (64-bit) and 2409 (32-bit), by R15 at 2439 and 2445. -/
theorem code2404 : code[2404]? = some (divDir .W64 .rcx) := by decide +kernel
theorem code2409 : code[2409]? = some (divDir .W32 .rcx) := by decide +kernel
theorem code2439 : code[2439]? = some (divDir .W64 .r15) := by decide +kernel
theorem code2445 : code[2445]? = some (divDir .W32 .r15) := by decide +kernel

/-- `c6` and `cW5` read neither the quotient's ghost nor the remainder's. -/
theorem c6_free : stFree (some 250) c6.S = true ∧ stFree (some 251) c6.S = true := by decide +kernel
theorem cW5_free : stFree (some 250) cW5.S = true ∧ stFree (some 251) cW5.S = true := by decide +kernel

end

end ProverAsm.Layout.X64.Build
