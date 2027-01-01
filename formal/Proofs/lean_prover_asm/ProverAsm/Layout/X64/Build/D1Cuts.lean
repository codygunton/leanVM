module

public import ProverAsm.Layout.X64.Build.Cuts
public import Bridge.ProverAsm.Statement.Build.X64

/-!
# `g_powers`' dispatch (D1) and `split_stack`'s start: the cuts (x86-64)

From D1 on, the cuts have S1's regions and `.LCPI325_0`. They do not have the pool: with one thread there is none. A
site that
publishes a job gets the pool's words from the facts along the fragment, for two threads or more.

- `cD` (215): `IN_TASK` set.
- `cP` (230): the publication's start, for more than `4096` words and two threads or more.
- `c339` (`.LBB325_51`): both paths of D1 join. `IN_TASK` is still set (its address at `128(%rsp)`), `g_powers`'
  buffer is in R13 and R15,
  the execution in R14.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-! ## The dispatch's regions, from D1 on -/

/-- `.LCPI325_0`'s region from D1 on (ghost 87), past S1's. -/
abbrev rLcpi0 : Nat := rs1.length

/-- The regions of D1's dispatch and after: S1's (`TOPOLOGY`, `POOL` and `GLOBAL_PANIC_COUNT` among them, 9 to 11),
`.LCPI325_0`
(`rLcpi0`). D1's and later segments' own regions are from `rD` on. -/
def rsD : List (Nat × Nat) := rs1 ++ [(87, 16)]

/-- The first region past the dispatch's. -/
abbrev rD : Nat := rLcpi0 + 1

/-- `IN_TASK`'s address: the thread's block of thread-local storage (ghost 23) plus its `@DTPOFF`. -/
def inTaskS : Sym := .bin .add .W64 (.var 23) (.label ProverAsm.Runtime.inTaskDtpoffLabel)

/-- The read-only regions: S1's, the constant. -/
def roD : List Nat := ro1 ++ [rLcpi0]

/-- The constant at its label, `IN_TASK` (`inTaskS`). -/
def aliasD : List (Sym × Nat × Int) := [(.label ".LCPI325_0", rLcpi0, 0), (inTaskS, 4, 0)]

/-- The frame's aligned slots and the constant's alignment (`vmovdqa`). -/
def boundsD : List (Sym × Nat) := frameAligned ++ [alignFactAt rLcpi0 0 16]

/-- `num_threads()`: `TOPOLOGY`'s two counts (ghosts 84, 85). -/
def nThreads : Sym := .bin .add .W64 (.var 84) (.var 85)

/-- The statics' words: `TOPOLOGY`'s counts and its `Once` word `0`; no panic; `.LCPI325_0`'s bytes
(`nibbleReduceBytes`), little-endian. -/
def wStatics : List Write :=
  [⟨9, 0, 8, .var 84⟩, ⟨9, 8, 8, .var 85⟩, ⟨9, 16, 4, .lit 0⟩, ⟨11, 0, 8, .lit 0⟩, ⟨rLcpi0, 0, 8,
      .lit 0x415a776c2d361b00⟩, ⟨rLcpi0, 8, 8, .lit 0x9982afb4f5eec3d8⟩]

/-- `IN_TASK` set, its address at `128(%rsp)` (`+ 8`). -/
def wTask : List Write := [⟨0, 136, 8, inTaskS⟩, ⟨4, 0, 1, .lit 1⟩]

/-- The frame's words from D1 on: S1's, the job's, `IN_TASK`'s, the result (R14) at `1816(%rsp)` and `cycles`
(ghost 25) at `2152(%rsp)` (each `+ 8`). -/
def wFr : List Write :=
  inW ++ w1 ++ wJ ++ wTask ++ [⟨0, 1824, 8, .var Reg64.r14.idx⟩, ⟨0, 2160, 8, .var 25⟩]

/-- D1's and S2's dirty ranges: S1's, `IN_TASK`. -/
def dirtyD : List (Nat × Nat × Nat) := dirtyB ++ [(4, 0, 1)]

/-- D1's dirty ranges to `split_stack`'s start: `dirtyF` (the `Layout`'s bytes at `2432(%rsp)` kept), `IN_TASK`. -/
def dirtyFD : List (Nat × Nat × Nat) := dirtyF ++ [(4, 0, 1)]

/-- **`split_stack`'s start** (`.LBB325_51`, 339): RBP `2^61 - 1`, R13 and R15 `g_powers`' buffer, R14 the
execution; `q`'s `malloc` returns to 534. -/
def c339 : Cut2 where
  i := 339
  rs := rsD
  regs := [(.rsp, .ptr 0 8), (.rbp, .lit 2305843009213693951), (.r13, .var 22), (.r14, .ptr 1 0), (.r15, .var 22)]
  words := wFr ++ wStatics
  bounds := boundsD
  aliases := aliasD
  dirty := dirtyD
  labels := labs1
  ro := roD
  ret := 534

/-- **`c339` as D1 reaches it**: its dirty ranges `dirtyFD`, the `Layout`'s bytes at `2432(%rsp)` as at the start.
`AtB.wide339` widens it to `c339`, where S2 begins. -/
def c339F : Cut2 := { c339 with dirty := dirtyFD }

/-! ## D1 -/

/-- R13 and R15 the buffer, the other callee-saved registers as S1 leaves them. -/
def savedD : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .lit 2305843009213693951), (.r12, .var 25), (.r13, .var 22), (.r14, .var Reg64.r14.idx),
    (.r15, .var 22)]

/-- **`IN_TASK` set** (215): `TOPOLOGY`'s `Once` word next. -/
def cD : Cut2 where
  i := 215
  rs := rsD
  regs := savedD
  words := inW ++ w1 ++ wJ ++ wTask ++ wStatics
  bounds := boundsD
  aliases := aliasD
  dirty := dirtyFD
  labels := labs1
  ro := roD

/-- `cD` as the edge from `cT` gives it: S1's words only. The statics' words and the new region's
(the constant) are facts at that edge. -/
def cDb : Cut2 := { cD with words := inW ++ w1 ++ wJ ++ wTask }

/-- The task count `⌈n / 4096⌉`, as RBX holds it. -/
def tasksS : Sym := .bin .shr .W64 (.bin .add .W64 (.var 26) (.lit 4095)) (.lit 12)

/-- **The publication's start** (230): RBX the task count. -/
def cP : Cut2 where
  i := 230
  rs := rsD
  regs := savedD ++ [(.rbx, tasksS)]
  words := wFr ++ wStatics
  bounds := boundsD
  aliases := aliasD
  dirty := dirtyFD
  labels := labs1
  ro := roD

/-- D1's cuts' directives. -/
def cutsD : List Nat := [215, 230, 339, 377] ++ stopSites

end

end ProverAsm.Layout.X64.Build
