module

public import ProverAsm.Layout.X64.Build.Cuts

/-!
# `split_stack` (S2): its start cut

`c339` (`.LBB325_51`) is where `g_powers`' dispatch (D1) joins, both its paths: `IN_TASK` still set (its address
at `128(%rsp)`), `g_powers`' buffer in R13 and R15, the execution in R14. It keeps
D1's dispatch regions (`rsD`), the constant `.LCPI325_0` (`rLcpi0`) among them.

From here on no cut states the thread pool: with one thread it is never set up. Region `rPool` has no bytes, its base
(ghost 83) `0`, and the later dispatches (D2 to D5) take the pool from the runtime's facts where there are two threads
or more. D1's own pool path has the `Pool`'s 640 bytes there (`rsQ`, `Build.D1Cuts`), as `poolOf` gives them to a later
dispatch's.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-! ## The dispatch's regions, from D1 on -/

/-- The `Pool`'s region (ghost 83), past S1's: its 640 bytes on a dispatch's pool path, none elsewhere. -/
abbrev rPool : Nat := rs1.length

/-- `.LCPI325_0`'s region from D1 on (ghost 87). -/
abbrev rLcpi0 : Nat := rPool + 1

/-- The regions of a dispatch with `n` bytes of the `Pool`: S1's (`TOPOLOGY`, `POOL` and `GLOBAL_PANIC_COUNT` among
them, 9 to 11), the `Pool` (`rPool`), `.LCPI325_0` (`rLcpi0`). -/
def rsN (n : Nat) : List (Nat × Nat) := rs1 ++ [(83, n), (87, 16)]

/-- The regions from D1 on, with no byte of the `Pool`. D1's and later segments' own regions are from `rD` on. -/
def rsD : List (Nat × Nat) := rsN 0

/-- The first region past the dispatch's. -/
abbrev rD : Nat := rLcpi0 + 1

/-- `IN_TASK`'s address: the thread's block of thread-local storage (ghost 23) plus its `@DTPOFF`. -/
def inTaskS : Sym := .bin .add .W64 (.var 23) (.label ProverAsm.Runtime.inTaskDtpoffLabel)

/-- The read-only regions: S1's, the constant. -/
def roD : List Nat := ro1 ++ [rLcpi0]

/-- The `Pool`'s region at ghost 83, the constant at its label, `IN_TASK` (`inTaskS`). -/
def aliasD : List (Sym × Nat × Int) := [(.var 83, rPool, 0), (.label ".LCPI325_0", rLcpi0, 0), (inTaskS, 4, 0)]

/-- The frame's aligned slots and the constant's alignment (`vmovdqa`). -/
def boundsD : List (Sym × Nat) := frameAligned ++ [alignFactAt rLcpi0 0 16]

/-- `num_threads()`: `TOPOLOGY`'s two counts (ghosts 84, 85). -/
def nThreads : Sym := .bin .add .W64 (.var 84) (.var 85)

/-- The statics' words: `TOPOLOGY`'s counts and its `Once` word `0`; no panic; `.LCPI325_0`'s bytes
(`nibbleReduceBytes`), little-endian. `POOL`'s are not among them: with one thread they are unknown. -/
def wStatics : List Write :=
  [⟨9, 0, 8, .var 84⟩, ⟨9, 8, 8, .var 85⟩, ⟨9, 16, 4, .lit 0⟩, ⟨11, 0, 8, .lit 0⟩,
    ⟨rLcpi0, 0, 8, .lit 0x415a776c2d361b00⟩, ⟨rLcpi0, 8, 8, .lit 0x9982afb4f5eec3d8⟩]

/-- `IN_TASK` set, its address at `128(%rsp)` (`+ 8`). -/
def wTask : List Write := [⟨0, 136, 8, inTaskS⟩, ⟨4, 0, 1, .lit 1⟩]

/-- The frame's words from D1 on: S1's, the job's, `IN_TASK`'s, the result (R14) at `1816(%rsp)` and `cycles`
(ghost 25) at `2152(%rsp)` (each `+ 8`). -/
def wFr : List Write :=
  inW ++ w1 ++ wJ ++ wTask ++ [⟨0, 1824, 8, .var Reg64.r14.idx⟩, ⟨0, 2160, 8, .var 25⟩]

/-- `POOL`'s words, the pool (ghost 83) and its `Once` word `0`. -/
def wOnce : List Write := [⟨10, 0, 8, .var 83⟩, ⟨10, 8, 4, .lit 0⟩]

/-- The `Pool` between two dispatches (`PoolAt`): both locks free and not poisoned, no payload, the workers'
array (ghost 86) and its length `num_threads()`. -/
def wPool : List Write :=
  [⟨rPool, 536, 4, .lit 0⟩, ⟨rPool, 540, 1, .lit 0⟩, ⟨rPool, 544, 4, .lit 0⟩, ⟨rPool, 548, 1, .lit 0⟩,
    ⟨rPool, 552, 8, .lit 0⟩, ⟨rPool, 576, 8, .var 86⟩, ⟨rPool, 584, 8, nThreads⟩]

/-- **A dispatch's pool path's head `c` with the pool** as `PoolReady` gives it: the `Pool`'s 640 bytes at `rPool`,
dirty, `POOL`'s words and the `Pool`'s between two dispatches. -/
def poolOf (c : Cut2) : Cut2 :=
  { c with
    rs := c.rs.map fun q => if q.1 == 83 then (83, 640) else q
    words := c.words ++ (wOnce ++ wPool)
    dirty := c.dirty ++ [(rPool, 0, 640)] }

/-- D1's and S2's dirty ranges: S1's, `IN_TASK`. The `Pool`'s bytes a dispatch writes are outer memory. -/
def dirtyD : List (Nat × Nat × Nat) := dirtyB ++ [(4, 0, 1)]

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
  born := [rPool]
  labels := labs1
  ro := roD
  ret := 534

end

end ProverAsm.Layout.X64.Build
