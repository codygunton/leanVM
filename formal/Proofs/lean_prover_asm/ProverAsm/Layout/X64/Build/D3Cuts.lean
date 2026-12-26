module

public import ProverAsm.Layout.X64.Build.S3Cut

/-!
# `write_committed`'s `run` dispatch (D3): its cuts

D3 runs from `cD3` (1856) to `c4` (`.LBB325_326`, 2009, S4's start). It checks `IN_TASK` clear (else `panic_fmt`)
and sets it, then reads `TOPOLOGY`: with fewer than `513` rows or fewer than two threads it calls `for_each` on
`run`'s job serially (2008); else, from `cP3` (1892, `POOL`'s `Once` word next), it publishes the job in the pool, wakes
the workers (2311 to 2330), calls `drain` (1933) and joins (1934 to 2002). Both paths meet at `c4`, `IN_TASK` still set.
No cut of the pool path is here: lane B's dispatch kit runs it, as D4's (`Build.D4Site`).

The job's environment is in the frame (`wJob3`, written at 1858 to 1877): the pair at `928(%rsp)` points at
`1344(%rsp)`, whose words are the blocks' count's address, the `Blocks`' buffer, the rows, the depth's address,
the extent's capacity's (`2192(%rsp)`, `-1`: no extent), `q_keccak`'s window's and the padding's.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `parallel::for_each` of `run`'s job, the serial path's call. -/
def forEachRunLabel : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witness3runs_0E0BG_"

/-- `run`'s job's environment (1858 to 1877, each `+ 8`): `q_keccak`'s window (`320(%rsp)`), the rounded rows
(`328`), `50` (`336`), the blocks (`816`), no extent (`2192`, `-1`), the environment's words at `1344` (the blocks'
address, the `Blocks`' buffer, the rows, the depth's address, the extent's, the window's, the padding's) and its
address at `928`. -/
def wJob3 : List Write :=
  [⟨0, 328, 8, .var 204⟩, ⟨0, 336, 8, .var 212⟩, ⟨0, 344, 8, .lit 50⟩, ⟨0, 824, 8, nBlk⟩,
    ⟨0, 2200, 8, .lit 18446744073709551615⟩, ⟨0, 1352, 8, .ptr 0 824⟩, ⟨0, 1360, 8, .var 28⟩,
    ⟨0, 1368, 8, .var 29⟩, ⟨0, 1376, 8, .ptr 0 312⟩, ⟨0, 1384, 8, .ptr 0 2200⟩, ⟨0, 1392, 8, .ptr 0 328⟩,
    ⟨0, 1400, 8, .ptr 0 856⟩, ⟨0, 936, 8, .ptr 0 1352⟩]

/-- D3's words: `cD3`'s but `104(%rsp)` (`taus[KECCAK] & 63`, overwritten at 1912) and `IN_TASK`
(each cut states it); the job's. -/
def wD3 : List Write :=
  (w3L ++ wBL).filter (fun w => !(w.r == 0 && w.off == 112) && w.r != 4) ++
    [⟨0, 168, 8, .var 206⟩, ⟨0, 304, 8, .var 214⟩, ⟨0, 312, 8, .lit 12⟩, ⟨0, 856, 8, .var 207⟩,
      ⟨0, 864, 8, .var 208⟩, ⟨0, 2144, 8, .var 214⟩] ++ wJob3

/-- `IN_TASK` set. -/
def wSet3 : List Write := [⟨4, 0, 1, .lit 1⟩]

/-- The words D3's cuts and `c4` share: `wD3`, `IN_TASK` set. -/
def wD3s : List Write := wD3 ++ wSet3

/-- A cut of D3 at `i`: S3's regions and facts. -/
def cutD3 (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 where
  i := i
  rs := rs3
  regs := regs
  words := words
  bounds := boundsD
  aliases := c3.aliases
  dirty := c3.dirty
  born := c3.born
  labels := labs1
  ro := c3.ro

/-- **The pool path's head** (1892): at least `513` rows and two threads; `POOL`'s `Once` word next. RBX the tasks, R13
the padding's buffer. -/
def cP3 : Cut2 := cutD3 1892 [(.rsp, .ptr 0 8), (.rbx, .var 213), (.r13, .var 211)] wD3s

/-! ## S4's start -/

/-- **S4's start** (`.LBB325_326`, 2009): R13 the padding's buffer, R14 the program, R15 the padding's capacity;
the padding block's `free` returns to 2022. -/
def c4 : Cut2 :=
  { cutD3 2009 [(.rsp, .ptr 0 8), (.r13, .var 211), (.r14, .var Reg64.r12.idx), (.r15, .var 206)]
      wD3s with ret := 2022 }

/-- D3's cuts' directives. -/
def cutsD3 : List Nat := [1892, 2009] ++ stopSites

end

end ProverAsm.Layout.X64.Build
