module

public import ProverAsm.Layout.X64.Build.S2BCuts
public import ProverAsm.Layout.X64.Build.D1Walks
public import Elf.X64.Sym.Cfg.Call2

/-!
# The pad tail's dispatch (D2): its cuts

D2 runs from `c1038` (`.LBB325_164`, `split_stack`'s placements' end, `Build.S2BCuts`) to `c1552`
(`.LBB325_250`, S3's start). It writes the pad tail's job (`parallel::chunks_mut` of `q`'s rest, chunks of
`65536` words: the chunk view at `1344(%rsp)`, the pair of addresses at `2192(%rsp)`, their address at
`320(%rsp)`), checks `IN_TASK` clear (else `panic_fmt`, 1462) and sets it, then reads `TOPOLOGY`: with fewer than
`65537` words or fewer than two threads it zeroes the chunks inline, one `memset` a chunk (the loop at 1186, its
task count by a 64- or 32-bit `div`, 1198 and 1207); else, from `cP2` (1066, `POOL`'s `Once` word next), it
publishes the job in the pool, wakes the workers (1227 to 1256), calls `drain` (1107) and joins (1108 to 1171), as
D1 does. No cut of the pool path is here: lane B's dispatch kit runs it, as D4's (`Build.D4Site`).

Its cuts have the placements' regions (`rsB rsWin`, 0 to `rD + 3`: the dispatch's, the output and input words,
`.LCPI325_1`, the windows). Ghosts from 260: the inline loop's task (260), a `div`'s quotient and remainder (261, 262).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-! ## The words -/

/-- The pad tail's job: the closure's (zero-sized) environment `191(%rsp)` at `240`, the chunk view (`q`'s rest,
`65536`, its length) at `1344`, the pair of their addresses at `2192`, its address at `320` (each `+ 8`). -/
def wJ2 : List Write :=
  [⟨0, 248, 8, .ptr 0 199⟩, ⟨0, 1352, 8, .var 182⟩, ⟨0, 1360, 8, .lit 65536⟩, ⟨0, 1368, 8, .var 183⟩,
    ⟨0, 2200, 8, .ptr 0 248⟩, ⟨0, 2208, 8, .ptr 0 1352⟩, ⟨0, 328, 8, .ptr 0 2200⟩]

/-- D2's words: the placements' end's, the job, `IN_TASK` set. -/
def wT2 : List Write := ovr c1038.words (wJ2 ++ [⟨4, 0, 1, .lit 1⟩])

/-- The task count `⌈len / 65536⌉`, as RBX holds it. -/
def tasks2 : Sym := .bin .shr .W64 (.bin .add .W64 (.var 183) (.lit 65535)) (.lit 16)

/-! ## The cuts -/

/-- A cut of D2: directive, regions past `rD + 3`, registers, words, those regions born and read-only, aliases, dirty
ranges, `ret`. -/
def cutD2 (i : Nat) (xs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write)
    (born ro : List Nat := []) (al : List (Sym × Nat × Int) := []) (dirty : List (Nat × Nat × Nat) := [])
    (ret : Nat := 0) : Cut2 :=
  cutB i (rsWin ++ xs) regs words (born := [rD + 3] ++ born) (ro := [rD + 2] ++ ro)
    (dirty := [(rD + 3, 0, 3360)] ++ dirty)
    (al := alC ++ al) (ret := ret)

/-- **The inline loop's head** (`.LBB325_193`, 1186) at task `t` (ghost 260): RBX the task count, R14 the job's
pair, RBP `memset`, R12 the output words. -/
def cMS : Cut2 :=
  cutD2 1186 [] [(.rbx, tasks2), (.r14, .ptr 0 2200), (.r15, .var 260), (.rbp, .label "memset"), (.r12, .ptr rD 0)]
    wT2 (ret := 1226)

/-- **After a chunk's `memset`** (1226). -/
def cMR : Cut2 := { cMS with i := 1226, ret := 0 }

/-- **The pool path's head** (1066): at least `65537` words and two threads; `POOL`'s `Once` word next. -/
def cP2 : Cut2 := cutD2 1066 [] [(.rbx, tasks2), (.r12, .ptr rD 0)] wT2

/-- **S3's start** (`.LBB325_250`, 1552), as D2 leaves it: R12 the output words, `IN_TASK` set. -/
def c1552 : Cut2 :=
  cutD2 1552 [] [(.r12, .ptr rD 0)] (wT2.filter fun w => w.r != 0 || w.off != 168)

/-! ## The walks' targets -/

/-- D2's cuts' directives. -/
def cutsD2 : List Nat := [1066, 1186, 1226, 1552] ++ stopSites

/-- The state after a `div`: RAX and RDX the ghosts `261` and `262`, the flags unknown. -/
def afterDiv2 (S : SState) : SState :=
  ((S.setReg .rax (some (.var 261))).setReg .rdx (some (.var 262))).setFlags unknownFlags

/-- The inline loop's `div`s, by the chunk's `65536` words (RCX), RDX `0`. -/
def divs2 : List Nat := [1198, 1207]

def tgt1038 : Nat → Option EdgeB
  | 1066 => some { B := cP2 }
  | 1186 => some { B := cMS }
  | 1552 => some { B := c1552 }
  | _ => none

def tgtMS : Nat → Option EdgeB
  | 1186 => some { B := cMS }
  | 1226 => some { B := cMR, call := some "memset" }
  | 1552 => some { B := c1552 }
  | _ => none

def tgtMR : Nat → Option EdgeB
  | 1186 => some { B := cMS }
  | 1552 => some { B := c1552 }
  | _ => none

end

end ProverAsm.Layout.X64.Build
