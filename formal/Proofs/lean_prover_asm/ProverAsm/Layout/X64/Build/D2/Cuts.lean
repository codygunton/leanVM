module

public import ProverAsm.Layout.X64.Build.S2End
public import ProverAsm.Layout.X64.Build.T.Kit

/-!
# The pad tail's dispatch (D2): its cuts (x86-64)

D2 runs from `c1038` (`.LBB325_164`, S2's end) to `c1552` (`.LBB325_250`, S3's start). It writes the pad tail's job
(`parallel::chunks_mut` of
`q`'s rest, chunks of `65536` words: the chunk view at `1344(%rsp)`, the pair of addresses at `2192(%rsp)`, their
address at `320(%rsp)`) and sets
`IN_TASK`. With `65537` words or more and two threads it publishes the job in the pool (`c1066`, the site of the
pad tail);
else it zeroes the chunks
itself, one `memset` a chunk (the loop at 1186, its task count by a 64- or 32-bit `div`, 1198 and 1207).

The cuts have S2's regions (`rsE`) and no frame (`T.AtT`). Ghosts from 260: the loop's task (260), a `div`'s quotient
and remainder (261, 262).
-/

namespace ProverAsm.Layout.X64.Build.D2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.X64.Build.T
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

@[expose] public section

/-- The pad tail's job: the closure's (zero-sized) environment `191(%rsp)` at `240`, the chunk view (`q`'s rest,
`65536`, its length) at `1344`, the pair of their addresses at `2192`, its address at `320` (each `+ 8`). -/
def wJ2 : List Write :=
  [⟨0, 248, 8, .ptr 0 199⟩, ⟨0, 1352, 8, .var 182⟩, ⟨0, 1360, 8, .lit 65536⟩, ⟨0, 1368, 8, .var 183⟩,
      ⟨0, 2200, 8, .ptr 0 248⟩,
    ⟨0, 2208, 8, .ptr 0 1352⟩, ⟨0, 328, 8, .ptr 0 2200⟩]

/-- The caller's word at `472(%rsp)` (ghost 91), which the build keeps. -/
def wPub : List Write := [⟨0, 480, 8, .var 91⟩]

/-- D2's words: S2's end's, the job, `IN_TASK` set, the caller's word. -/
def wT2 : List Write := ovr c1038.words (wJ2 ++ [⟨4, 0, 1, .lit 1⟩]) ++ wPub

/-- The task count `⌈len / 65536⌉`, as RBX holds it. -/
def tasks2 : Sym := .bin .shr .W64 (.bin .add .W64 (.var 183) (.lit 65535)) (.lit 16)

/-- A cut of D2. -/
def cutD2 (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) : Cut2 :=
  toT (cutB i rsWin regs words (ro := [rD + 2]) (al := alC) (ret := ret))

/-- **S2's end** (1038), without its frame, with `.LCPI325_1`'s place and the caller's word. -/
def c1038T : Cut2 := { toT c1038 with aliases := (toT c1038).aliases ++ alC, words := (toT c1038).words ++ wPub }

/-- **The publication's start** (1066). -/
def c1066 : Cut2 := cutD2 1066 [(.rbx, tasks2), (.r12, .ptr rD 0)] wT2

/-- **The inline loop's head** (`.LBB325_193`, 1186) at task `t` (ghost 260): RBX the task count, R14 the job's pair,
RBP `memset`, R12 the output words. -/
def cMS : Cut2 :=
  cutD2 1186 [(.rbx, tasks2), (.r14, .ptr 0 2200), (.r15, .var 260), (.rbp, .label "memset"), (.r12, .ptr rD 0)] wT2
      (ret := 1226)

/-- **After a chunk's `memset`** (1226). -/
def cMR : Cut2 := { cMS with i := 1226, ret := 0 }

/-- **S3's start** (`.LBB325_250`, 1552), as D2 leaves it: R12 the output words, `IN_TASK` set. The dispatch writes
`120(%rsp)` and `160(%rsp)`. -/
def c1552 : Cut2 := cutD2 1552 [(.r12, .ptr rD 0)] (wT2.filter fun w ↦ w.r != 0 || w.off != 168 && w.off != 128)

/-- D2's cuts' directives. -/
def cutsD2 : List Nat := [1066, 1186, 1226, 1552] ++ stopSites

/-- The state after a `div`, its quotient ghost 261 and its remainder ghost 262. -/
def afterD (S : SState) : SState := afterDiv 261 262 S

end

end ProverAsm.Layout.X64.Build.D2
