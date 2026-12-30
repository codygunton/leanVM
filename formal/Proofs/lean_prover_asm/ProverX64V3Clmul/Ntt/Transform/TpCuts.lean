module

public import ProverX64V3Clmul.Ntt.Transform.TransposeCuts
public import ProverX64V3Clmul.Ntt.Transform.GaCuts

/-!
# `transform`: the transpose's cuts from its call of `__tls_get_addr` to its dispatch's edges

From 291 on the cuts (`tpBase`) have `gaRs`' regions: `base`'s and the dispatcher's `IN_TASK` byte (region `7`, ghost
`81`). The code reads and writes the byte at RAX's block plus the byte's offset (`itS`), an alias of the region's base.

| cut | directive | place |
| --- | --- | --- |
| `c290r` | 290 | `c290` with RBX, R13 and R15 named, its call returning to 291 |
| `c291` | 291 | after the call |
| `c291b`, `c291k` | 291 | with the `IN_TASK` byte's region; `c291k` knows the byte `0` |
| `c418` | 418 | the inline path, `IN_TASK` set |
| `c305` | 305 | the pool's path, before `POOL` is read, `IN_TASK` set |
| `c424` | 424 | the inline call of the transpose's task closure, before it runs |
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `c290` with RBX, R13 and R15 named (ghosts `46`, `44` and `45`), its call returning to `291`. -/
def c290r : Cut2 :=
  { c290 with ret := 291, regs := c290.regs ++ [(.rbx, .var 46), (.r13, .var 44), (.r15, .var 45)] }

/-- The plan's words and the closure's (`c290`'s own). -/
def tpWords : List Write :=
  logW ++ storedW ++ [⟨0, 32, 8, .var 21⟩, ⟨0, 64, 8, .var 26⟩] ++ gW ++ tlmWords

/-- The registers after the call: RAX the thread's block of thread-local storage (ghost `30`), R14 the task count. -/
def regs291 : List (Reg64 × Sym) :=
  [(.rax, .var 30), (.rbx, .var 46), (.rbp, .var 25), (.r12, .var 2), (.r13, .var 44), (.r14, .var 31), (.r15, .var 45)]

/-- **After the transpose's `__tls_get_addr`** (directive `291`): RAX the thread's block, the callee-saved registers and
the frame's words as before the call. -/
def c291 : Cut2 := base 291 regs291 tpWords

/-- `IN_TASK`'s address: RAX's block and the byte's offset. -/
def itS : Sym := .bin .add .W64 (.var 30) (.label ProverAsm.Runtime.inTaskDtpoffLabel)

/-- The aliases: the stack argument's, and `IN_TASK`'s address the base of region `7`. -/
def tpA : List (Sym × Nat × Int) := [(.ptr 0 632, 6, 0), (itS, 7, 0)]

/-- The fields of a cut from 291 on. -/
def tpBase (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 where
  i := i
  rs := gaRs
  regs := (.rsp, .ptr 0 8) :: regs
  words := entryW ++ savedW ++ argW ++ tpWords ++ words
  dirty := dirtyG
  born := [7]
  labels := entry.labels
  ro := [1, 2, 5, 6]
  aliases := tpA

/-- `c291` with the `IN_TASK` byte's region. -/
def c291b : Cut2 := tpBase 291 regs291 []

/-- `c291b` with the `IN_TASK` byte `0`. -/
def c291k : Cut2 := { c291b with words := c291b.words ++ [⟨7, 0, 1, .lit 0⟩] }

/-- The registers after the dispatch's head: RBX `IN_TASK`'s address, R14 the task count. -/
def regsT : List (Reg64 × Sym) :=
  [(.rbx, itS), (.rbp, .var 25), (.r12, .var 2), (.r13, .var 44), (.r14, .var 31), (.r15, .var 45)]

/-- **The inline path** (`.L…_72`, directive `418`), `IN_TASK` set. -/
def c418 : Cut2 := tpBase 418 regsT [⟨7, 0, 1, .lit 1⟩]

/-- **The pool's path** (directive `305`), `IN_TASK` set, before `POOL`'s `Once` word is read. -/
def c305 : Cut2 := tpBase 305 regsT [⟨7, 0, 1, .lit 1⟩]

/-- **The inline call of the transpose's task closure** (directive `424`), before it runs: RDI the job's environment,
RSI `0`, RDX the task count. -/
def c424 : Cut2 :=
  { tpBase 424 ([(.rdi, .ptr 0 176), (.rsi, .lit 0), (.rdx, .var 31)] ++ regsT) [⟨7, 0, 1, .lit 1⟩] with ret := 425 }

end

end ProverX64V3Clmul.Ntt.Transform
