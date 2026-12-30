module

public import ProverX64V3Clmul.Ntt.Transform.Cuts

/-!
# `transform`: the cuts from the first gathered pass to its dispatch's edges

The cuts after 439, each `gBase`: `base`'s regions and one more, `7`, the dispatcher's `IN_TASK` byte (ghost `81`, its
address). It is outer memory at the entry (`born`), and the code writes it at 605. The frame holds its address at
`(%rsp)`, so `.var 81` is an alias of the region's base. The walks write the frame, the source's tag (466) and this
byte (`dirtyG`).

| cut | directive | place |
| --- | --- | --- |
| `c461`, `c461k` | 461 | the pass's head; `c461k` knows the `IN_TASK` byte `0` |
| `c602` | 602 | the dispatch's head, the pass's words in the frame |
| `c722` | 722 | the inline path, `IN_TASK` set |
| `c619` | 619 | the pool's path, before `POOL` is read, `IN_TASK` set |
| `c728` | 728 | the inline call of the task closure, before it runs |
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- Where the walks from 461 write: the frame, the source's tag, the `IN_TASK` byte. -/
def dirtyG : List (Nat × Nat × Nat) := [(0, 0, 624), (3, 0, 8), (7, 0, 1)]

/-- The regions: `base`'s and the `IN_TASK` byte. -/
def gaRs : List (Nat × Nat) := entry.rs ++ [stkR, (81, 1)]

/-- The aliases: the stack argument's, and `IN_TASK`'s address the region's base. -/
def gaA : List (Sym × Nat × Int) := [(.ptr 0 632, 6, 0), (.var 81, 7, 0)]

/-- The words of every cut from 461 on: the source's tag `t`, `TOPOLOGY`'s `Once` word, the saved registers, the
plan's words, the address of the source's words from `16`, `IN_TASK`'s address at `(%rsp)`. -/
def gaW (t : Sym) : List Write :=
  [⟨3, 0, 8, t⟩, ⟨5, 16, 4, .lit 0⟩] ++ savedW ++ argW ++ logW ++ storedW ++
    [⟨0, 32, 8, .var 21⟩, ⟨0, 64, 8, .var 26⟩] ++ gW ++ [⟨0, 320, 8, .ptr 3 16⟩, ⟨0, 8, 8, .var 81⟩]

/-- The fields of a cut from 461 on, the source's tag `t`. -/
def gBase (t : Sym) (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 where
  i := i
  rs := gaRs
  regs := (.rsp, .ptr 0 8) :: regs
  words := gaW t ++ words
  dirty := dirtyG
  born := [7]
  labels := entry.labels
  ro := [1, 2, 5, 6]
  aliases := gaA

/-- The registers at 461: RBP `log_d`, R9 the pass's first layer (ghost `80`), R12 the passes' end. -/
def regs461 : List (Reg64 × Sym) := [(.rbp, .var 21), (.r9, .var 80), (.r12, .var 26)]

/-- **A gathered pass's head** (`.L…_80`, directive `461`): the source's tag the ghost `82`; `208(%rsp)` is
16-aligned. -/
def c461 : Cut2 := { gBase (.var 82) 461 regs461 [] with bounds := [alignFactAt 0 216 16] }

/-- `c461` with the `IN_TASK` byte `0`. -/
def c461k : Cut2 :=
  { gBase (.var 82) 461 regs461 [⟨7, 0, 1, .lit 0⟩] with bounds := [alignFactAt 0 216 16] }

/-- The frame words a pass writes before its dispatch: the address of the window's words (`80(%rsp)`), `136(%rsp)`, the
job's environment (`208(%rsp)` to `232(%rsp)`: the pass, the window, the table, the address `80(%rsp)`), the pass's 24
words from `320(%rsp)`, the word at `8(%rsp)`, the stream byte. The first layer is at `96(%rsp)`. -/
def passW : List Write :=
  [⟨0, 104, 8, .var 80⟩, ⟨0, 88, 8, .var 100⟩, ⟨0, 144, 8, .var 101⟩, ⟨0, 216, 8, .ptr 0 328⟩,
    ⟨0, 224, 8, .ptr 1 0⟩, ⟨0, 232, 8, .ptr 2 0⟩, ⟨0, 240, 8, .ptr 0 88⟩, ⟨0, 16, 8, .var 130⟩,
    ⟨0, 520, 1, .var 131⟩] ++ (List.range 24).map fun i => ⟨0, 328 + 8 * i, 8, .var (106 + i)⟩

/-- **The pass's dispatch's head** (directive `602`): R12 the pass's layers (ghost `83`), R14 its step (`84`), RBX's low
byte the batch's test (`85`), R15 the batch (`86`). -/
def c602 : Cut2 :=
  gBase (.lit 0) 602 [(.r12, .var 83), (.r13, .lit 0), (.r14, .var 84), (.rbx, .var 85), (.r15, .var 86)]
    (passW ++ [⟨7, 0, 1, .lit 0⟩])

/-- The registers after the head: R13 the task count (ghost `87`). -/
def regsN : List (Reg64 × Sym) := [(.r12, .var 83), (.r13, .var 87), (.r14, .var 84), (.r15, .var 86)]

/-- **The inline path** (`.L…_118`, directive `722`), `IN_TASK` set. -/
def c722 : Cut2 := gBase (.lit 0) 722 regsN (passW ++ [⟨7, 0, 1, .lit 1⟩])

/-- **The pool's path** (directive `619`), `IN_TASK` set, before `POOL`'s `Once` word is read. -/
def c619 : Cut2 := gBase (.lit 0) 619 regsN (passW ++ [⟨7, 0, 1, .lit 1⟩])

/-- **The inline call of the pass's task closure** (directive `728`), before it runs: RDI the job's environment, RSI
`0`, RDX the task count. -/
def c728 : Cut2 :=
  { gBase (.lit 0) 728 ([(.rdi, .ptr 0 216), (.rsi, .lit 0), (.rdx, .var 87)] ++ regsN)
      (passW ++ [⟨7, 0, 1, .lit 1⟩]) with ret := 729 }

end

end ProverX64V3Clmul.Ntt.Transform
