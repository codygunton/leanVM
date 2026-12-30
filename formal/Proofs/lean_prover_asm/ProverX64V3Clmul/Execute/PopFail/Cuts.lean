module

public import ProverAsm.Runtime.X64.Fmt.Kit
public import Bridge.ProverX64V3Clmul.Code.Execute.StreamPop
public meta import Bridge.ProverX64V3Clmul.Code.Execute.StreamPop
public meta import ProverAsm.Runtime.X64.Fmt.Kit

/-!
# `Stream::pop`'s failing paths (x86-64): the cuts and the walks

`Stream::pop(out, self, len)` (RDI, RSI, EDX), ingested as `ProverX64V3Clmul.Execute.StreamPop`. Its success path is
`Execute/Pop.lean`'s; here are the three that build a `Fault::Witness` message with `format_inner`.

Region 0 is the frame: the 304 bytes below the entry's RSP (two pushes, 280 bytes of locals, a callee's return slot)
and the return address; a body offset `x` is frame offset `x + 8`. Region 1 is the result (RDI, 72 bytes), region 2 the
stream (RSI, 40 bytes, read only), region 3 the entry's `Vec` at the stream's cursor (24 bytes, read only).

| cut | directive | what |
|---|---|---|
| `entry` | `0` | the tests of the entries' pointer and of the cursor |
| `lenC` | `15` | the entry's length against `len`; `format_inner` for the wrong length |
| `noneC` | `32` | no entries: `format_inner` |
| `exhC` | `55` | past the entries: `format_inner` |
| `postN` | `41` | the message at frame offset `152`, to the result |
| `postE` | `75` | the message at `224`, to the result |
| `postL` | `109` | the message at `120`, moved to `36` |
| `copyL` | `113` | the message at `36`, to the result |

The ghosts past the entry's: 20 the entry's address, 21 the entries' pointer, 22 the cursor, 23 and 24 the name's
pointer and length, 25 the entries' count.
-/

namespace ProverX64V3Clmul.Execute.PopFail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.StreamPop

set_option Elab.async false

@[expose] public section

/-- The frame below the entry's RSP. -/
abbrev fsz : Nat := 304

/-- `len`, as the code spills it. -/
def lenS : Sym := .un .trunc .W32 (.var Reg64.rdx.idx)

/-- The entry's `Vec`: `24 · next` bytes into the entries, the pointer `p` and the cursor `n`. -/
def entryS (p n : Sym) : Sym :=
  .bin .add .W64 p (.bin .mul .W64 (.bin .add .W64 n (.bin .mul .W64 n (.lit 2))) (.lit 8))

/-- The entry. -/
def entry : Cut2 := Cut2.entry fsz [(Reg64.rdi.idx, 72), (Reg64.rsi.idx, 40)] [] [] 0 [2]

/-- The registers every cut past the entry keeps. -/
def baseRegs (r14 : Sym) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, r14), (.rbp, .var Reg64.rbp.idx), (.r12, .var Reg64.r12.idx),
    (.r13, .var Reg64.r13.idx), (.r15, .var Reg64.r15.idx)]

/-- The frame's words: the return address and the two pushed registers. -/
def frameWords : List Write :=
  [⟨0, 304, 8, .var 16⟩, ⟨0, 296, 8, .var Reg64.r14.idx⟩, ⟨0, 288, 8, .var Reg64.rbx.idx⟩]

/-- A cut before a call of `format_inner`, which returns to `ret`: the name (a `&str`) at `96`, `len` at `28`. -/
def body (i ret : Nat) (more : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (al : List (Sym × Nat × Int))
    (ro : List Nat) : Cut2 where
  i := i
  rs := [(17, 312), (Reg64.rdi.idx, 72), (Reg64.rsi.idx, 40)] ++ more
  regs := baseRegs (.var Reg64.r14.idx) ++ regs
  words := frameWords ++ [⟨0, 96, 8, .var 23⟩, ⟨0, 104, 8, .var 24⟩, ⟨0, 28, 4, lenS⟩]
  aliases := al
  dirty := [(0, 0, fsz)]
  ret := ret
  ro := ro

/-- No entries. -/
def noneC : Cut2 := body 32 41 [] [] [] [2]

/-- The cursor past the entries. -/
def exhC : Cut2 := body 55 75 [] [(.rax, .var 22), (.rdi, .var 25)] [] [2]

/-- An entry at the cursor. -/
def lenC : Cut2 :=
  body 15 109 [(20, 24)] [(.rcx, .var 21), (.rax, .var 22), (.rdx, .var Reg64.rdx.idx), (.rsi, .ptr 2 0)]
    [(entryS (.var 21) (.var 22), 3, 0)] [2, 3]

/-- A cut after a call of `format_inner`. -/
def post (i : Nat) (r14 : Sym) : Cut2 where
  i := i
  rs := [(17, 312), (Reg64.rdi.idx, 72)]
  regs := baseRegs r14
  words := frameWords
  dirty := [(0, 0, fsz)]

def postN : Cut2 := post 41 (.var Reg64.r14.idx)
def postE : Cut2 := post 75 (.ptr 0 232)
def postL : Cut2 := post 109 (.var Reg64.r14.idx)
def copyL : Cut2 := post 113 (.var Reg64.r14.idx)

/-- The ghosts the entry's walk gives. -/
def nameσ : List (Nat × Sym) := [(23, .load 2 0 8), (24, .load 2 8 8)]
def exhσ : List (Nat × Sym) := (22, .load 2 32 8) :: (25, .load 2 24 8) :: nameσ
def lenσ : List (Nat × Sym) :=
  (20, entryS (.load 2 16 8) (.load 2 32 8)) :: (21, .load 2 16 8) :: (22, .load 2 32 8) :: nameσ

sym_walk wEntry := run code (jumpTable code) [15, 32, 55] 0 entry.S
sym_walk wLen := run code (jumpTable code) [] 15 lenC.S
sym_walk wNone := run code (jumpTable code) [] 32 noneC.S
sym_walk wExh := run code (jumpTable code) [] 55 exhC.S
sym_walk wPostN := run code (jumpTable code) [] 41 postN.S
sym_walk wPostE := run code (jumpTable code) [] 75 postE.S
sym_walk wPostL := run code (jumpTable code) [113] 109 postL.S
sym_walk wCopyL := run code (jumpTable code) [] 113 copyL.S

/-! ## A leaf's copies -/

/-- Byte `j` of region `r` is the frame's byte `src` at the cut. -/
def copied (ws : List Write) (r j src : Nat) : Bool :=
  match findWrite r j ws with
  | some (.load 0 o n, t) => decide (t < n ∧ n ≤ 8 ∧ o + t = src)
  | _ => false

/-- The 16 bytes at `j` of region `r` are the frame's at `src`. -/
def copied16 (ws : List Write) (r j src : Nat) : Bool :=
  (List.range 16).all fun i ↦ copied ws r (j + i) (src + i)

/-- **A leaf that returns the fault**: its exit, the tag `5`, the message's capacity and pointer from the frame's
`src`. -/
def faultOk (A : Cut2) (S : SState) (src : Nat) : Bool :=
  exitOk fsz A.toCut S (.var 16) [(1, 0, 72)] &&
    ((List.range 4).all fun i ↦ findWrite 1 i S.mem == some (.lit 5, i)) && copied16 S.mem 1 8 src

end

public section

theorem okN : faultOk postN wPostN.S0 152 = true := by decide +kernel
theorem okE : faultOk postE wPostE.S0 224 = true := by decide +kernel
theorem okL : faultOk copyL wCopyL.S0 36 = true := by decide +kernel
theorem okMove : copied16 wPostL.S0.mem 0 36 120 = true := by decide +kernel

end

end ProverX64V3Clmul.Execute.PopFail
