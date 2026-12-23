module

public import ProverAsm.Bus.X64.Products.VMessage.Loop.Cuts

/-!
# `vertical::message`'s task: the search's cuts

`covered(ones, 16 g..16 g + 16)`, the binary search the code inlines (`partition_point`), from the
loop's body `lc`:

- `sp` (directive 84, the probe's load): RAX `16 g` (ghost 38), RCX the middle (39), RSI the base
  (40), RDX the size (41), RDI the half (42), R8 `16 mid` (43); the run there (region 8, ghost 44);
- `sf` (directive 93, the last probe's load): RCX the base, RSI `16 base`, the run there;
- `se` (directive 99, the run's end's load): RAX `16 g + 16`, RDX `16 idx`; the end of the run before
  the index (region 8, 8 bytes);
- `sn` (directive 101, `.LBB396_9`): the group not covered, the head's state.
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Bus.X64.Products.Closure

@[expose] public section

/-- A cut of the search at `i`: the head's state, the registers `regs`, the run as region 8 at
`a`, `n` bytes. -/
def mkS (i : Nat) (regs : List (Reg64 × Sym)) (a : Sym) (n : Nat) : Cut2 where
  i := i
  rs := baseRs ++ [(44, n)]
  regs := head.regs ++ regs
  words := head.words
  labels := head.labels
  aliases := head.aliases ++ [(a, 8, 0)]
  bounds := head.bounds
  ro := head.ro ++ [8]
  born := head.born
  dirty := head.dirty

/-- The probe. -/
def sp : Cut2 :=
  mkS 84 [(.rax, .var 38), (.rcx, .var 39), (.rsi, .var 40), (.rdx, .var 41), (.rdi, .var 42), (.r8, .var 43)]
    (.bin .add .W64 (.var 31) (.var 43)) 16

/-- The last probe. -/
def sf : Cut2 :=
  mkS 93 [(.rax, .var 38), (.rcx, .var 39), (.rsi, .var 43), (.rdx, .lit 0)]
    (.bin .add .W64 (.var 31) (.var 43)) 16

/-- The run's end. -/
def se : Cut2 :=
  mkS 99 [(.rax, .var 38), (.rdx, .var 43)]
    (.bin .add .W64 (.bin .add .W64 (.var 31) (.var 43)) (.lit 18446744073709551608)) 8

/-- The group not covered. -/
def sn : Cut2 := { head with i := 101 }

end

end ProverAsm.Bus.X64.Products.VMessage
