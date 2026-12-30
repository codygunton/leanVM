module

public import Elf.X64.Sym.Cfg.At2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.At2
public import ProverAsm.Runtime.X64.EnvLookup.Env
public import Bridge.ProverX64V3Clmul.Code.Runtime.EnvVarInner
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.EnvVarInner
public import Bridge.ProverX64V3Clmul.Code.Runtime.Getenv0
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.Getenv0

/-!
# The lookup of `DBG_PROF`: the cuts and the walks

`Inner`: `std::env::var::inner(res, key, len)` (RDI, RSI, RDX), a frame of 464 bytes. It copies the key to `16` of its frame, looks for a zero byte
among the 9 bytes there, and calls the closure, whose result is at `400`. `Closure`: `std::sys::env::unix::getenv::{closure#0}(out, key)`
(RDI, RSI), a frame of 48 bytes. It takes `ENV_LOCK` for reading around the C library's `getenv`.

The cuts are the entries and the calls' returns. A cut knows the values that hold when `DBG_PROF` is unset and the lock is free. The GOT slot of
`strlen` is no region of the closure's cuts, so the walk stops at its call, which a null `getenv` does not reach.
-/

namespace ProverAsm.Runtime.X64.EnvLookup

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

namespace Closure

open ProverX64V3Clmul.Runtime.Getenv0

@[expose] public section

/-- The entry: `out` (RDI), `ENV_LOCK`, free, and `getenv`'s slot, read only. -/
def entry : Cut2 := Cut2.entry 48 [(5, 24)] [(envLockLabel, 12), (gotLabel "getenv", 8)]
  [⟨2, 0, 4, .lit 0⟩, ⟨3, 0, 8, .label "getenv"⟩] 19 [3]

/-- After `getenv`, RAX the ghost 20: the lock is held by one reader. -/
def post : Cut2 where
  i := 19
  rs := [(17, 56), (5, 24), (18, 12), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 40), (.rbx, .ptr 1 0), (.r13, .var 13), (.rax, .var 20)]
  words := [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 7⟩, ⟨0, 32, 8, .var 15⟩, ⟨0, 24, 8, .var 14⟩, ⟨0, 16, 8, .var 12⟩, ⟨0, 8, 8, .var 1⟩,
    ⟨2, 0, 4, .lit 1⟩]
  dirty := [(0, 0, 48), (2, 0, 4)]
  labels := [(envLockLabel, 2), (gotLabel "getenv", 3)]
  ro := [3]

end

sym_walk wEntry := run code jumpTargets [60] entry.i entry.S

sym_walk wPost := run code jumpTargets [64] post.i post.S

end Closure

namespace Inner

open ProverX64V3Clmul.Runtime.EnvVarInner

@[expose] public section

/-- The entry: the result's first 16 bytes (RDI) and `memcpy`'s slot, read only. -/
def entry : Cut2 := Cut2.entry 464 [(5, 16)] [(gotLabel "memcpy", 8)] [⟨2, 0, 8, .label "memcpy"⟩] 12 [2]

/-- The frame's words: the return address and the saved registers. -/
def saved : List Write :=
  [⟨0, 464, 8, .var 16⟩, ⟨0, 456, 8, .var 7⟩, ⟨0, 448, 8, .var 15⟩, ⟨0, 440, 8, .var 14⟩, ⟨0, 432, 8, .var 12⟩, ⟨0, 424, 8, .var 1⟩]

/-- The registers inside the function. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 456), (.rbx, .ptr 1 0), (.r13, .var 13)]

/-- The key's copy, byte by byte. -/
def keyW : List Write :=
  [⟨0, 16, 1, .lit 68⟩, ⟨0, 17, 1, .lit 66⟩, ⟨0, 18, 1, .lit 71⟩, ⟨0, 19, 1, .lit 95⟩, ⟨0, 20, 1, .lit 80⟩,
    ⟨0, 21, 1, .lit 82⟩, ⟨0, 22, 1, .lit 79⟩, ⟨0, 23, 1, .lit 70⟩]

/-- A cut inside the function at `i`, its calls returning to `ret`. -/
def mid (i ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 where
  i := i
  rs := [(17, 472), (5, 16), (18, 8)]
  regs := regs
  words := words
  dirty := [(0, 0, 464)]
  labels := [(gotLabel "memcpy", 2)]
  ret := ret
  ro := [2]

/-- After `memcpy`, the length (ghost 3) as the entry gave it. -/
def copied : Cut2 := mid 12 29 ((.r14, .var 3) :: body) saved

/-- After `memcpy`, the length and the key's copy known. -/
def key : Cut2 := mid 12 29 ((.r14, .lit 8) :: body) (keyW ++ saved)

/-- After the closure. -/
def back : Cut2 := mid 29 0 body saved

/-- After the closure, its result known: no value. -/
def none : Cut2 := mid 29 0 body (⟨0, 400, 8, .lit 18446744073709551615⟩ :: saved)

end

sym_walk wEntry := run code jumpTargets [] entry.i entry.S

sym_walk wKey := run code jumpTargets [] key.i key.S

sym_walk wNone := run code jumpTargets [] none.i none.S

end Inner

end ProverAsm.Runtime.X64.EnvLookup
