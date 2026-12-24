module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteWith
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteWith

/-!
# `execute_with`'s cuts

The cuts of `execute::execute_with`'s walk (`Shim/ExecuteWith.lean` describes the proof and runs
the walks). Region `0` is the frame (`680` bytes from ghost `17`: the callees' return slot, the
616-byte frame, the six pushes and the return address; the frame's offset `o` is region offset
`o + 8`, RSP `8` above the base past the pushes), `1` the result's 296 bytes (RDI at the entry),
`2` the lanes' `Vec` (R9 at the entry, 24 bytes).

The ghosts past the entry's: `20` to `22` the `Vec`'s capacity, buffer and length after the first
`execute_once`, `30` to `66` the 37 words of an `execute_once`'s result (at `320(%rsp)` after the
first, `24(%rsp)` after the second).
-/

namespace ProverX64V3Clmul.Shim.ExecuteWith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.ExecuteExecuteWith (code)

set_option Elab.async false

@[expose] public section

/-- The frame's size: the callees' return slot, the 616-byte frame and the six pushes. -/
abbrev frameSize : Nat := 672

/-- The pushed callee-saved registers and the return address. -/
def keepWords : List Write :=
  [⟨0, 624, 8, .var Reg64.rbx.idx⟩, ⟨0, 632, 8, .var Reg64.r12.idx⟩,
    ⟨0, 640, 8, .var Reg64.r13.idx⟩, ⟨0, 648, 8, .var Reg64.r14.idx⟩,
    ⟨0, 656, 8, .var Reg64.r15.idx⟩, ⟨0, 664, 8, .var Reg64.rbp.idx⟩, ⟨0, 672, 8, .var 16⟩]

/-- `n` words of ghosts `g0, g0 + 1, …` from region `r`'s offset `off`. -/
def wordsOf (r off g0 n : Nat) : List Write :=
  (List.range n).map fun j => ⟨r, off + 8 * j, 8, .var (g0 + j)⟩

/-- The memory results of a call: `n` words of ghosts from `g0` at region `r`'s offset `off`. -/
def resOf (r off g0 n : Nat) : List (Nat × Nat × Nat) :=
  (List.range n).map fun j => (r, off + 8 * j, g0 + j)

/-- The first `execute_once`'s result at `320(%rsp)`: ghosts `30` to `66`. -/
def slot1W : List Write := wordsOf 0 328 30 37

/-- The second `execute_once`'s result at `24(%rsp)`: ghosts `30` to `66`. -/
def slot2W : List Write := wordsOf 0 32 30 37

/-- The lanes' `Vec` after the first `execute_once`: ghosts `20` to `22`. -/
def vecW : List Write := wordsOf 2 0 20 3

/-- The entry: the frame, the result at RDI, the `Vec` at R9, its length `0`; the call of
`execute_once` returns to directive 19. -/
def entry : Cut2 :=
  Cut2.entry frameSize [(Reg64.rdi.idx, 296), (Reg64.r9.idx, 24)] [] [⟨2, 16, 8, .lit 0⟩] 19

/-- The registers past the prologue: RBX the result, R14 the `Vec`, RBP, R13, R12 and R15 the
program, the witness, its length and the public input. -/
def regsK : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .ptr 2 0), (.rbp, .var Reg64.rsi.idx),
    (.r13, .var Reg64.rdx.idx), (.r12, .var Reg64.rcx.idx), (.r15, .var Reg64.r8.idx)]

/-- A cut past the entry: the regions, the registers past the prologue, the pushed registers; the
frame and the `Vec` dirty. -/
def mk (i : Nat) (words : List Write) (ret : Nat := 0) : Cut2 where
  i := i
  ret := ret
  rs := [(17, frameSize + 8), (Reg64.rdi.idx, 296), (Reg64.r9.idx, 24)]
  regs := regsK
  words := keepWords ++ words
  dirty := [(0, 0, frameSize), (2, 0, 24)]

/-- After the first `execute_once`: the `Vec`'s length at the call at `16(%rsp)` (`0`), the `Vec`,
the result at `320(%rsp)`; the call of the rerun returns to directive 59. -/
def after1 : Cut2 := mk 19 (⟨0, 24, 8, .lit 0⟩ :: vecW ++ slot1W) (ret := 59)

/-- After the second `execute_once`: its result at `24(%rsp)`; `expect`'s panic would return to
directive 115. -/
def after2 : Cut2 := mk 59 slot2W (ret := 115)

/-- The cuts of the walks. -/
def cuts : List Nat := [19, 59]

end

end ProverX64V3Clmul.Shim.ExecuteWith
