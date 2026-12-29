module

public import Elf.X64.Sym.Cfg.Cut2
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# `add_scalar` inlined into `whir::recursive_prover_with_prepared_basis` (3193 to 3208): the cuts

`cO` the start, whose walk ends at the call of `observe` (3200); `cS` its return (3201), whose walk ends at the call of
`send` (3207). Region 0 is the callee's return slot and the frame's 7832 bytes, so the slot `o(%rsp)` is its offset
`o + 8`. Ghosts: 17 the region's base, 19 the `ProverState`'s address, 20 to 22 RBP, RBX, R12, 23 to 25 the scalar's
words.
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite.Whir

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The cuts' directives: the two calls' returns. -/
def cuts : List Nat := [3201, 3208]

/-- The registers the fragment keeps: the scalar's first and last word are in R14 and R13, the spill slot's address is
in R15. -/
def keptS : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .var 20), (.rbx, .var 21), (.r12, .var 22), (.r13, .var 25), (.r14, .var 23),
    (.r15, .ptr 0 3144)]

/-- **The start.** -/
def cO : Cut2 where
  i := 3193
  rs := [(17, 7840)]
  regs := keptS ++ [(.r11, .var 24)]
  words := [⟨0, 7832, 8, .var 19⟩]
  ret := 3201

/-- **After `observe`**: the scalar's second word is in its slot. -/
def cS : Cut2 where
  i := 3201
  rs := [(17, 7840)]
  regs := keptS
  words := [⟨0, 7832, 8, .var 19⟩, ⟨0, 1952, 8, .var 24⟩]
  ret := 3208

/-- What both walks write: the return slot and the spilled scalar. -/
def limS : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 3144, 3168)]

/-- What the first walk writes: also the scalar's second word in its slot. -/
def limO : List (Nat × Nat × Nat) := limS ++ [(0, 1952, 1960)]

/-- The registers at both calls. -/
def argsS : List (Reg64 × Sym) := [(.rdi, .var 19), (.rsi, .ptr 0 3144), (.rsp, .ptr 0 0)]

end

end ProverAsm.Transcript.X64Tier.ObserveSite.Whir
