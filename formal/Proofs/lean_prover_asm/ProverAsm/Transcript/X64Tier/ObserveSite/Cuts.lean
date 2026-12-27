module

public import ProverAsm.Transcript.X64Tier.Init.Cuts
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `add_scalar` inlined into `leaf::prove_balance` (5909 to 5925): the cuts

`cO` the start, whose walk ends at the call of `observe` (5918); `cS` its return (5919), whose walk ends at the call of
`send` (5924). Region 0 is the callee's return slot and the frame's 2528 bytes, so the slot `o(%rsp)` is its offset
`o + 8`; region 1 of `cO` is the scalar. Ghosts: 17 the frame region's base, 18 the scalar's address, 19 the
`ProverState`'s, 20 to 22 RBP, R13, R14, 23 to 25 the scalar's words.
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The cuts' directives: the two calls' returns. -/
def cuts : List Nat := [5919, 5925]

/-- The registers the fragment keeps. -/
def keptS : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .var 20), (.r13, .var 21), (.r14, .var 22)]

/-- **The start.** -/
def cO : Cut2 where
  i := 5909
  rs := [(17, 2536), (18, 24)]
  regs := keptS
  words := [⟨0, 64, 8, .ptr 1 0⟩, ⟨0, 2528, 8, .var 19⟩]
  ret := 5919

/-- The scalar's words in registers. -/
def wordsR : List (Reg64 × Nat) := [(.rbx, 0), (.r15, 1), (.r12, 2)]

/-- **After `observe`.** -/
def cS : Cut2 where
  i := 5919
  rs := [(17, 2536)]
  regs := keptS ++ [(.rbx, .var 23), (.r15, .var 24), (.r12, .var 25)]
  words := [⟨0, 2528, 8, .var 19⟩]
  ret := 5925

/-- What a walk writes: the return slot and the spilled scalar. -/
def lim : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 280, 304)]

/-- The registers at both calls. -/
def argsS : List (Reg64 × Sym) := [(.rdi, .var 19), (.rsi, .ptr 0 280), (.rsp, .ptr 0 0)]

end

end ProverAsm.Transcript.X64Tier.ObserveSite
