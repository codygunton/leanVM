module

public import ProverAsm.Transcript.X64Tier.ObserveSite.WhirCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Transcript.X64Tier.ObserveSite.WhirCuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# The call of `grind` in `whir::recursive_prover_with_prepared_basis` (3208 to 3210): the cut and the walk

`cG` is the return of the inlined `add_scalar`; its walk `wG` loads the `ProverState`'s address and ends at the call of
`grind` (3209). Region 0 and the ghosts are `WhirCuts`'s.
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite.Whir

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis

set_option Elab.async false

@[expose] public section

/-- The callee-saved registers, which the walk keeps. -/
def savedG : List (Reg64 × Sym) :=
  [(.rbp, .var 20), (.rbx, .var 21), (.r12, .var 22), (.r13, .var 26), (.r14, .var 27), (.r15, .var 28)]

/-- **Before the call of `grind`.** -/
def cG : Cut2 where
  i := 3208
  rs := [(17, 7840)]
  regs := (.rsp, .ptr 0 8) :: savedG
  words := [⟨0, 7832, 8, .var 19⟩]
  ret := 3210

/-- What the walk writes: the return slot. -/
def limG : List (Nat × Nat × Nat) := [(0, 0, 8)]

sym_walk wG := run code [] [3210] cG.i cG.S

theorem wG_ok : writesWithin wG.S0 limG = true ∧ wG.S0.reg .rdi = some (.var 19) ∧
    wG.S0.reg .rsp = some (.ptr 0 0) ∧ ∀ q ∈ savedG, wG.S0.reg q.1 = some q.2 := by
  decide +kernel

end

end ProverAsm.Transcript.X64Tier.ObserveSite.Whir
