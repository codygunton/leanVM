module

public import ProverAsm.Transcript.X64Tier.ObserveSite.WhirGrindCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Transcript.X64Tier.ObserveSite.WhirGrindCuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# The loop of `add_scalar` and the `grind` after it in `whir::recursive_prover_with_prepared_basis`: cuts and walks

`cP i ret`: the state of `WhirGrindCuts.cG` at directive `i`. `wA` goes from the loop's head (7687) to the call of
`add_scalar` (7691), `wB` from its return to the head or to the loop's exit (7695), `wE` from there to the call of
`grind` (7697).
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite.Whir

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis

set_option Elab.async false

@[expose] public section

/-- **The loop's cut** at `i`, the next call returning at `ret`: the frame with the `ProverState`'s address, the
callee-saved registers. -/
def cP (i ret : Nat) : Cut2 := { cG with i := i, ret := ret }

sym_walk wA := run code [] [7692] 7687 (cP 7687 7692).S
sym_walk wB := run code [(7694, 7687)] [7687, 7695] 7692 (cP 7692 7692).S
sym_walk wE := run code [] [7698] 7695 (cP 7695 7698).S

/-- The registers kept but the loop's two. -/
def savedP : List (Reg64 × Sym) := [(.rbp, .var 20), (.r12, .var 22), (.r13, .var 26), (.r14, .var 27)]

theorem wA_ok : writesWithin wA.S0 limG = true ∧ wA.S0.reg .rdi = some (.var 19) ∧
    wA.S0.reg .rsi = some (.var 21) ∧ wA.S0.reg .rsp = some (.ptr 0 0) ∧
    ∀ q ∈ savedG, wA.S0.reg q.1 = some q.2 := by
  decide +kernel

theorem wB_ok : writesWithin wB.S0 [] = true ∧ wB.S0.reg .rsp = some (.ptr 0 8) ∧
    (∀ q ∈ savedP, wB.S0.reg q.1 = some q.2) ∧
    wB.S0.reg .rbx = some (.bin .add .W64 (.lit 24) (.var 21)) ∧
    wB.S0.reg .r15 = some (.bin .add .W64 (.lit 18446744073709551592) (.var 28)) := by
  decide +kernel

theorem wB_mem : wB.S0.mem = [] := by
  decide +kernel

theorem wE_ok : writesWithin wE.S0 limG = true ∧ wE.S0.reg .rdi = some (.var 19) ∧
    wE.S0.reg .rbx = some (.var 19) ∧ wE.S0.reg .rsp = some (.ptr 0 0) ∧
    ∀ q ∈ savedP, wE.S0.reg q.1 = some q.2 := by
  decide +kernel

end

end ProverAsm.Transcript.X64Tier.ObserveSite.Whir
