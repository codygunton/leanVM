module

public import ProverAsm.Transcript.X64Tier.ObserveSite.WhirCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Transcript.X64Tier.ObserveSite.WhirCuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# `add_scalar` inlined into `whir::recursive_prover_with_prepared_basis`: the walks

`wO` from the start to the call of `observe`, `wS` from its return to the call of `send`, and what their leaves show:
the arguments, the registers kept, the scalar's words at `3136(%rsp)`, its second word at `1944(%rsp)`, nothing else
written but the return slot.
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite.Whir

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis

set_option Elab.async false

@[expose] public section

sym_walk wO := run code [] cuts cO.i cO.S
sym_walk wS := run code [] cuts cS.i cS.S

theorem wO_ok : writesWithin wO.S0 limO = true ∧ (∀ q ∈ argsS, wO.S0.reg q.1 = some q.2) ∧
    (∀ q ∈ keptS.tail, wO.S0.reg q.1 = some q.2) ∧
    (∀ t < 3, ∀ i < 8, findWrite 0 (3144 + 8 * t + i) wO.S0.mem = some (.var (23 + t), i)) ∧
    ∀ i < 8, findWrite 0 (1952 + i) wO.S0.mem = some (.var 24, i) := by
  decide +kernel

theorem wS_ok : writesWithin wS.S0 limS = true ∧ (∀ q ∈ argsS, wS.S0.reg q.1 = some q.2) ∧
    (∀ q ∈ keptS.tail, wS.S0.reg q.1 = some q.2) ∧
    ∀ t < 3, ∀ i < 8, findWrite 0 (3144 + 8 * t + i) wS.S0.mem = some (.var (23 + t), i) := by
  decide +kernel

end

end ProverAsm.Transcript.X64Tier.ObserveSite.Whir
