module

public import ProverAsm.Transcript.X64Tier.ObserveSite.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Transcript.X64Tier.ObserveSite.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `add_scalar` inlined into `leaf::prove_balance`: the walks

`wO` from the start to the call of `observe`, `wS` from its return to the call of `send`, and what their leaves show:
the arguments, the registers kept, the scalar's words at `272(%rsp)`, nothing else written but the return slot.
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

sym_walk wO := run code [] cuts cO.i cO.S
sym_walk wS := run code [] cuts cS.i cS.S

theorem wO_ok : writesWithin wO.S0 lim = true ∧ (∀ q ∈ argsS, wO.S0.reg q.1 = some q.2) ∧
    (∀ q ∈ keptS.tail, wO.S0.reg q.1 = some q.2) ∧
    (∀ q ∈ wordsR, wO.S0.reg q.1 = some (.load 1 (8 * q.2) 8)) ∧
    ∀ t < 3, ∀ i < 8, findWrite 0 (280 + 8 * t + i) wO.S0.mem = some (.load 1 (8 * t) 8, i) := by
  decide +kernel

theorem wS_ok : writesWithin wS.S0 lim = true ∧ (∀ q ∈ argsS, wS.S0.reg q.1 = some q.2) ∧
    (∀ q ∈ keptS.tail, wS.S0.reg q.1 = some q.2) ∧
    ∀ t < 3, ∀ i < 8, findWrite 0 (280 + 8 * t + i) wS.S0.mem = some (.var (23 + t), i) := by
  decide +kernel

end

end ProverAsm.Transcript.X64Tier.ObserveSite
