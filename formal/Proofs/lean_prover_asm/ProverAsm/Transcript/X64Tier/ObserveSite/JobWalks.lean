module

public import ProverAsm.Transcript.X64Tier.ObserveSite.JobCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Transcript.X64Tier.ObserveSite.JobCuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `add_scalar` inlined into `leaf::prove_balance`: the walks of a job's value and of a table's value

For each fragment `wO` runs from the start to the call of `observe` and `wS` from its return to the call of `send`.
Their
leaves show the arguments, the registers kept, the scalar's words at `272(%rsp)` before each call that reads them there,
and nothing else written but the return slot and, for a table's value, the count at `32(%rsp)`.
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

namespace Job

sym_walk wO := run code [] cuts cO.i cO.S
sym_walk wS := run code [] cuts cS.i cS.S

theorem wO_ok : writesWithin wO.S0 limO = true ∧ (∀ q ∈ argsO, wO.S0.reg q.1 = some q.2) ∧
    ∀ q ∈ keptS.tail, wO.S0.reg q.1 = some q.2 := by
  decide +kernel

theorem wS_ok : writesWithin wS.S0 limS = true ∧ (∀ q ∈ argsS, wS.S0.reg q.1 = some q.2) ∧
    (∀ q ∈ keptS.tail, wS.S0.reg q.1 = some q.2) ∧
    ∀ t < 3, ∀ i < 8, findWrite 0 (280 + 8 * t + i) wS.S0.mem = some (.var (23 + t), i) := by
  decide +kernel

end Job

namespace Share

sym_walk wO := run code [] cuts cO.i cO.S
sym_walk wS := run code [] cuts cS.i cS.S

theorem wO_ok : writesWithin wO.S0 limO = true ∧ (∀ q ∈ argsS, wO.S0.reg q.1 = some q.2) ∧
    (∀ q ∈ keptS.tail, wO.S0.reg q.1 = some q.2) ∧
    (∀ t < 3, ∀ i < 8, findWrite 0 (280 + 8 * t + i) wO.S0.mem = some (.var (23 + t), i)) ∧
    ∀ i < 8, findWrite 0 (40 + i) wO.S0.mem = some (.lit 16, i) := by
  decide +kernel

theorem wS_ok : writesWithin wS.S0 limS = true ∧ (∀ q ∈ argsS, wS.S0.reg q.1 = some q.2) ∧
    (∀ q ∈ keptS.tail, wS.S0.reg q.1 = some q.2) ∧ wS.S0.reg .r14 = some (.lit 16) ∧
    ∀ t < 3, ∀ i < 8, findWrite 0 (280 + 8 * t + i) wS.S0.mem = some (.var (23 + t), i) := by
  decide +kernel

end Share

end

end ProverAsm.Transcript.X64Tier.ObserveSite
