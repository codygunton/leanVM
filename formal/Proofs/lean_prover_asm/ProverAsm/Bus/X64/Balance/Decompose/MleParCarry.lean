module

public import ProverAsm.Bus.X64.Balance.Decompose.MleParEnv
public import ProverAsm.Bus.X64.Balance.Decompose.Facts

/-!
# `mle_eval_par`'s call in `prove_balance`: stage 1, what the runtime and `Kept` carry

`MleParEnv`'s read-only regions are data memory that no runtime block of the entry or since owns. At a cut with
`PSideGIn`'s `RtAt rt (widen a σ0) m0 σ d` and `Kept m0.dmem d.dmem`, those clauses of the entry's
`RodataSafe` hold at `(σ, d)` (`RoOwn`, `roOwn_carry`): a byte mapped at the entry is not one the runtime has
handed out since (`σ.own p → σ0.own p ∨ Unm m0 p`), and stays mapped (`Kept`).

`PSideGIn` counts the runtime from `widen a σ0`, whose extra blocks are the transcript's; `roOwn_carry` takes the
base runtime `σ0` as given, so applying it there needs the regions apart from `a.ps.regions` (stage 2).

**Open until stage 3**: the pool clauses of `RodataSafe` (`¬PoolMem`), `SharedApart`, `PoolReady`, and the
`tls_index` and `IN_TASK` words are about the current memory's values and are not carried here (stage 2); the
call's bridge (`cJc_bridge`) and the joint witness are stage 3.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance

@[expose] public section

section
variable [Kraken.Labels]

/-- **The regions `rs` are mapped and none of their bytes is the runtime's**: `RodataSafe`'s clauses about
data memory and the runtime, not the pool's. -/
def RoOwn (σ : RtState) (d : DataMem) (rs : List (BitVec 64 × Nat)) : Prop :=
  ∀ r ∈ rs, Mapped d r.1 r.2 ∧ ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i)

omit [Kraken.Labels] in
/-- `RodataSafe`'s runtime clauses. -/
theorem RodataSafe.roOwn {σ : RtState} {pool wp : BitVec 64} {T : Nat} {d : DataMem}
    {rs : List (BitVec 64 × Nat)} (h : RodataSafe σ pool wp T d rs) : RoOwn σ d rs :=
  fun r hr => ⟨(h r hr).1, fun i hi => (h r hr).2 i hi |>.1⟩

/-- **A byte mapped at the entry and not the runtime's then is not the runtime's at `σ`.** -/
theorem not_own_of_rtAt {rt : Runtime} {σ0 σ : RtState} {m0 d : MachineData}
    (hrt : RtAt rt σ0 m0 σ d) {p : BitVec 64} (hm : (m0.dmem.get? p).isSome) (h0 : ¬σ0.own p) : ¬σ.own p :=
  fun ho => (hrt.2.2 p ho).elim h0 fun hu => by
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at hm
    cases hm

/-- **Stage 1: the entry's `RodataSafe` gives `RoOwn` at a later cut**, from the runtime at `σ` counted from the
entry (`RtAt`) and the memory kept. -/
theorem roOwn_carry {rt : Runtime} {σ0 σ : RtState} {m0 d : MachineData} {pool wp : BitVec 64} {T : Nat}
    {rs : List (BitVec 64 × Nat)} (hrt : RtAt rt σ0 m0 σ d) (hk : Kept m0.dmem d.dmem)
    (hs : RodataSafe σ0 pool wp T m0.dmem rs) : RoOwn σ d.dmem rs := fun r hr =>
  ⟨fun i hi => hk _ ((hs r hr).1 i hi), fun i hi =>
    not_own_of_rtAt hrt ((hs r hr).1 i hi) ((hs r hr).2 i hi).1⟩

end

end

end ProverAsm.Bus.X64.Balance.Decompose
