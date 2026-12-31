module

public import ProverX64V3Clmul.Runtime.PoolSet
import ProverAsm.Heavy

/-!
# The setup of `POOL` with its address in a set, with its ends inside a run (x86-64)

- `PoolEndsOf.ends`, `PoolEnds.of_true`: the fact on the address forgotten, and the set of all addresses;
- **`PoolEnds.on_tied`**: `PoolEnds.on` where each end is one that a run from `s0` reaches inside a call of the setup, as `SetupsFrom.tied` has it for the plain contract. So the address is in `PoolSet`, or the end is in `G`, or no run from `s0` comes there.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage

public section

variable [Host] {r : Nat → MachineState} {rt : Runtime} {tb : BitVec 64} {off : Nat} {d : DataMem} {E Et G : MachineState → Prop} {W : BitVec 64 → Prop} {s0 : MachineState}

theorem PoolEndsOf.ends (h : PoolEndsOf W E rt tb off) : PoolEnds E rt tb off where
  run hS hs hc σ T m hm := (h.run hS hs hc σ T m hm).mono fun _ h ↦ h.imp_left fun ⟨h1, h2, ⟨σ', p, wp, h3, _⟩, h4⟩ ↦ ⟨h1, h2, ⟨σ', p, wp, h3⟩, h4⟩

theorem PoolEnds.of_true (h : PoolEnds E rt tb off) : PoolEndsOf (fun _ ↦ True) E rt tb off := ⟨fun hS hs hc ↦ (h.run hS hs hc).of_true⟩

/-- **The setup gives an address of the set of `r`**, or ends in `G`, or at a state that no run from `s0` reaches. `hG`: `G` has the ends of the setup that a run from `s0` reaches inside a call of it, also at a state that `r` does not have. -/
theorem PoolEnds.on_tied (h : PoolEnds (OrOff E r) rt tb off) (hG : ∀ st, SetupStopOf Et (OrOff E r) rt tb off s0 st → G st) :
    PoolEndsOf (PoolSet r rt tb off d) (fun st ↦ G st ∨ ¬ Runs Host.exe s0 st) rt tb off where
  run {S} hS hs hc σ T m hm := by
    by_cases hr : Runs Host.exe s0 ⟨m, Kraken.label! poolInitLabel⟩
    swap
    · exact .done _ (.inr (.inr hr))
    let Q : MachineData → MachineData → Prop := fun m m' ↦ (∃ σ' p wp, PoolInitPost rt S off σ T m m' σ' p wp) ∧ m'.df = false
    have stop : ∀ st, OrOff E r st → RunsBy Host.exe (Returned Q m) ⟨m, Kraken.label! poolInitLabel⟩ st → G st := fun st h1 h2 ↦ hG st (.inr ⟨S, hS, hs, σ, T, h1, m, hm, hr, h2⟩)
    by_cases hon : ∃ i, r i = ⟨m, Kraken.label! poolInitLabel⟩
    swap
    · exact .done _ (.inr (.inl (stop _ (.inr fun i hi ↦ hon ⟨i, hi⟩) (.refl _))))
    obtain ⟨i, hi⟩ := hon
    refine (eventually_runsBy (R := Returned Q m) (fun _ h ↦ .inl h) (h.run hS hs hc σ T m hm)).mono fun st ⟨h1, hb⟩ ↦ ?_
    rcases h1 with ⟨h1, h2, ⟨σ', p, wp, h3⟩, h4⟩ | h1
    swap
    · exact .inr (.inl (stop st h1 hb))
    by_cases hq : ∃ j, r j = st
    · obtain ⟨j, rfl⟩ := hq
      have hb' : Runs Host.exe ⟨m, Kraken.label! poolInitLabel⟩ (r j) := hb.mono fun _ h ↦ h.elim
      exact .inl ⟨h1, h2, ⟨σ', p, wp, h3, .inr ⟨i, j, S, T, σ, σ', wp, hS, by rw [hi], by rw [hi]; exact hm, by rw [hi]; exact hb', by rw [hi]; exact h1, by rw [hi]; exact h2, by rw [hi]; exact h3⟩⟩, h4⟩
    · exact .inr (.inl (stop st (.inr fun j hj ↦ hq ⟨j, hj⟩) hb))

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.PoolEnds.on_tied
