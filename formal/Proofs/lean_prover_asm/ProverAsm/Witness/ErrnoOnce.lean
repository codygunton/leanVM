module

public import ProverAsm.Runtime.X64.Topology.Out
import ProverX64V3Clmul.Runtime.TraceBack
import ProverX64V3Clmul.Runtime.TraceOff
import ProverAsm.Heavy

/-!
# `ErrnoFrom` names one address (x86-64)

`ErrnoFrom m e` says that `__errno_location`, called from `m`, returns `e`. **`errnoFrom_unique`**: where the run ends at `m`'s return address, at most one `e` is so named. **`errnoFrom_refused`**: so any other address than the one that the library's contract names is refused.

**Not said**: the same for a return address with code, from which a later place of the run can be at this address again.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk
open ProverX64V3Clmul.DispKit (Trace eventually_iff_traces)

public section

variable [Host] {m : MachineData} {e e' : BitVec 64}

/-- **Two addresses that `__errno_location` returns from `m` are one**, if no step starts at `m`'s return address. `hlv`: each call of the library has an answer. `hb`: `m` is a state of the host's thread. -/
theorem errnoFrom_unique (hlv : ∀ s : MachineState, Host.library.entry s.pc → ∃ t, Host.library.ans s t) (hb : m.fsBase = Host.tp) (stuck : ∀ d Q, ¬ Host.step ⟨d, retOf m⟩ Q) (h : ErrnoFrom m e) (h' : ErrnoFrom m e') : e = e' := by
  refine Classical.byContradiction fun hne ↦ ?_
  have all := (eventually_iff_traces hlv hb).mp h
  have all' := (eventually_iff_traces hlv hb).mp h'
  obtain ⟨t, ht, h0⟩ := ProverX64V3Clmul.DispKit.trace_exists hlv ⟨m, Kraken.label! "__errno_location"⟩
  obtain ⟨i, hi, ei⟩ := all t ht h0
  obtain ⟨j, hj, ej⟩ := all' t ht h0
  have stay : ∀ {n : Nat}, (t n).pc = retOf m → ∀ l, n ≤ l → t l = t n := fun {n} hp ↦ Trace.stays_from ht (by
    have hs := stuck (t n).data
    rw [← hp] at hs
    exact hs)
  refine hne (ei.symm.trans (.trans ?_ ej))
  rcases Nat.le_total i j with h | h
  · rw [stay hi.1 j h]
  · rw [stay hj.1 i h]

/-- **A wrong address is refused**, at a call that meets the library's contract and returns to where the run ends. -/
theorem errnoFrom_refused {rt : Runtime} {S : Nat} {σ : RtState} (hlv : ∀ s : MachineState, Host.library.entry s.pc → ∃ t, Host.library.ans s t) (hb : m.fsBase = Host.tp) (hL : ErrnoLocationSpec rt S e) (hm : CallPre rt S σ m)
    (stuck : ∀ d Q, ¬ Host.step ⟨d, retOf m⟩ Q) (hne : e' ≠ e) : ¬ ErrnoFrom m e' :=
  fun h ↦ hne (errnoFrom_unique hlv hb stuck h (errnoFrom hL hm))

end

end ProverAsm.Runtime.Topo

#guard_axioms ProverAsm.Runtime.Topo.errnoFrom_unique
#guard_axioms ProverAsm.Runtime.Topo.errnoFrom_refused
