module

public import ProverAsm.Witness.SetupConditions
public import ProverX64V3Clmul.Runtime.CutHost
import ProverX64V3Clmul.Execute.ExecOnce.ExitUnmask
import ProverX64V3Clmul.Runtime.DispKit.LibDf
import ProverAsm.Heavy

/-!
# The named ends of `POOL`'s setup, for a stretch that is taken at a host with masked code (x86-64)

A stretch that ends at a place inside a function is taken at the host with data at this place. If it sets the pool up, the setup's contract has to hold there, with ends that are ends at the first host.

- **`PoolCodeAt`**: the code and the library of `POOL`'s setup (`PoolLibrary`) at the host with data at the directive `n`. It says that the setup, the library and a new thread's start do not pass this place. It is no consequence of the same facts at the first host: a contract says where a call ends, and not which addresses it
  passes. The setup's own code is the same at both hosts if it does not hold the directive `n`. So what is asked is on the library, and on a new thread's start;
- **`poolNamed_mask`**: then the setup's contract holds there, and each of its ends is a named end at the first host (`NamedSetupStop`), on a run from `s0`.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open ProverAsm.Witness.ColdCall (PoolLibrary)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.ExecOnce (runsBy_unmask reaches_unmask dtorNoMemory_unmask)

/-- **The code and the library of `POOL`'s setup at the host with data at the directive `n`.** `kl`: the place of the closure that makes the threads. -/
@[expose] public def PoolCodeAt [H : Host] (n : Nat) (rt : Runtime) (tb : BitVec 64) (off kl : Nat) : Prop :=
  ∃ (Sp S0 k0 k1 St lib : Nat) (A : Attrs) (K : PthreadKeys), @PoolLibrary (cutHost H n) rt Sp S0 k0 k1 kl St lib tb off A K (@StartRefused (@instLabelsOfHost (cutHost H n)))

/-- **The setup entered at `m`** returns, or is at a named end, at a state of a run from the entry with no return before. -/
private theorem poolSetup_runs [Host] {Sp S0 k0 k1 kl St lib S off T : Nat} {A : Attrs} {K : PthreadKeys} {rt : Runtime} {tb : BitVec 64} {σ : RtState} {m : MachineData} (P : PoolLibrary rt Sp S0 k0 k1 kl St lib tb off A K StartRefused)
    (h : PoolSystem ⟨m, Kraken.label! poolInitLabel⟩) (hS : rt.budget ≤ S) (hm : PoolInitPre rt S σ T tb off m) :
    Eventually (step1 Host.exe) (fun st ↦ (Returned (fun m m' ↦ (∃ σ' p wp, PoolInitPost rt S off σ T m m' σ' p wp) ∧ m'.df = false) m st ∨ PoolSetupEnd kl StartRefused ⟨m, Kraken.label! poolInitLabel⟩ st) ∧
      RunsBy Host.exe (Returned (fun m m' ↦ (∃ σ' p wp, PoolInitPost rt S off σ T m m' σ' p wp) ∧ m'.df = false) m) ⟨m, Kraken.label! poolInitLabel⟩ st) ⟨m, Kraken.label! poolInitLabel⟩ := by
  have hc := (poolSetup_ends h.processors h.ids h.attrs P.budget P.entry P.once P.loop P.pool P.spawn P.stack P.stack' P.malloc P.realloc P.memalign P.memcpy P.cxa P.tls P.plt).up hS σ T m hm
  exact eventually_runsBy (fun _ h ↦ .inl h) (eventually_tied hc)

section
variable [H : Host] {N : Nat → Prop} [DecidablePred N] {s0 st : MachineState} {l : Label} {e : Int64} {C : BitVec 32 → Prop} {kl : Nat}

private theorem runGave_unmask (h : @RunGave (H.mask N) s0 C l e st) : RunGave s0 C l e st := by
  obtain ⟨c, h1, h2, h3, r, h4, h5, h6⟩ := h
  rw [mask_inst] at h2
  exact ⟨c, runsBy_unmask h1, h2, h3, r, h4, runsBy_unmask h5, runsBy_unmask h6⟩

private theorem runRefused_unmask (h : @RunRefused (H.mask N) s0 l e st) : RunRefused s0 l e st := by
  obtain ⟨c, h1, h2, h3, r, h4, h5, h6⟩ := h
  rw [mask_inst] at h2
  exact ⟨c, runsBy_unmask h1, h2, h3, r, h4, runsBy_unmask h5, runsBy_unmask h6⟩

/-- The conditions on the system hold on the runs of the masked host. -/
private theorem poolSystem_mask (h : PoolSystem st) : @PoolSystem (H.mask N) st := by
  refine @PoolSystem.mk (H.mask N) _ (fun a T hr ht ↦ ?_) (fun a hr ↦ ?_) fun e a ↦ ⟨fun h' ↦ (h.attrs e a).1 (runGave_unmask h'), fun h' ↦ (h.attrs e a).2.1 (runGave_unmask h'), fun h' ↦ (h.attrs e a).2.2 (runGave_unmask h')⟩
  · rw [mask_inst] at ht
    exact h.processors a T (runsBy_unmask hr) ht
  · rw [mask_inst]
    exact h.ids a (runsBy_unmask hr)

private theorem poolSetupEnd_unmask (h : @PoolSetupEnd (H.mask N) kl (@StartRefused (@instLabelsOfHost (H.mask N))) s0 st) : PoolSetupEnd kl StartRefused s0 st := by
  rcases h with h | h | h | ⟨c, h1, h2, h3, h4⟩
  · unfold AllocAbort at h
    rw [mask_inst] at h
    exact .inl h
  · unfold ThreadRefused at h
    rw [mask_addrOf, mask_addrOf, mask_addrOf, mask_addrOf] at h
    exact .inr (.inl (h.imp (.imp_right runRefused_unmask) (.imp_right runRefused_unmask)))
  · rw [mask_inst] at h
    exact .inr (.inr (.inl h))
  · rw [mask_inst] at h2 h3
    exact .inr (.inr (.inr ⟨c, reaches_unmask h1, h2, h3, dtorNoMemory_unmask h4⟩))

/-- **`POOL`'s setup at the host with data at the directive `n`, with its named ends at the first host**, on the runs from `s0`. -/
public theorem poolNamed_mask {n S off : Nat} {rt : Runtime} {tb : BitVec 64} (hU : SetupConditions rt tb off kl StartRefused s0) (h : PoolCodeAt n rt tb off kl) (hS : rt.budget ≤ S) (hspec : PoolInitSpec rt S tb off) :
    @PoolInitIn (cutHost H n) (fun st ↦ NamedSetupStop rt tb off kl StartRefused s0 st ∨ ¬ @Runs (cutHost H n) (@Host.exe (cutHost H n)) s0 st) rt S tb off := by
  obtain ⟨Sp, S0, k0, k1, St, lib, A, K, P⟩ := h
  unfold PoolInitIn CallOrStop
  rw [mask_inst]
  intro σ T m hm
  by_cases hr : @Runs (cutHost H n) (@Host.exe (cutHost H n)) s0 ⟨m, Kraken.label! poolInitLabel⟩
  swap
  · exact .done _ (.inr (.inr hr))
  have hsys : @PoolSystem (cutHost H n) ⟨m, Kraken.label! poolInitLabel⟩ := poolSystem_mask (hU.system.pool m (runsBy_unmask hr))
  have R := @poolSetup_runs (cutHost H n) Sp S0 k0 k1 kl St lib S off T A K rt tb σ m P (by rw [mask_inst]; exact hsys) hS (by rw [mask_inst]; exact hm)
  rw [mask_inst] at R
  refine eventually_weaken _ _ _ _ (fun st ⟨h1, h2⟩ ↦ h1.imp_right fun h1 ↦ ?_) R
  rw [← mask_inst (M := AtBad (· = Host.addrOf n))] at h1
  have h1 := poolSetupEnd_unmask h1
  rw [mask_inst] at h1
  exact .inl (.inr ⟨S, hS, hspec, σ, T, h1.earlier (runsBy_unmask hr), m, hm, runsBy_unmask hr, runsBy_unmask h2⟩)

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.poolNamed_mask
