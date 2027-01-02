import ProverX64V3Clmul.Execute.ExecOnce.ProveBuildFirst
import ProverX64V3Clmul.Shim.P08.ExitSetups
import ProverAsm.Heavy

/-!
# The setup of `POOL` passes no cut of the build (x86-64)

`PassesNoCut` is a part of `PassesFront`, a premise of P.09 and P.10 (`PassesFront.noCut`): that of the setup of `POOL` and of the stub, at the build's three cuts. **`passesNoCut_of_code`** proves it from the placed code of the setup and of what it calls: none of these functions has an instruction at a cut of `prove_execution` or at `drain`'s entry (by their labels).

What is left is not the prover's code (`SetupPasses`), at the host with data at the cut and at `drain`'s entry:

- **the C library where the threads are made** (`ThreadLibrary`): `pthread_create`, `pthread_attr_init`, `sysconf`, `dlsym` and the others that the setup calls. `LibraryAnswers` has none of them;
- `RUST_MIN_STACK` is not set;
- **the start of a new thread** (`WorkerStartSpec`) gives the hand back, or ends in `StartRefused`. It is std's and the prover's code on the new thread, and an open obligation, as in P.08 (`ThreadsPassNoExit.start`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open Frozen.P08 (exitHost Clear setupBodies ThreadLibrary setupPlaced_exitHost poolInitDf_of)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Prove (CpuProveExecution.code)
open ProverX64V3Clmul.Pool (ParallelDrain.code ParallelPoolClosure02.code)

/-- **The library and the start of a new thread in the setup of `POOL`, at the host with data at the addresses `A`.** `Sb`: the library's stack in the setup, `Sc`: a call's, `Sw`: a job's. -/
structure SetupPasses [Host] (A : List Int64) (rt : Runtime) (Sb Sc Sw : Nat) (At : Attrs) (Ks : PthreadKeys) (tb : BitVec 64) (off : Nat) : Prop where
  library : ∃ lib, @ThreadLibrary (exitHost A) rt Sb Sc Sw lib At Ks tb off
  minStack : @ProverAsm.Runtime.X64.EnvLookup.Closure.GetenvUnsetSpec (exitHost A) minStackKey rt Sb
  start : @WorkerStartSpec (exitHost A) (@StartRefused (@instLabelsOfHost (exitHost A))) rt Ks Sc Sw off

private theorem bodies_apart : (setupBodies.all fun F ↦ apart F CpuProveExecution.code && apart F ParallelDrain.code) = true := by heavy_decide

private theorem sites : (siteOk ParallelDrain.code 0 && [1856, 2009, 2656].all fun n ↦ siteOk CpuProveExecution.code n) = true := by heavy_decide

private theorem drain_label : ParallelDrain.code[0]? = some (.label drainLabel) := by
  have h : (match ParallelDrain.code[0]? with | some (Kraken.Directive.label l) => l == drainLabel | _ => false) = true := by heavy_decide
  split at h
  · next l hl => rw [hl, eq_of_beq h]
  · cases h

/-- **The setup of `POOL` and the stub of `__tls_get_addr` pass none of the build's cuts**, from the placed code. -/
theorem passesNoCut_of_code [Host] {cd kl Sb Sc Sw off : Nat} {rt : Runtime} {At : Attrs} {Ks : PthreadKeys} {tb : BitVec 64} (hl : ListPlaced) (hcd : Placed CpuProveExecution.code cd) (hk : Placed ParallelPoolClosure02.code kl) (hP : addrOf poolLabel ≠ 0)
    (L : ∀ n ∈ [1856, 2009, 2656], SetupPasses [Host.addrOf (cd + n), Kraken.label! drainLabel] rt Sb Sc Sw At Ks tb off) : PassesNoCut cd rt tb off := by
  intro n hn
  obtain ⟨kd, hkd⟩ := drain_placed hl
  obtain ⟨s0, sn⟩ := Bool.and_eq_true_iff.1 sites
  have hD : Kraken.label! drainLabel = Host.addrOf (kd + 0) := hkd.label drain_label
  have hA : Clear setupBodies [Host.addrOf (cd + n), Kraken.label! drainLabel] := fun F hF k hp a ha ↦ by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 bodies_apart F hF)
    rcases List.mem_cons.1 ha with rfl | ha
    · exact off_site (offOk_mk h1 (List.all_eq_true.1 sn n hn) (Nat.le_refl _)) hp hcd
    · obtain rfl := List.mem_singleton.1 ha
      rw [hD]
      exact off_site (offOk_mk h2 s0 (Nat.le_refl _)) hp hkd
  have e : (fun q ↦ q = Host.addrOf (cd + n) ∨ q = Kraken.label! drainLabel) = (· ∈ [Host.addrOf (cd + n), Kraken.label! drainLabel]) := funext fun q ↦ by simp
  obtain ⟨⟨lib, hL, -, hc, hcr, hst, b1, b2, b3⟩, hg, hw⟩ := L n hn
  rw [e]
  refine ⟨@ProverAsm.Runtime.X64.PoolInit.LibraryAt.plt (exitHost [Host.addrOf (cd + n), Kraken.label! drainLabel]) _ _ _ hL, ?_⟩
  exact @PoolInitEnds.up (exitHost [Host.addrOf (cd + n), Kraken.label! drainLabel]) _ _ _ _ _
    (@poolInitDf_of (exitHost [Host.addrOf (cd + n), Kraken.label! drainLabel]) _ _ _ _ _ _ _ _ _ _ (setupPlaced_exitHost hA hl hk) hL b1 b2 (by rw [mask_inst]; exact hP) (@SpawnExternal.mk (exitHost [Host.addrOf (cd + n), Kraken.label! drainLabel]) _ _ _ _ _ _ _ _ _ hc (hcr _) hg hst hw)) b3

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.passesNoCut_of_code
