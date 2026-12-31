import ProverAsm.Runtime.X64.Hrk.EntropyAt
import ProverAsm.Heavy

/-!
# C12.17 (entropy): the corrected text against the landed one

`Deployment.C12.Target.entropyReturnFrame` is C12.17's corrected entropy text. `ProverAsm.Runtime.Hrk.hashmap_random_keys_on` proves it
(`entropyReturnFrame_holds`).
-/

namespace Deployment.C12.Target
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk
open ProverX64V3Clmul.DispKit (Trace BackFrom)

/-- **C12.17: `hashmap_random_keys` in a given execution `r`.** The contracts of the C library and the kernel (`HrkCallsOn`) say what holds if a call returns: not that it returns, nor how often its result
may ask for the same call again. So from its entry the function comes to one of four ends:

- it returns, with the frame facts of `LeafPost`;
- it is at one of its two stops, after a request that failed on this execution (`EntropyAt`);
- its requests are asked again for ever (`EntropyEndless`), as with `EINTR` each time;
- one of its requests has no return (`EntropyBlocked`).

Corrected texts, both of 31 December 2026. The first text (`drafts/targets/C12.17Other.lean`) placed none of the six functions that the run enters, took no contract, and left out the end in which no random bytes
come. The second one took `HrkLibc`, with a bound on the results that ask again (`Retries`). A library that gives `EINTR` twice in a row has no such bound (`no_retries_of_repeat`), so that premise was false for a
correct library. In its place there are the last two ends.

**Weaker** than the second text: the two ends; and the 16 bytes of the path's constant are a premise (`PathMaskAt`). **Stronger**: no bound and no return of a request is asked, and a stop has its failed request. Nothing
is said of the two result words. -/
def entropyReturnFrame [Host] (rt : Runtime) (S S0 : Nat) (e : BitVec 64) (V : Seen)
    (k kn kd ko ki kc : Nat) : Prop :=
  832 + S0 ≤ S →
  NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k →
  NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn →
  NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd →
  NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko →
  NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki →
  NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc →
  -- In each execution `r` that enters the function at the place `p`: it returns; or it stops after a failed request; or the requests are asked again for ever; or a request has no answer.
  ∀ (r : Nat → MachineState) (p : Nat) (σ : RtState) (m : MachineData), Trace r → HrkCallsOn r rt S0 e V →
    r p = ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ → LeafPre rt S σ m → PathMaskAt m.dmem →
    ∃ j, p ≤ j ∧ (BackFrom m (r j) ∧ LeafPost rt S σ m (r j).data ∨
      -- `i`: a place at which `r` enters the function in this same state.
      ∃ i, p ≤ i ∧ (EntropyAt r i V e m j ∨ EntropyEndless r i e m ∨ EntropyBlocked r i m j))

theorem entropyReturnFrame_holds [Host] (rt : Runtime) (S S0 : Nat) (e : BitVec 64) (V : Seen)
    (k kn kd ko ki kc : Nat) : Deployment.C12.Target.entropyReturnFrame rt S S0 e V k kn kd ko ki kc :=
  fun hS h1 h2 h3 h4 h5 h6 r p σ m ht hL h0 hm hpm ↦
    let ⟨j, _, h⟩ := hashmap_random_keys_on (p := p)
      (G := fun j ↦ p ≤ j ∧ (BackFrom m (r j) ∧ LeafPost rt S σ m (r j).data ∨ ∃ i, p ≤ i ∧ (EntropyAt r i V e m j ∨ EntropyEndless r i e m ∨ EntropyBlocked r i m j)))
      hS h1 h2 h3 h4 h5 h6 hL ht hm hpm
      (fun s a b c ↦ .done _ fun i hi hs ↦ ⟨i, Nat.le_refl _, hi, .inl ⟨by rw [hs]; exact ⟨a, b⟩, by rw [hs]; exact c⟩⟩)
      (fun i _ hi hk h ↦ ⟨Nat.le_trans hi hk, .inr ⟨i, hi, .inl h⟩⟩) (fun i hi h ↦ ⟨hi, .inr ⟨i, hi, .inr (.inl h)⟩⟩)
      (fun i _ hi h ↦ let ⟨_, _, _, _, _, hk, _⟩ := h; ⟨Nat.le_trans hi hk, .inr ⟨i, hi, .inr (.inr h)⟩⟩) p (Nat.le_refl _) h0
    ⟨j, h⟩

#guard_axioms entropyReturnFrame_holds

end Deployment.C12.Target
