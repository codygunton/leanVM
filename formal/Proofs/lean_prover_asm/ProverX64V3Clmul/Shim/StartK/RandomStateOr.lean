module

public import ProverX64V3Clmul.Shim.StartK.OrStop
public import ProverX64V3Clmul.Shim.StartK.RandomCaller
import ProverX64V3Clmul.Shim.StartK.PathMask
import ProverAsm.Heavy

/-!
# `RandomState::new`'s contract with the leaf's stops

- `randomStateSpecOr_entropy`: `RandomStateSpecOr` with the two calls where `hashmap_random_keys` gives up (`AtEntropyFailure`).
- `randomStateFrom_cause`: from memory with the image's bytes of the path's constant, each stop has a failure that the library's relations admit (`AtEntropyCause`).

**Open**: the premises of `randomState_call` (`Shim/StartK/RandomCaller.lean`), first `HrkLibc` with `Retries`.
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk

public section

variable [Host] {V : Seen} {rt : Runtime} {Q : Retries rt} {S Sh St : Nat} {e tb : BitVec 64} {SM : BitVec 64 → Prop}

/-- **`RandomState::new` with the leaf's two stops**, from the library's contracts. -/
theorem randomStateSpecOr_entropy (hr : RandomPlaced) (hL : HrkLibc Q Sh e V) (htls : TlsGetAddrSpec rt St tb) (hplt : PltJmp "__tls_get_addr")
    (hSh : Sh + 848 ≤ S) (hSt : St + 16 ≤ S) : RandomStateSpecOr AtEntropyFailure rt S SM tb :=
  fun _ _ hm ↦ (randomState_call_site hr hL htls hplt hSh hSt hm).mono fun _ h ↦ h.imp (fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩) And.right

/-- **The same with the causes of the stops**, from memory that has the path's constant as the entry's memory `d0` has it. -/
theorem randomStateFrom_cause {d0 : DataMem} (hr : RandomPlaced) (hL : HrkLibc Q Sh e V) (htls : TlsGetAddrSpec rt St tb) (hplt : PltJmp "__tls_get_addr")
    (hSh : Sh + 848 ≤ S) (hSt : St + 16 ≤ S) (hmask : PathMaskAt d0) : RandomStateFrom (AtEntropyCause V e) rt S SM tb d0 :=
  fun _ _ ⟨hm, hag⟩ ↦ (randomState_call hr hL htls hplt hSh hSt hm (hmask.of_agree hag)).mono fun _ h ↦ h.imp (fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩) And.right

/-- The two sites are stop entries. -/
theorem atStop_of_entropy {st : MachineState} (h : AtEntropyFailure st) : AtStop st := by
  obtain ⟨_, _, h | h⟩ := h
  · exact ⟨_, by simp [stopEntries], h.1⟩
  · exact ⟨_, by simp [stopEntries], h.1⟩

end

#guard_axioms randomStateSpecOr_entropy
#guard_axioms randomStateFrom_cause
#guard_axioms atStop_of_entropy

end ProverX64V3Clmul.Shim.StartK
