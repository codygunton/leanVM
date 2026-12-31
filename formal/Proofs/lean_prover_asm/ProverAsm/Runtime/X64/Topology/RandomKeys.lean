module

public import ProverAsm.Runtime.X64.Hrk.Main
public import ProverAsm.Runtime.X64.Topology.Premises
public import ProverAsm.Runtime.X64.Topology.Stops

/-!
# The hash keys' draw, as `TOPOLOGY`'s setup calls it (x86-64)

`RandomKeysSpec`: `hashmap_random_keys` returns, or is at one of the setup's stops. `randomKeys_spec`: from the pinned code and the C
library's functions (`HrkLibc`). Its two stops are `panic_fmt`, for an error of `getrandom` that std neither repeats nor answers by
`/dev/urandom`, and `Result::unwrap_failed`, for a device that does not supply the bytes.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk

/-- **`hashmap_random_keys`**, with its statics `HrkStatics` and `RandomInit`: memory changed only in the runtime's memory, the scratch
stack and `hrkWrites`; the statics valid for the next call; the runtime given nothing, its live blocks and the hole as before. -/
@[expose] public def RandomKeysSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, TopoOrStop (Kraken.label! hashmapRandomKeysLabel)
    (fun m ↦ RtPre rt S σ m ∧ m.df = false ∧ HrkStatics S σ m ∧ RandomInit S σ m)
    (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun p ↦ ∃ r ∈ hrkWrites, InRange r.1 r.2 p) m m' ∧
      NoGift σ σ' m ∧ σ'.live = σ.live ∧ HoleKept m m' ∧ RandomStatics m'.dmem) ∧ m'.df = false)

public theorem randomKeys_spec [Host] {V : Seen} {rt : Runtime} {R : Retries rt} {S S0 : Nat} {e : BitVec 64} {k kn kd ko ki kc : Nat}
    (hS : 832 + S0 ≤ S) (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc) (hL : HrkLibc R S0 e V) : RandomKeysSpec rt S :=
  fun σ m ⟨h1, h2, h3, h4⟩ ↦
    (hashmap_random_keys_spec hS hp hpn hpd hpo hpi hpc hL σ m ⟨h1, h2, h4, fun r hr ↦ (h3 r hr).1⟩).mono fun _ h ↦
      h.imp (fun ⟨a, b, c, d, _⟩ ↦ ⟨a, b, c, d⟩) fun h ↦
        h.elim (fun h ↦ .of_call .keysError hp ⟨h.1, h.2.1⟩ trivial) fun h ↦ .of_call .keysDevice hp ⟨h.1, h.2.1⟩ trivial

#guard_axioms randomKeys_spec

end ProverAsm.Runtime.Topo
