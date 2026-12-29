module

public import ProverX64V3Clmul.Shim.Start.Callees.RandomState
public import ProverAsm.Runtime.X64.Hrk.Entropy
public import ProverAsm.Contract.Prove.ColdTopology
import ProverAsm.Heavy

/-!
# `RandomState::new` from the C library's contracts

`randomState_library`: `RandomState::new` returns as `RandomStateSpec` says, or it stops at one of the leaf's two sites
(`AtEntropyFailure`). `randomState_cause`: the same with the failed call that each stop comes from (`AtEntropyCause`), from
an entry that has the image's bytes of the path's constant. `randomState_succeeds`: without a failed call it returns.
The premises on the leaf are the contracts of the C library's five functions (`HrkLibc`), no contract of the leaf.
`pathMask_of_file`: a loaded image that has the constant among its checked parts gives `PathMaskAt`.
-/

namespace ProverX64V3Clmul.Shim.P04

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk
open ProverX64V3Clmul.Shim.Start ProverX64V3Clmul.Shim.Start.RandomState

public section

/-- **The constant's bytes from the loaded image**: the part `(.LCPI1124_0, 0, pathMask)`. The image's lists have the
constant as an object that is only read (`setupImage.reads`), not its bytes, so this part is new. -/
theorem pathMask_of_file [Kraken.Labels] {I : ProverAsm.Contract.Prove.EntryImage.Image} {d : DataMem}
    (h : ProverAsm.Contract.Prove.EntryImage.FileAt I d) (hp : (".LCPI1124_0", 0, pathMask) ∈ I.parts) : PathMaskAt d :=
  ProverAsm.Contract.Prove.EntryImage.part_zero h hp

section
variable [Host] {V : Seen} {rt : Runtime} {R : Retries rt} {S S0 St Sh : Nat} {e tb : BitVec 64} {SM : BitVec 64 → Prop}
  {k kr kn kd ko ki kc : Nat}

/-- **`RandomState::new` returns, or stops at one of the leaf's two sites.** `Sh` is the leaf's stack, its own 832 bytes and
`S0` for one call of the library. -/
theorem randomState_library (hr : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RandomRandomState.code kr)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc) (hL : HrkLibc R S0 e V)
    (htls : TlsGetAddrSpec rt St tb) (hplt : PltJmp "__tls_get_addr") (h0 : 832 + S0 ≤ Sh) (hSt : St + 16 ≤ S)
    (hSh : Sh + 16 ≤ S) : RandomStateSpecIn AtEntropyFailure False rt S SM tb :=
  randomState_specIn hr htls hplt (fun σ m hm ↦
    entropy_returnsOrFails h0 hp hpn hpd hpo hpi hpc hL σ m hm.1) hSt hSh

/-- **The same with the causes**, from an entry with the image's bytes of the path's constant. -/
theorem randomState_cause (hr : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RandomRandomState.code kr)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc) (hL : HrkLibc R S0 e V)
    (htls : TlsGetAddrSpec rt St tb) (hplt : PltJmp "__tls_get_addr") (h0 : 832 + S0 ≤ Sh) (hSt : St + 16 ≤ S)
    (hSh : Sh + 16 ≤ S) : RandomStateSpecIn (AtEntropyCause V e) True rt S SM tb :=
  randomState_specIn hr htls hplt (fun σ m hm ↦
    entropy_cause h0 hp hpn hpd hpo hpi hpc hL σ m ⟨hm.1, hm.2 trivial⟩) hSt hSh

/-- **Without a failed call `RandomState::new` returns**: no `getrandom` without a fallback, no failed `open64`, no `read`
that fails or gives nothing. -/
theorem randomState_succeeds (h : RandomStateSpecIn (AtEntropyCause V e) True rt S SM tb) (h1 : ¬ Refused V e)
    (h2 : ¬ OpenFailed V e) (h3 : ¬ ReadFailed V e) (σ : RtState) :
    Spec (Kraken.label! ProverX64V3Clmul.Isa.RandomRandomState.entryLabel)
      (fun m ↦ (m.df = false ∧ RtPre rt S σ m ∧ KeysPre SM tb σ m S) ∧ PathMaskAt m.dmem)
      (RandomState.Post rt S SM tb σ) := fun m hm ↦
  (h σ m ⟨hm.1, fun _ ↦ hm.2⟩).mono fun _ h ↦ h.resolve_right fun h ↦ no_cause h1 h2 h3 h.2

end

end

#guard_axioms pathMask_of_file
#guard_axioms randomState_library
#guard_axioms randomState_cause
#guard_axioms randomState_succeeds

end ProverX64V3Clmul.Shim.P04
