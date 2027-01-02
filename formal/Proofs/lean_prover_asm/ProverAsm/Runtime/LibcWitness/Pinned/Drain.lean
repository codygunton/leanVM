module

public import ProverAsm.Runtime.LibcWitness.Pinned.Lib
public import ProverAsm.Runtime.X64.Drain.Alone
public import ProverAsm.Runtime.X64.OnceCall
public import ProverAsm.Runtime.Late
import ProverAsm.Heavy

/-!
# The runtime's contracts on a host that keeps the pinned `drain`

- `drain_code`: the pinned `parallel::drain` meets `DrainSpec` on each host that places the witness's C library, rustc's
  `memcpy` and `memset`, and the pinned `Once::call`.
- `runtime_of_setups`: there all of `RuntimeContracts` holds, if the contracts of the two setups do. No function of the
  pinned code has a stand-in at its label.

**What this is not.** The host has one thread: only the dispatcher takes claims (`DrainWalk.drain_alone`). So this shows
that the contracts can hold together beside the pinned code. It may not discharge `DrainSpec` for the real process,
where other threads join: that stays trusted (`TCB-runtime.md`, "The pool's dispatch"). The library is not the C library
of a process.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Isa ProverX64V3Clmul.Pool

public section

variable [Host] {k kc ks ko kd B : Nat} {N : Names}

/-- What a claim that runs alone needs of the library. -/
theorem loneLib_pinned (hp : NativeRustcX64.Placed (libcOf N) k) (hno : (libcOf N).all noZmmsDf = true)
    (hc : NativeRustcX64.Placed Common.Memcpy.code kc) (hs : NativeRustcX64.Placed Common.Memset.code ks)
    (ho : NativeRustcX64.Placed OnceCall.code ko) (hR : Host.refuses := by trivial) : LoneLib (wrt B) (BitVec.ofNat 64 tlsBase) :=
  have L := lib_pinned (B := B) hp hno hc hs ho
  ⟨⟨L.memcpy _, L.memmove _, L.memset _, L.bcmp _⟩, L.plt, L.tls _, (L.cxa _).spec, L.memalign _, L.malloc _, L.calloc _,
    L.free _, L.realloc _⟩

/-- **The pinned `drain` meets its contract on a host of one thread**, at every stack and for every job. -/
theorem drain_code (hp : NativeRustcX64.Placed (libcOf N) k) (hno : (libcOf N).all noZmmsDf = true)
    (hc : NativeRustcX64.Placed Common.Memcpy.code kc) (hs : NativeRustcX64.Placed Common.Memset.code ks)
    (ho : NativeRustcX64.Placed OnceCall.code ko) (hd : NativeRustcX64.Placed ParallelDrain.code kd) (hR : Host.refuses := by trivial)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) {S off : Nat} :
    DrainSpec (wrt B) S (BitVec.ofNat 64 tlsBase + addrOf workerIdDtpoffLabel) off := by
  intro T job c σ tbs lines Post slot out priv J I stop μ wp o m hpre hce hrt _ _ hoff P _ hen hex hqo hq _ hsafe
  have htb : tbs 0 = BitVec.ofNat 64 tlsBase := by
    generalize addrOf workerIdDtpoffLabel = x at hce
    generalize BitVec.ofNat 64 tlsBase = y at hce ⊢
    bv_omega
  refine ⟨(DrainWalk.drain_alone hd ho (loneLib_pinned hp hno hc hs ho)
    ((lib_pinned (B := B) hp hno hc hs ho).futexWake _) (DrainWalk.ownFixed_witness B) htn htb hpre hce hrt hoff P hen
    hex hqo hq (hsafe Host.refuses)).mono ?_, fun _ he ↦ (code_noEntries hp he).elim⟩
  rintro st (h | ⟨h1, h2, h3, γ, h4, h5⟩)
  · exact .inl ⟨_, id, h⟩
  · exact .inr ⟨h1, h2, ⟨0, by decide, h3⟩, _, h5 _ _ (Late.refl h4)⟩

/-- **All of the runtime's contracts beside the pinned code**, from the contracts of the two setups. A witness only: `drain` is run by one thread, so this may
not supply `RuntimeContracts` to a theorem about the real process. -/
theorem runtime_of_setups (hp : NativeRustcX64.Placed (libcOf N) k) (hno : (libcOf N).all noZmmsDf = true)
    (hc : NativeRustcX64.Placed Common.Memcpy.code kc) (hs : NativeRustcX64.Placed Common.Memset.code ks)
    (ho : NativeRustcX64.Placed OnceCall.code ko) (hd : NativeRustcX64.Placed ParallelDrain.code kd) (hR : Host.refuses := by trivial)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) {S off : Nat} (hf : RuntimeFits (wrt B) S)
    (hT : TopologyInitSpec (wrt B) S (BitVec.ofNat 64 tlsBase))
    (hP : PoolInitSpec (wrt B) S (BitVec.ofNat 64 tlsBase) off) (Sw : Nat) :
    RuntimeContracts (wrt B) S Sw (BitVec.ofNat 64 tlsBase)
      (BitVec.ofNat 64 tlsBase + addrOf workerIdDtpoffLabel) off :=
  have C := cContracts (B := B) (S := S) hp hno hc hs
  ⟨⟨hf, rfl, C.memcpy, C.memmove, C.memset, C.bcmp, C.malloc, C.calloc, C.realloc, C.memalign, C.free, C.futexWake,
    C.tls, C.plt, C.log10, C.cxa, hT, hP, drain_code hp hno hc hs ho hd hR htn, OnceWalk.onceCall_spec ho⟩,
    fun _ _ _ ↦ drain_code hp hno hc hs ho hd hR htn, fun _ ↦ OnceWalk.onceCall_spec ho⟩

end

#guard_axioms drain_code
#guard_axioms runtime_of_setups

end ProverAsm.Runtime.LibcWitness
