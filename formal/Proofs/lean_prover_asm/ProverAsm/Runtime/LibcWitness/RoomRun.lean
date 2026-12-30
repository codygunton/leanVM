module

public import ProverAsm.Runtime.LibcWitness.RoomMemalign
public import ProverAsm.Runtime.X64.BcmpDf
public import ProverAsm.Runtime.X64.LoneRoom
import ProverAsm.Heavy

/-!
# The library's contracts with room in the heap, on a host of the witness's library

`roomLib_host`: a host that places the library, `memcpy` and `memset` has `RoomLib`, for the runtimes `wrtR B`. So a
claim that runs alone there does not fail to allocate while the heap has room (`LocalJob.lone_room`).
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime
open ProverAsm.Contract.Commit.Room

public section

/-- `__cxa_thread_atexit_impl` keeps the room. -/
theorem cxa_room [Host] {k B S : Nat} {N : Names} (hp : NativeRustcX64.Placed (libcOf N) k) (hdf : DfKept) (r : Nat) :
    CxaThreadAtexitSpec (wrtR B r) S := by
  intro σ
  refine spec_df hdf fun m hpre _ => ?_
  rw [lbl hp (i := 56) rfl]
  exact Eventually.mono (ret0 hp rfl (by simp [cxa]) e_cxa rfl rfl rfl (by decide)
    (st := ⟨m, _⟩) rfl (stackOk_zero hpre.1) rfl rfl) fun _ ⟨h1, h2, h3, _, h5⟩ =>
    ⟨h1, h2, σ, rtPost_same hpre h5 h3 _, rfl, holeKept_of_eq h3⟩

/-- `bcmp` keeps the direction flag clear. -/
theorem bcmp_df [Host] {k S : Nat} {N : Names} (hp : NativeRustcX64.Placed (libcOf N) k) (hdf : DfKept) :
    BcmpSpecDf S :=
  spec_df hdf fun m hm _ => bcmp_spec hp m hm

/-- **`RoomLib` on a host that places the witness's library.** -/
theorem roomLib_host [h : Host] {N : Names} {k kc ks : Nat} (B : Nat) (hp : NativeRustcX64.Placed (libcOf N) k)
    (hno : (libcOf N).all noZmmsDf = true) (hc : NativeRustcX64.Placed Common.Memcpy.code kc)
    (hs : NativeRustcX64.Placed Common.Memset.code ks) (hplt : PltJmp "__tls_get_addr" := by library_stub) :
    RoomLib (wrt B) (wrtR B) (BitVec.ofNat 64 tlsBase) := by
  have hL : @instLabelsOfHost (stripZmmsDfHost h) = @instLabelsOfHost h := stripZmmsDfHost_labels h
  have hdf := dfKept_stripZmmsDf h
  have hp' := hp.toStripZmmsDf hno
  have C : CContracts (wrt B) B (BitVec.ofNat 64 tlsBase) := cContracts hp hno hc hs
  have hb := @bcmp_df (stripZmmsDfHost h) k B N hp' hdf
  unfold BcmpSpecDf at hb
  rw [hL] at hb
  refine ⟨⟨⟨C.memcpy, C.memmove, C.memset, spec_of_strip hb⟩, C.plt, C.tls, C.cxa, C.memalign, C.malloc, C.calloc,
    C.free, C.realloc⟩, wrtR_wrt B, wrtR_weak, fun r σ σ' d ⟨h, hi, hr⟩ ⟨h', hi'⟩ => ?_, (rooms_host B B hp hno hs).2,
    fun r σ => ?_, fun r σ => ?_, fun j n a hj => memalignTo_host B B hp hno a hj⟩
  · obtain rfl : h = h' := hi.bump.2.symm.trans hi'.bump.2
    exact ⟨_, hi', hr⟩
  · have e := @tlsGetAddr_spec (stripZmmsDfHost h) k B N hp' hdf (wrtR B r)
    unfold TlsGetAddrSpec at e
    rw [hL] at e
    exact spec_of_strip (e σ)
  · have e := @cxa_room (stripZmmsDfHost h) k B B N hp' hdf r
    unfold CxaThreadAtexitSpec at e
    rw [hL] at e
    exact spec_of_strip (e σ)

end

#guard_axioms roomLib_host

end ProverAsm.Runtime.LibcWitness
