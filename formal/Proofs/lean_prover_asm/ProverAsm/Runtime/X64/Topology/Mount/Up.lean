module

public import ProverAsm.Runtime.X64.Topology.Mount.Contract
public import ProverAsm.Runtime.Mono

/-!
# The C library's contracts with more stack

A contract with `S` bytes of stack holds with `S' ≥ S`: the precondition asks for the larger stack, and the callee
writes less of it. `Runtime/Mono.lean` has this for its contracts; here are those that `find_mountpoint` takes besides.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk

public section

section
variable [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ : RtState} {m : MachineData}

theorem callPre_down (hle : S ≤ S') (h : CallPre rt S' σ m) : CallPre rt S σ m := ⟨RtPre.down hle h.1, h.2⟩

omit [Kraken.Labels] in
theorem callerBytes_down {a : BitVec 64} {n : Nat} (hs : StackOk m S') (hle : S ≤ S') (h : CallerBytes σ S' m a n) :
    CallerBytes σ S m a n :=
  ⟨h.1, h.2.1, fun i hi ↦ ⟨(h.2.2 i hi).1, fun hq ↦ (h.2.2 i hi).2 (scratch_mono hs hle hq)⟩⟩

end

section
variable [Host] {rt : Runtime} {Rt : Retries rt} {M : MountInfo rt} {S S' : Nat} {e : BitVec 64}

theorem errno_up (h : ErrnoLocationSpec rt S e) (hle : S ≤ S') : ErrnoLocationSpec rt S' e := fun σ ↦
  Spec.weaken (h σ) (fun _ h ↦ callPre_down hle h) fun _ _ hm ⟨⟨a, b⟩, c⟩ ↦
    ⟨⟨SameOutside.mono a fun _ ↦ scratch_mono' hm.1.1 hle, b⟩, c⟩

theorem close_up (h : CloseSpec rt S) (hle : S ≤ S') : CloseSpec rt S' := fun σ ↦
  Spec.weaken (h σ) (fun _ h ↦ callPre_down hle h) fun _ _ hm ⟨⟨σ', a, b⟩, c⟩ ↦
    ⟨⟨σ', RtPost.up hm.1.1 hle a, b⟩, c⟩

/-- What is taken of the kernel and the C library on `/proc/self/mountinfo`. -/
theorem mountLibc_up (h : MountInfoLibc Rt M S e) (hle : S ≤ S') : MountInfoLibc Rt M S' e where
  open64 σ := Spec.weaken (h.open64 σ) (fun _ ⟨a, b, c⟩ ↦ ⟨callPre_down hle a, callerBytes_down a.1.1 hle b, c⟩)
    fun _ _ hm ⟨⟨σ', a, b⟩, c⟩ ↦ ⟨⟨σ', RtPost.up hm.1.1.1 hle a, b⟩, c⟩
  read σ bs := Spec.weaken (h.read σ bs)
    (fun _ ⟨a, b, c, d⟩ ↦ ⟨callPre_down hle a, b, callerBytes_down a.1.1 hle c, d⟩)
    fun _ _ hm ⟨⟨σ', a, b⟩, c⟩ ↦ ⟨⟨σ', RtPost.up hm.1.1.1 hle a, b⟩, c⟩
  malloc σ fd bs := Spec.weaken (h.malloc σ fd bs) (fun _ ⟨a, b⟩ ↦ ⟨RtPre.down hle a, b⟩)
    fun _ _ hm ⟨⟨σ', a, b⟩, c⟩ ↦ ⟨⟨σ', Allocated.up hm.1 hle a, b⟩, c⟩
  realloc σ n0 fd bs := Spec.weaken (h.realloc σ n0 fd bs)
    (fun _ ⟨a, l, mp, nw, ns, r⟩ ↦
      ⟨RtPre.down hle a, l, mp, nw, fun i hi hq ↦ ns i hi (scratch_mono a.1 hle hq), r⟩)
    fun m _ hm ⟨⟨σ', a, b⟩, c⟩ ↦ ⟨⟨σ', a.imp (fun ⟨p, q, r⟩ ↦ ⟨p, RtPost.up hm.1.1 hle q, r⟩)
      fun ⟨p, q, hh, r⟩ ↦ ⟨p, RtPostRel.up hm.1.1 hle q, Handed.up hm.1 (fun _ hg hs ↦ by
        obtain ⟨i, hi, he⟩ := InRange.offset hg
        exact hm.2.2.2.2.1 i hi (he ▸ hs)) hh, r⟩, b⟩, c⟩

end

end

end ProverAsm.Runtime.Topo
