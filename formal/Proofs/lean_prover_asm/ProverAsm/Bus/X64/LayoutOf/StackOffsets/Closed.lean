module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Spec
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain.Code

/-!
# `stack_offsets` with its sort proved

`stackOffsets_code_spec`: `stackOffsets_spec'` with `driftsort_main`'s contract from its code
(`DriftMain.driftsort_code_spec`). The allocator's contracts are taken at one budget `Sm`, the one
`driftsort_main`'s own calls get; `stack_offsets`' calls, with more stack, get them by
`MallocSpec.mono`, `CallocSpec.mono` and `FreeSpec.mono`.

An allocator's contract with `S'` bytes of scratch gives the one with `S ≥ S'`: a caller with more
stack meets the smaller precondition, and the postcondition's scratch stack grows. A block handed
out is the runtime's or was unmapped, so it is off the larger scratch stack too: `RtPre` keeps the
runtime off it and `StackOk` maps it.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Verifier.MultilinearStackOffsets

@[expose] public section

section stack
variable {S S' : Nat} {m : MachineData}

/-- `p - (rsp - S)` is `p - (rsp - S')` and `S - S'`. -/
theorem scratch_off {p : BitVec 64} (hs : StackOk m S) (hle : S' ≤ S) :
    (p - (rspOf m - BitVec.ofNat 64 S)).toNat =
      ((p - (rspOf m - BitVec.ofNat 64 S')).toNat + (S - S')) % 2 ^ 64 := by
  have := hs.1
  have := (rspOf m).isLt
  have := p.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The scratch stack of `S'` bytes is in that of `S ≥ S'`. -/
theorem scratch_le {p : BitVec 64} (hs : StackOk m S) (hle : S' ≤ S) (h : scratch m S' p) :
    scratch m S p := by
  unfold scratch InRange at h ⊢
  rw [scratch_off hs hle]
  have := hs.1
  omega

/-- The scratch stack and return address of `S'` bytes are in those of `S ≥ S'`. -/
theorem scratchRet_le {p : BitVec 64} (hs : StackOk m S) (hle : S' ≤ S) (h : scratchRet m S' p) :
    scratchRet m S p := by
  unfold scratchRet InRange at h ⊢
  rw [scratch_off hs hle]
  have := hs.1
  have := hs.2.1
  omega

/-- The scratch stack and the return address are mapped. -/
theorem scratchRet_mapped {p : BitVec 64} (hs : StackOk m S) (h : scratchRet m S p) :
    (m.dmem.get? p).isSome := by
  have := hs.2.2 _ h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

end stack

section budget
variable [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ σ' : RtState} {m m' : MachineData}

/-- `RtPre` with more stack gives it with less. -/
theorem RtPre.le (h : RtPre rt S σ m) (hle : S' ≤ S) : RtPre rt S' σ m :=
  ⟨ProverX64V3Clmul.Runtime.StackOk.mono h.1 hle, h.2.1, h.2.2.1,
    fun p hp => h.2.2.2.1 p (scratchRet_le h.1 hle hp), h.2.2.2.2.1,
    fun l hl i hi hs => h.2.2.2.2.2 l hl i hi (scratchRet_le h.1 hle hs)⟩

/-- `RtPost` with less stack gives it with more. -/
theorem RtPost.le {G : BitVec 64 → Prop} (hs : StackOk m S) (hle : S' ≤ S)
    (h : RtPost rt S' σ σ' G m m') : RtPost rt S σ σ' G m m' :=
  ⟨h.1, h.2.1, h.2.2.1,
    fun p hp => h.2.2.2.1 p fun h' => hp (h'.imp_right (Or.imp_left (scratch_le hs hle))),
    h.2.2.2.2⟩

/-- An allocation with less stack is one with more, from a state that meets `RtPre`. -/
theorem Allocated.le {p : BitVec 64} {n : Nat} {align : BitVec 64 → Prop} (hpre : RtPre rt S σ m)
    (hle : S' ≤ S) (h : Allocated rt S' σ σ' m m' p n align) : Allocated rt S σ σ' m m' p n align :=
  ⟨RtPost.le hpre.1 hle h.1, h.2.imp id fun ⟨hp, ⟨hm, hw, hb⟩, hal, hl⟩ =>
    ⟨hp, ⟨hm, hw, fun i hi => let ⟨ho, hno, _⟩ := hb i hi
      ⟨ho, hno, fun hsr => ho.elim (hpre.2.2.2.1 _ hsr) fun hu => hu.elim
        (fun hu => absurd (Option.isNone_iff_eq_none.mp hu ▸ scratchRet_mapped hpre.1 hsr) (by simp)) id⟩⟩, hal, hl⟩⟩

end budget

section
variable [Host] {rt : Runtime} {S S' : Nat}

/-- **`malloc` with more stack.** -/
theorem MallocSpec.mono (h : MallocSpec rt S') (hle : S' ≤ S) : MallocSpec rt S :=
  fun σ m ⟨hpre, hn, hdf⟩ => (h σ m ⟨RtPre.le hpre hle, hn, hdf⟩).mono
    fun _ ⟨hpc, hr, ⟨⟨σ', ha⟩, hdf'⟩⟩ => ⟨hpc, hr, ⟨σ', Allocated.le hpre hle ha⟩, hdf'⟩

/-- **`calloc` with more stack.** -/
theorem CallocSpec.mono (h : CallocSpec rt S') (hle : S' ≤ S) : CallocSpec rt S :=
  fun σ m ⟨hpre, hn, hdf⟩ => (h σ m ⟨RtPre.le hpre hle, hn, hdf⟩).mono
    fun _ ⟨hpc, hr, ⟨⟨σ', ha, hz⟩, hdf'⟩⟩ => ⟨hpc, hr, ⟨σ', Allocated.le hpre hle ha, hz⟩, hdf'⟩

/-- **`free` with more stack.** -/
theorem FreeSpec.mono (h : FreeSpec rt S') (hle : S' ≤ S) : FreeSpec rt S :=
  fun σ n m ⟨⟨hpre, hb⟩, hdf⟩ => (h σ n m ⟨⟨RtPre.le hpre hle, hb⟩, hdf⟩).mono
    fun _ ⟨hpc, hr, ⟨⟨σ', hq⟩, hdf'⟩⟩ => ⟨hpc, hr, ⟨σ', hq.imp
      (fun ⟨h0, hp, hl⟩ => ⟨h0, RtPost.le hpre.1 hle hp, hl⟩)
      fun ⟨h0, hp, hl⟩ => ⟨h0, RtPost.le hpre.1 hle hp, hl⟩⟩, hdf'⟩

variable {k ki kv kq kd k3 k4 km Sm : Nat}

/-- **`stack_offsets` meets its contract**, with `insertion_sort_shift_left` and `driftsort_main`
proved from their code (`Ins.insertion_spec`, `DriftMain.driftsort_code_spec`): the eight functions
placed, the contracts of `malloc`, `calloc` and `free` with `Sm` bytes of stack and `memcpy`'s with
`1280`, `23408` bytes of stack and `Sm + 4240`. -/
theorem stackOffsets_code_spec (hp : Placed code k)
    (hpi : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure04.code ki)
    (hpv : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Vec.code kv)
    (hq : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06.code kq)
    (hd : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05.code kd)
    (h3 : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure0.code k3)
    (h4 : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure02.code k4)
    (hm : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure03.code km)
    (hmal : MallocSpec rt Sm) (hcal : CallocSpec rt Sm) (hfree : FreeSpec rt Sm)
    (hcpy : MemcpySpec 1280) (hSm : Sm + 4240 ≤ S) (hS : 23408 ≤ S) : StackOffsetsSpec rt S :=
  stackOffsets_spec' (Sr := S - 80) hp hpi (MallocSpec.mono hmal (by omega))
    (CallocSpec.mono hcal (by omega)) (FreeSpec.mono hfree (by omega))
    (DriftMain.driftsort_code_spec hpv hq hd h3 h4 hm hcpy hmal hfree (by omega) (by omega))
    (by omega) (by omega)

end

end

#guard_axioms stackOffsets_code_spec

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
