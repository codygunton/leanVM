module

public import ProverX64V3Clmul.Execute.SegWalk.GrowL
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Plan
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.TblCuts
public import ProverX64V3Clmul.Execute.WalkMem.Callees
public import ProverX64V3Clmul.Runtime.GrowRun
public import ProverAsm.Runtime.X64.GrowOneCopies
public import ProverAsm.Runtime.X64.GrowOneU32
import all ProverAsm.Runtime.X64.GrowOneCopies
import all ProverAsm.Runtime.X64.GrowOneU32
import ProverAsm.Heavy

/-!
# `grow_one` of the walk's `Vec`s under a run (x86-64)

`growOne_S`: `GrowOneS` (with `GrowOneS.toL` it gives `GrowOneL`, so `GrowOneE`) for a copy of `RawVec<T>::grow_one` that calls `lean_vm_core`'s `finish_grow`, from its two walks, with `128`
bytes of stack above the allocator's. Its instances are the copies that `walk::<Segment>` and its callees call.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Statement.RawVec (GrowOnePreFor GrowOnePostFor)

public section

variable [Host] {E : RunCfg} {k kf S : Nat}

/-- **`grow_one`'s contract as `GrowOneL`, for an old block of fewer than `2 ^ 62` bytes.** The copy asks for twice the capacity, and `finish_grow` refuses more than
`2 ^ 63` bytes with the alignment (a capacity overflow, which is a panic). So this bound of the old block's length is what a call must show to stop only at a failed allocation. -/
@[expose] def GrowOneS (E : RunCfg) (sym : Label) (size align : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h, E.SpecStop (Kraken.label! sym) (fun m ↦ (GrowOnePreFor size rt S σ h m ∧ GrowInL E σ S size h m) ∧ size * h.cap.toNat < 2 ^ 62)
    (GrowOnePostFor size align rt S σ h)

omit [Host] in
/-- An old block of fewer than `2 ^ 62` bytes: twice the capacity fits. The element sizes are multiples of 4. -/
theorem growFits_of_short {size : Nat} {h : VecHdr} (h4 : 4 ∣ size) (hs : size ≤ 2 ^ 10) (hb : size * h.cap.toNat < 2 ^ 62) :
    ProverX64V3Clmul.Runtime.GrowFits size h := by
  obtain ⟨n, rfl⟩ := h4
  unfold ProverX64V3Clmul.Runtime.GrowFits
  rcases Nat.le_total (2 * h.cap.toNat) 4 with hc | hc
  · rw [Nat.max_eq_right hc]; omega
  · rw [Nat.max_eq_left hc, Nat.mul_mul_mul_comm]
    rw [Nat.mul_assoc] at hb
    omega

/-- **A copy of `grow_one` that calls `lean_vm_core`'s `finish_grow` meets `GrowOneS`** under any run. -/
theorem growOne_S (hE : E.Ok) {code : List Directive} {sym : Label} {size align : Nat} (hp : NativeRustcX64.Placed code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) (hsym : code[0]? = some (.label sym))
    (hwE : run code (jumpTable code) [] (GrowOne.entry 16).i (GrowOne.entry 16).S =
      some [GrowOne.callLeaf FinishGrow.fgSym align (some size) 16])
    (hwP : run code (jumpTable code) [] (GrowOne.post 16).i (GrowOne.post 16).S = some (GrowOne.postLeaves 16))
    (hS : E.rt.budget + 128 ≤ S) (hsz : 2 ≤ size) (hs10 : size ≤ 2 ^ 10) (h4 : 4 ∣ size) (hdvd : align ∣ 8) (h0 : 0 < align) :
    GrowOneS E sym size align E.rt S := fun σ h m ⟨⟨hpre, hin⟩, hb⟩ ↦
  ProverX64V3Clmul.Runtime.GrowRun.grow_one_run hE hp hsym hwE hwP
    (ProverX64V3Clmul.Runtime.GrowRun.fg_run hE hpf (Nat.le_refl _) (Nat.le_refl _))
    (by omega) hsz (by omega) hdvd h0 σ h m hpre hin.stk hin.hdr hin.thaw
    fun st h hr ↦ have a := ProverX64V3Clmul.Runtime.AllocAbort.of_raw h (hr (growFits_of_short h4 hs10 hb)); hE.stop st a.1 a.2

/-- The old block of a claim's `Vec` has fewer than `2 ^ 62` bytes, as the real allocator handed it out (`SmallLive`, by `RunCfg.Full.small`). -/
theorem short_of_live (hF : E.Full) {size : Nat} {σ : RtState} {h : VecHdr} {m : MachineData} (hpre : GrowOnePreFor size E.rt S σ h m) :
    size * h.cap.toNat < 2 ^ 62 := by
  by_cases hc : h.cap = 0
  · rw [hc, show (0 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero]; exact Nat.two_pow_pos 62
  · have hl := hpre.2.2.2.2.1 _ (by unfold VecHdr.block; rw [ite_eq_right hc]; exact List.mem_singleton_self _)
    exact hF.small hpre.2.1.2.1 _ hl.1

/-- **`GrowOneL` in a claim's run**, the old block's length from the real allocator. -/
theorem GrowOneS.toL (hF : E.Full) {sym : Label} {size align : Nat} (H : GrowOneS E sym size align E.rt S) : GrowOneL E sym size align E.rt S := fun σ h m hm ↦
  H σ h m ⟨hm, short_of_live hF hm.1⟩

/-- `grow_one` of the pending counts' `Vec<(u8, u32)>`. -/
theorem pendGrow_L (hE : E.Ok) (hF : E.Full) (hp : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecGrowOne4.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) (hS : E.rt.budget + 128 ≤ S) :
    GrowOneL E Arith.Reads.RC.pendGrowLabel 8 4 E.rt S :=
  (growOne_S hE hp hpf rfl (GrowOneU32.u8u32WE.trans (rfl : _ = some [GrowOne.callLeaf FinishGrow.fgSym 4 (some 8) 16])) (GrowOneU32.u8u32WP.trans rfl) hS
    (by decide) (by decide) (by decide) (by decide) (by decide)).toL hF

/-- `grow_one` of the events' `Vec<Event>`. -/
theorem eventGrow_L (hE : E.Ok) (hF : E.Full) (hp : NativeRustcX64.Placed ProverX64V3Clmul.Execute.SegmentsEventGrowOne.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) (hS : E.rt.budget + 128 ≤ S) :
    GrowOneL E ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 E.rt S :=
  (growOne_S hE hp hpf rfl (GrowOneCopies.eventWE.trans (rfl : _ = some [GrowOne.callLeaf FinishGrow.fgSym 8 (some 32) 16])) (GrowOneCopies.eventWP.trans rfl) hS
    (by decide) (by decide) (by decide) (by decide) (by decide)).toL hF

/-- `grow_one` of the count fixups' `Vec<Fixup>`. -/
theorem fixupGrow_L (hE : E.Ok) (hF : E.Full) (hp : NativeRustcX64.Placed ProverX64V3Clmul.Execute.SegmentsFixupGrowOne.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) (hS : E.rt.budget + 128 ≤ S) :
    GrowOneL E GrowOneCopies.fixupGrowOneSym 12 4 E.rt S :=
  (growOne_S hE hp hpf rfl (GrowOneCopies.fixupWE.trans (rfl : _ = some [GrowOne.callLeaf FinishGrow.fgSym 4 (some 12) 16])) (GrowOneCopies.fixupWP.trans rfl) hS
    (by decide) (by decide) (by decide) (by decide) (by decide)).toL hF

/-- `grow_one` of the rows' chunks, `Vec<Vec<Drow>>`. -/
theorem chunksGrow_L (hE : E.Ok) (hF : E.Full) (hp : NativeRustcX64.Placed ProverX64V3Clmul.Execute.TraceDrowGrowOne.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) (hS : E.rt.budget + 128 ≤ S) :
    GrowOneL E RowKit.drowChunksSym 24 8 E.rt S :=
  (growOne_S hE hp hpf rfl (GrowOneCopies.drowVecWE.trans (rfl : _ = some [GrowOne.callLeaf FinishGrow.fgSym 8 (some 24) 16])) (GrowOneCopies.drowVecWP.trans rfl) hS
    (by decide) (by decide) (by decide) (by decide) (by decide)).toL hF

/-- `grow_one` of the KECCAK lanes, `Vec<[u64; 25]>`. -/
theorem lanesGrow_L (hE : E.Ok) (hF : E.Full) (hp : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecGrowOne2.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) (hS : E.rt.budget + 128 ≤ S) :
    GrowOneL E GrowOneCopies.lanesGrowOneSym 200 8 E.rt S :=
  (growOne_S hE hp hpf rfl (GrowOneCopies.lanesWE.trans (rfl : _ = some [GrowOne.callLeaf FinishGrow.fgSym 8 (some 200) 16])) (GrowOneCopies.lanesWP.trans rfl) hS
    (by decide) (by decide) (by decide) (by decide) (by decide)).toL hF

/-- `grow_one` of the links' and `spread`'s `Vec<u32>`. -/
theorem u32Grow_L (hE : E.Ok) (hF : E.Full) (hp : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecGrowOne7.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) (hS : E.rt.budget + 128 ≤ S) :
    GrowOneL E ProverX64V3Clmul.Execute.WalkMem.u32GrowOneLabel 4 4 E.rt S :=
  (growOne_S hE hp hpf rfl (GrowOneU32.u32WE.trans (rfl : _ = some [GrowOne.callLeaf FinishGrow.fgSym 4 (some 4) 16])) (GrowOneU32.u32WP.trans rfl) hS
    (by decide) (by decide) (by decide) (by decide) (by decide)).toL hF

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.pendGrow_L
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.eventGrow_L
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.fixupGrow_L
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.chunksGrow_L
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.lanesGrow_L
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.u32Grow_L

end ProverX64V3Clmul.Execute.SegWalk
