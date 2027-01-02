module

public import ProverAsm.Bus.X64.LeafFns.Contract
public import ProverAsm.Bus.X64.LeafFns.Layout.Spec
public import ProverAsm.Bus.X64.LayoutOf.Tail.SegG.Stack
import ProverAsm.Bus.X64.LayoutOf.Tail.End.Callees
import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Fence
import ProverAsm.Runtime.Mono

/-!
# `leaf::layout` ends at its return or at a refused allocation

`layoutTo_code`: `leaf::layout`'s contract from the code, its stops in `Stp`. `leafLayout_to` says all but the hole. It holds
for every runtime, so also for the one that keeps the hole (`Runtime.fence`). `leafLayout_abort` is `LeafLayoutAbort`.
-/

namespace ProverAsm.Bus.X64.LeafLayout

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.LeafLayout ProverAsm.Model.Bus.Balance
open ProverAsm.Bus.X64.LayoutOf.StackOffsets (stackOffsets_to Ins.insertion_to DriftMain.driftsort_code_to)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sm Sc k ks ki kv kq kd k3 k4 km : Nat}

/-- **`leaf::layout` from the code**: its own, that of `stack_offsets`, and that of the seven functions of its sort. The
premises are the contracts of `malloc`, `calloc` and `free` with `Sm` bytes of stack and that of `memcpy` with `Sc`. The
only stop is that of a failed allocation. -/
theorem layoutTo_code (hst : ∀ st, AllocStop st → Stp st) (hl : Placed ProverX64V3Clmul.Bus.LeafLayout.code k)
    (hp : Placed ProverX64V3Clmul.Verifier.MultilinearStackOffsets.code ks)
    (hpi : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure04.code ki)
    (hpv : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Vec.code kv)
    (hq : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06.code kq)
    (hd : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05.code kd)
    (h3 : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure0.code k3)
    (h4 : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure02.code k4)
    (hm : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure03.code km) (hmal : MallocSpec rt Sm)
    (hcal : CallocSpec rt Sm) (hfree : FreeSpec rt Sm) (hcpy : MemcpySpec rt Sc) (hSc : 1280 ≤ Sc)
    (hSm : Sm + 4320 ≤ S) (hS : Sc + 22208 ≤ S) (σ : RtState) (bs : List Block) (m : MachineData)
    (hpre : LeafLayoutPre rt S σ bs m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      LeafLayoutPost rt S σ bs m st.data) ∨ Stp st) ⟨m, Kraken.label! leafLayoutLabel⟩ := by
  let H : BitVec 64 → Prop := fun p ↦ InHole p ∧ (m.dmem.get? p).isNone
  have hH : ∀ p, H p → InHole p := fun _ h ↦ h.1
  have hn : ∀ p, H p → (m.dmem.get? p).isNone := fun _ h ↦ h.2
  obtain ⟨h1, h2, h3', h4', h5, h6, h7, h8, h9⟩ := id hpre
  have hmap : ∀ r ∈ [(reg m .rdi, 32), (reg m .rsi, 40 * bs.length)], Mapped m.dmem r.1 r.2 := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h2
    · exact h3'.2.1
  have hpre' : LeafLayoutPre (rt.fence H) S (σ.guard H) bs m :=
    ⟨h1.fence hn, h2, h3', h4', h5, h6, h7.guard hn hmap, ⟨fun p hp ↦ by
      obtain ⟨q1, q2, q3, q4, q5⟩ := h8.1 p hp
      exact ⟨q1, q2, q3, q4, fun i hi ↦ RtState.not_guard hn (LayoutOf.StackOffsets.usizes_mapped q1 i hi) (q5 i hi)⟩, h8.2⟩, h9⟩
  have hdrift := DriftMain.driftsort_code_to (S := S - 160) hst hpv hq hd h3 h4 hm (hcpy.fence (H := H)) hSc (hmal.fence hH)
    (hfree.fence hH) (by omega) (by omega)
  have hso : SoTo Stp (rt.fence H) (S - 80) := soTo_of hp (by omega)
    (stackOffsets_to hst hp ((hmal.fence hH).up (by omega)) ((hcal.fence hH).up (by omega)) ((hfree.fence hH).up (by omega))
      (Ins.insertion_to hpi (by omega)) hdrift (by omega))
  refine (leafLayout_to hst hl ((hmal.fence hH).up (by omega)) ((hfree.fence hH).up (by omega)) hso (by omega) _ bs m
    hpre').mono fun st h ↦ h.imp_left fun ⟨e1, e2, h⟩ ↦ ⟨e1, e2, ?_⟩
  obtain ⟨τ, q, r1, r2, r3, r4, r5, r6, r7⟩ := h
  obtain ⟨σ', rfl, r1, hn'⟩ := r1.of_fence hn
  refine ⟨σ', q, r1, fun a ha ↦ (r2 a (.inl ha)).elim (fun h ↦ h.imp_right (hn a)) .inr, r3, r4, r5,
    r6.imp_right fun ⟨g0, ⟨g1, g2, g3⟩, g4⟩ ↦ ⟨g0, ⟨g1, g2, fun i hi ↦ ?_⟩, g4⟩, fun a h1 h2 ↦ hn' a ⟨h1, h2⟩, r7⟩
  obtain ⟨g5, g6, g7⟩ := g3 i hi
  refine ⟨?_, fun h ↦ g6 (.inl h), g7⟩
  rcases g5 with (h | h) | h | h
  · exact .inl h
  · exact .inr (.inl (hn _ h))
  · exact .inr (.inl h)
  · exact h.elim

/-- **`LeafLayoutAbort` from the code.** -/
theorem leafLayout_abort (hl : Placed ProverX64V3Clmul.Bus.LeafLayout.code k)
    (hp : Placed ProverX64V3Clmul.Verifier.MultilinearStackOffsets.code ks)
    (hpi : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure04.code ki)
    (hpv : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Vec.code kv)
    (hq : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06.code kq)
    (hd : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05.code kd)
    (h3 : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure0.code k3)
    (h4 : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure02.code k4)
    (hm : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure03.code km) (hmal : MallocSpec rt Sm)
    (hcal : CallocSpec rt Sm) (hfree : FreeSpec rt Sm) (hcpy : MemcpySpec rt Sc) (hSc : 1280 ≤ Sc)
    (hSm : Sm + 4320 ≤ S) (hS : Sc + 22208 ≤ S) : ProverAsm.Bus.X64.LeafFns.LeafLayoutAbort rt S :=
  fun σ bs m hpre ↦ layoutTo_code (Stp := AllocAbort) (fun _ h ↦ h.abort) hl hp hpi hpv hq hd h3 h4 hm hmal hcal hfree
    hcpy hSc hSm hS σ bs m hpre

end

#guard_axioms leafLayout_abort

end ProverAsm.Bus.X64.LeafLayout
