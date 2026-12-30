module

public import ProverX64V3Clmul.Execute.ExecOnce.ImageCall
public import ProverAsm.Contract.Prove.ToExecution
import ProverAsm.Heavy

/-!
# `ExecLoaded.off` at `prove`'s entry (x86-64)

`RoApart I σ M`: no byte that the image `I` fixes is the runtime's, in a live heap block, or in the memory `M` that the pool of an earlier call keeps. It is
all that
`off` asks of the runtime's state (`off_iff`): the rest of `off` is that the call's own objects and stack are none of the image. It has no producer: `RtPre`
says nothing
of the image, and `StackOffLive` only of the stack. The joint packet's `CallImage I` has the first two parts for its list `I` (`CallImage.roApart`), so the
clause is that
premise with `execImage` as the list, and `MemSafe execImage` for a call with a pool.

`ExecLoaded.at_cpu`: from `prove`'s entry to `cpu::prove`'s, where `publication_reaches` takes `ExecLoaded`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- **The read-only image is none of the runtime's memory**: no byte that `I` fixes is owned by the runtime, in a live heap block, or in the memory `M` that
an earlier
call's pool keeps. -/
def RoApart [Kraken.Labels] (I : Image) (σ : RtState) (M : BitVec 64 → Prop) : Prop :=
  ∀ q, InRegions I.fixed q → ¬ σ.own q ∧ (∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) ∧ ¬ M q

end

public section

variable [Kraken.Labels] {I : Image} {Z M : BitVec 64 → Prop} {σ : RtState} {m : MachineData} {tb : BitVec 64} {off n unit cap : Nat} {R : BitVec 64 → Prop}
  {buf : BitVec 64}

/-- **What `off` asks of `σ`, exactly.** `C`: the call's own bytes that it may write (its stack and objects); `M`: the pool's memory. -/
theorem off_iff {C : BitVec 64 → Prop} (hm : ∀ r ∈ I.fixed, Mapped m.dmem r.1 r.2) :
    (∀ q, InRegions I.fixed q → ¬ HeapByte (fun q ↦ C q ∨ M q) σ m q) ↔ RoApart I σ M ∧ ∀ q, InRegions I.fixed q → ¬ C q := by
  refine ⟨fun h ↦ ⟨fun q hq ↦ ⟨fun hx ↦ h q hq (.inl hx), fun b hb hx ↦ h q hq (.inr (.inr (.inl ⟨b, hb, hx⟩))),
      fun hx ↦ h q hq (.inr (.inr (.inr (.inr hx))))⟩,
    fun q hq hx ↦ h q hq (.inr (.inr (.inr (.inl hx))))⟩, fun ⟨h, hC⟩ q hq hx ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := h q hq
  rcases hx with hx | hx | ⟨b, hb, hx⟩ | hx | hx
  · exact h1 hx
  · obtain ⟨r, hr, hin⟩ := hq
    have := BarFix.mapped (hm r hr) hin
    rw [Option.isNone_iff_eq_none.1 hx] at this
    cases this
  · exact h2 b hb hx
  · exact hC q hq hx
  · exact h3 hx

/-- **The joint packet's image premise gives the clause** for its list, with no pool. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.CallImage.roApart (h : CallImage I σ tb off n unit R buf cap m) : RoApart I σ fun _ ↦ False :=
  fun q ⟨r, hr, hq⟩ ↦ have k := (h.held.held r (List.mem_append_left _ hr)).2 q hq
    ⟨k.1, k.2.1, id⟩

end

public section

/-- **The image at `cpu::prove`'s entry**, from `prove`'s entry (`σ0`, `m0`) by the run between them. `hZ`: what `cpu::prove`'s call may write is what the
run from the
entry may. -/
theorem ExecLoaded.at_cpu [Host] {Z : BitVec 64 → Prop} {σ0 σ : RtState} {m0 m : MachineData} {tb : BitVec 64} {off S : Nat} {H : BitVec 64 → Prop}
    (h : ExecLoaded Z σ0 m0 tb off) (hr : RunSeg Z σ0 m0 σ m) (hZ : ∀ q, callMine S m q ∨ HeldMem σ H q → HeapByte Z σ0 m0 q) :
    ExecLoaded (fun q ↦ callMine S m q ∨ HeldMem σ H q) σ m tb off :=
  { h.at_call hr with
    off := fun q hq hx ↦ (h.at_call hr).off q hq (hx.imp_right fun hx ↦ hx.imp_right fun hx ↦ hx.imp_right (hZ q)) }

end

#guard_axioms off_iff
#guard_axioms ProverAsm.Contract.Prove.EntryImage.CallImage.roApart
#guard_axioms ExecLoaded.at_cpu

end ProverX64V3Clmul.Execute.ExecOnce
