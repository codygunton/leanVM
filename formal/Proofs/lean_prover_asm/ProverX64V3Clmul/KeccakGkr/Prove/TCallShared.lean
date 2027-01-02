module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailCallees
public import ProverX64V3Clmul.Mle.FillTab.There

/-!
# The shared memory at a transcript call that dispatches (x86-64)

`TCallPre.sharedApart`: the common precondition of `prove_layer` and `open` has `SharedApart`, for the call's stack, its arguments' regions, the
transcript and its blocks. It states it through `Disp.Shared`, which holds `TOPOLOGY`, `POOL`, the panic count, the dispatcher's `WORKER_ID`, the
pool's memory, what the workers write and the words that only the threads' code reads.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement.TranscriptTier (ProverStateAt PsHeap Region psSize)
open LeanVM.Protocol.Compile
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

public section

/-- **A call that dispatches has `SharedApart`** for its stack and the regions `rs`, if no byte of them is one that the dispatch shares. -/
theorem sharedApart_of [Kraken.Labels] {N : Nat} {σ : RtState} {X : Disp} {lines : Nat → BitVec 64 × Nat} {rs : List Region} {m : MachineData} (hD : DispAt X σ lines m.dmem)
    (hS : ∀ q, scratchRet m N q → ¬ X.Shared lines m.dmem q) (hR : ∀ r ∈ rs, ∀ q, InRange r.1 r.2 q → ¬ X.Shared lines m.dmem q) (hTh : 2 ≤ X.T → X.There σ lines m.dmem) :
    SharedApart σ N X.p X.wp X.T X.cell ⟨X.tbs, X.off, lines⟩ rs m [] := by
  have hsh : ∀ q, X.Fixed m.dmem q → X.Shared lines m.dmem q := fun q hf ↦ Disp.shared_iff.mpr (.inl hf)
  have hrs : ∀ q, X.Shared lines m.dmem q → ∀ r ∈ rs, ¬ InRange r.1 r.2 q := fun q hq r hr hin ↦ hR r hr q hin hq
  have key : ∀ q, X.Fixed m.dmem q → (∀ i < X.T, ¬ InRange (scratchCell (X.tbs i) X.off) scratchCellBytes q) →
      ¬ scratchRet m N q ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ X64.InRegions (Scratches.regions ⟨X.tbs, X.off, lines⟩ X.T) q := fun q hf hc ↦
    ⟨fun hs ↦ hS q hs (hsh q hf), (hD.own q (hsh q hf)).1, (hD.own q (hsh q hf)).2 hc, fun ⟨r, hr, hin⟩ ↦ by
      obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
      have hi := List.mem_range.1 hi
      rcases List.mem_cons.1 hr with rfl | hr
      · exact hc i hi hin
      · obtain rfl := List.mem_singleton.1 hr
        exact hD.linesApart i hi q hin hf⟩
  refine ⟨fun q hq hs ↦ ?_, hD.pub.topoNw, hD.pub.poolNw, fun q hq ↦ ?_, fun hT q hq ↦ ?_, fun hT ↦ (hTh hT).start hT⟩
  · have ha := hD.apart q (.inl ⟨hq.1, .inl hq⟩)
    rcases hs with hs | hs | hs | hs
    · exact ha.1 (.inl hs)
    · exact ha.1 (.inr (.inl hs))
    · exact ha.2.1 hs
    · exact ha.1 (.inr (.inr hs))
  · have hf := ProverX64V3Clmul.Mle.FillTab.poolBytes_fixed hD.thr hq
    obtain ⟨a, b, c, e⟩ := key q hf fun i hi hc ↦ by
      obtain ⟨c1, -, c3⟩ := hD.cellsApart i hi q hc
      rcases hq with (hq | hq | hq | hq | hq) | hq
      · exact (hD.apart q (.inl ⟨hq.1, .inl hq⟩)).2.2.2.1 i hi hc
      · exact c1 (.inl (.inl hq))
      · exact c1 (.inl (.inr (.inl hq)))
      · exact c1 (.inr (.inr hq))
      · exact c1 (.inl (.inr (.inr hq)))
      · refine c3 ?_
        unfold Disp.Work
        unfold WorkerMem StartMem at hq ⊢
        rw [hD.thr] at hq
        exact hq
    refine ⟨a, b, c, fun ⟨r, hr, hin⟩ ↦ ?_⟩
    exact (List.mem_append.1 hr).elim (fun hr ↦ e ⟨r, hr, hin⟩) fun hr ↦ hrs q (hsh q hf) r hr hin
  · have hf : X.Fixed m.dmem q := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨hT, hq⟩)))))))
    obtain ⟨a, b, c, e⟩ := key q hf fun i hi hc ↦ (hTh hT).cellRo i hi q hc hq
    exact ⟨a, b, c, e, fun r hr hin ↦ absurd hin (hrs q (hsh q hf) r hr)⟩

/-- **A transcript call that dispatches has `SharedApart`**: what a dispatch reads and its workers write is off the call's stack, its arguments, the
transcript and its blocks. -/
theorem TCallPre.sharedApart [Kraken.Labels] {rt : Runtime} {N : Nat} {σ : RtState} {X : Disp} {lines : Nat → BitVec 64 × Nat} {ps : BitVec 64}
    {sp : Sponge} {pf : List UInt8} {os : List (List UInt8)} {h : PsHeap} {rs : List Region} {m : MachineData}
    (H : TCallPre rt N σ X lines ps sp pf os h rs m) :
    SharedApart σ N X.p X.wp X.T X.cell ⟨X.tbs, X.off, lines⟩ ((ps, psSize) :: rs ++ h.blocks) m [] := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hD, hS, hTh⟩ := H
  refine sharedApart_of hD (fun q hq ↦ hS q (.inl hq)) (fun r hr q hin ↦ ?_) hTh
  rcases List.mem_append.1 hr with hr | hr
  · rcases List.mem_cons.1 hr with rfl | hr
    · exact hS q (.inr (.inr (.inl hin)))
    · exact hS q (.inr (.inr (.inr (.inl ⟨r, hr, hin⟩))))
  · exact hS q (.inr (.inr (.inr (.inr ⟨r, hr, hin⟩))))

end

#guard_axioms sharedApart_of
#guard_axioms TCallPre.sharedApart

end ProverX64V3Clmul.KeccakGkr.Prove
