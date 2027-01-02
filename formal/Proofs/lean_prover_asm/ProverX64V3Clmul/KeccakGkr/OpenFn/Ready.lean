module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.RunCtx
public import ProverX64V3Clmul.KeccakGkr.OpenFn.CutState
public import ProverX64V3Clmul.Mle.FillTab.There

/-!
# The pool is ready for each dispatch of `open` (x86-64)

`ORun.shared_get`: a shared byte that the dispatches do not write keeps its value along the run. `ORun.there`, `ORun.ready`: the pool is ready for a dispatch along the run, with one thread too.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (PsHeap psSize InRegions Region ProverStateAt VecHdr)
open ProverAsm.Contract.Prove.Cut
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.Runtime (PubBytes Statics)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange not_unm_of_isSome inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.SlotWeights (inRange_first)
open LeanVM.Parameters LeanVM.Protocol.Compile

public section

variable [Kraken.Labels] {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {d : MachineData}

/-- A byte of the blocks that the call takes is none of the threads', of the call's stack or of a GOT slot. -/
theorem OEntry.takes_ok (he : OEntry c) {q : BitVec 64} (hq : ProverAsm.Statement.TranscriptTier.InRegions c.takes q) : ¬c.X.Shared c.lines c.m0.dmem q ∧ ¬scratchRet c.m0 c.N q ∧ GotApart q 1 := by
  rcases takes_cases hq with hq | hq
  · have hb := block_blocks (h := c.h) hq
    refine ⟨he.shared q (.inr (.inr (.inr (.inr hb)))), (he.psOff q (.inr hb)).1, fun l hl i hi hin ↦ ?_⟩
    have e : gotAddr l + BitVec.ofNat 64 i = q := by unfold InRange at hin; bv_omega
    obtain ⟨b, hb', hin'⟩ := hq
    exact he.rt.2.2.2.2.1.2.1 b (he.psBlocks_live b (by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb'))) l hl i hi (by rw [e]; exact hin')
  · have hr : ProverAsm.Statement.TranscriptTier.InRegions c.rs q := hq.imp fun _ h ↦ ⟨taken_rs h.1, h.2⟩
    have h1 := he.rsOffAll q hr
    exact ⟨he.sharedAll q (.inr (.inr (.inr (.inl hr)))), h1.1, h1.2.2.2.2.2⟩

/-- A shared byte that the dispatches do not write keeps its value along the run. -/
theorem ORun.shared_get (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) {q : BitVec 64} (hs : c.X.Shared c.lines c.m0.dmem q) (hW : ¬c.X.W c.lines c.m0.dmem q) :
    d.dmem.get? q = c.m0.dmem.get? q := by
  refine h.frame.get_eq (he.disp.own q hs).1 ?_ ?_ (he.disp.mapped q hs)
  · rintro (h' | h' | h' | h')
    · exact he.shared q (.inl (scratch_ret h')) hs
    · exact he.shared q (.inr (.inr (.inr (.inl (out_rs h'))))) hs
    · exact he.shared q (.inr (.inr (.inl h'))) hs
    · exact hW h'
  · rintro (h' | h')
    · exact hW (.inr (.inr h'))
    · exact (he.takes_ok h').1 hs

/-- **The pool's threads are ready for a dispatch along the run.** -/
theorem ORun.there (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) (hT : 2 ≤ c.X.T) : c.X.There σc lines d.dmem := by
  have h0 := he.there hT
  have hst : ∀ q, scratchRet c.m0 c.N q → ¬c.X.Shared c.lines c.m0.dmem q := fun q hq ↦ he.shared q (.inl hq)
  refine h0.next_give (h0.entryOk_give he.rt he.disp hst fun q hq ↦ ?_) hT (h.since hT) h.disp (fun b hb hp h1 h2 ↦ h.keep b hb hp h1 h2) fun q hq ↦
    h.shared_get he (Disp.shared_of_ro hT hq) (h0.ro_not_W he.disp hT hq)
  exact he.takes_ok hq

/-- **The pool is ready for the next dispatch along the run**, with one thread too. -/
theorem ORun.ready (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) (h0 : PoolReady c.σ c.X.T c.X.p c.X.wp c.X.cell ⟨c.X.tbs, c.X.off, c.lines⟩ c.m0.dmem) :
    PoolReady σc c.X.T c.X.p c.X.wp c.X.cell ⟨c.X.tbs, c.X.off, lines⟩ d.dmem := by
  by_cases hT : 2 ≤ c.X.T
  · exact (h.there he hT).ready
  have hD := h.disp
  have st : ∀ q, Statics q → (d.dmem.get? q) = c.m0.dmem.get? q := fun q hq ↦
    h.shared_get he (.inr (.inl (.inl hq))) fun hw ↦ (he.disp.apart q hw).1 hq
  have inS : ∀ {a : BitVec 64} {n : Nat} (i : Nat), i < n → InRange a n (a + BitVec.ofNat 64 i) := fun i hi ↦ inRange_of_lt _ hi
  refine ⟨⟨hD.pub.topo, fun h' ↦ absurd h' hT, hD.w0E ▸ hD.pub.cellW, hD.tls, hD.cellE, h0.1.2.2.2.2.2.1, fun h' ↦ absurd h' hT, fun i hi ↦ ?_, ?_⟩,
    hD.cellsGot, fun h' ↦ absurd h' hT, fun h' ↦ absurd h' hT, fun i _ hi _ ↦ absurd hi (by omega)⟩
  · rw [st _ (.inr (.inl (inS i hi)))]
    exact h0.1.2.2.2.2.2.2.2.1 i hi
  · exact WordAt.of_agree h0.1.2.2.2.2.2.2.2.2 fun i hi ↦ st _ (.inr (.inr (inS i hi)))

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.ORun.ready
