module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.RunCtx
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.CutState
public import ProverX64V3Clmul.Mle.FillTab.There

/-!
# The full states give what the rows promise (x86-64)

- `LRun.there`, `LRun.ready`: the pool is ready for a dispatch along the run;
- `Body.kept`: what each full state has of the call is the row's `LayerKept`;
- `Body.transcript`: the row's `LayerTranscript`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (PsHeap psSize InRegions Region ProverStateAt VecHdr)
open ProverAsm.Contract.Prove.Cut
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.Runtime (PubBytes Statics)
open ProverX64V3Clmul.KeccakGkr.Prove (scratchBlocks claimBlocks eq_add_of_inRange not_unm_of_isSome inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.SlotWeights (inRange_first)
open LeanVM.Parameters LeanVM.Protocol.Compile
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs LayerEntry LayerKept LayerTranscript lf layerStack)
open ProverAsm.Contract.Bus.Rows (rbpSlots)

public section

variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {d : MachineData}

/-- A shared byte that the dispatches do not write keeps its value along the run. -/
theorem LRun.shared_get (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) {q : BitVec 64} (hs : c.X.Shared c.lines c.m0.dmem q) (hW : ¬c.X.W c.lines c.m0.dmem q) :
    d.dmem.get? q = c.m0.dmem.get? q := by
  refine h.frame.get_eq (he.disp.own q hs).1 ?_ ?_ (he.disp.mapped q hs)
  · rintro (h' | h' | h' | h' | h')
    · exact he.shared q (.inl (scratch_ret h')) hs
    · exact he.shared q (.inr (.inr (.inr (.inl (out_rs (.inl h')))))) hs
    · exact he.shared q (.inr (.inr (.inr (.inl (out_rs (.inr h')))))) hs
    · exact he.shared q (.inr (.inr (.inl h'))) hs
    · exact hW h'
  · rintro (h' | h')
    · exact hW (.inr (.inr h'))
    · exact he.shared q (.inr (.inr (.inr (.inr (block_blocks h'))))) hs

/-- **The pool's threads are ready for a dispatch along the run.** -/
theorem LRun.there (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (hT : 2 ≤ c.X.T) : c.X.There σc lines d.dmem := by
  have h0 := he.there hT
  have hst : ∀ q, scratchRet c.m0 c.N q → ¬c.X.Shared c.lines c.m0.dmem q := fun q hq ↦ he.shared q (.inl hq)
  refine h0.next_give (h0.entryOk_give he.rt he.disp hst fun q hq ↦ ?_) hT (h.since hT) h.disp (fun b hb hp h1 h2 ↦ h.keep b hb hp h1 h2) fun q hq ↦
    h.shared_get he (Disp.shared_of_ro hT hq) (h0.ro_not_W he.disp hT hq)
  have hb := block_blocks (h := c.h) hq
  refine ⟨he.shared q (.inr (.inr (.inr (.inr hb)))), (he.psOff q (.inr hb)).1, fun l hl i hi hin ↦ ?_⟩
  have e : gotAddr l + BitVec.ofNat 64 i = q := by unfold InRange at hin; bv_omega
  obtain ⟨b, hb', hin'⟩ := hq
  exact he.rt.2.2.2.2.1.2.1 b (he.psBlocks_live b (by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb'))) l hl i hi (by rw [e]; exact hin')

/-- **The pool is ready for the next dispatch along the run**, with one thread too. -/
theorem LRun.ready (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (h0 : PoolReady c.σ c.X.T c.X.p c.X.wp c.X.cell ⟨c.X.tbs, c.X.off, c.lines⟩ c.m0.dmem) :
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

/-! ## The row's facts -/

variable {rt : Runtime} {S S0 dd : Nat} {a : LayerArgs} {m0 m : MachineData} {tb cell : BitVec 64} {off : Nat}

/-- **The row's entry gives the run's entry**, with the room that the row's stack has. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.Rows.LayerEntry.entry (h : LayerEntry rt S tb cell off a dd m0) (hS : layerStack S0 ≤ S) : LEntry (a.call rt S m0) where
  pre := h.pre
  image := h.image
  link := h.link
  room := by
    have : layerStack S0 = 108664 + S0 := rfl
    show 74552 + 32768 ≤ S
    omega

/-- **What each full state has of the call is the row's `LayerKept`**, the held blocks the proof's and the frame's. -/
theorem Body.kept (h : LayerEntry rt S tb cell off a dd m0) (hS : layerStack S0 ≤ S) (hB : Body rt S a m0 lines bl sp' pf' pv σc m) :
    LayerKept rt S tb a m0 σc lines (pv.block 1 ++ bl) m := by
  have he := h.entry hS
  have R := hB.run
  have hthr := he.disp.thr
  have ht0 : a.X.tbs 0 = tb := h.thread.1
  have hblk : ∀ b ∈ pv.block 1, b ∈ (hT (a.call rt S m0) pv).blocks := fun b hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)
  refine ⟨hB.rsp, hB.df, hB.saved, R.ret, ⟨R.frame.rtAt, fun b hb h1 h2 ↦ ?_, R.ready he h.ready, fun q hq ↦ ?_, fun i hi p hp ↦ ?_, fun b hb hnb p hp ↦ ?_, fun p hp ↦ ?_,
    R.frame.threads⟩, ?_, R.hole, fun p hp ↦ R.frame.2.2.2.1 p fun hc ↦ hp ?_, ?_⟩
  · refine R.keep b hb (he.rt.2.2.1.2.2 b hb).2.2.2.2.1 h2 fun i hi e ↦ h1 ?_
    rw [e]
    exact List.mem_map_of_mem (f := fun i ↦ lineBlock (a.lines i)) (List.mem_range.mpr hi)
  · by_cases hT : 2 ≤ a.X.T
    · exact poolMem_thr (sc := ⟨a.X.tbs, a.X.off, a.lines⟩) hT (R.since hT) hq
    · exact absurd hq.1 hT
  · exact (R.linesFrom i hi p hp).elim (fun h ↦ .inl (.inl h)) fun h ↦ h.elim (fun h ↦ .inl (.inr (.inl h))) fun h ↦ h.elim (fun h ↦ .inl (.inr (.inr h))) .inr
  · exact (R.newLive b hb hnb p hp).elim (fun h ↦ .inl (.inl h)) fun h ↦ h.elim (fun h ↦ .inl (.inr (.inl h))) fun h ↦ h.elim (fun h ↦ .inl (.inr (.inr h))) .inr
  · rcases R.frame.2.2.2.2.1 p hp with h' | h' | ⟨i, hi, h'⟩ | ⟨b, hb, h'⟩
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr ⟨_, List.mem_append_right _ (List.mem_map_of_mem (f := fun i ↦ lineBlock (a.lines i)) (List.mem_range.mpr hi)), h'⟩)
    · exact .inr (.inr ⟨b, List.mem_append_left _ hb, h'⟩)
  · have := R.disp.pub.inTask
    rw [show (a.call rt S m0).X = a.X from rfl, h.inTask] at this
    exact this
  · rcases hc with h' | (h' | h' | h' | h' | h') | (⟨i, hi, h'⟩ | ⟨b, hb, h'⟩) | h'
    · exact .inl (.inr (.inl h'))
    · exact .inl (.inl h')
    · exact .inr (.inr ⟨_, List.mem_cons_self .., h'⟩)
    · obtain ⟨b, hb, h'⟩ := h'
      exact .inr (.inr ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hb)), h'⟩)
    · exact .inr (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h'⟩)
    · rcases h' with ⟨hT, h' | h'⟩ | h' | h'
      · exact .inl (.inr (.inr (.inr (.inl (.inl h')))))
      · exact .inl (.inr (.inr (.inr (.inl (.inr ⟨hT, (Disp.late_iff hthr).mp h'⟩)))))
      · exact .inr (.inl (by rw [← h.inTask]; exact h'))
      · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨_, h'.choose_spec.1, .inr h'.choose_spec.2⟩)))))
    · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr h'⟩)))))
    · exact .inr (.inr ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hb)), h'⟩)
    · exact .inl (.inr (.inr (.inl h')))
  · have hlive : ∀ b ∈ pv.block 1 ++ bl, b ∈ σc.live := fun b hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ R.psLive b (hblk b hb)) fun hb ↦ (R.blocks b hb).1
    have hoff : ∀ b ∈ pv.block 1 ++ bl, ∀ p, InRange b.1 b.2 p → ¬scratchRet m0 S p := fun b hb p hp ↦
      (List.mem_append.mp hb).elim (fun hb hs ↦ R.obj_ps he (.inl hs) (.inr ⟨b, hblk b hb, hp⟩)) fun hb ↦ (R.block_off he hb hp).1
    refine ⟨hlive, List.pairwise_append.mpr ⟨?_, R.blApart, fun b hb b' hb' ↦ ?_⟩, fun b hb ↦ ⟨(R.frame.2.2.1.2.2 b (hlive b hb)).2.1, ?_⟩⟩
    · unfold VecHdr.block; split
      · exact .nil
      · exact List.pairwise_singleton ..
    · refine (@List.Pairwise.forall _ _ _ ⟨fun _ _ h ↦ Or.symm h⟩ R.frame.2.2.1.2.1 _ (R.psLive b (hblk b hb)) _ (R.blocks b' hb').1 fun e ↦ ?_)
      exact (R.blOff b' hb' b'.1 (inRange_first (R.blocks b' hb').2.1)).2.2 ⟨b, hblk b hb, by rw [e]; exact inRange_first (R.blocks b' hb').2.1⟩
    · obtain ⟨-, h2, h3, -, -⟩ := he.rsp_toNat
      have hn := (R.frame.2.2.1.2.2 b (hlive b hb))
      refine apart_of_off (a := rspOf m0 - BitVec.ofNat 64 S) (n := S + 8) ?_ hn.2.1 (by omega) hn.2.2.2.2.1 fun q hq hin ↦ hoff b hb q hin hq
      have h1 := he.stack.1
      unfold NoWrap
      have : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := h3
      show (rspOf m0 - BitVec.ofNat 64 S).toNat + (S + 8) ≤ 2 ^ 64
      change S ≤ (rspOf m0).toNat at h1
      change (rspOf m0).toNat + 8 ≤ 2 ^ 64 at h2
      omega

/-- **The row's transcript.** -/
theorem Body.transcript (hB : Body rt S a m0 lines bl sp' pf' pv σc m) : LayerTranscript (pv.block 1 ++ bl) σc a m0 sp' pf' m :=
  ⟨pv, hB.run.ps, fun _ hb ↦ List.mem_append_left _ hb⟩

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Body.kept
