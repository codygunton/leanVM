module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Entry
import ProverAsm.Heavy

/-!
# The run across a stretch of the skip phase (x86-64)

The skip phase's stretches say what they keep by `LSt` over the caller's bytes (`Plain`). `LRun.plain` takes such a stretch into the run of `prove_layer`, with the run's blocks that it frees (`G`) and those that it makes.
`AtStart.run`: at the head of the dispatch of `skip_sums` the run holds the workers' slots too.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt add_add_ofNat
open ProverX64V3Clmul.KeccakGkr.Prove (psAt_keep psBlocks_pos)
open ProverX64V3Clmul.KeccakGkr.SlotWeights (inRange_first)
open ProverX64V3Clmul.KeccakGkr.Skip (SkipModel)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

public section

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl bl' : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc σ2 : RtState} {d d' : MachineData} {G : BitVec 64 → Prop} {r : Nat}
  {dr : List (Nat × Nat)}

/-- **The run across a stretch that keeps the caller's bytes** but `G`, bytes of blocks that the run held. A new block has none of the kept bytes and none of the stack's. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.plain (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (L : LSt c.dc r (fun q ↦ Plain c.dc σc d q ∧ ¬G q) dr d σ2 d') (hth : SameThreads σc σ2)
    (hG : ∀ q, G q → InRegions bl q) (hlive : ∀ b ∈ σc.live, b ∈ σ2.live ∨ (b.2 ≠ 0 ∧ ∀ q, InRange b.1 b.2 q → G q))
    (hnew : ∀ b ∈ σ2.live, b ∈ σc.live ∨ ∀ q, InRange b.1 b.2 q → ¬(Plain c.dc σc d q ∧ ¬G q) ∧ ¬skipK.Stk c.dc q)
    (hbl : ∀ b ∈ bl', b ∈ σ2.live ∧ 0 < b.2 ∧ (b ∈ bl ∨ ∀ q, InRange b.1 b.2 q → ¬(Plain c.dc σc d q ∧ ¬G q) ∧ ¬skipK.Stk c.dc q)) (hap : bl'.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) :
    LRun c lines bl' sp' pf' pv σ2 d' := by
  -- A byte that is neither kept nor the stack's was the runtime's, unmapped, or is taken.
  have out : ∀ q, ¬(Plain c.dc σc d q ∧ ¬G q) → ¬skipK.Stk c.dc q → Born σc d.dmem q ∨ G q := fun q h1 h2 ↦ by
    by_contra hn
    rw [not_or] at hn
    refine h1 ⟨⟨?_, fun ho ↦ hn.1 (.inl ho), h2⟩, hn.2⟩
    cases hg : d.dmem.get? q with
    | none => exact absurd (.inr (by rw [hg]; rfl)) hn.1
    | some _ => rfl
  have hps : ∀ q, σc.own q ∨ skipK.Stk c.dc q ∨ G q ∨ (d.dmem.get? q).isNone → ¬PsB c pv q := fun q hq hp ↦ by
    rcases hq with hq | hq | hq | hq
    · exact h.fix_off he (.inr (.inl hp)) (.inl hq)
    · exact h.obj_ps he (.inl (he.stk_ret hq)) hp
    · obtain ⟨b, hb, hin⟩ := hG q hq
      exact (h.block_off he hb hin).2.1 hp
    · exact h.fix_off he (.inr (.inl hp)) (.inr hq)
  have hf : ProverX64V3Clmul.KeccakGkr.Frame c.rt σc σ2 (skipK.Stk c.dc) G d d' := by
    refine ⟨fun q hq hm ↦ ?_, L.rt.1, L.rt.2.1, fun q hq ↦ ?_, fun q hq ↦ ?_, L.rt.2.2, hth⟩
    · by_cases hs : skipK.Stk c.dc q
      · exact (L.stk q hs).1
      · exact (L.keep q ⟨⟨hm, fun ho ↦ hq (.inl ho), hs⟩, fun hg ↦ hq (.inr hg)⟩).2.1
    · rw [not_or, not_or, not_or] at hq
      refine (L.keep q ⟨⟨?_, hq.1, hq.2.1⟩, hq.2.2.1⟩).1
      cases hg : d.dmem.get? q with
      | none => rw [hg] at hq; exact absurd rfl hq.2.2.2
      | some _ => rfl
    · have := out q (fun hk ↦ (L.keep q hk).2.2 hq) fun hs ↦ (L.stk q hs).2.1 hq
      exact this.elim (fun h ↦ h.elim .inl fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h)
  have hpl : ∀ b ∈ (hT c pv).blocks, ∀ q, InRange b.1 b.2 q → PsB c pv q := fun b hb q hq ↦ .inr ⟨b, hb, hq⟩
  refine h.call he hf L.hole (fun q hq ↦ .inl (he.stk_scratch hq)) (fun q hq ↦ .inl (hG q hq)) hlive (fun b hb ↦ (hnew b hb).imp_right fun h1 q hq ↦ out q (h1 q hq).1 (h1 q hq).2)
    (psAt_keep h.ps hf.2.2.2.1 (fun q hq ↦ ⟨fun h1 ↦ hps q hq (.inl h1), fun h1 ↦ hps q hq (.inr h1)⟩) fun b hb ↦ ?_) (fun q hq ↦ .inl hq) (fun b hb ↦ ?_) hap
  · refine (hlive b (h.psLive b hb)).resolve_right fun ⟨_, hg⟩ ↦ ?_
    have h0 := inRange_first (psBlocks_pos hb)
    exact hps _ (.inr (.inr (.inl (hg _ h0)))) (hpl b hb _ h0)
  · obtain ⟨h1, h2, h3⟩ := hbl b hb
    refine ⟨h1, h2, h3.imp_right fun h3 q hq ↦ out q (h3 q hq).1 (h3 q hq).2, fun q hq hp ↦ ?_⟩
    rcases h3 with h3 | h3
    · exact (h.blOff b h3 q hq).2.2 hp
    · refine hps q ?_ (.inr hp)
      exact (out q (h3 q hq).1 (h3 q hq).2).elim (fun h ↦ h.elim .inl fun h ↦ .inr (.inr (.inr h))) fun h ↦ .inr (.inr (.inl h))

end

section
variable [Host] {k : Nat} {c : LCall} {M : SkipModel} {WitInv : DataMem → Prop} {WitFp : BitVec 64 → Prop} {W R t g q : BitVec 64} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge}
  {pf' : List UInt8} {pv : VecHdr} {σc σ' : RtState} {d : MachineData} {st : MachineState}

/-- **The run at the head of the dispatch of `skip_sums`** holds the workers' slots. -/
theorem AtStart.run (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (S : AtStart k c.dc (Plain c.dc σc d) M WitInv WitFp W R t g σc lines d q σ' st) :
    LRun c lines ((q, 128 * c.X.T) :: bl) sp' pf' pv σ' st.data := by
  have hql : (q, 128 * c.X.T) ∈ σ'.live := by rw [S.live]; exact List.mem_cons_self
  have hpos : 0 < 128 * c.X.T := (S.ls.rt.2.1.2.2 _ hql).2.2.2.2.1
  have hnd := S.ls.rt.2.1.2.1
  unfold LiveDisjoint at hnd
  rw [S.live] at hnd
  have hoff : ∀ x, InRange q (128 * c.X.T) x → ¬(Plain c.dc σc d x ∧ ¬False) ∧ ¬skipK.Stk c.dc x := fun x hx ↦ ⟨fun hp ↦ (S.off x hx).1 hp.1, (S.off x hx).2.1⟩
  refine h.plain (G := fun _ ↦ False) he (S.ls.sub fun _ hq ↦ hq.1) S.threads (fun _ hq ↦ hq.elim) (fun b hb ↦ .inl (by rw [S.live]; exact List.mem_cons_of_mem _ hb)) (fun b hb ↦ ?_) (fun b hb ↦ ?_)
    (List.pairwise_cons.mpr ⟨fun b hb ↦ (List.pairwise_cons.mp hnd).1 b (h.blocks b hb).1, h.blApart⟩)
  · rw [S.live] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact .inr hoff
    · exact .inl hb
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨hql, hpos, .inr hoff⟩
    · exact ⟨by rw [S.live]; exact List.mem_cons_of_mem _ (h.blocks b hb).1, (h.blocks b hb).2.1, .inl hb⟩

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.plain
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.AtStart.run
