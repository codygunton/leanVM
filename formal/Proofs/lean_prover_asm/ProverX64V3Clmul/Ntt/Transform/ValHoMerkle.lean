module

public import ProverX64V3Clmul.Ntt.Transform.ValHoSteps

/-!
# The hand-over's sink facts for the Merkle sink (`Call.HoLinOk`, `Call.HoReal`)

`Call.merkle_hoLinOk`: for a call whose sink is the Merkle sink's job (`merkleJob`, the scratch cells `Free` the
call's `SCRATCH` cells, the heap `merkleHeap`), the witnesses of `SinkAdmissible`'s linearizable branch with the held
draft R1'(a) rev 6's additions (`Call.HoLinOk`), and the sink's realization of the claims' steps (`Call.HoReal`) from
the Merkle form of decision 10's `hreal`.

The witnesses are `merkle_sinkAdmissible`'s: the blocks `B` the bytes of `Arena` in the flags' block, `P` `Arena`,
the scratch cells and the flags' pointer, the footprints `W` the header words and the nodes and counters, the reads
`R` all but the worker's cell, the claims' steps `cstep`. `merkle_sinkAdmissible` states them under an existential,
so its proof is followed here with the witnesses explicit. Rev 6's clauses are lane B's per-step lemmas
(`MerkleStepFoot`): `stepW` from `cstep_footB`, `stepH` from `cstep_heap`; `hB` (`B` in `Fresh = Arena`) and `hP`
(`P` in `J`, `Fresh` or the cells) from the witnesses' definitions.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym LeanVM.Parameters LeanVM.Semantics ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.DispKit

@[expose] public section

section
variable [Host] {c : Call}

/-- **`HoLinOk` and `HoReal` for the Merkle sink**: the call's sink the Merkle job (`hj`, its scratch cells the
call's `SCRATCH` cells), its heap the flags' block (`hH`), the window of `wt` blocks of `2^b` rows from task `first0`,
the builder laid out as the steps need (`hL`), the job's bytes holding the header words and the nodes and counters
(`hJ`), the worker's cell off them and off `Arena` (`hcell`), the flags placed at `a` in `Arena` (`hfa`), and the
sink's code realizing the claims' steps (`hreal`, decision 10). -/
theorem Call.merkle_hoLinOk {cx : Ctx} {p base units a : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
    {lh : LeafHasher} {tabs : List (BitVec 64 × List UInt8)} {Arena : BitVec 64 → Prop} {first0 wt : Nat}
    {blk : Nat → List K}
    (hj : c.j = merkleJob p base units uptr N cut lh tabs Arena c.cellsF (merkleEff cx p base uptr N cut Arena a)
      (MerklePre cx p base uptr N cut Arena c.cellsF wt blk))
    (hH : c.H = merkleHeap p) (hL : Layout p base uptr N cut Arena c.cellsF)
    (hF : ∀ q, InBuilder base uptr N cut q → ¬ c.cellsF q) (hAF : ∀ q, Arena q → ¬ c.cellsF q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (hN : N = 2 ^ cx.sh.h) (hk : c.kL = cx.sh.b) (hfirst : c.a.firstRow = first0 * 2 ^ cx.sh.b)
    (hwt : c.a.windowRows / 2 ^ cx.sh.b = wt) (hw0 : 0 < wt) (hw : wt ∣ first0)
    (hJ : ∀ q, HdrW p q ∨ InBuilder base uptr N cut q → c.J q)
    (hcell : ∀ i < 8, ¬ Hdr p (c.cell + BitVec.ofNat 64 i) ∧
      ¬ InBuilder base uptr N cut (c.cell + BitVec.ofNat 64 i) ∧ ¬ Arena (c.cell + BitVec.ofNat 64 i))
    {L : DataMem → List (BitVec 64 × Nat)} {O : List (BitVec 64 × Nat)} (hLa : ∀ d, AlignedWords (L d))
    (hOa : AlignedWords O)
    (hreal : SinkStepsRealized Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T wt c.a.firstRow cx.sh.b
      (blockRows c.a.N c.a.start c.a.numNtts cx.sh.b c.a.lane) L O
      (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0) l0
      (c.j.Ready c.a.firstRow c.a.windowRows cx.sh.b (blockRows c.a.N c.a.start c.a.numNtts cx.sh.b c.a.lane))
      c.j.Same) :
    ∃ x : HoLinW, c.HoLinOk x ∧ c.HoReal x := by
  -- the claims' effect is their steps'
  have hEff : ∀ cl d, c.hoEff cl d =
      (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0 cl) (d, l0 cl)).1 := by
    intro cl d
    show claimEff (c.a.blockEff c.j c.kL) cl d = _
    rw [hj, hk]
    exact claimEff_eq c.a hfirst cl d
  have hc : ∀ q, InRange c.cell 8 q → ¬ Hdr p q ∧ ¬ InBuilder base uptr N cut q ∧ ¬ Arena q := fun q hr ↦ by
    have := hcell _ hr
    rwa [← ProverAsm.Runtime.eq_add_of_inRange hr] at this
  have hHdrF : ∀ q, Hdr p q → ¬ c.cellsF q := fun q ⟨i, hi, e⟩ ↦ by rw [e]; exact (hL.hdr i hi).2.2
  have hSame : c.j.Same = MerkleSame p Arena c.cellsF := by rw [hj]; rfl
  have hInv : c.j.Inv = MerkleInv p base units uptr N cut lh tabs Arena c.cellsF := by rw [hj]; rfl
  refine ⟨⟨fun d q ↦ FlagsBlk p d q ∧ Arena q, fun q ↦ Arena q ∨ c.cellsF q ∨ PtrWord p q,
    fun _ q ↦ HdrW p q ∨ InBuilder base uptr N cut q, fun _ q ↦ ¬ InRange c.cell 8 q, MLoc,
    Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0, l0, L, O⟩,
    ⟨?hu, ⟨?w1, ?w2, ?w3⟩, ?hBH, ?hif, ?his, ?hrsm, ?hff, fun _ q hq ↦ hJ q hq, ?hrs, ?hlin, hLa, hOa,
      fun _ _ h ↦ by rw [hj]; exact h.2, ?hP, ?stepW, ?stepH⟩, ?hR⟩
  case hu =>
    rw [hSame]
    refine ⟨MerkleSame.refl, fun _ _ h ↦ h.symm, fun _ _ _ h h' ↦ h.trans h', fun cl d d' h ↦ ?_,
      fun d d' h q _ _ hP ↦ h.outside q (fun h' ↦ hP (.inl h')) (fun h' ↦ hP (.inr (.inl h')))
        fun h' ↦ hP (.inr (.inr h'))⟩
    rw [hEff, hEff]
    exact eff_same hL hF hfa first0 cl h
  case w1 =>
    -- a claim writes its footprint and the flags' block of `Arena`
    intro cl d q hq
    beta_reduce at hq
    rw [hEff] at hq ⊢
    by_cases hB : FlagsBlk p (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0 cl)
      (d, l0 cl)).1 q
    · have hA : ¬ Arena q := fun ha ↦ hq (.inr ⟨hB, ha⟩)
      by_cases hg : MerkleInst.Good cx p Arena d
      · rcases eff_flagsBlk_cases hL hfa.2 first0 cl d hB with hB0 | ⟨i, hi, rfl⟩
        · refine absurd ?_ hA
          rw [ProverAsm.Runtime.eq_add_of_inRange hB0.2]
          exact (hg hB0.1).1.2 _ hB0.2
        · exact absurd (hfa.2 i hi) hA
      · show (runSteps ((claimLabels first0 cl).map (cstep cx p base uptr N cut Arena (fun _ ↦ a) cl))
          (d, fun _ ↦ none)).1.get? q = d.get? q
        rw [steps_bad hg cl]
    · exact eff_footB hL hfa.2 first0 cl d q fun h ↦ h.elim (fun h ↦ hq (.inl (.inl h)))
        fun h ↦ h.elim (fun h ↦ hq (.inl (.inr h))) hB
  case w2 =>
    -- what a claim writes depends only on all but the cell
    intro cl d d' h q hq
    rw [hEff, hEff]
    refine eff_agree (X := fun q ↦ ¬ InRange c.cell 8 q) (fun q hh hr ↦ (hc q hr).1 hh)
      (fun q hb hr ↦ (hc q hr).2.1 hb) (fun q ha hr ↦ (hc q hr).2.2 ha) first0 cl (fun q hq ↦ h q (.inl hq)) q
      fun hr ↦ ?_
    rcases hq with hq | hq
    · exact (hc q hr).1 (hdr_of_hdrW hq)
    · exact (hc q hr).2.1 hq
  case w3 =>
    intro _ i hi
    refine ⟨fun hW ↦ ?_, fun hR ↦ hR (inRange_add hi)⟩
    rcases hW with hW | hW
    · exact (hcell i hi).1 (hdr_of_hdrW hW)
    · exact (hcell i hi).2.1 hW
  case hBH =>
    intro d q h
    rw [hH]
    exact ⟨_, mem_merkleHeap h.1.1, h.1.2⟩
  case hif =>
    rw [hInv]
    exact fun _ _ hi hk hs ↦ merkle_invFrameB hi hk hs
  case his =>
    rw [hSame, hInv]
    exact merkle_invSame base units uptr N cut lh tabs
  case hrsm =>
    rw [hSame, hj]
    exact merkle_readySame base units uptr N cut lh tabs _ (Pre := MerklePre cx p base uptr N cut Arena c.cellsF wt blk)
      (fun _ _ _ _ h hp ↦ merklePre_same hL hF h hp) c.a c.kL
  case hff =>
    rw [hInv]
    refine ⟨fun d d' hi hk hs ↦ inv_of_read hi hk fun q hq ↦ hs q (hi.1 q (merkleRead_own hq)).2.1,
      fun cl d d' hr _ hs ↦ ?_, fun cl d d' hs q hq ↦ ?_⟩
    · -- the readiness: a change of the scratch cells is a renaming, the flags in `Arena` (`Pre`)
      rw [hj] at hr ⊢
      by_cases hcs : cl.start < cl.stop
      · have hr' := hr
        dsimp only [TransformArgs.claimReady, merkleJob] at hr'
        obtain ⟨-, -, -, d0, x, hR, -⟩ := hr' cl.start le_rfl hcs
        exact merkle_readySame base units uptr N cut lh tabs _
          (Pre := MerklePre cx p base uptr N cut Arena c.cellsF wt blk)
          (fun _ _ _ _ h hp ↦ merklePre_same hL hF h hp) c.a c.kL cl d d'
          (same_of_free (cx := cx) hL hAF (fun ho ↦ ⟨(hR.2.2.2.1 ho).1, (hR.2.2.2.1 ho).2.1⟩) hs) hr
      · intro i h1 h2; omega
    · -- what a claim writes outside the scratch cells does not depend on them
      rw [hEff, hEff]
      exact eff_agree (X := fun q ↦ ¬ c.cellsF q) (fun q hh ↦ hHdrF q hh) hF hAF first0 cl
        (fun q hq ↦ (hs q hq).symm) q hq
  case hrs =>
    show ReadySteps (c.j.Ready c.a.firstRow c.a.windowRows c.kL (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane))
      c.j.Inv l0 (c.a.claimReady c.j c.kL) (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0)
      (c.a.windowRows / 2 ^ c.kL)
    rw [hk, hwt, hj]
    exact ⟨MQ cx p base units uptr N cut lh tabs Arena c.cellsF first0 wt,
      fun d hd ↦ mq_of_window hL hfirst hwt hw0 hw hd, fun _ hs ↦ hs.1,
      fun cl hcl f hf s hs ↦ by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
        exact mq_step hL hfa hw0 hw hcl (Ctx.mem_claimBlocks_of_labels ht) hs,
      fun cl cl' hc1 hc' hap f hf s hs hr ↦ by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
        exact ready_step hL hfa hN hfirst hw0 hw hc1 hc' hap (Ctx.mem_claimBlocks_of_labels ht) hs hr⟩
  case hlin =>
    show Linearizable (c.j.Ready c.a.firstRow c.a.windowRows c.kL
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane)) c.j.Same
      (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0) l0 c.hoEff c.T
    rw [show c.hoEff = fun cl d ↦
      (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0 cl) (d, l0 cl)).1 from
      funext₂ hEff, hk, hj]
    refine ⟨fun _ _ ↦ rfl, fun cl n cs ht ι hι d hd ↦ ?_⟩
    obtain ⟨d0, x, hR, hq⟩ := quiet_of_window hL hfirst hwt hw0 hw hd
    obtain ⟨hob, -, -⟩ := merkle_obligations (cx := cx) (d0 := d0) (first := first0)
      (fun i hi ↦ ⟨(hL.hdr i hi).2.1, (hL.hdr i hi).2.2⟩) (simulates hL fun _ ↦ hfa) heldOk l0 held_l0 c.T
    exact hob.2 cl n cs ht ι hι d (mpre_of_quiet hR hq)
  case hP =>
    rintro q (h | h | h)
    · exact .inr (.inl (by rw [hj]; exact h))
    · exact .inr (.inr h)
    · exact .inl (hJ q (.inl (.inl h)))
  case stepW =>
    intro cl f hf s
    obtain ⟨t, rfl⟩ := mStepsL_cstep hf
    exact cstep_footB hL hfa.2 cl t s
  case stepH =>
    intro cl f hf s q hq
    obtain ⟨t, rfl⟩ := mStepsL_cstep hf
    rw [hH] at hq ⊢
    exact (cstep_heap hfa.2 hL cl t s hq).imp_right fun h ↦ by rw [hj]; exact h
  case hR =>
    show SinkStepsRealized Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T (c.a.windowRows / 2 ^ c.kL) c.a.firstRow c.kL
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) L O
      (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0) l0
      (c.j.Ready c.a.firstRow c.a.windowRows c.kL (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane)) c.j.Same
    rw [hk, hwt]
    exact hreal

end

end

end ProverX64V3Clmul.Ntt.Transform
