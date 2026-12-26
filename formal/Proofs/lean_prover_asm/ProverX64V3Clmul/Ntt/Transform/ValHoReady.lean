module

public import ProverX64V3Clmul.Ntt.Transform.ValHoMerkle
public import ProverX64V3Clmul.Ntt.Transform.ValHoOwnPart
public import ProverAsm.Commit.X64.Keep.MerkleLater

/-!
# A claim's block steps keep its later blocks ready, for the Merkle job (F5)

The hand-over's own code carries the readiness of a claim's blocks from `i + 1` across block `i`'s call (`Kf` of
`Call.hoOwn`). The sink's part keeps it across the call's own steps by `Call.HoQOwn`, a fact of the job: a claim's
block steps keep its later blocks ready. This is the operator's option (c) for F5: an internal lemma for the
concrete job, no end premise and no statement change.

- `Call.ho_readyStepsG`: `Call.ho_readySteps`' run invariant, with the readiness's guard `Call.hoG` in each of its
  states;
- `Call.merkle_hoQOwn`: for the Merkle job's witnesses (`Call.merkleW`), a run invariant `Q` with `Call.HoQ` and
  `Call.HoQOwn` at the Merkle sink's block steps (`Keep.mBsteps`: block `i` of a claim is task `first0 + i`'s
  `131` steps): `ho_readyStepsG`'s invariant and the Merkle run invariant `MQ`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym LeanVM.Parameters LeanVM.Semantics ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.DispKit

@[expose] public section

section
variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
/-- **`ReadySteps`' run invariant for the hand-over's job with its guard** (`Call.ho_readySteps`): the invariant
`Call.HoQ`, and the readiness's guard `Call.hoG` in each of its states (`HandOver.HoArgs.readySteps_lift_gen`
carries it in the lifted invariant). -/
theorem Call.ho_readyStepsG (hnf : c.plan.fusesRows = false) {x : HoLinW} (hx : c.HoLinOk x)
    (hJrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.J p) (hFrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.j.Fresh p) :
    ∃ Q, c.HoQ x Q ∧ ∀ s, Q s → c.hoG s.1 := by
  have hn : c.a.windowRows / 2 ^ c.kL = c.hoN := by
    show _ = c.a.windowRows / 2 ^ c.hoArgs.lr
    rw [c.lr_kL hnf]
  have hrs := hx.hrs
  rw [hn] at hrs
  obtain ⟨Q, h0, hQI, hQs, hR⟩ := HandOver.HoArgs.readySteps_lift_gen (E := fun d ↦ c.hoArgs.Env d ∧ c.WinCode d)
    (H := c.H) (X := InRegions c.hoArgs.rs) (Fresh := c.j.Fresh) hrs
    (fun d d' ⟨he, hw⟩ hag ↦ ⟨he.of_agree hag, fun r hr l hl ↦
      (winBuf_congr (fun p hp ↦ hag p ⟨_, Call.win_rs, hp⟩) hr hl).trans (hw r hr l hl)⟩)
    (fun cl _ f hf s _ _ _ p hp ↦ hx.stepW cl f hf s p fun hw ↦ hw.elim (fun hw ↦ hJrs p hp (hx.hWJ cl p hw))
      fun hb ↦ hFrs p hp (hx.hB _ p hb))
    (fun cl _ f hf s p hh ↦ hx.stepH cl f hf s p hh) hFrs
  have hg : ∀ s, Q s → c.hoG s.1 := fun s hq ↦ by
    obtain ⟨-, ⟨he, hw⟩, ho⟩ := hQI s hq
    exact ⟨he, hw, ho⟩
  exact ⟨Q, ⟨h0, fun s hq ↦ (hQI s hq).1, hQs, fun cl cl' hc hc' hap f hf s hq hrg ↦
    ⟨hR cl cl' hc hc' hap f hf s hq hrg.1, hg _ (hQs cl' hc' f hf s hq)⟩⟩, hg⟩

end

section
variable [Host] {c : Call}

omit [Host] in
/-- **F5 for the Merkle job**: for the Merkle job's witnesses (`Call.merkleW`, the hypotheses of
`Call.merkle_hoLinOk` that the steps read), a run invariant `Q` of the sink's witnesses' steps (`Call.HoQ`) whose
states keep a claim's later blocks ready across its block steps (`Call.HoQOwn` at `Keep.mBsteps`, the Merkle sink's
block steps): `Call.ho_readyStepsG`'s invariant and the Merkle run invariant `MQ`. A step of block `i` is the
claim's step on task `first0 + i`, none of the blocks from `i + 1` (`Keep.ready_step_of_ne`); the guard comes from the
first invariant. -/
theorem Call.merkle_hoQOwn {cx : Ctx} {p base units a : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
    {lh : LeafHasher} {tabs : List (BitVec 64 × List UInt8)} {Arena : BitVec 64 → Prop} {first0 wt : Nat}
    {blk : Nat → List K} {L : DataMem → List (BitVec 64 × Nat)} {O : List (BitVec 64 × Nat)}
    (hj : c.j = merkleJob p base units uptr N cut lh tabs Arena c.cellsF (merkleEff cx p base uptr N cut Arena a)
      (MerklePre cx p base uptr N cut Arena c.cellsF wt blk))
    (hL : Layout p base uptr N cut Arena c.cellsF) (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (hN : N = 2 ^ cx.sh.h) (hk : c.kL = cx.sh.b) (hfirst : c.a.firstRow = first0 * 2 ^ cx.sh.b)
    (hwt : c.a.windowRows / 2 ^ cx.sh.b = wt) (hw0 : 0 < wt) (hw : wt ∣ first0)
    (hnf : c.plan.fusesRows = false) (hx : c.HoLinOk (c.merkleW cx p base uptr N cut Arena a first0 L O))
    (hJrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.J p) (hFrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.j.Fresh p) :
    ∃ Q, c.HoQ (c.merkleW cx p base uptr N cut Arena a first0 L O) Q ∧
      c.HoQOwn Q (ProverAsm.Commit.X64.Keep.mBsteps (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0) := by
  obtain ⟨Q, hQ, hG⟩ := c.ho_readyStepsG hnf hx hJrs hFrs
  have hn : c.hoN = wt := by
    show c.a.windowRows / 2 ^ c.hoArgs.lr = wt
    rw [c.lr_kL hnf, hk, hwt]
  let Q' : DataMem × (Claim → MLoc) → Prop := fun s ↦
    Q s ∧ MQ cx p base units uptr N cut lh tabs Arena c.cellsF first0 wt s
  have hQs : ∀ cl, cl.stop ≤ c.hoN →
      ∀ f ∈ Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0 cl, ∀ s, Q' s → Q' (liftStep cl f s) :=
    fun cl hcl f hf s hq ↦ by
      obtain ⟨t, ht, rfl⟩ := ProverAsm.Commit.X64.Keep.mStepsL_mem hf
      exact ⟨hQ.2.2.1 cl hcl _ hf s hq.1, mq_step hL hfa hw0 hw (hn ▸ hcl) ht hq.2⟩
  refine ⟨Q', ⟨fun d hd ↦ ⟨hQ.1 d hd, ?_⟩, fun s hq ↦ hQ.2.1 s hq.1, hQs,
    fun cl cl' hc hc' hap f hf s hq hr ↦ hQ.2.2.2 cl cl' hc hc' hap f hf s hq.1 hr⟩, ?_⟩
  · have h1 : c.preS d := hd.1
    unfold Call.preS at h1
    rw [hj, hk] at h1
    exact mq_of_window hL hfirst hwt hw0 hw h1
  · intro cl i hcl hi hi' f hf s hq hr
    have hfe : f = cstep cx p base uptr N cut Arena (fun _ ↦ a) cl (first0 + i) := List.eq_of_mem_replicate hf
    have hst : f ∈ Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0 cl := by
      rw [ProverAsm.Commit.X64.Keep.mSplit]
      exact List.mem_flatMap.mpr ⟨i, List.mem_range'_1.mpr ⟨hi, by omega⟩, hf⟩
    have ht : first0 + i ∈ Ctx.claimBlocks first0 cl := by
      simp only [Ctx.claimBlocks, claimTasks, List.mem_map, List.mem_range'_1]
      exact ⟨i, ⟨hi, by omega⟩, rfl⟩
    refine ⟨?_, hG _ (hQ.2.2.1 cl hcl f hst s hq.1)⟩
    have hr1 := hr.1
    rw [hj, hk] at hr1 ⊢
    rw [hfe]
    exact ProverAsm.Commit.X64.Keep.ready_step_of_ne hL hfa hN hfirst hw0 hw (c := ⟨i + 1, cl.stop, cl.worker⟩)
      (show cl.stop ≤ wt by omega)
      (show cl.stop ≤ wt by omega) ht (fun i' h1 _ ↦ by dsimp only at h1; omega) hq.2 hr1

end

#guard_axioms Call.merkle_hoQOwn

end

end ProverX64V3Clmul.Ntt.Transform
