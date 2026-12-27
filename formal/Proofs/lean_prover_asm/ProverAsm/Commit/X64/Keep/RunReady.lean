module

public import ProverAsm.Commit.X64.Keep.RunSegs
import ProverAsm.Heavy

/-!
# A call keeps the later blocks of its claim ready

A claim can have several blocks. The steps of a concurrent claim keep them ready (`mqP_other`). This module says the
same of the claim's own steps for an earlier block, because each step changes the place of its own task only.

- `mqP_at`: a step for the task `t` leaves every other task at its place. It is `mqP_next` with the task named.
- `mqP_off`: so a block of the window with another task stays ready.
- `runSegs_ready`: the steps of a segment of block `i` keep the block `i'` ready, `i < i'`. This is the field `later` of
  `SinkCodeStepsOnce`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle

@[expose] public section

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {a : BitVec 64} {first0 wt : Nat}
  {s : DataMem × (Claim → MLoc)}

/-- **A step for the task `t` leaves every other task at its place.** -/
theorem mqP_at (hL : Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) {c : Claim} {t : Nat}
    (ht : t ∈ Ctx.claimBlocks first0 c) {f : DataMem × MLoc → DataMem × MLoc}
    (hf : f = pstep cx p Arena (fun _ ↦ a) t ∨ f = cstep cx p base uptr N cut Arena (fun _ ↦ a) c t)
    (hQ : MQP cx p base units uptr N cut lh tabs Arena Free first0 wt s) :
    ∃ d0 x x', RepP cx p base uptr N cut d0 Arena Free first0 s x ∧
      RepP cx p base uptr N cut d0 Arena Free first0 (liftStep c f s) x' ∧ ∀ β, β ≠ t → x'.2 β = x.2 β := by
  obtain ⟨-, d0, x, hR, -, h1⟩ := hQ
  rcases hf with rfl | rfl
  · refine ⟨d0, x, x, hR, ?_, fun _ _ ↦ rfl⟩
    rcases hR with hR | hR
    · rcases rep_pstep hfa c t hR with h | h
      · exact .inr h.2.2.2
      · rw [h.2]
        exact .inl hR
    · rw [pub_pstep hL _ c t hR]
      exact .inr hR
  · obtain ⟨x', hR', -, hx⟩ := step_repP hL hF hfa ht hR h1
    exact ⟨d0, x, x', hR, hR', hx⟩

/-- **A step for the task `first0 + i` keeps the readiness of every other block `i'` of the window.** `hQ'` is the run
invariant after the step. -/
theorem mqP_off (hL : Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hN : N = 2 ^ cx.sh.h) (hw0 : 0 < wt)
    (hw : wt ∣ first0) {c : Claim} {i : Nat} (ht : first0 + i ∈ Ctx.claimBlocks first0 c)
    {f : DataMem × MLoc → DataMem × MLoc}
    (hf : f = pstep cx p Arena (fun _ ↦ a) (first0 + i) ∨
      f = cstep cx p base uptr N cut Arena (fun _ ↦ a) c (first0 + i))
    (hQ : MQP cx p base units uptr N cut lh tabs Arena Free first0 wt s)
    (hQ' : MQP cx p base units uptr N cut lh tabs Arena Free first0 wt (liftStep c f s)) {i' fr : Nat} (hi : i' < wt)
    (hne : i' ≠ i) (hfr : fr / 2 ^ cx.sh.b = first0 + i') {blk : Nat → List K} {xs : List K}
    (hP : MerklePreP cx p base uptr N cut Arena Free wt blk fr xs s.1) :
    MerklePreP cx p base uptr N cut Arena Free wt blk fr xs (liftStep c f s).1 ∧
      ¬ MerkleDone p (liftStep c f s).1 fr ∧
      ∀ n, MerkleFits p cx.sh.b fr n s.1 → MerkleFits p cx.sh.b fr n (liftStep c f s).1 := by
  obtain ⟨d0, x, x', hR, hR', hx⟩ := mqP_at hL hF hfa ht hf hQ
  obtain ⟨hxs, d1, y, hRy, hy, -⟩ := hP
  have hne' : fr / 2 ^ cx.sh.b ≠ first0 + i := by rw [hfr]; omega
  have hst : AtStart (x'.2 (fr / 2 ^ cx.sh.b)) := by
    rw [hx _ hne']
    exact (atStart_detP (d := s.1) (ls' := s.2) hL hRy hR (lt_of_atStartP hRy hy)).mp hy
  exact mqP_ready hL hN hw0 hw hQ.1 hQ' hi hfr hxs hR' hst

end

section
variable {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {Arena : BitVec 64 → Prop}
  {fa : DataMem → BitVec 64} {first0 : Nat} {c : Claim} {i b : Nat}

/-- **The steps of a segment of block `i` are for its task**: the begin of the initializer, or a step of the published
model for the task `first0 + i`. -/
theorem runSegs_task {g : DataMem × RLoc → DataMem × RLoc}
    (hg : g ∈ (runSegs cx p base uptr N cut Arena fa first0 c i).getD b []) :
    g = RunStep.fn p .opens ∨ ∃ f, (g = RunStep.fn p (.publishes f) ∨ g = RunStep.fn p (.run f)) ∧
      (f = pstep cx p Arena fa (first0 + i) ∨ f = cstep cx p base uptr N cut Arena fa c (first0 + i)) := by
  have h := mem_flatten_getD hg
  rw [runSegs_flat] at h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
  rcases List.mem_cons.mp hy with rfl | hy
  · exact .inl rfl
  rcases List.mem_cons.mp hy with rfl | hy
  · exact .inr ⟨_, .inl rfl, .inl rfl⟩
  · rw [List.eq_of_mem_replicate hy]
    exact .inr ⟨_, .inr rfl, .inr rfl⟩

end

section
variable [Host] {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat} {c : Claim}
  {i i' b : Nat}

/-- One step for the task of block `i` keeps the run invariant, and the block `i'` ready. -/
theorem runReady_own (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a)
    (hcl : ClaimOf T (2 ^ (cx.sh.h - cx.sh.b - pin.b)) c) (hlo : c.start ≤ i) (hii : i < i') (hhi : i' < c.stop)
    {s : DataMem × (Claim → MLoc)} {f : DataMem × MLoc → DataMem × MLoc}
    (hf : f = pstep cx (frameAt m0 1344) (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w + i) ∨
      f = cstep cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
        (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) c (winTask cx pin w + i))
    (hQ : RunInv cx σ0 T sc lanes m0 pin w s) (hP : RunReady cx σ0 T sc lanes m0 msg pin a w i' s.1) :
    RunInv cx σ0 T sc lanes m0 pin w (liftStep c f s) ∧
      RunReady cx σ0 T sc lanes m0 msg pin a w i' (liftStep c f s).1 := by
  obtain ⟨σp, dp, hps⟩ := hs.pins
  have hL := layout_of_pin hs.pre hs.stack hps
  have hi : i ∈ claimTasks c := List.mem_range'_1.mpr ⟨hlo, by omega⟩
  have ht : winTask cx pin w + i ∈ Ctx.claimBlocks (winTask cx pin w) c := List.mem_map.mpr ⟨i, hi, rfl⟩
  have hmem : f ∈ pSteps cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w) c := by
    refine List.mem_flatMap.mpr ⟨i, hi, ?_⟩
    rcases hf with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_replicate.mpr ⟨by decide, rfl⟩)
  have hQ' := mqP_step hL (free_of_inv hQ.1) hs.place (Nat.two_pow_pos _) (Nat.dvd_mul_right _ _) hmem hcl.2.1 hQ
  obtain ⟨h1, h2, h3⟩ := mqP_off hL (free_of_inv hQ.1) hs.place (by rw [hs.ctx.hh]) (Nat.two_pow_pos _)
    (Nat.dvd_mul_right _ _) ht hf hQ hQ' (i' := i') (Nat.lt_of_lt_of_le hhi hcl.2.1) (Nat.ne_of_gt hii)
    (callRow_task hs.pre hps hs.ctx w i') hP.1
  exact ⟨hQ', h1, h2, h3 _ hP.2.2⟩

/-- A step of a segment of block `i`, as `runSegs_task` gives it. -/
abbrev OwnStep (cx : Ctx) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData) (pin : JPins)
    (a : BitVec 64) (w : Nat) (c : Claim) (i : Nat) (g : DataMem × RLoc → DataMem × RLoc) : Prop :=
  g = RunStep.fn (frameAt m0 1344) .opens ∨
    ∃ f, (g = RunStep.fn (frameAt m0 1344) (.publishes f) ∨ g = RunStep.fn (frameAt m0 1344) (.run f)) ∧
      (f = pstep cx (frameAt m0 1344) (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w + i) ∨
        f = cstep cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
          (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) c (winTask cx pin w + i))

omit [Host] in
theorem dropRun_fst (s : DataMem × (Claim → RLoc)) : (dropRun s).1 = s.1 := rfl

/-- The same for one step of the model with the opener. -/
theorem runReady_one (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a)
    (hcl : ClaimOf T (2 ^ (cx.sh.h - cx.sh.b - pin.b)) c) (hlo : c.start ≤ i) (hii : i < i') (hhi : i' < c.stop)
    {s : DataMem × (Claim → RLoc)} {g : DataMem × RLoc → DataMem × RLoc}
    (hg : OwnStep cx σ0 T sc lanes m0 pin a w c i g) (hQ : RunInv cx σ0 T sc lanes m0 pin w (dropRun s))
    (hP : RunReady cx σ0 T sc lanes m0 msg pin a w i' s.1) :
    RunInv cx σ0 T sc lanes m0 pin w (dropRun (liftStep c g s)) ∧
      RunReady cx σ0 T sc lanes m0 msg pin a w i' (liftStep c g s).1 := by
  rcases hg with rfl | ⟨f, hg, hf⟩
  · have e := dropRun_opens (p := frameAt m0 1344) (c := c) (s := s)
    have e1 : (liftStep c (RunStep.fn (frameAt m0 1344) .opens) s).1 = s.1 :=
      (dropRun_fst _).symm.trans ((congrArg Prod.fst e).trans (dropRun_fst _))
    rw [e, e1]
    exact ⟨hQ, hP⟩
  · have e : dropRun (liftStep c g s) = liftStep c f (dropRun s) := by
      rcases hg with rfl | rfl
      · exact dropRun_publishes f
      · exact dropRun_run f
    have e1 : (liftStep c g s).1 = (liftStep c f (dropRun s)).1 := (dropRun_fst _).symm.trans (congrArg Prod.fst e)
    rw [e, e1]
    exact runReady_own hs hcl hlo hii hhi hf hQ hP

/-- The same for a list of such steps. -/
theorem runReady_list (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a)
    (hcl : ClaimOf T (2 ^ (cx.sh.h - cx.sh.b - pin.b)) c) (hlo : c.start ≤ i) (hii : i < i') (hhi : i' < c.stop) :
    ∀ (l : List (DataMem × RLoc → DataMem × RLoc)) (s : DataMem × (Claim → RLoc)),
      (∀ g ∈ l, OwnStep cx σ0 T sc lanes m0 pin a w c i g) → RunInv cx σ0 T sc lanes m0 pin w (dropRun s) →
        RunReady cx σ0 T sc lanes m0 msg pin a w i' s.1 →
          RunReady cx σ0 T sc lanes m0 msg pin a w i' (runSteps (l.map (liftStep c)) s).1 := by
  intro l
  induction l with
  | nil => exact fun _ _ _ h ↦ h
  | cons g l ih =>
    intro s hl hQ hP
    obtain ⟨h1, h2⟩ := runReady_one hs hcl hlo hii hhi (hl g List.mem_cons_self) hQ hP
    rw [List.map_cons, runSteps_cons]
    exact ih _ (fun g' hg' ↦ hl g' (List.mem_cons_of_mem _ hg')) h1 h2

/-- **The field `later`**: a segment of block `i` keeps each later block `i'` of the claim ready. -/
theorem runSegs_ready (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a)
    (hcl : ClaimOf T (2 ^ (cx.sh.h - cx.sh.b - pin.b)) c) (hlo : c.start ≤ i) (hii : i < i') (hhi : i' < c.stop)
    {M : DataMem} {γ : Ghost} {s : DataMem × (Claim → RLoc)}
    (hrep : RunRep rt cx σ0 T sc lanes m0 pin a w M γ s) (hP : RunReady cx σ0 T sc lanes m0 msg pin a w i' s.1) :
    RunReady cx σ0 T sc lanes m0 msg pin a w i' (runSteps (((runSegs cx (frameAt m0 1344) pin.np
      (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut (keepArena σ0 T sc lanes m0 pin)
      (fun _ ↦ a) (winTask cx pin w) c i).getD b []).map (liftStep c)) s).1 := by
  have hl : ∀ g ∈ (runSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w) c i).getD b [],
      OwnStep cx σ0 T sc lanes m0 pin a w c i g := fun _ hg ↦ runSegs_task hg
  obtain ⟨M1, ⟨hQ, -⟩, -⟩ := hrep.model
  generalize (runSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
    (builder0 lanes m0).cut (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w) c i).getD b [] = l at hl ⊢
  exact runReady_list hs hcl hlo hii hhi l s hl hQ hP

end

end

#guard_axioms mqP_at
#guard_axioms mqP_off
#guard_axioms runSegs_task
#guard_axioms runReady_list
#guard_axioms runSegs_ready

end ProverAsm.Commit.X64.Keep
