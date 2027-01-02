import ProverAsm.Script.Agree
import ProverEnd.Opening
import ProverX64V3Clmul.Shim.ProveJoin.Examples.Script
import ProverAsm.Heavy

/-!
# A stage of the prover's run beside the verifier's program

The verifier's program is a sequence of stages, and the specification's prover runs beside it (`run`). A stage whose script only sends and draws has a run by itself (`transcriptRun`), from a sponge. This file joins the two:

- `Same`: two sponges that no transcript tells apart. The code's record names one sponge, the specification's run has one of its own, and only their states are equal;
- `Reaches`: the specification's run goes through a stage, sends the stage's bytes and goes on from the stage's results;
- **`stage`**: a script that follows the stage's program (`FollowsUpTo`) and that completeness says is accepted (`lean_vm`'s `Follows`) reaches the stage's end, and there both relations hold;
- `run_require`: a check at the program's end sends nothing;
- `run_proveFrom`: the prover's state after the run, from a sponge that is the same.
-/

namespace ProverEnd.Values

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open LeanVM.Prover.Script (Sim FollowsUpTo VReturns)
open LeanVM.Protocol.Whir.Complete (Commits)
open ProverAsm.Statement.Bus (transcriptRun)
open ProverAsm.Statement.Transcript (observed sampled)
open ProverAsm.Model.Transcript (ProverState Holds GrindsOk proveFrom holds_observe holds_sample)

/-- The specification's run of the script `S` beside the program `P`, over Keccak-f[1600]. -/
abbrev run {α β : Type} (P : VerifierProgram α) (S : Script β) (sp : Sponge) (ts : List (Tree × Nat)) : Option (List UInt8) :=
  Id.run (runFrom (m := Id) keccakF1600 P (some S) sp ts)

/-! ## Sponges with the same state -/

/-- **Two sponges that no transcript tells apart**: one state of the code stands for both. -/
def Same (s t : Sponge) : Prop := ∃ fs, Holds fs s ∧ Holds fs t

theorem Same.observe {s t : Sponge} (h : Same s t) (x : E) : Same (observed s x) (observed t x) := by
  obtain ⟨fs, h1, h2⟩ := h
  exact ⟨_, holds_observe keccakF1600 h1 x, holds_observe keccakF1600 h2 x⟩

theorem Same.sample {s t : Sponge} (h : Same s t) : (sampled s).1 = (sampled t).1 ∧ Same (sampled s).2 (sampled t).2 := by
  obtain ⟨fs, h1, h2⟩ := h
  exact ⟨(holds_sample keccakF1600 h1).1.symm.trans (holds_sample keccakF1600 h2).1, _, (holds_sample keccakF1600 h1).2, (holds_sample keccakF1600 h2).2⟩

/-! ## A stage -/

/-- **The run goes through a stage**: from the sponge `sp` the script `S` beside the program `P` sends `bs` and comes to the results `b` of `P` and `c` of `S` at the sponge `sp'`, whatever follows. -/
def Reaches {β γ : Type} (P : VerifierProgram β) (S : Script γ) (sp : Sponge) (bs : List UInt8) (sp' : Sponge) (b : β) (c : γ) : Prop :=
  ∀ {δ ε : Type} (k : β → VerifierProgram δ) (f : γ → Script ε) (ts : List (Tree × Nat)), run (P.bind k) (S.bind f) sp ts = (run (k b) (f c) sp' ts).map (bs ++ ·)

theorem Reaches.eq {β γ δ ε : Type} {P : VerifierProgram β} {S : Script γ} {sp sp' : Sponge} {bs : List UInt8} {b : β} {c : γ} (h : Reaches P S sp bs sp' b c) (k : β → VerifierProgram δ) (f : γ → Script ε) (ts : List (Tree × Nat)) :
    run (P.bind k) (S.bind f) sp ts = (run (k b) (f c) sp' ts).map (bs ++ ·) := h k f ts

/-- A simulation of a script with its result mapped is one of the script. -/
theorem follows_of_map {α β γ : Type} {Q : Commits → β → γ → Prop} {f : α → β} : ∀ {M : Script α} {P : VerifierProgram γ} {cs : Commits}, LeanVM.Protocol.Whir.Complete.Follows Q (M.map f) P cs →
    LeanVM.Protocol.Whir.Complete.Follows (fun cs a c ↦ Q cs (f a) c) M P cs := by
  intro M
  induction M with
  | ret a => intro P cs h; cases P <;> exact h
  | send x k ih => intro P cs h; cases P <;> first | exact ih h | exact h
  | sample k ih => intro P cs h; cases P <;> first | exact fun c ↦ ih c (h c) | exact h
  | grind k ih => intro P cs h; cases P <;> first | exact ih h | exact h
  | commit w k ih => intro P cs h; cases P <;> first | exact ⟨h.1, ih h.2⟩ | exact h
  | query k ih =>
    intro P cs h
    cases P <;> first | exact h | (obtain ⟨rows, h1, hr, h2⟩ := h; exact ⟨rows, h1, hr, ih _ h2⟩)

/-- A simulation is one of the first script alone. -/
theorem followsUpTo_of_sim {α β γ : Type} {R : β → α → γ → Prop} {P : VerifierProgram β} {M : Script α} {S : Script γ} (h : Sim R P M S) : FollowsUpTo (fun b a ↦ ∃ c, R b a c) P M := by
  induction h with
  | ret h => exact .ret ⟨_, h⟩
  | fail M _ => exact .fail M
  | read x _ ih => exact .read x ih
  | sample _ ih => exact .sample ih
  | grind _ ih => exact .grind ih
  | commit _ _ ih => exact .commit ih
  | query _ ih => exact .query ih

/-- **A stage of scripts with the same moves**, by induction on the moves. The script `M` has the run; `S` is the one in the specification's prover. -/
theorem reaches_of_sim {α β γ : Type} {R : β → α → γ → Prop} {Q : Commits → α → β → Prop} {cs : Commits} {P : VerifierProgram β} {M : Script α} {S : Script γ} (h : Sim R P M S) :
    ∀ {sp sp' spT : Sponge} {a : α} {bs : List UInt8}, LeanVM.Protocol.Whir.Complete.Follows Q M P cs → transcriptRun M sp = some (a, sp', bs) → Same sp spT →
      ∃ b c spT', R b a c ∧ Q cs a b ∧ Same sp' spT' ∧ Reaches P S spT bs spT' b c := by
  induction h with
  | @ret b a c h =>
    intro sp sp' spT a' bs hQ hr hs
    obtain ⟨rfl, rfl, rfl⟩ : a = a' ∧ sp = sp' ∧ [] = bs := by simpa [transcriptRun] using hr
    exact ⟨b, c, spT, h, hQ, hs, fun k f ts ↦ by simp [VerifierProgram.bind, Script.bind]⟩
  | fail M S => intro _ _ _ _ _ hQ; cases M <;> exact hQ.elim
  | read x _ ih =>
    intro sp sp' spT a bs hQ hr hs
    obtain ⟨⟨a1, sp1, b1⟩, hr1, e⟩ := Option.map_eq_some_iff.1 (show (transcriptRun _ (observed sp x)).map _ = some _ from hr)
    obtain ⟨rfl, rfl, rfl⟩ : a1 = a ∧ sp1 = sp' ∧ x.toBytes ++ b1 = bs := by simpa using e
    obtain ⟨b, c, spT', h1, h2, h3, h4⟩ := ih hQ hr1 (hs.observe x)
    refine ⟨b, c, spT', h1, h2, h3, fun k f ts ↦ ?_⟩
    refine (ProverAsm.Model.Transcript.runFrom_read keccakF1600 (some (Script.send x _)) spT ts _).trans ?_
    refine (congrArg (Option.map _) (h4 k f ts)).trans ?_
    rw [Option.map_map]
    exact congrArg (Option.map · _) (funext fun r ↦ (List.append_assoc _ _ _).symm)
  | sample _ ih =>
    intro sp sp' spT a bs hQ hr hs
    obtain ⟨e, hs'⟩ := hs.sample
    obtain ⟨b, c, spT', h1, h2, h3, h4⟩ := ih (sampled sp).1 (hQ _) hr hs'
    refine ⟨b, c, spT', h1, h2, h3, fun k f ts ↦ ?_⟩
    have h := h4 k f ts
    rw [e] at h
    exact h
  | grind _ _ => intro _ _ _ _ _ _ hr; exact nomatch (show none = some _ from hr)
  | commit _ _ _ => intro _ _ _ _ _ _ hr; exact nomatch (show none = some _ from hr)
  | query _ _ => intro _ _ _ _ _ _ hr; exact nomatch (show none = some _ from hr)

/-- **A stage of the prover.** `M` is the stage's script with its run; in the specification's prover it stands with its result forgotten, beside the program `P`, whose value `b` it ends in. `R` relates the two results, and `Q` is what completeness says of `b`. -/
theorem stage {α β : Type} [Inhabited β] {R : β → α → Prop} {Q : Commits → Unit → β → Prop} {cs : Commits} {P : VerifierProgram β} {M : Script α} {H : Script Unit} (hM : FollowsUpTo R P M)
    (hH : (M.map fun _ ↦ ()) = H) (hQ : LeanVM.Protocol.Whir.Complete.Follows Q H P cs) {sp sp' spT : Sponge} {a : α} {bs : List UInt8} (hr : transcriptRun M sp = some (a, sp', bs)) (hs : Same sp spT) :
    ∃ b spT', R b a ∧ VReturns P b ∧ Q cs () b ∧ Same sp' spT' ∧ Reaches P (Script.alongside P H) spT bs spT' b b := by
  subst hH
  obtain ⟨b, c, spT', ⟨⟨h1, rfl⟩, h2⟩, h3, h4, h5⟩ := reaches_of_sim (hM.sim_alongside fun _ ↦ ()).returns (follows_of_map hQ) hr hs
  exact ⟨_, spT', h1, h2, h3, h4, h5⟩

/-! ## Runs of scripts -/

theorem transcriptRun_map {α β : Type} (f : α → β) (S : Script α) (sp : Sponge) : transcriptRun (S.map f) sp = (transcriptRun S sp).map fun r ↦ (f r.1, r.2) := by
  refine (ProverAsm.Contract.Bus.transcriptRun_bind _ S sp).trans ?_
  cases transcriptRun S sp with
  | none => rfl
  | some r => simp [transcriptRun]

/-- A run of a script and then of another, in two. -/
theorem transcriptRun_split {α β : Type} {S : Script α} {f : α → Script β} {sp sp' : Sponge} {b : β} {bs : List UInt8} (h : transcriptRun (S.bind f) sp = some (b, sp', bs)) :
    ∃ a sp1 b1 b2, transcriptRun S sp = some (a, sp1, b1) ∧ transcriptRun (f a) sp1 = some (b, sp', b2) ∧ bs = b1 ++ b2 := by
  rw [ProverAsm.Contract.Bus.transcriptRun_bind] at h
  obtain ⟨⟨a, sp1, b1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨b', sp2, b2⟩, h2, h⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨rfl, rfl, rfl⟩ : b' = b ∧ sp2 = sp' ∧ b1 ++ b2 = bs := by simpa using h
  exact ⟨a, sp1, b1, b2, h1, h2, rfl⟩

/-- **A run of a script that sends and draws leaves the prover's state at the run's sponge**, with the bytes sent. -/
theorem play_run {α : Type} (S : Script α) : ∀ {ps : ProverState} {sp sp' : Sponge} {a : α} {bs : List UInt8}, Holds ps.fs sp → transcriptRun S sp = some (a, sp', bs) →
    ∃ ps', ProverAsm.Model.Whir.Recursive.play keccakF1600 S ps = some (a, ps') ∧ Holds ps'.fs sp' ∧ ps'.proof = ps.proof ++ bs := by
  induction S with
  | ret a =>
    intro ps sp sp' a' bs h hr
    obtain ⟨rfl, rfl, rfl⟩ : a = a' ∧ sp = sp' ∧ [] = bs := by simpa [transcriptRun] using hr
    exact ⟨ps, rfl, h, (List.append_nil _).symm⟩
  | send x k ih =>
    intro ps sp sp' a bs h hr
    obtain ⟨⟨a1, sp1, b1⟩, hr1, e⟩ := Option.map_eq_some_iff.1 (show (transcriptRun _ (observed sp x)).map _ = some _ from hr)
    obtain ⟨rfl, rfl, rfl⟩ : a1 = a ∧ sp1 = sp' ∧ x.toBytes ++ b1 = bs := by simpa using e
    obtain ⟨ps', h1, h2, h3⟩ := ih (ps := ps.addScalar keccakF1600 x) (by rw [ProverAsm.Model.Transcript.addScalar_fs]; exact holds_observe keccakF1600 h x) hr1
    exact ⟨ps', h1, h2, by rw [h3, ProverAsm.Model.Transcript.addScalar_proof, List.append_assoc]⟩
  | sample k ih =>
    intro ps sp sp' a bs h hr
    have hs := holds_sample keccakF1600 h
    have e1 : (ps.sample keccakF1600).1 = (sampled sp).1 := (ProverAsm.Model.Transcript.sample_fst keccakF1600 ps).trans hs.1
    obtain ⟨ps', h1, h2, h3⟩ := ih (ps.sample keccakF1600).1 (ps := (ps.sample keccakF1600).2) (sp := (sampled sp).2) (by rw [ProverAsm.Model.Transcript.sample_fs]; exact hs.2) (by rw [e1]; exact hr)
    exact ⟨ps', h1, h2, by rw [h3, ProverAsm.Model.Transcript.sample_proof]⟩
  | grind k _ => intro _ _ _ _ _ _ hr; exact nomatch (show none = some _ from hr)
  | commit w k _ => intro _ _ _ _ _ _ hr; exact nomatch (show none = some _ from hr)
  | query k _ => intro _ _ _ _ _ _ hr; exact nomatch (show none = some _ from hr)

/-! ## The end of a run -/

/-- **A check at the program's end sends nothing**: a run ends alike where the program returns and where it rejects. -/
theorem run_require {α β : Type} (c : α → Prop) [∀ a, Decidable (c a)] (P : VerifierProgram α) : ∀ (S : Option (Script β)) (sp : Sponge) (ts : List (Tree × Nat)),
    Id.run (runFrom (m := Id) keccakF1600 (P.bind fun a ↦ VerifierProgram.require (c a)) S sp ts) = Id.run (runFrom (m := Id) keccakF1600 P S sp ts) := by
  induction P with
  | ret a =>
    intro S sp ts
    show Id.run (runFrom (m := Id) keccakF1600 (if c a then VerifierProgram.ret () else VerifierProgram.fail) S sp ts) = _
    split <;> rfl
  | fail => exact fun _ _ _ ↦ rfl
  | read k ih => exact fun S sp ts ↦ congrArg (Option.map _) (ih _ _ _ _)
  | sample k ih => exact fun S sp ts ↦ ih _ _ _ _
  | grind b k ih =>
    intro S sp ts
    refine (ProverAsm.Model.Transcript.runFrom_grind keccakF1600 S sp ts b _).trans (Eq.trans ?_ (ProverAsm.Model.Transcript.runFrom_grind keccakF1600 S sp ts b k).symm)
    cases Id.run (findNonceM (m := Id) keccakF1600 b sp) with
    | none => rfl
    | some n => exact congrArg (Option.map _) (ih _ _ _)
  | commit h w r k ih => exact fun S sp ts ↦ congrArg (Option.map _) (ih _ _ _)
  | query i qs k ih =>
    intro S sp ts
    refine (ProverAsm.Model.Transcript.runFrom_query keccakF1600 S sp ts i qs _).trans (Eq.trans ?_ (ProverAsm.Model.Transcript.runFrom_query keccakF1600 S sp ts i qs k).symm)
    cases ts[i]? with
    | none => rfl
    | some t => exact congrArg (Option.map _) (ih _ _ _ _)

/-- **The prover's state after a run**, from a state for the sponge `sp` with the bytes `proof` and no opening: its proof is the bytes before, and those of the specification's run from a sponge that is the same. -/
theorem run_proveFrom {α β : Type} {P : VerifierProgram α} (hP : GrindsOk P) (S : Script β) {ps : ProverState} {sp spT : Sponge} (h : Holds ps.fs sp) (hs : Same sp spT) (ho : ps.openings = []) (ts : List (Tree × Nat)) :
    (proveFrom keccakF1600 P (some S) ps ts).map ProverState.intoProof = (run P S spT ts).map (ps.proof ++ ·) := by
  obtain ⟨fs, h1, h2⟩ := hs
  have e : fs = ps.fs := by
    have a1 := h1.state.trans h.state.symm
    have a2 := h1.nPending.trans h.nPending.symm
    have a3 := h1.ground.trans h.ground.symm
    cases fs
    cases hps : ps.fs
    simp_all
  rw [ProverAsm.Model.Transcript.proveFrom_intoProof keccakF1600 P hP (some S) ps spT ts (e ▸ h2)]
  exact congrArg (Option.map · _) (funext fun r ↦ by simp [ho])

#guard_axioms stage
#guard_axioms play_run
#guard_axioms run_require
#guard_axioms run_proveFrom

end ProverEnd.Values
