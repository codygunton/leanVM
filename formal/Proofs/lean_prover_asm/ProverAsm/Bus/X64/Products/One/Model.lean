module

public import ProverAsm.Bus.X64.Products.Children.Model

/-!
# A step of one level: the specification's side

Only the first step can have one level, and it has no round: the prover draws a combiner that it does not use, sends the two children of each root, and draws the challenge. Each value is a root's two children interpolated there.
-/

namespace ProverAsm.Bus.X64.Products.One

open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Statement.Transcript ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Model.Gkr ProverAsm.Contract.Bus
open ProverAsm.Bus.X64.Products.Children (observedAll sendList_run)

public section

/-- An odd number of levels is left at the first step alone. -/
theorem odd_first {D : Nat} : ∀ {j : Nat}, leftAt D j % 2 = 1 → j = 0
  | 0, _ => rfl
  | j + 1, h => by
    rw [leftAt, stepHeight] at h
    split at h <;> omega

/-- **The state after a step of one level**, from the state at the start. -/
theorem one_run {g : ProductsArgs} {s : GkrState} {sp0 sp : Sponge} {bytes : List UInt8} (h : transcriptRun (gkrAt (layersOf g 0) (layersOf g 1) (layersOf g 2) g.D 0) sp0 = some (s, sp, bytes)) (hD : g.D % 2 = 1)
    (hp : s.point = []) (h2 : ∀ t, ((layersOf g t).getD (g.D - 1) #[]).size = 2) {T : Fin 3 → Array E} (hT : ∀ t, T t = (layersOf g t).getD (g.D - 1) #[]) {lam c : E} {sp1 sp2 : Sponge} (hl : sampled sp = (lam, sp1))
    (hc : sampled (observedAll sp1 [(T 0).getD 0 0, (T 0).getD 1 0, (T 1).getD 0 0, (T 1).getD 1 0, (T 2).getD 0 0, (T 2).getD 1 0]) = (c, sp2)) :
    transcriptRun (gkrAt (layersOf g 0) (layersOf g 1) (layersOf g 2) g.D 1) sp0 =
      some (⟨[interp ((T 0).getD 0 0) ((T 0).getD 1 0) c, interp ((T 1).getD 0 0) ((T 1).getD 1 0) c, interp ((T 2).getD 0 0) ((T 2).getD 1 0) c], [c]⟩, sp2,
        bytes ++ [(T 0).getD 0 0, (T 0).getD 1 0, (T 1).getD 0 0, (T 1).getD 1 0, (T 2).getD 0 0, (T 2).getD 1 0].flatMap E.toBytes) := by
  have hs : stepHeight (leftAt g.D 0) = 1 := by unfold stepHeight; rw [ite_eq_left (show leftAt g.D 0 % 2 = 1 from hD)]
  have h1 : leftAt g.D 1 = g.D - 1 := by rw [leftAt, hs]; rfl
  have t : ∀ u, ((layersOf g u).getD (g.D - 1) #[]).toList = [(T u).getD 0 0, (T u).getD 1 0] := fun u ↦ by rw [hT]; exact toList_two (h2 u)
  have er : gkrNext (layersOf g 0) (layersOf g 1) (layersOf g 2) g.D 0 s = Script.sample fun _ ↦ (Script.sendList [(T 0).getD 0 0, (T 0).getD 1 0, (T 1).getD 0 0, (T 1).getD 1 0, (T 2).getD 0 0, (T 2).getD 1 0]).bind fun _ ↦
      Script.sample fun c ↦ .ret ⟨[interp ((T 0).getD 0 0) ((T 0).getD 1 0) c, interp ((T 1).getD 0 0) ((T 1).getD 1 0) c, interp ((T 2).getD 0 0) ((T 2).getD 1 0) c], [c]⟩ := by
    rw [gkrNext, ite_eq_right (show leftAt g.D 0 ≠ 0 by show g.D ≠ 0; omega), step_split _ _ _ _ 0, hs, h1]
    unfold stepRounds stepRest
    simp only [hp, List.take_nil, List.map_nil, sumcheckBy, script_ret_bind, Script.sampleE]
    show Script.sample _ = _
    refine congrArg _ (funext fun lam ↦ ?_)
    simp only [Script.bind, hp, List.drop_nil, List.map_nil, sumcheckBy, script_ret_bind, t, script_sampleN_one_bind, multilinearEval_two, List.append_nil]
    rw [show ∀ a b c d e f : E, [a, b, c, d, e, f] = [a, b] ++ [c, d] ++ [e, f] from fun _ _ _ _ _ _ ↦ rfl, script_sendList_append, script_sendList_append]
  rw [gkrAt, transcriptRun_bind, h, Option.bind_some, er, transcriptRun, hl]
  simp only
  rw [transcriptRun_bind, sendList_run, Option.bind_some, transcriptRun, hc]
  simp [transcriptRun]

end

end ProverAsm.Bus.X64.Products.One
