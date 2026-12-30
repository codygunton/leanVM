module

public import Kraken.X64.OmniSemantics

/-!
# A whole run with another step at some places

A machine executes the linker's one move where the model executes a call. `Can tr Q s t`: the model CAN go from `s` to
`t` outside `Q`: at each step `t`'s side is one of the outcomes that the semantics leaves open. If at each site the model
can reach what the machine's own step gives, then each goal that the model inevitably reaches is one that the machine
inevitably reaches (`run_sites`). The model's run is for ALL outcomes, so its one well-founded tree has the machine's run
as a branch. The states at the machine's steps are EQUAL to states of the model: there is no relation to keep.
-/

namespace ProverAsm.Runtime.TlsRun

@[expose] public section

variable {St : Type}

/-- The step relation `tr` can take `s` to `t`, with `Q` false at each state before `t`. -/
inductive Can (tr : St → (St → Prop) → Prop) (Q : St → Prop) : St → St → Prop
  | refl (s : St) : Can tr Q s s
  | step {s t u : St} : ¬ Q s → (∀ P, tr s P → P t) → Can tr Q t u → Can tr Q s u

/-- The machine: at a site it makes the move `mov` (it is stuck where there is none); inside a move (`inner`) it has no
step; elsewhere it makes the step `tr`. -/
def siteStep (tr : St → (St → Prop) → Prop) (site inner : St → Prop) (mov : St → St → Prop) (s : St) (P : St → Prop) : Prop :=
  (site s ∧ (∃ t, mov s t) ∧ ∀ t, mov s t → P t) ∨ (¬ site s ∧ ¬ inner s ∧ tr s P)

/-- Where the machine's run is not the model's: a site at which `ok` is false, or a place inside a move. -/
def Off (site ok inner : St → Prop) (s : St) : Prop := site s ∧ ¬ ok s ∨ inner s

end

public section

variable {St : Type} {tr : St → (St → Prop) → Prop} {Q : St → Prop} {site ok inner : St → Prop} {mov : St → St → Prop}

/-- **A whole run.** `ok` is what a site needs of the state there. Where the model inevitably reaches `Q`, the machine
inevitably reaches `Q`, or a state of `Off`.

This is NOT a coverage of the deployed process: the run may end at `Off`. A user must show, from facts of the process
that this theorem does not have, that no state of `Off` is reached. -/
theorem run_sites (hsite : ∀ s, site s → ok s → (∃ t, mov s t) ∧
      ∀ t, mov s t → ∃ r, (∀ P, tr s P → P r) ∧ Can tr Q r t) {s : St} (h : Eventually tr Q s) :
    Eventually (siteStep tr site inner mov) (fun s ↦ Q s ∨ Off site ok inner s) s := by
  suffices H : ∀ t, Can tr Q s t → Eventually (siteStep tr site inner mov) (fun s ↦ Q s ∨ Off site ok inner s) t from
    H s (.refl s)
  induction h with
  | done s hq =>
    intro t hc
    cases hc with
    | refl => exact .done _ (.inl hq)
    | step hn _ _ => exact absurd hq hn
  | step s mid ht _ ih =>
    intro t hc
    cases hc with
    | step _ hr hc => exact ih _ (hr mid ht) t hc
    | refl =>
      by_cases hi : inner s
      · exact .done _ (.inr (.inr hi))
      by_cases hs : site s
      · by_cases ho : ok s
        · obtain ⟨hex, hall⟩ := hsite s hs ho
          refine .step s (mov s) (.inl ⟨hs, hex, fun _ h ↦ h⟩) fun t hm ↦ ?_
          obtain ⟨r, hr, hc⟩ := hall t hm
          exact ih r (hr mid ht) t hc
        · exact .done _ (.inr (.inl ⟨hs, ho⟩))
      · exact .step s mid (.inr ⟨hs, hi, ht⟩) fun m hm ↦ ih m hm m (.refl m)

end

end ProverAsm.Runtime.TlsRun
