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

/-- The machine: at a site it makes the move `mov` (it is stuck where there is none), elsewhere the step `tr`. -/
def siteStep (tr : St → (St → Prop) → Prop) (site : St → Prop) (mov : St → St → Prop) (s : St) (P : St → Prop) : Prop :=
  (site s ∧ (∃ t, mov s t) ∧ ∀ t, mov s t → P t) ∨ (¬ site s ∧ tr s P)

end

public section

variable {St : Type} {tr : St → (St → Prop) → Prop} {Q : St → Prop} {site ok : St → Prop} {mov : St → St → Prop}

/-- **A whole run.** `ok` is what a site needs of the state there. Where the model inevitably reaches `Q`, the machine
inevitably reaches `Q`, or a site at which `ok` is false. -/
theorem run_sites (hsite : ∀ s, site s → ok s → (∃ t, mov s t) ∧
      ∀ t, mov s t → ∃ r, (∀ P, tr s P → P r) ∧ Can tr Q r t) {s : St} (h : Eventually tr Q s) :
    Eventually (siteStep tr site mov) (fun s ↦ Q s ∨ site s ∧ ¬ ok s) s := by
  suffices H : ∀ t, Can tr Q s t → Eventually (siteStep tr site mov) (fun s ↦ Q s ∨ site s ∧ ¬ ok s) t from H s (.refl s)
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
      by_cases hs : site s
      · by_cases ho : ok s
        · obtain ⟨hex, hall⟩ := hsite s hs ho
          refine .step s (mov s) (.inl ⟨hs, hex, fun _ h ↦ h⟩) fun t hm ↦ ?_
          obtain ⟨r, hr, hc⟩ := hall t hm
          exact ih r (hr mid ht) t hc
        · exact .done _ (.inr ⟨hs, ho⟩)
      · exact .step s mid (.inr ⟨hs, ht⟩) fun m hm ↦ ih m hm m (.refl m)

end

end ProverAsm.Runtime.TlsRun
