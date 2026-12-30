module

public import ProverX64V3Clmul.Runtime.SetupStopIn
import ProverAsm.Heavy

/-!
# Several facts of one run, on one path (x86-64)

`Eventually Q a` says that each run from `a` meets `Q`. Two such facts from one state speak of the same runs, but do not say in which order a run meets them. Here they are put on one path:

- `OnPath a l st`: a run from `a` to `st` through the states `l`, in this order;
- `Eventually.along`: a run from `a` that has come to `c` met `Q` on its way, or it meets `Q` from `c` on;
- `Can b C a P`: each path from `b` through the states `C`, then `a`, goes on to a path with `P`, and `P` stays when more states are named on it. `P` speaks of the list of all named states.
  That `C` is a sublist of it (`C <+ L`) says that the path goes through the states `C` in this order;
- `Can.next`: one more state, at which `Q` holds; `Can.and`: two facts on the same path; **`Can.path`**: the path.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open scoped List

@[expose] public section

/-- **A run from `a` to `st` through the states `l`**, in this order. -/
def OnPath [Host] : MachineState → List MachineState → MachineState → Prop
  | a, [], st => Runs Host.exe a st
  | a, q :: l, st => Runs Host.exe a q ∧ OnPath q l st

/-- **Each path from `b` through `C` and `a` goes on to a path with `P`**, a fact of the list of its named states that stays when more of them are named. -/
def Can [Host] (b : MachineState) (C : List MachineState) (a : MachineState) (P : List MachineState → Prop) : Prop :=
  ∀ l st, OnPath b l st → C ++ [a] <+ b :: l →
    Eventually (step1 Host.exe) (fun st' ↦ ∃ l', OnPath b l' st' ∧ b :: l <+ b :: l' ∧ ∀ L, b :: l' <+ L → P L) st

end

public section

variable [Host] {Q : MachineState → Prop} {a b c st : MachineState} {l C : List MachineState} {P P' : List MachineState → Prop}

/-- **A run from `a` that has come to `c`** met `Q` on its way, or it meets `Q` from `c` on. -/
theorem _root_.NativeRustcX64.Eventually.along (h : Eventually (step1 Host.exe) Q a) (hr : Runs Host.exe a c) :
    (∃ q, Q q ∧ Runs Host.exe a q ∧ Runs Host.exe q c) ∨ Eventually (step1 Host.exe) Q c := by
  induction hr with
  | refl a => exact .inr h
  | @step a a' c h1 h2 h3 h4 ih =>
    by_cases hq : Q a
    · exact .inl ⟨a, hq, .refl a, .step h1 h2 h3 h4⟩
    · cases h with
      | done _ h => exact absurd h hq
      | step _ mid hs hm => exact (ih (hm _ (h3 mid hs))).imp_left fun ⟨q, k1, k2, k3⟩ ↦ ⟨q, k1, .step h1 h2 h3 k2, k3⟩

theorem OnPath.mem (h : OnPath a l st) {q : MachineState} (hq : q ∈ a :: l) : Runs Host.exe a q ∧ Runs Host.exe q st := by
  induction l generalizing a q with
  | nil =>
    obtain rfl := List.mem_singleton.1 hq
    exact ⟨.refl _, h⟩
  | cons b l ih =>
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨.refl _, h.1.trans (ih h.2 List.mem_cons_self).2⟩
    · exact ⟨h.1.trans (ih h.2 hq).1, (ih h.2 hq).2⟩

theorem OnPath.snoc (h : OnPath a l st) (hr : Runs Host.exe st c) : OnPath a (l ++ [c]) c := by
  induction l generalizing a with
  | nil => exact ⟨h.trans hr, .refl _⟩
  | cons b l ih => exact ⟨h.1, ih h.2⟩

/-- One more state after the first one. -/
private theorem insert_head (h : OnPath a l st) (hq : Eventually (step1 Host.exe) Q a) :
    (∃ q l', OnPath a l' st ∧ l <+ l' ∧ [q] <+ l' ∧ Q q) ∨ Eventually (step1 Host.exe) Q st := by
  induction l generalizing a with
  | nil => exact (hq.along h).imp_left fun ⟨q, k1, k2, k3⟩ ↦ ⟨q, [q], ⟨k2, k3⟩, List.nil_sublist _, .refl _, k1⟩
  | cons b l ih =>
    rcases hq.along h.1 with ⟨q, k1, k2, k3⟩ | hb
    · exact .inl ⟨q, q :: b :: l, ⟨k2, k3, h.2⟩, .cons _ (.refl _), .cons_cons _ (List.nil_sublist _), k1⟩
    · exact (ih h.2 hb).imp_left fun ⟨q, l', k1, k2, k3, k4⟩ ↦ ⟨q, b :: l', ⟨h.1, k1⟩, .cons_cons _ k2, .cons _ k3, k4⟩

/-- One more state after `C` and `a`. -/
private theorem insert_after (h : OnPath b l st) (hc : C ++ [a] <+ b :: l) (hq : Eventually (step1 Host.exe) Q a) :
    (∃ q l', OnPath b l' st ∧ b :: l <+ b :: l' ∧ C ++ [a, q] <+ b :: l' ∧ Q q) ∨ Eventually (step1 Host.exe) Q st := by
  induction l generalizing b C with
  | nil =>
    match C, hc with
    | [], hc =>
      obtain rfl : a = b := by simpa using hc
      exact (insert_head h hq).imp_left fun ⟨q, l', k1, k2, k3, k4⟩ ↦ ⟨q, l', k1, .cons_cons _ k2, .cons_cons _ k3, k4⟩
    | c :: C, hc => simp at hc
  | cons d l ih =>
    have skip : ∀ {C : List MachineState}, C ++ [a] <+ d :: l → (∃ q l', OnPath b l' st ∧ b :: d :: l <+ b :: l' ∧ b :: (C ++ [a, q]) <+ b :: l' ∧ Q q) ∨
        Eventually (step1 Host.exe) Q st := fun hc ↦
      (ih h.2 hc).imp_left fun ⟨q, l', k1, k2, k3, k4⟩ ↦ ⟨q, d :: l', ⟨h.1, k1⟩, .cons_cons _ k2, .cons_cons _ k3, k4⟩
    generalize e : C ++ [a] = D at hc
    cases hc with
    | cons _ hc => subst e; exact (skip hc).imp_left fun ⟨q, l', k1, k2, k3, k4⟩ ↦ ⟨q, l', k1, k2, (List.sublist_cons_self _ _).trans k3, k4⟩
    | cons_cons _ hc =>
      match C, e with
      | [], e =>
        obtain ⟨rfl, -⟩ := List.cons.inj e
        exact (insert_head h hq).imp_left fun ⟨q, l', k1, k2, k3, k4⟩ ↦ ⟨q, l', k1, .cons_cons _ k2, .cons_cons _ k3, k4⟩
      | c :: C, e =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj e
        exact skip hc

/-- Nothing more to do. -/
theorem Can.pure (h : ∀ L, C ++ [a] <+ L → P L) : Can b C a P :=
  fun l _ hl hc ↦ .done _ ⟨l, hl, .refl _, fun _ hL ↦ h _ (hc.trans hL)⟩

theorem Can.mono (h : Can b C a P) (hp : ∀ L, C ++ [a] <+ L → P L → P' L) : Can b C a P' :=
  fun l st hl hc ↦ (h l st hl hc).mono fun _ ⟨l', k1, k2, k3⟩ ↦ ⟨l', k1, k2, fun L hL ↦ hp L (hc.trans (k2.trans hL)) (k3 L hL)⟩

/-- **Two facts on the same path.** -/
theorem Can.and (h : Can b C a P) (h' : Can b C a P') : Can b C a (fun L ↦ P L ∧ P' L) :=
  fun l st hl hc ↦ (h l st hl hc).bind fun st1 ⟨l1, k1, k2, k3⟩ ↦ (h' l1 st1 k1 (hc.trans k2)).mono fun _ ⟨l2, j1, j2, j3⟩ ↦
    ⟨l2, j1, k2.trans j2, fun L hL ↦ ⟨k3 L (j2.trans hL), j3 L hL⟩⟩

/-- **One more state on the path**, after `a`: one with `Q`, and the path goes on from it. -/
theorem Can.next (h : Eventually (step1 Host.exe) Q a) (k : ∀ q, Q q → Runs Host.exe b a → Runs Host.exe a q → Can b (C ++ [a]) q P) : Can b C a P := fun l st hl hc ↦ by
  have hba := (hl.mem (hc.subset (List.mem_append_right _ (List.mem_singleton_self a)))).1
  have go : ∀ q l' st', OnPath b l' st' → b :: l <+ b :: l' → C ++ [a, q] <+ b :: l' → Q q ∧ Runs Host.exe a q →
      Eventually (step1 Host.exe) (fun st' ↦ ∃ l', OnPath b l' st' ∧ b :: l <+ b :: l' ∧ ∀ L, b :: l' <+ L → P L) st' := fun q l' st' h1 h2 h3 h4 ↦
    (k q h4.1 hba h4.2 l' st' h1 (by rwa [List.append_assoc])).mono fun _ ⟨l2, j1, j2, j3⟩ ↦ ⟨l2, j1, h2.trans j2, j3⟩
  rcases insert_after hl hc (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h) with ⟨q, l', h1, h2, h3, h4⟩ | hq
  · exact go q l' st h1 h2 h3 h4
  · refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) hq).bind fun q ⟨h4, h5⟩ ↦ go q (l ++ [q]) q (hl.snoc h5) (.cons_cons _ (List.sublist_append_left _ _)) ?_ h4
    have := hc.append (List.Sublist.refl [q])
    simpa using this

/-- **The path**, from `b` on. -/
theorem Can.path (h : Can b [] b P) : Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath b l st ∧ P (b :: l)) b :=
  (h [] b (.refl b) (.refl _)).mono fun _ ⟨l, k1, _, k3⟩ ↦ ⟨l, k1, k3 _ (.refl _)⟩

end

#guard_axioms NativeRustcX64.Eventually.along
#guard_axioms Can.and
#guard_axioms Can.next
#guard_axioms Can.path

end ProverX64V3Clmul.DispKit
