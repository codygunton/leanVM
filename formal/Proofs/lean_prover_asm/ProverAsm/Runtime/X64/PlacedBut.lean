module

public import Elf.X64.Sym.Cfg.Div
public import ProverAsm.Heavy

/-!
# A function that is placed but for one of its directives (x86-64)

A theorem of a stretch of a function that ends at a place inside the function is taken at the host where this place is data, so that the first arrival there is the end of the run. At this host the function is not placed (`Placed`): one directive, `c`, is another one.

- **`PlacedBut c code k`**: `code` is placed at `k`, or it is but for the directive `c`, which is no label in either. The usual placement gives it (`Placed.but`, also as a coercion).
- **`FenceAt c code jt cuts`**: one check for all walks with the list `cuts`. Its list `B` holds `c` and each directive from which the code comes to `c` with no cut between: `fenceOk` checks that each way into `B` is from `B` or at a cut. A directive that ends a walk or jumps (`call`, `jmp`, `ret`) does not
  go on to the next one. An indirect jump may go to each label, so the code must have none (`noInd`).
- **`walk_fence`, `run_fence`**: a walk that starts outside `B` finds the same leaves on the code with another directive at `c`. No walk is computed again.
- `FenceAt.all`: the check for the empty list holds for each list. So one check for each `c` serves all walks that start outside its `B`, and a list with a cut near `c` has its own.
- `PlacedBut.walkFrom`, `PlacedBut.infix`: what the proofs of a stretch take from the placement: a walk (`WalkFrom`), and one directive.
-/

namespace NativeRustcX64.Sym

@[expose] public section

/-- **`code` is placed at `k`, but perhaps for its directive `c`.** -/
def PlacedBut [Host] (c : Nat) (code : List Directive) (k : Nat) : Prop :=
  Placed code k ∨ (∀ l, code[c]? ≠ some (.label l)) ∧ ∃ d : Directive, (∀ l, d ≠ .label l) ∧ Placed (code.set c d) k

/-- The directive ends a walk or jumps: the walk does not go on to the next one. -/
def leaves : Directive → Bool
  | .instr (.regular _ _ (.jmp _)) | .instr (.regular _ _ (.call _)) | .instr (.regular _ _ .ret) => true
  | _ => false

/-- The directive is no indirect jump. -/
def noInd : Directive → Bool
  | .instr (.regular _ _ (.jmp t)) => (relTarget t).isSome
  | _ => true

/-- **Each way into `B` is from `B`, or it is at a cut**, and `c` is in `B`. -/
def fenceOk (c : Nat) (code : List Directive) (jt : List (Nat × Nat)) (cuts B : List Nat) : Bool :=
  B.contains c && B.all (fun j ↦ cuts.contains j || match j with
    | 0 => true
    | i + 1 => B.contains i || (code[i]?.all leaves)) &&
  jt.all fun p ↦ !B.contains p.2 || cuts.contains p.2 || B.contains p.1

/-- **The directives from which a walk with the list `cuts` can come to `c`** are in `B`. -/
class FenceAt (c : Nat) (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) where
  B : List Nat
  ok : fenceOk c code jt cuts B = true
  ind : code.all noInd = true

/-- **What a proof takes from the placement of a function for a walk from its directive `i`**: each walk that the executor finds from there is a run to one of its leaves. -/
def WalkFrom [Host] (code : List Directive) (k : Nat) (jt : List (Nat × Nat)) (cuts : List Nat) (i : Nat) : Prop :=
  ∀ {env : Env} {S : SState} {lv : List Leaf}, run code jt cuts i S = some lv → env.WFRo → (∀ lf ∈ lv, lf.stop.RetOk env k) → ∀ {st : MachineState}, st.pc = Host.addrOf (k + i) → Match env S st.data →
    ∀ {R : MachineState → Prop}, (∀ lf ∈ lv, ∀ st', lf.Holds env k st' → Eventually (step1 Host.exe) R st') → Eventually (step1 Host.exe) R st

end

public section

theorem leaves_step {d : Directive} (h : leaves d = true) {S S' : SState} {x : Exit} (hs : stepD d S = some (S', x)) : x ≠ .fall ∧ ∀ b l, x ≠ .cond b l := by
  unfold leaves at h
  split at h
  · rename_i w _ t
    cases w <;> simp only [stepD, reduceCtorEq] at hs
    simp only [stepOp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨_, _, _, rfl⟩ := hs
    exact ⟨nofun, nofun⟩
  · rename_i w _ t
    cases w <;> simp only [stepD, reduceCtorEq] at hs
    simp only [stepOp, Step.call, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hs
    exact ⟨nofun, nofun⟩
  · rename_i w _
    cases w <;> simp only [stepD, reduceCtorEq] at hs
    simp only [stepOp, Step.ret, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨_, _, _, _, _, rfl⟩ := hs
    exact ⟨nofun, nofun⟩
  · cases h

theorem leaves_cmpxchg {d : Directive} (h : leaves d = true) (S : SState) : stepCmpxchg d S = none := by
  unfold leaves at h
  split at h
  · rename_i w _ _; cases w <;> rfl
  · rename_i w _ _; cases w <;> rfl
  · rename_i w _; cases w <;> rfl
  · cases h

/-- A jump with its target in it is a step of the executor, so it is not taken for an indirect one. -/
theorem noInd_step {d : Directive} (h : noInd d = true) {S : SState} (hs : stepD d S = none) : stepJmpVal d S = none := by
  unfold stepJmpVal
  split
  · rename_i t
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (show (relTarget t).isSome = true from h)
    cases t with
    | rel e => simp only [stepD, stepOp, SState.target, hl, Option.bind_eq_bind, Option.bind_some, reduceCtorEq] at hs
    | _ => cases hl
  · rfl

section
variable {c : Nat} {code code' : List Directive} {jt : List (Nat × Nat)} {cuts B : List Nat}

private theorem drop_cons {xs : List Directive} {i : Nat} {d : Directive} (h : xs[i]? = some d) : xs.drop i = d :: xs.drop (i + 1) := by
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.drop_eq_getElem_cons hl

private theorem drop_nil {xs : List Directive} {i : Nat} (h : xs[i]? = none) : xs.drop i = [] := List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 h)

/-- **A walk from outside `B` finds the same leaves on a code that differs at `c` only**, where neither is a label. -/
theorem walk_fence (hok : fenceOk c code jt cuts B = true) (hind : code.all noInd = true) (same : ∀ j, j ≠ c → code'[j]? = code[j]?) (h1 : ∀ l, code[c]? ≠ some (.label l)) (h2 : ∀ l, code'[c]? ≠ some (.label l)) :
    ∀ (fuel : Nat) (cs : List (SBool × Bool)) (i : Nat) (S : SState), i ∉ B → walk code' jt cuts fuel cs i (code'.drop i) S = walk code jt cuts fuel cs i (code.drop i) S := by
  simp only [fenceOk, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨hc, hnext⟩, hjump⟩ := hok
  have hlab : ∀ (l : Label) (j : Nat), code'[j]? = some (.label l) ↔ code[j]? = some (.label l) := fun l j ↦ by
    by_cases h : j = c
    · exact ⟨fun h' ↦ absurd (h ▸ h') (h2 l), fun h' ↦ absurd (h ▸ h') (h1 l)⟩
    · rw [same j h]
  intro fuel
  induction fuel with
  | zero => exact fun _ _ _ _ ↦ rfl
  | succ fuel ih =>
    intro cs i S hi
    have hs := same i fun h ↦ hi (h ▸ hc)
    cases hd : code[i]? with
    | none => rw [drop_nil hd, drop_nil (hs.trans hd)]; rfl
    | some d =>
      have go : ∀ (j : Nat), (j ∉ cuts → j ∉ B) → ∀ cs S, goOn cuts (walk code' jt cuts fuel) cs j (code'.drop j) S = goOn cuts (walk code jt cuts fuel) cs j (code.drop j) S := fun j hj cs S ↦ by
        unfold goOn
        split
        · rfl
        · next h => exact ih cs j S (hj fun hm ↦ h (List.contains_iff_mem.2 hm))
      have next : leaves d = false → ∀ cs S, goOn cuts (walk code' jt cuts fuel) cs (i + 1) (code'.drop (i + 1)) S = goOn cuts (walk code jt cuts fuel) cs (i + 1) (code.drop (i + 1)) S := fun hl ↦ go _ fun hn hm ↦ by
        rcases hnext _ hm with h | h
        · exact hn h
        · rcases Bool.or_eq_true_iff.1 h with h | h
          · exact hi (List.contains_iff_mem.1 h)
          · rw [hd] at h
            exact Bool.false_ne_true (hl.symm.trans h)
      have at_ : ∀ (xs : List Directive) (j : Nat), (if i + 1 ≤ j then dropN (j - (i + 1)) (xs.drop (i + 1)) else dropN j xs) = xs.drop j := fun xs j ↦ by
        split
        · rw [dropN_eq, List.drop_drop]
          congr 1
          omega
        · rw [dropN_eq]
      have jumps : ∀ cs (l : Label) S, goTo code' jt cuts (walk code' jt cuts fuel) cs i (code'.drop (i + 1)) l S = goTo code jt cuts (walk code jt cuts fuel) cs i (code.drop (i + 1)) l S := fun cs l S ↦ by
        unfold goTo
        cases hj : jt.lookup i with
        | none => rfl
        | some j =>
          dsimp only
          rw [at_, at_]
          have hg := go j (fun hn hm ↦ by
            rcases hjump _ (List.lookup_eq_some_iff.1 hj |>.elim fun l₁ h ↦ h.elim fun l₂ h ↦ h.1 ▸ List.mem_append_right _ List.mem_cons_self) with (h | h) | h
            · exact Bool.false_ne_true (h.symm.trans (List.contains_iff_mem.2 hm))
            · exact hn h
            · exact hi h) cs S
          by_cases hl : ∃ l', code[j]? = some (.label l')
          · obtain ⟨l', hl⟩ := hl
            rw [drop_cons hl, drop_cons ((hlab l' j).2 hl)] at hg ⊢
            dsimp only
            rw [hg]
          · have none_ : ∀ (xs : List Directive) (r : List Directive → Option (List Leaf)), (¬ ∃ l', xs[j]? = some (.label l')) → (match xs.drop j with | .label l' :: rest => if l' = l then r (.label l' :: rest) else none | _ => none) = none := fun xs r h ↦ by
              split
              · next l' rest e => exact absurd ⟨l', by rw [← List.head?_drop, e]; rfl⟩ h
              · rfl
            exact (none_ code' (fun ds ↦ goOn cuts (walk code' jt cuts fuel) cs j ds S) fun ⟨l', h⟩ ↦ hl ⟨l', (hlab l' j).1 h⟩).trans (none_ code (fun ds ↦ goOn cuts (walk code jt cuts fuel) cs j ds S) hl).symm
      have hni := List.all_eq_true.1 hind d (List.mem_of_getElem? hd)
      rw [drop_cons hd, drop_cons (hs.trans hd)]
      simp only [walk]
      cases hst : stepD d S with
      | none =>
        cases hl : leaves d with
        | true => simp only [leaves_cmpxchg hl, noInd_step hni hst]
        | false => simp only [next hl, noInd_step hni hst]
      | some r =>
        obtain ⟨S', x⟩ := r
        cases hl : leaves d with
        | true =>
          obtain ⟨n1, n2⟩ := leaves_step hl hst
          cases x with
          | fall => exact absurd rfl n1
          | cond b l => exact absurd rfl (n2 b l)
          | jump l => exact jumps _ _ _
          | _ => rfl
        | false =>
          cases x with
          | cond b l => cases b with
            | lit v => cases v <;> simp only [next hl, jumps]
            | _ => simp only [next hl, jumps]
          | _ => simp only [next hl, jumps]

/-- The check for the empty list is the check for each list. -/
theorem fenceOk_all (h : fenceOk c code jt [] B = true) : fenceOk c code jt cuts B = true := by
  simp only [fenceOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_nil, Bool.false_eq_true, false_or, or_false] at h ⊢
  exact ⟨⟨h.1.1, fun j hj ↦ .inr (h.1.2 j hj)⟩, fun p hp ↦ (h.2 p hp).imp_left .inl⟩

/-- **The fence of the empty list is one for each list.** -/
@[expose, instance_reducible] def FenceAt.all (F : FenceAt c code jt []) : FenceAt c code jt cuts := ⟨F.B, fenceOk_all F.ok, F.ind⟩

theorem run_fence [F : FenceAt c code jt cuts] (same : ∀ j, j ≠ c → code'[j]? = code[j]?) (h1 : ∀ l, code[c]? ≠ some (.label l)) (h2 : ∀ l, code'[c]? ≠ some (.label l)) {i : Nat} (hi : i ∉ F.B) (S : SState) :
    run code' jt cuts i S = run code jt cuts i S := by
  unfold run
  rw [dropN_eq, dropN_eq]
  exact walk_fence F.ok F.ind same h1 h2 _ _ i S hi

end

section
variable [Host] {c k : Nat} {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {env : Env}

theorem _root_.NativeRustcX64.Placed.but (h : Placed code k) : PlacedBut c code k := .inl h

instance : Coe (Placed code k) (PlacedBut c code k) := ⟨.inl⟩

/-- A directive of the function other than `c`. -/
theorem PlacedBut.infix (h : PlacedBut c code k) {i : Nat} (hi : i ≠ c) {d : Directive} (hd : code[i]? = some d) : [d].IsInfixAt Host.prog (k + i) := by
  rcases h with h | ⟨-, e, -, h⟩
  · exact Cfg.placed_infix h hd
  · exact Cfg.placed_infix h ((List.getElem?_set_ne (Ne.symm hi)).trans hd)

theorem _root_.NativeRustcX64.Placed.walkFrom (hp : Placed code k) (i : Nat) : WalkFrom code k jt cuts i := fun hw hwf hret _ hpc hm _ cont ↦ Sym.walk_cases hp hw hwf hret hpc hm cont

/-- The code that is placed there has the same leaves on a walk that does not come to `c`. -/
theorem PlacedBut.run [F : FenceAt c code jt cuts] (hp : PlacedBut c code k) {i : Nat} (hi : i ∉ F.B) {S : SState} {lv : List Leaf} (hw : Sym.run code jt cuts i S = some lv) :
    ∃ code', Placed code' k ∧ Sym.run code' jt cuts i S = some lv := by
  rcases hp with hp | ⟨h1, e, h2, hp⟩
  · exact ⟨code, hp, hw⟩
  refine ⟨_, hp, (run_fence (fun j hj ↦ List.getElem?_set_ne (Ne.symm hj)) h1 (fun l hl ↦ ?_) hi S).trans hw⟩
  rw [List.getElem?_set] at hl
  split at hl
  · split at hl
    · exact h2 l (Option.some.inj hl)
    · cases hl
  · exact h1 l hl

/-- A block of the function that does not hold `c`. -/
theorem PlacedBut.infixAt (h : PlacedBut c code k) {b : List Directive} {o : Nat} (hb : b.IsInfixAt code o) (hc : c < o ∨ o + b.length ≤ c) : b.IsInfixAt Host.prog (k + o) := by
  refine List.isInfixAt_iff_getElem?.2 fun j hj ↦ ?_
  have hd := List.isInfixAt_iff_getElem?.1 hb j hj
  have h1 := List.isInfixAt_iff_getElem?.1 (h.infix (i := o + j) (by omega) hd) 0 Nat.one_pos
  rwa [Nat.add_zero, ← Nat.add_assoc] at h1

/-- **A walk of the function, from a directive from which it does not come to `c`.** -/
theorem PlacedBut.walkFrom [F : FenceAt c code jt cuts] (hp : PlacedBut c code k) {i : Nat} (hi : i ∉ F.B) : WalkFrom code k jt cuts i := fun hw hwf hret _ hpc hm _ cont ↦
  let ⟨_, hp, hw⟩ := hp.run hi hw
  Sym.walk_cases hp hw hwf hret hpc hm cont

end

end

end NativeRustcX64.Sym

#guard_axioms NativeRustcX64.Sym.walk_fence
#guard_axioms NativeRustcX64.Sym.PlacedBut.walkFrom
