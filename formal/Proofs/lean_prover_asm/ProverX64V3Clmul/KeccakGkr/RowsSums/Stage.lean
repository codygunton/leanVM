module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Terms
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Edge

/-!
# The edge between two cuts of an inlined product

The code between two cuts computes with limbs only, so the next cut's ghosts from `200` on are what the leaf's state has at their places (`mkσ`).
`stageOk` checks the edge with these ghosts and gives their terms (`stepTab`). `tabAt` is the table after some edges of a chain. `tabs`
computes the whole chain once, so that no edge's theorem computes the tables before it again (`tabs_at`, `tabs_end`, `stageOk_of`).
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A ghost of `B` from `lo` on and the value at its place, unless they are the same. -/
def pick (lo j : Nat) (v : Sym) : Option (Nat × Sym) := if lo ≤ j then (if v = .var j then none else some (j, v)) else none

/-- **The ghosts of `B` from `lo` on, from the leaf's state `S`**: by their place in `B`'s registers, vector registers and words. -/
def mkσG (lo : Nat) (B : Cut2) (S : SState) : List (Nat × Sym) :=
  (B.regs.filterMap fun p ↦ match p.2 with
    | .var j => (S.reg p.1).bind (pick lo j)
    | _ => none) ++
  ((B.vregs.flatMap fun p ↦ match S.vreg p.1 with
    | some ls => p.2.zipIdx.filterMap fun q ↦ match q.1 with
      | .var j => pick lo j (vlaneAt ls q.2)
      | _ => none
    | none => []) ++
  (B.words.filterMap fun w ↦ match w.v with
    | .var j => (overlapS w.r w.off w.n S).bind fun u ↦ pick lo j u.v
    | _ => none))

/-- The next cut's ghosts between the cuts of an inlined product. -/
def mkσ : Cut2 → SState → List (Nat × Sym) := mkσG 200

/-- **An edge between two cuts with the same `p` regions**: its check with `mkσ`'s ghosts, and their terms, `eB`. -/
def stageOk (D : Nat → List Term) (nm : List (Nat × List Nat)) (gs : List Nat) (A B : Cut2) (p : Nat) (S : SState)
    (lim lim' : List (Nat × Nat × Nat)) (eA eB : Tab) : Bool :=
  (mkσ B S).all (fun q ↦ decide (200 ≤ q.1)) && edgeC (mkσ B S) A B p S lim lim' [] && decide (stepTab D nm (mkσ B S) gs eA = some eB)

/-- What `stageOk` says without the terms. -/
def edgeOk (A B : Cut2) (p : Nat) (S : SState) (lim lim' : List (Nat × Nat × Nat)) : Bool :=
  (mkσ B S).all (fun q ↦ decide (200 ≤ q.1)) && edgeC (mkσ B S) A B p S lim lim' []

/-! ## The tables of a chain of edges -/

/-- What an edge gives `stepTab`: the names, the ghosts' words, the ghosts. -/
abbrev TabStep := List (Nat × List Nat) × List (Nat × Sym) × List Nat

/-- The table after the first `i` edges of `ss`, from `e` on. -/
def tabAt (D : Nat → List Term) : List TabStep → Tab → Nat → Tab
  | s :: ss, e, i + 1 => tabAt D ss ((stepTab D s.1 s.2.1 s.2.2 e).getD []) i
  | _, e, _ => e

/-! `k` of a value, the value computed first: the kernel does not compute an argument once for all its uses. -/

def withNat {β : Type} (n : Nat) (k : Nat → β) : β := match n with
  | 0 => k 0
  | n + 1 => k (n + 1)

def withAtom {β : Type} (a : Atom) (k : Atom → β) : β := match a with
  | .v i => withNat i fun i ↦ k (.v i)
  | .lo i j => withNat i fun i ↦ withNat j fun j ↦ k (.lo i j)
  | .hi i j => withNat i fun i ↦ withNat j fun j ↦ k (.hi i j)

def withTerms {β : Type} : List Term → (List Term → β) → β
  | [], k => k []
  | t :: l, k => withNat t.1 fun n ↦ withAtom t.2 fun a ↦ withTerms l fun l ↦ k ((n, a) :: l)

def withTab {β : Type} : Tab → (Tab → β) → β
  | [], k => k []
  | r :: e, k => withNat r.1 fun j ↦ withTerms r.2 fun l ↦ withTab e fun e ↦ k ((j, l) :: e)

/-- **The tables of the edges `ss`, from `e` on**, are there, and the last one passes `p`. -/
def tabs (D : Nat → List Term) (p : Tab → Bool) : List TabStep → Tab → Bool
  | [], e => p e
  | s :: ss, e => match stepTab D s.1 s.2.1 s.2.2 e with
    | some e' => withTab e' (tabs D p ss)
    | none => false

end

public section

theorem withNat_eq {β : Type} (n : Nat) (k : Nat → β) : withNat n k = k n := by cases n <;> rfl

theorem withAtom_eq {β : Type} (a : Atom) (k : Atom → β) : withAtom a k = k a := by
  cases a <;> simp only [withAtom, withNat_eq]

theorem withTerms_eq {β : Type} : ∀ (l : List Term) (k : List Term → β), withTerms l k = k l
  | [], _ => rfl
  | t :: l, k => by simp only [withTerms, withNat_eq, withAtom_eq, withTerms_eq l]

theorem withTab_eq {β : Type} : ∀ (e : Tab) (k : Tab → β), withTab e k = k e
  | [], _ => rfl
  | r :: e, k => by simp only [withTab, withNat_eq, withTerms_eq, withTab_eq e]

private theorem tabs_cons {D : Nat → List Term} {p : Tab → Bool} {s : TabStep} {ss : List TabStep} {e : Tab} (h : tabs D p (s :: ss) e = true) :
    ∃ e', stepTab D s.1 s.2.1 s.2.2 e = some e' ∧ tabs D p ss e' = true := by
  unfold tabs at h
  split at h
  · next e' he => exact ⟨e', he, by rwa [withTab_eq] at h⟩
  · cases h

/-- **The edge `i` of the chain.** -/
theorem tabs_at {D : Nat → List Term} {p : Tab → Bool} : ∀ {ss : List TabStep} {e : Tab}, tabs D p ss e = true → ∀ (i : Nat) (hi : i < ss.length),
    stepTab D ss[i].1 ss[i].2.1 ss[i].2.2 (tabAt D ss e i) = some (tabAt D ss e (i + 1))
  | s :: ss, e, h, 0, _ => by
    obtain ⟨e', he, -⟩ := tabs_cons h
    simp only [List.getElem_cons_zero, tabAt, he, Option.getD_some]
  | s :: ss, e, h, i + 1, hi => by
    obtain ⟨e', he, h⟩ := tabs_cons h
    simp only [List.getElem_cons_succ, tabAt, he, Option.getD_some]
    exact tabs_at h i (Nat.lt_of_succ_lt_succ hi)

/-- **The chain's last table passes `p`.** -/
theorem tabs_end {D : Nat → List Term} {p : Tab → Bool} : ∀ {ss : List TabStep} {e : Tab}, tabs D p ss e = true → ∀ (n : Nat), n = ss.length →
    p (tabAt D ss e n) = true
  | [], _, h, _, rfl => h
  | s :: ss, e, h, _, rfl => by
    obtain ⟨e', he, h⟩ := tabs_cons h
    simp only [List.length_cons, tabAt, he, Option.getD_some]
    exact tabs_end h _ rfl

/-- `stageOk` from its two halves. -/
theorem stageOk_of {D : Nat → List Term} {nm : List (Nat × List Nat)} {gs : List Nat} {A B : Cut2} {p : Nat} {S : SState}
    {lim lim' : List (Nat × Nat × Nat)} {eA eB : Tab} (h : edgeOk A B p S lim lim' = true) (ht : stepTab D nm (mkσ B S) gs eA = some eB) :
    stageOk D nm gs A B p S lim lim' eA eB = true :=
  Bool.and_eq_true_iff.mpr ⟨h, decide_eq_true ht⟩

end

end ProverX64V3Clmul.KeccakGkr.RowsSums
