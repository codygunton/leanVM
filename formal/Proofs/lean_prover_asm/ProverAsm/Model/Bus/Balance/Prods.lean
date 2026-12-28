module

public import ProverAsm.Model.Bus.Balance.Model

/-!
# `prove_balance`'s forms: their products are few

A form gains one product for each `Prod` coordinate added to it, a `Sum`'s `Prod` children each
(`accumulateForm_prods`). So side `s`'s forms, from `BusForm::new`'s, hold at most as many
products as side `s`'s blocks have `Prod` coordinates (`blocksProds`), whatever the challenges
(`proveBalance_prods_le`). `ScriptReach s a`: the script `s` can return `a`, for some challenges.
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Balance

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover

/-- **The script `s` can return `a`**, for some challenges and opened rows. -/
inductive ScriptReach {α : Type} : Script α → α → Prop where
  | ret (a : α) : ScriptReach (.ret a) a
  | send {x : E} {k : Script α} {a : α} : ScriptReach k a → ScriptReach (.send x k) a
  | sample {k : E → Script α} (c : E) {a : α} : ScriptReach (k c) a → ScriptReach (.sample k) a
  | grind {k : Script α} {a : α} : ScriptReach k a → ScriptReach (.grind k) a
  | commit {w} {k : Script α} {a : α} : ScriptReach k a → ScriptReach (.commit w k) a
  | query {k : List (List K) → Script α} (r : List (List K)) {a : α} : ScriptReach (k r) a →
      ScriptReach (.query k) a

theorem scriptReach_ret {α : Type} {a b : α} (h : ScriptReach (.ret a) b) : b = a := by
  cases h
  rfl

/-- **A value of `s.bind f`** is a value of `f` at a value of `s`. -/
theorem scriptReach_bind {α β : Type} {f : α → Script β} {s : Script α} {b : β} (h : ScriptReach (s.bind f) b) :
    ∃ a, ScriptReach s a ∧ ScriptReach (f a) b := by
  induction s generalizing b with
  | ret a => exact ⟨a, .ret a, h⟩
  | send x k ih =>
    change ScriptReach (.send x (k.bind f)) b at h
    cases h with
    | send h => obtain ⟨a, h1, h2⟩ := ih h; exact ⟨a, .send h1, h2⟩
  | sample k ih =>
    change ScriptReach (.sample fun c ↦ (k c).bind f) b at h
    cases h with
    | sample c h => obtain ⟨a, h1, h2⟩ := ih c h; exact ⟨a, .sample c h1, h2⟩
  | grind k ih =>
    change ScriptReach (.grind (k.bind f)) b at h
    cases h with
    | grind h => obtain ⟨a, h1, h2⟩ := ih h; exact ⟨a, .grind h1, h2⟩
  | commit w k ih =>
    change ScriptReach (.commit w (k.bind f)) b at h
    cases h with
    | commit h => obtain ⟨a, h1, h2⟩ := ih h; exact ⟨a, .commit h1, h2⟩
  | query k ih =>
    change ScriptReach (.query fun r ↦ (k r).bind f) b at h
    cases h with
    | query r h => obtain ⟨a, h1, h2⟩ := ih r h; exact ⟨a, .query r h1, h2⟩

/-! ## A form's products -/

/-- The products a coordinate other than a `Sum` adds: one for a `Prod`. -/
def atomProds : Coord → Nat
  | .prod _ _ _ => 1
  | _ => 0

/-- **The products a coordinate adds** (`accumulate_form`): its own, or its `Sum`'s children's. -/
def coordProds : Coord → Nat
  | .sum cs => (cs.map atomProds).sum
  | c => atomProds c

/-- **A block's `Prod` coordinates.** -/
def blockProds (b : Block) : Nat := (b.coords.map coordProds).sum

/-- **The blocks' `Prod` coordinates.** -/
def blocksProds (bs : List Block) : Nat := (bs.map blockProds).sum

theorem atomProds_offset (base : Nat) (c : Coord) : atomProds (offsetAtom base c) = atomProds c := by
  cases c <;> rfl

/-- `offset_coord` keeps a coordinate's products. -/
theorem coordProds_offset (base : Nat) (c : Coord) : coordProds (offsetCoord base c) = coordProds c := by
  cases c with
  | sum cs => simp only [offsetCoord, coordProds, List.map_map, Function.comp_def, atomProds_offset]
  | _ => rfl

theorem atomProds_le_one (c : Coord) : atomProds c ≤ 1 := by
  cases c <;> simp [atomProds]

theorem sum_atomProds_le (cs : List Coord) : (cs.map atomProds).sum ≤ cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := atomProds_le_one c
    omega

/-- **`tables::coord`'s coordinate has at most one `Prod` a term.** -/
theorem coordProds_coordOfForm_le (f : Form) : coordProds (coordOfForm f) ≤ f.terms.length := by
  unfold coordOfForm
  dsimp only
  split
  · rename_i t ht
    have hm : t ∈ [t] := List.mem_singleton_self t
    rw [← ht] at hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    have h1 : 1 ≤ f.terms.length := List.length_pos_of_mem (List.mem_filter.mp hx).1
    refine Nat.le_trans ?_ h1
    split <;> (try split) <;> simp [coordProds, atomProds]
  · exact (sum_atomProds_le _).trans (by rw [List.length_map]; exact List.length_filter_le _ _)

theorem accumulateAtom_prods (base : Nat) (c : Coord) (w : E) (f : BusForm) :
    (accumulateAtom base c w f).prods.length = f.prods.length + atomProds c := by
  cases c <;> simp [accumulateAtom, atomProds]

theorem foldl_atoms_prods (base : Nat) (w : E) :
    ∀ (cs : List Coord) (f : BusForm),
      (cs.foldl (fun f c ↦ accumulateAtom base c w f) f).prods.length = f.prods.length + (cs.map atomProds).sum
  | [], f => by simp
  | c :: cs, f => by
    rw [List.foldl_cons, foldl_atoms_prods base w cs, accumulateAtom_prods, List.map_cons, List.sum_cons]
    omega

/-- **`accumulate_form` adds `coordProds c` products.** -/
theorem accumulateForm_prods (base : Nat) (c : Coord) (w : E) (f : BusForm) :
    (accumulateForm base c w f).prods.length = f.prods.length + coordProds c := by
  cases c with
  | sum cs => exact foldl_atoms_prods base w cs f
  | _ => exact accumulateAtom_prods _ _ _ _

theorem foldl_forms_prods (base : Nat) (W : Coord × Nat → E) :
    ∀ (l : List (Coord × Nat)) (f : BusForm),
      (l.foldl (fun f ci ↦ accumulateForm base ci.1 (W ci) f) f).prods.length =
        f.prods.length + (l.map fun ci ↦ coordProds ci.1).sum
  | [], f => by simp
  | ci :: l, f => by
    rw [List.foldl_cons, foldl_forms_prods base W l, accumulateForm_prods, List.map_cons, List.sum_cons]
    omega

/-- **A table's block adds its `Prod` coordinates** to its owner's form. -/
theorem tableBlockForm_prods (lay : LeafLayout) (zeta w : List E) (beta : E) (base : Nat) (blk : Block)
    (b : Nat) (form : BusForm) :
    (tableBlockForm lay zeta w beta base blk b form).prods.length = form.prods.length + blockProds blk := by
  unfold tableBlockForm
  dsimp only
  rw [foldl_forms_prods]
  have : (blk.coords.zipIdx.map fun ci ↦ coordProds ci.1) = blk.coords.map coordProds := by
    conv_rhs => rw [← List.zipIdx_map_fst 0 blk.coords]
    rw [List.map_map]
    rfl
  rw [this]
  rfl

/-- Every form of `fs` has at most `n` products. -/
abbrev FormsProdsLe (n : Nat) (fs : Array BusForm) : Prop :=
  ∀ (t : Nat) (f : BusForm), fs[t]? = some f → f.prods.length ≤ n

theorem FormsProdsLe.mono {n n' : Nat} {fs : Array BusForm} (h : FormsProdsLe n fs) (hn : n ≤ n') :
    FormsProdsLe n' fs := fun t f hf ↦ (h t f hf).trans hn

/-- **A pass of the blocks loop** adds at most the block's `Prod` coordinates to a form. -/
theorem decomposeStep_prods {lay : LeafLayout} {zeta w : List E} {beta : E} {owners : List (Option (Nat × Nat))}
    {claims : List ColumnClaim} {acc : Array BusForm × List (Nat × Nat)} {bb : Block × Nat} {n : Nat}
    (h : FormsProdsLe n acc.1) :
    FormsProdsLe (n + blockProds bb.1) (decomposeStep lay zeta w beta owners claims acc bb).1 := by
  unfold decomposeStep
  split
  · intro t f hf
    simp only [Array.getElem?_modify] at hf
    split at hf
    · obtain ⟨f0, h0, rfl⟩ := Option.map_eq_some_iff.mp hf
      rw [tableBlockForm_prods]
      have := h t f0 h0
      omega
    · exact (h t f hf).trans (Nat.le_add_right _ _)
  · exact h.mono (Nat.le_add_right _ _)

theorem foldl_decomposeStep_prods {lay : LeafLayout} {zeta w : List E} {beta : E}
    {owners : List (Option (Nat × Nat))} {claims : List ColumnClaim} :
    ∀ (l : List (Block × Nat)) (acc : Array BusForm × List (Nat × Nat)) (n : Nat), FormsProdsLe n acc.1 →
      FormsProdsLe (n + (l.map fun bb ↦ blockProds bb.1).sum)
        (l.foldl (decomposeStep lay zeta w beta owners claims) acc).1
  | [], _, n, h => by simpa using h
  | bb :: l, acc, n, h => by
    rw [List.foldl_cons, List.map_cons, List.sum_cons, ← Nat.add_assoc]
    exact foldl_decomposeStep_prods l _ _ (decomposeStep_prods h)

/-- **A side's forms**, from forms of at most `n` products, hold at most `n` more than its blocks' `Prod`
coordinates. -/
theorem decomposeProve_prods {blocks : List Block} {lay : LeafLayout} {cols : Array (Array K)} {zeta w : List E}
    {beta : E} {owners : List (Option (Nat × Nat))} {forms : Array BusForm} {claims : List ColumnClaim}
    {r : Array BusForm × List ColumnClaim} {n : Nat} (hf : FormsProdsLe n forms)
    (h : ScriptReach (decomposeProve blocks lay cols zeta w beta owners forms claims) r) :
    FormsProdsLe (n + blocksProds blocks) r.1 := by
  obtain ⟨c, -, hr⟩ := scriptReach_bind h
  rw [scriptReach_ret hr]
  have := foldl_decomposeStep_prods (lay := lay) (zeta := zeta) (w := w) (beta := beta) (owners := owners)
    (claims := claims) blocks.zipIdx (forms, []) n hf
  have e : (blocks.zipIdx.map fun bb ↦ blockProds bb.1) = blocks.map blockProds := by
    conv_rhs => rw [← List.zipIdx_map_fst 0 blocks]
    rw [List.map_map]
    rfl
  rw [e] at this
  exact this

/-- `BusForm::new`'s hold no products. -/
theorem forms0_prods (tables : List (Nat × Nat)) :
    FormsProdsLe 0 (tables.map fun t ↦ BusForm.new t.2).toArray := by
  intro t f hf
  rw [List.getElem?_toArray, List.getElem?_map] at hf
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hf
  exact Nat.le_refl _

/-- **`prove_balance`'s forms hold at most `N` products each**, when no side's blocks have more than `N` `Prod`
coordinates, whatever the challenges. -/
theorem proveBalance_prods_le {push pull count : List Block} {cols : Array (Array K)} {stackedBytecode : Array K}
    {owners : List (List (Option (Nat × Nat)))} {tables : List (Nat × Nat)}
    {buildLeaves : List E → E → Array E × Array E × Array E} {bus : BusProof} {N : Nat}
    (hpush : blocksProds push ≤ N) (hpull : blocksProds pull ≤ N) (hcount : blocksProds count ≤ N)
    (h : ScriptReach (proveBalance push pull count cols stackedBytecode owners tables buildLeaves) bus) :
    ∀ (s t : Nat) (f : BusForm), (bus.forms.getD s #[])[t]? = some f → f.prods.length ≤ N := by
  unfold proveBalance at h
  obtain ⟨w, -, h⟩ := scriptReach_bind h
  obtain ⟨beta, -, h⟩ := scriptReach_bind h
  obtain ⟨g, -, h⟩ := scriptReach_bind h
  unfold busDecompose at h
  obtain ⟨r0, h0, h⟩ := scriptReach_bind h
  obtain ⟨r1, h1, h⟩ := scriptReach_bind h
  obtain ⟨r2, h2, h⟩ := scriptReach_bind h
  obtain ⟨_, -, h⟩ := scriptReach_bind h
  obtain rfl := scriptReach_ret h
  have f0 := forms0_prods tables
  have q0 : FormsProdsLe N _ := (decomposeProve_prods f0 h0).mono (by have := hpush; omega)
  have q1 : FormsProdsLe N _ := (decomposeProve_prods f0 h1).mono (by have := hpull; omega)
  have q2 : FormsProdsLe N _ := (decomposeProve_prods f0 h2).mono (by have := hcount; omega)
  intro s t f hf
  match s, hf with
  | 0, hf => exact q0 t f hf
  | 1, hf => exact q1 t f hf
  | 2, hf => exact q2 t f hf
  | _ + 3, hf => simp at hf

end ProverAsm.Model.Bus.Balance

end
