module

public import ProverAsm.Bus.X64.Products.Shape

/-!
# `gkr::prove_products_with`: the jobs' premises at `Q`'s dispatches

The first messages' dispatches (`round_message`, `gkr.rs:899`) hand their jobs (`RmsJobSpec`,
`VMessageJobSpec`) premises about the trees' states and the `SplitEq`, which `Q`'s data gives:

- `ones_sorted`: tree `t`'s leaves' identity runs are sorted (`LeavesOf`);
- `q_identity`: the runs `coarsen(ones, layer)` stores and the scalar kernel's `coarsen(·, 1)` of
  them sorted (`sorted_identity`);
- `q_eqFits`: `SplitEq::new(point[1..])` over the round's variables fits the groups of the values
  (`splitEq_shape`), from three variables on, at most `8 · 2^vars` values;
- `q_loBits`: its low bits below `64` (the variables fewer than `64`);
- `q_pairs`: the full pairs' rows within the values, `8 · (n / 4 / 2) ≤ n`;
- `within_mono`: an object within the bytes a job reads (`Within`) within any larger set.
-/

namespace ProverAsm.Bus.X64.Products.Q

open ProverAsm.Model.Gkr ProverAsm.Statement.Bus

@[expose] public section

/-- **The leaves' identity runs are sorted**: `LeavesOf` states them sorted, disjoint, nonempty. -/
theorem ones_sorted {P : Array LeanVM.Parameters.E} {D : Nat} {l : LeafVecs} (h : LeavesOf P D l) :
    Sorted l.ones :=
  ⟨h.2.2.2.2.1, fun r hr => (h.2.2.2.2.2 r hr).1⟩

/-- **The trees' states' runs sorted**: `coarsen(ones, layer)` (the state's `ones`) and the scalar
kernel's `coarsen(·, 1)` of it (its identity pairs). -/
theorem q_identity {P : Array LeanVM.Parameters.E} {D : Nat} {l : LeafVecs} (h : LeavesOf P D l) (layer : Nat) :
    Sorted (coarsen l.ones layer) ∧ Sorted (coarsen (coarsen l.ones layer) 1) :=
  sorted_identity (ones_sorted h) layer 1

/-- **`SplitEq::new` fits a layer's groups**: over `3 ≤ |vars| < 67` variables, at most
`8 · 2^|vars|` values (`64` values a group). -/
theorem q_eqFits {vars : List LeanVM.Parameters.E} (h3 : 3 ≤ vars.length) (h67 : vars.length < 67)
    {n : Nat} (hn : n ≤ 8 * 2 ^ vars.length) : EqFits (SplitEq.new vars) ((n + 63) / 64) := by
  refine splitEq_shape h3 h67 ?_
  have e : 2 ^ vars.length = 8 * 2 ^ (vars.length - 3) := by
    rw [show 8 = 2 ^ 3 from rfl, ← Nat.pow_add]; congr 1; omega
  rw [e] at hn ⊢
  generalize 2 ^ (vars.length - 3) = q at hn ⊢
  omega

/-- **`SplitEq::new`'s low bits below `64`**, over fewer than `64` variables. -/
theorem q_loBits {vars : List LeanVM.Parameters.E} (h : vars.length < 64) : (SplitEq.new vars).loBits < 64 :=
  Nat.lt_of_le_of_lt (SplitEq.loBits_le vars) h

/-- **The full pairs' rows within the values**: `n / 4` rows, `n / 4 / 2` full pairs of eight
values. -/
theorem q_pairs (n : Nat) : 8 * (n / 4 / 2) ≤ n := by omega

/-- An object within the bytes `inp` within any larger set. -/
theorem within_mono {inp inp' : BitVec 64 → Prop} (h : ∀ p, inp p → inp' p) {a : BitVec 64} {n : Nat}
    (hw : Within inp a n) : Within inp' a n := fun i hi => h _ (hw i hi)

end

end ProverAsm.Bus.X64.Products.Q
