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
- `within_mono`: an object within the bytes a job reads (`Within`) within any larger set;
- `q_rmsJob`, `q_vmJob`: the jobs' contracts at `Q`'s dispatches (`round_message_scalar`'s over the
  full pairs `n / 8`, `vertical::message`'s), their premises discharged by the above.
-/

namespace ProverAsm.Bus.X64.Products.Q

open ProverAsm.Model.Gkr ProverAsm.Statement.Bus ProverAsm.Runtime
open ProverAsm.Contract.Bus.Callees (LaneReps)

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

/-- **`round_message_scalar`'s job at `Q`'s scalar dispatch** (`RmsJobSpec`): tree `l`'s state's
runs `coarsen(ones, layer)`, the kernel's identity pairs `coarsen(·, 1)` of them (`q_identity`), the
`SplitEq` over fewer than `64` variables (`q_loBits`), the full pairs `n / 8` of the `n` values
(`q_pairs`, the code's `n >> 3`). -/
theorem q_rmsJob [Host] {rt : Runtime} {S dtp : Nat} {cell : BitVec 64} (hj : RmsJobSpec rt S dtp cell)
    {P : Array LeanVM.Parameters.E} {D : Nat} {l : LeafVecs} (hl : LeavesOf P D l) (layer : Nat)
    {vars : List LeanVM.Parameters.E} (hv : vars.length < 64) {y : SlotView} {vt : BitVec 64} {R : Nat}
    {values : Array LeanVM.Parameters.E} {inputs : BitVec 64 → Prop} (hs : y.stride = 128) (hk : y.k = 4)
    (hR0 : 0 < R) (hR : R ≤ 2 ^ 10) (hsz : 24 * values.size < 2 ^ 63) :
    SlotJobSpec rt S dtp cell 1 y vt ((values.size / 8 + R - 1) / R)
      (fun d ↦ RmsEnvAt inputs d y.env R (values.size / 8) (coarsen (coarsen l.ones layer) 1)
        (SplitEq.new vars) values) inputs
      (fun i ↦ List.ofFn (rmsWindow R (values.size / 8) (coarsen (coarsen l.ones layer) 1) (SplitEq.new vars)
        values i)) (fun _ d ↦ d) (fun _ ↦ False) :=
  hj y vt R (values.size / 8) _ _ values inputs hs hk (q_identity hl layer).2 (q_loBits hv)
    (by have := q_pairs values.size; omega) hR0 hR hsz

/-- **`vertical::message`'s job at `Q`'s dispatch** (`VMessageJobSpec`): tree `l`'s state's runs
`coarsen(ones, layer)` sorted (`q_identity`), the `SplitEq` over `3 ≤ |vars| < 67` variables fitting
the values' groups (`q_eqFits`). -/
theorem q_vmJob [Host] {Rp : LaneReps} {rt : Runtime} {S dtp : Nat} {cell : BitVec 64}
    (hj : VMessageJobSpec Rp rt S dtp cell) {P : Array LeanVM.Parameters.E} {D : Nat} {l : LeafVecs}
    (hl : LeavesOf P D l) (layer : Nat) {vars : List LeanVM.Parameters.E} (h3 : 3 ≤ vars.length)
    (h67 : vars.length < 67) {y : SlotView} {vt : BitVec 64} {values : Array LeanVM.Parameters.E}
    {inputs : BitVec 64 → Prop} (hs : y.stride = 128) (hk : y.k = 4) (hsz : 24 * values.size < 2 ^ 63)
    (hn : values.size ≤ 8 * 2 ^ vars.length) :
    SlotJobSpec rt S dtp cell 3 y vt (((values.size + 63) / 64 + Vertical.TASK - 1) / Vertical.TASK)
      (fun d ↦ VMessageEnvAt Rp inputs d y.env values (coarsen l.ones layer) (SplitEq.new vars)) inputs
      (fun i ↦ List.ofFn (Vertical.messageTask values (coarsen l.ones layer) (SplitEq.new vars) i))
      (fun _ d ↦ d) (fun _ ↦ False) :=
  hj y vt values _ _ inputs hs hk hsz (q_eqFits h3 h67 hn) (q_identity hl layer).1

end

end ProverAsm.Bus.X64.Products.Q
