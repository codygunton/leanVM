module

public import ProverAsm.Model.Execute.GPow
public import ProverAsm.Model.Execute.Machine

/-!
# `heap_base::<Mem>`'s model facts

The model's `heapBase` (`Model.Execute.Model`) on a `Mem` over `GPow`: on a word in `K` its result
is `GPow::log`'s, the table after it `heapG`'s (`heapModelFacts`); an `Ok` keeps the `Mem` but its
table (`heapBase_ok`).

The kernel unfolds `GPow.log` when it has to equate two different matchers on its result (one in a
definition, one in a statement), so the facts go through one matcher, `okOr`, and are proved for any
table and any result (`gLogOr_okOr`, `heapBase_of_ok`), the logarithm a parameter of `gAfter`;
only `logBelow_maxCells` names `GPow`, by its definition. `heapBaseS_of_ok` and `heapBaseS_of_error`
are the same split for any machine (`heap_base::<Segment>`'s model): `inK`, then `gLogOrS`.
-/

namespace ProverX64V3Clmul.Execute.HeapBase

open ProverAsm.Model.Hints
open ProverAsm.Model.Execute (Mem Fault heapBase heapBaseS inK Machine GPowTable)

@[expose] public section

/-- The table after `heap_base` on the `in_k` result `e`, `L` the logarithm: `L`'s on a word in `K`,
else `g`. (`L` a parameter, so that no equation about it unfolds `GPow.log`.) -/
def gAfter (L : LeanVM.Parameters.K → Option Nat × GPow) (g : GPow) :
    Except Fault LeanVM.Parameters.K → GPow
  | .ok y => (L y).2
  | .error _ => g

/-- The `GPow` after `heap_base` on cell `c`: `GPow::log`'s on a word in `K`, else unchanged. -/
def heapG (mm : Mem GPow) (c : Nat) : GPow := gAfter mm.g.log mm.g (inK (mm.word c))

/-- `g_log_or`'s result from the logarithm's `r`: `Ok` of the exponent and the `Mem` with `r`'s table,
or the fault `f`. The one matcher on a logarithm's result that statements about `Mem` use. -/
def okOr {T : Type} (mm : Mem T) (r : Option Nat × T) (f : Fault) : Except Fault (Nat × Mem T) :=
  match r.1 with
  | some k => .ok (k, { mm with g := r.2 })
  | none => .error f

/-- **The model's `heap_base` on the `in_k` result**, stated for the main theorem: on a word `y` in
`K` the table is `GPow::log`'s and the result its exponent or `NotAGPower`; on a fault `f` the table
is unchanged and the result `f` (`heapModelFacts`). -/
def HeapModelFacts : Prop :=
  ∀ (mm : Mem GPow) (c : Nat),
    (∀ y, inK (mm.word c) = .ok y → heapG mm c = (mm.g.log y).2 ∧
      heapBase mm c = okOr mm (mm.g.log y) (.notAGPower y)) ∧
    ∀ f, inK (mm.word c) = .error f → heapG mm c = mm.g ∧ heapBase mm c = .error f

end

public section

/-! ## For any table and any machine -/

theorem gAfter_ok (L : LeanVM.Parameters.K → Option Nat × GPow) (g : GPow) (y : LeanVM.Parameters.K) :
    gAfter L g (.ok y) = (L y).2 := rfl

theorem gAfter_error (L : LeanVM.Parameters.K → Option Nat × GPow) (g : GPow) (f : Fault) :
    gAfter L g (.error f) = g := rfl

/-- **`g_log_or` on a `Mem`** is `okOr` of the table's logarithm, for any table: no check unfolds
a logarithm. -/
theorem gLogOr_okOr {T : Type} [GPowTable T] (m : Mem T) (x : LeanVM.Parameters.K) (b : Nat)
    (f : Fault) : m.gLogOr x b f = okOr m (GPowTable.logBelow m.g x b) f := by
  unfold Mem.gLogOr Mem.gLogBelow
  generalize GPowTable.logBelow m.g x b = q
  rcases q with ⟨_ | k, t⟩ <;> rfl

/-- **`heap_base` on a word in `K`**, for any table: `okOr` of its logarithm below `MAX_CELLS`. -/
theorem heapBase_of_ok {T : Type} [GPowTable T] {m : Mem T} {c : Nat} {y : LeanVM.Parameters.K}
    (hk : inK (m.word c) = .ok y) :
    heapBase m c = okOr m (GPowTable.logBelow m.g y ProverAsm.Model.Execute.maxCells)
      (.notAGPower y) := by
  unfold heapBase; rw [hk]; exact gLogOr_okOr m y _ _

/-- **`heap_base` on a word outside `K`**, for any table: `in_k`'s fault. -/
theorem heapBase_of_error {T : Type} [GPowTable T] {m : Mem T} {c : Nat} {f : Fault}
    (hk : inK (m.word c) = .error f) : heapBase m c = .error f := by
  unfold heapBase; rw [hk]; rfl

/-- **`heap_base` over any machine, on a word in `K`**: `gLogOrS` from the machine after the read. -/
theorem heapBaseS_of_ok {M : Type} [Machine M] {s : M} {c : Nat} {y : LeanVM.Parameters.K}
    (hk : inK (Machine.get s c).1 = .ok y) :
    heapBaseS c s = Machine.gLogOrS y ProverAsm.Model.Execute.maxCells (.notAGPower y)
      (Machine.get s c).2 := by
  unfold heapBaseS
  change (liftM (inK (Machine.get s c).1) >>= fun p ↦ Machine.gLogOrS p
    ProverAsm.Model.Execute.maxCells (.notAGPower p) : ProverAsm.Model.Execute.MachineM M _)
    (Machine.get s c).2 = _
  rw [hk]; rfl

/-- **`heap_base` over any machine, on a word outside `K`**: `in_k`'s fault. -/
theorem heapBaseS_of_error {M : Type} [Machine M] {s : M} {c : Nat} {f : Fault}
    (hk : inK (Machine.get s c).1 = .error f) : heapBaseS c s = .error f := by
  unfold heapBaseS
  change (liftM (inK (Machine.get s c).1) >>= fun p ↦ Machine.gLogOrS p
    ProverAsm.Model.Execute.maxCells (.notAGPower p) : ProverAsm.Model.Execute.MachineM M _)
    (Machine.get s c).2 = _
  rw [hk]; rfl

/-! ## On `GPow` -/

/-- `GPow::log` is the table's logarithm below the executor's `MAX_CELLS`. -/
theorem logBelow_maxCells (t : GPow) (y : LeanVM.Parameters.K) :
    GPowTable.logBelow t y ProverAsm.Model.Execute.maxCells = t.log y := rfl

/-- **The model's `heap_base` facts.** -/
theorem heapModelFacts : HeapModelFacts := fun mm c ↦
  ⟨fun y hk ↦ ⟨by unfold heapG; rw [hk, gAfter_ok],
      by rw [heapBase_of_ok hk, logBelow_maxCells]⟩,
    fun f hk ↦ ⟨by unfold heapG; rw [hk, gAfter_error], heapBase_of_error hk⟩⟩

/-- **`heap_base`'s `Ok` keeps the `Mem` but its `GPow`**, which is `heapG`'s. -/
theorem heapBase_ok {mm mm' : Mem GPow} {c k : Nat}
    (h : heapBase mm c = .ok (k, mm')) : mm' = { mm with g := heapG mm c } := by
  have hF := heapModelFacts
  rcases hk : inK (mm.word c) with f | y
  · rw [((hF mm c).2 f hk).2] at h
    cases h
  · obtain ⟨hg, hb⟩ := (hF mm c).1 y hk
    rw [hb] at h
    rw [hg]
    revert h
    generalize mm.g.log y = r
    rcases r with ⟨_ | k', g'⟩
    · intro h; cases h
    · intro h; cases h; rfl

theorem word_of_lt {mm : Mem GPow} {c : Nat} (hc : c < mm.used) : mm.word c = (mm.cells c).word := by
  unfold Mem.word Mem.covered; simp only [hc, ↓reduceIte]

theorem word_of_ge {mm : Mem GPow} {c : Nat} (hc : ¬ c < mm.used) : mm.word c = 0 := by
  unfold Mem.word Mem.covered; simp only [hc, ↓reduceIte]

/-- `GPow::log` on a key the index finds below `MAX_CELLS`: its exponent, the table unchanged. -/
theorem log_of_found {t : GPow} {y : LeanVM.Parameters.K} {kk : Nat} (hf : t.index.find y = some kk)
    (hlt : kk < 2 ^ 28) : t.log y = (some kk, t) := by
  show t.logBelow y maxCells = _
  unfold GPow.logBelow GPow.lookup
  rw [hf]
  show ((some kk).filter (fun j ↦ decide (j < maxCells)), t) = _
  rw [Option.filter_some, show decide (kk < maxCells) = true from decide_eq_true hlt]
  rfl

/-- `GPow::log` on a key the index finds at or past `MAX_CELLS`: none, the table unchanged. -/
theorem log_of_big {t : GPow} {y : LeanVM.Parameters.K} {kk : Nat} (hf : t.index.find y = some kk)
    (hge : ¬ kk < 2 ^ 28) : t.log y = (none, t) := by
  show t.logBelow y maxCells = _
  unfold GPow.logBelow GPow.lookup
  rw [hf]
  show ((some kk).filter (fun j ↦ decide (j < maxCells)), t) = _
  rw [Option.filter_some, show decide (kk < maxCells) = false from decide_eq_false hge]
  rfl

end

end ProverX64V3Clmul.Execute.HeapBase
