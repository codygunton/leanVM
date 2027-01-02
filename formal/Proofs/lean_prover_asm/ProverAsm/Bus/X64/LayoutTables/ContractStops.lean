module

public import ProverAsm.Bus.X64.LayoutTables.Contract
public import ProverAsm.Runtime.X64.AllocStop
public import Bridge.ProverAsm.Statement.RawVec
import ProverAsm.Heavy

/-!
# `tables` and its callees: contracts and steps for any set of stops

- `CallTo Stp`: a contract whose run returns or reaches a state of `Stp`. `SpecOrStop` is `CallTo AtStop`;
- `TakesAlloc Stp`: `Stp` has the entries of a failed allocation (`AllocStop`). `AtStop` and `AllocStop` do;
- `Wide Stp`: `Stp` has every stop entry. A bound on lengths is asked only of a set that is not `Wide`: with the bound
  the run does not take the code's branch for a capacity overflow, so `AllocStop` is enough;
- `ColTo`, `ProdTo`, `PairTo`, `FormsGrowTo`, `FormatTo`, `TablesTo`: `Contract.lean`'s contracts with the stops `Stp`.
  With `AtStop` each is the contract there (`ColTo.iff` and the others);
- `allocLeaf`: a leaf of a walk at `handle_alloc_error`, or at `handle_error` with a literal in RDI that is not `0`;
- `Stop.Ok.call_alloc`: such a leaf is a stop of `Stp`;
- `StopLeaf`: a leaf at a failed allocation's label, or at any stop entry for `Wide Stp` (`Stop.Ok.call_leaf`).

`AllocStop` speaks of addresses of labels. That no overflow's or panic's entry has the address of a failed allocation's
entry is not proved and not a premise here.
-/

namespace ProverAsm.Bus.X64.LayoutTables

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- **`Stp` has the entries of a failed allocation.** -/
class TakesAlloc [Host] (Stp : MachineState → Prop) : Prop where
  of_alloc : ∀ st, AllocStop st → Stp st

/-- **`Stp` has every stop entry.** -/
def Wide [Host] (Stp : MachineState → Prop) : Prop := ∀ st, AtStop st → Stp st

/-- `Wide Stp`, or fewer than `2 ^ 32` rows on each side. -/
abbrev Few [Host] (Stp : MachineState → Prop) (lP lL : Nat) : Prop := Wide Stp ∨ lP < 2 ^ 32 ∧ lL < 2 ^ 32

instance [Host] : TakesAlloc AllocStop := ⟨fun _ h ↦ h⟩

instance [Host] : TakesAlloc AtStop := ⟨fun _ h ↦ h.atStop⟩

theorem wide_atStop [Host] : Wide AtStop := fun _ h ↦ h

/-- **A leaf at a failed allocation's label**, by its label and RDI. -/
def allocLeaf (l : Label) (S : SState) : Bool :=
  l == handleAllocErrorLabel ||
    l == rawVecHandleErrorLabel && (S.reg .rdi == some (.lit 8) || S.reg .rdi == some (.lit 1))

/-- **A leaf that calls `l` is a stop of `Stp`**: a failed allocation's label, or any stop entry for `Wide Stp`. -/
abbrev StopLeaf [Host] (Stp : MachineState → Prop) (l : Label) (S : SState) : Prop :=
  allocLeaf l S = true ∨ Wide Stp ∧ l ∈ stopEntries

section
variable [Host]

/-- **A contract whose run returns or stops in `Stp`.** -/
def CallTo (Stp : MachineState → Prop) (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) :
    Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ Stp st) ⟨m, entry⟩

/-- `ColSpec` with the stops `Stp`. -/
def ColTo (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, CallTo Stp (Kraken.label! colLabel) (ColPre rt S σ) (ColPost rt S σ)

/-- `ProdSpec` with the stops `Stp`. -/
def ProdTo (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, CallTo Stp (Kraken.label! prodLabel) (ProdPre rt S σ) (ProdPost rt S σ)

/-- **`RawVec<Vec<Form>>::grow_one`'s contract with the stops `Stp`**, for `Wide Stp` or a capacity whose growth is a
valid layout. -/
def FormsGrowTo (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h, (Wide Stp ∨ 24 * max (2 * h.cap.toNat) 4 + 8 ≤ 2 ^ 63) → CallTo Stp (Kraken.label! formsGrowOneLabel)
    (ProverAsm.Statement.RawVec.GrowOnePreFor 24 rt S σ h) (ProverAsm.Statement.RawVec.GrowOnePostFor 24 8 rt S σ h)

/-- **`PairSpec` with the stops `Stp`**, for `Wide Stp` or fewer than `2 ^ 32` rows on each side: a list grows only when
it is full, so its capacity is then the number of its rows. -/
def PairTo (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ bP bL lP lL, Few Stp lP lL → CallTo Stp (Kraken.label! pairLabel)
    (PairPre rt S σ bP bL lP lL) (PairPost rt S σ bP bL lP lL)

/-- **`FormatSpecI` with the stops `Stp`**, for `Wide Stp` or a text of at most `2 ^ 60` bytes. -/
def FormatTo (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sh n, (Wide Stp ∨ (sh.result n).utf8ByteSize ≤ 2 ^ 60) → CallTo Stp (Kraken.label! formatInnerLabel)
    (FormatPreI rt S σ sh n) (FormatPostI rt S σ sh n)

/-- `TablesSpecI` with the stops `Stp`. -/
def TablesTo (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, CallTo Stp (Kraken.label! tablesLabel) (TablesPreI rt S σ) (TablesPostI rt S σ)

end

end

public section

theorem _root_.NativeRustcX64.Sym.Stop.Ok.call_alloc [Host] {Stp : MachineState → Prop} [TakesAlloc Stp] {env : Env}
    {k i : Nat} {st : MachineState} {l : Label} {S : SState} (hpc : Stop.Ok env k st (.call l i))
    (hm : Match env S st.data) (h : allocLeaf l S = true) (href : Host.refuses) : Stp st := by
  refine TakesAlloc.of_alloc st ⟨?_, href⟩
  simp only [allocLeaf, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with rfl | ⟨rfl, h | h⟩
  · exact .inl hpc.1
  all_goals
    refine .inr ⟨hpc.1, ?_⟩
    rw [show reg st.data .rdi = _ from hm.regs .rdi _ h]
    show BitVec.ofNat 64 _ ≠ 0
    decide

set_option hygiene false in
/-- The refusal in the null case of the facts `hq'`, where `hz'` says that the block is null: the case is found behind the facts before it. -/
syntax "null_dig" : tactic

set_option hygiene false in
macro_rules
  | `(tactic| null_dig) => `(tactic| first
    | exact (Or.resolve_right hq' fun h => h.1 hz').2.2
    | exact (Or.resolve_right hq' fun h => h.1 hz').2
    | exact (Or.resolve_right hq'.1 fun h => h.1 hz').2.2
    | exact (Or.resolve_right hq'.1 fun h => h.1 hz').2
    | (obtain ⟨_, hq'⟩ := hq'; null_dig))

set_option hygiene false in
/-- **The cause at a null block's stop**: ghost `$x` is `0` by the walk's test `$hc`, so the cut's facts `$hp` are their null case, which has the refusal. -/
macro "null_cause " x:term ", " hc:term ", " hp:term : term => `(by
  have hz' : $x = 0 := by
    have hz'' := ($hc).1
    first
      | simpa [SBool.eval, Sym.eval, eq64, and64] using hz''
      | (simp only [SBool.eval, Sym.eval, eq64, and64, decide_eq_true_eq, beq_iff_eq, BitVec.and_self] at hz''; exact hz'')
  have hq' := $hp
  null_dig)

theorem _root_.NativeRustcX64.Sym.Stop.Ok.call_leaf [Host] {Stp : MachineState → Prop} [TakesAlloc Stp] {env : Env}
    {k i : Nat} {st : MachineState} {l : Label} {S : SState} (hpc : Stop.Ok env k st (.call l i))
    (hm : Match env S st.data) (h : StopLeaf Stp l S) (href : Host.refuses) : Stp st :=
  h.elim (hpc.call_alloc hm · href) fun ⟨hw, hl⟩ => hw _ (hpc.call_stop fun _ h => ⟨_, hl, h⟩)

end

public section
variable [Host] {rt : Runtime} {S : Nat}

theorem ColTo.iff : ColTo AtStop rt S ↔ ColSpec rt S := Iff.rfl

theorem ProdTo.iff : ProdTo AtStop rt S ↔ ProdSpec rt S := Iff.rfl

theorem FormsGrowTo.iff : FormsGrowTo AtStop rt S ↔
    ProverAsm.Statement.RawVec.GrowOneSpecFor formsGrowOneLabel 24 8 rt S :=
  ⟨fun h σ hd ↦ h σ hd (.inl wide_atStop), fun h σ hd _ ↦ h σ hd⟩

theorem PairTo.iff : PairTo AtStop rt S ↔ PairSpec rt S :=
  ⟨fun h σ bP bL lP lL ↦ h σ bP bL lP lL (.inl wide_atStop), fun h σ bP bL lP lL _ ↦ h σ bP bL lP lL⟩

theorem FormatTo.iff : FormatTo AtStop rt S ↔ FormatSpecI rt S :=
  ⟨fun h σ sh n ↦ h σ sh n (.inl wide_atStop), fun h σ sh n _ ↦ h σ sh n⟩

theorem TablesTo.iff : TablesTo AtStop rt S ↔ TablesSpecI rt S := Iff.rfl

end

#guard_axioms NativeRustcX64.Sym.Stop.Ok.call_alloc
#guard_axioms NativeRustcX64.Sym.Stop.Ok.call_leaf

end ProverAsm.Bus.X64.LayoutTables
