module

public import ProverAsm.Runtime.X64.LoadedStops
public import ProverAsm.Runtime.X64.FailStop
public import ProverAsm.Contract.Prove.Handoff.Defs
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Runtime.OnPath
import ProverAsm.Heavy

/-!
# The stop entries of a checked layout have different addresses, and a failed allocation is no other stop

The end theorems compare `pc` with a label's address. `stopsApart` (`LoadedStops.lean`) is one `Bool` on a layout. With `structuralOkExt` it gives `StopsInj`:

- **`stops_inj_of_layout`**: all stop entries but `_Unwind_Resume` have different addresses, if the layout has the C library's `abort`. These two are the libraries' (`importedStops`), and a layout may be without them. `stops_injAll_of_layout`: all 42, if it has both.
  `resume_apart`, `handleError_apart` and `stop_ne` are the premises of `allocAbort_not_resume`, `joinStop_least` and `other_entry`;
- **`AllocExact`**, `allocAbort_exact`, `allocationStop_exact`, `failStop_exact`: a state that the ends call a failed allocation is at such an entry, at the address of no other but perhaps `_Unwind_Resume`, and is no capacity overflow. So it is at no panic's entry. `AllocExact.all`: nor at `_Unwind_Resume`;
- **`exact_on_path`**: the same for each state of the list that an end theorem gives, a witness path and not a given execution.

**`alias_refused`**: `structuralOkExt` alone does not give this. It accepts a layout with all stop entries and two of them at one address; `stopsApart` refuses this layout. No theorem here says that `proverFileOk` does not give it. By reading, the
inspected clauses of the check on the file do not.

**Not said:** that a file passes `stopsApart`; why a run came to the entry.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime
open ProverAsm.Statement
open ProverAsm.Contract.Prove.Handoff (AllocationStop)
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

/-- **41 of the 42 stop entries have different addresses**: all but `_Unwind_Resume`, which is a library's. -/
def StopsInj [Kraken.Labels] : Prop := ∀ s ∈ stopEntries, s ≠ "_Unwind_Resume" → ∀ l ∈ stopEntries, l ≠ "_Unwind_Resume" → Kraken.label! l = Kraken.label! s → l = s

/-- **All 42 stop entries have different addresses.** -/
def StopsInjAll [Kraken.Labels] : Prop := ∀ s ∈ stopEntries, ∀ l ∈ stopEntries, Kraken.label! l = Kraken.label! s → l = s

/-- **A failed allocation's entry, by its address**: one of the three entries that say only this, or `raw_vec::handle_error` with the size's error in RDI (`0` there is a capacity overflow); and the address of no other
stop entry but `_Unwind_Resume`, such as `capacity_overflow`, `resume_unwind`, a panic's or the C library's `abort`. `AllocExact.all` has `_Unwind_Resume` too. -/
structure AllocExact [Host] (st : MachineState) : Prop where
  entry : (∃ l ∈ allocFailureEntries, l ≠ rawVecHandleErrorLabel ∧ st.pc = Kraken.label! l) ∨ st.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg st.data .rdi ≠ 0
  overflow : ¬ (st.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg st.data .rdi = 0)
  others : ∀ l ∈ stopEntries, l ∉ allocFailureEntries → l ≠ "_Unwind_Resume" → st.pc ≠ Kraken.label! l

end

public section

section
variable [Host] {st : MachineState}

omit [Host] in
private theorem alloc_stops : ∀ l ∈ allocFailureEntries, l ∈ stopEntries ∧ l ≠ "_Unwind_Resume" := by decide +kernel
omit [Host] in
private theorem raw_alloc : rawVecHandleErrorLabel ∈ allocFailureEntries := by decide +kernel
omit [Host] in
private theorem raw_not_abort : ∀ l ∈ abortEntries, (l ∈ stopEntries ∧ l ≠ "_Unwind_Resume") ∧ l ≠ rawVecHandleErrorLabel := by decide +kernel

/-- From the one form that all three stops have. -/
theorem allocationStop_exact (hi : StopsInj) (h : AllocationStop st) : AllocExact st := by
  obtain ⟨⟨l, hl, e⟩, -, h0⟩ := h
  refine ⟨?_, fun ⟨e', h'⟩ ↦ h0 e' h', fun s hs hn hs' e' ↦ hn ?_⟩
  · by_cases hr : l = rawVecHandleErrorLabel
    · subst hr
      exact .inr ⟨e, h0 e⟩
    · exact .inl ⟨l, hl, hr, e⟩
  · rw [hi l (alloc_stops l hl).1 (alloc_stops l hl).2 s hs hs' (e'.symm.trans e)]
    exact hl

/-- `raw_vec::handle_error` with an error of the size. -/
theorem failStop_exact (hi : StopsInj) (h : ProverAsm.Runtime.FailStop st) : AllocExact st :=
  allocationStop_exact hi ⟨⟨_, raw_alloc, h.1⟩, fun _ ↦ h.2⟩

/-- **`AllocAbort` is no overflow's entry and no panic's.** -/
theorem allocAbort_exact (hi : StopsInj) (h : AllocAbort st) : AllocExact st :=
  allocationStop_exact hi ⟨h.1, h.2.2, fun e ↦ h.2.1.elim (fun ⟨l, hl, e'⟩ ↦ absurd (hi l (raw_not_abort l hl).1.1 (raw_not_abort l hl).1.2 _ (alloc_stops _ raw_alloc).1 (alloc_stops _ raw_alloc).2 (e.symm.trans e')).symm (raw_not_abort l hl).2) (·.2)⟩

/-- **At no entry of the library either**, where all 42 have different addresses. -/
theorem AllocExact.all (h : AllocExact st) (hi : StopsInjAll) : ∀ l ∈ stopEntries, l ∉ allocFailureEntries → st.pc ≠ Kraken.label! l := by
  intro l hl hn e
  obtain ⟨a, ha, e'⟩ : ∃ a ∈ allocFailureEntries, st.pc = Kraken.label! a := h.entry.elim (fun ⟨a, ha, _, e⟩ ↦ ⟨a, ha, e⟩) fun h ↦ ⟨_, raw_alloc, h.1⟩
  exact hn (hi a (alloc_stops a ha).1 l hl (e.symm.trans e') ▸ ha)

end

/-- **Beside an end statement of a run**: each state of the list `l` that is a failed allocation is exactly that. `l` is the list that `Eventually` gives with the end: some path of steps to it. It is not one given execution, and not a maximal one. -/
theorem exact_on_path [Host] (hi : StopsInj) {a : MachineState} {E : List MachineState → Prop} (h : Eventually (step1 Host.exe) (fun st ↦ ∃ l, ProverX64V3Clmul.DispKit.Steps a l st ∧ E (a :: l)) a) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, ProverX64V3Clmul.DispKit.Steps a l st ∧ E (a :: l) ∧ ∀ q ∈ a :: l, AllocAbort q ∨ AllocationStop q ∨ ProverAsm.Runtime.FailStop q → AllocExact q) a :=
  h.mono fun _ ⟨l, h1, h2⟩ ↦ ⟨l, h1, h2, fun _ _ h ↦ h.elim (allocAbort_exact hi) fun h ↦ h.elim (allocationStop_exact hi) (failStop_exact hi)⟩

/-- **The addresses under one load base**: `base` added to both leaves different addresses different. This is for one part of a process, moved as a whole. It says nothing of two parts that are moved independently, such as the executable and a library. -/
theorem real_ne [Kraken.Labels] (hi : StopsInj) (base : BitVec 64) {s l : Kraken.Label} (hs : s ∈ stopEntries) (hs' : s ≠ "_Unwind_Resume") (hl : l ∈ stopEntries) (hl' : l ≠ "_Unwind_Resume") (h : l ≠ s) :
    (Kraken.label! l).toBitVec + base ≠ (Kraken.label! s).toBitVec + base := fun e ↦
  h (hi s hs hs' l hl hl' (Int64.toBitVec_inj.mp (by simpa using congrArg (· - base) e)))

section
variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

/-- **The stop entries of a checked layout but `_Unwind_Resume` have different addresses**, if the layout has the C library's `abort`. -/
theorem stops_inj_of_layout (hX : lay.structuralOkExt spec X = true) (h : stopsApart spec lay X = true) (ha : (layoutAddr spec lay X "abort").isSome) {Lb Rf tp} :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    StopsInj := by
  have some {s : Kraken.Label} (h1 : s ∈ stopEntries) (h2 : s ≠ "_Unwind_Resume") : (layoutAddr spec lay X s).isSome := by
    have h := List.all_eq_true.mp h s h1
    split at h
    · next a ha => rw [ha]; rfl
    · have h := List.contains_iff_mem.mp h
      simp only [importedStops, List.mem_cons, List.not_mem_nil, or_false] at h
      exact h.elim (fun e ↦ e ▸ ha) fun e ↦ absurd e h2
  exact fun s h1 h1' l h2 h2' e ↦ stop_unique hX h s h1 (some h1 h1') l (some h2 h2') e

/-- **All 42**, if the layout has the two that are the library's too. -/
theorem stops_injAll_of_layout (hX : lay.structuralOkExt spec X = true) (h : stopsApart spec lay X = true) (hs : ∀ s ∈ importedStops, (layoutAddr spec lay X s).isSome) {Lb Rf tp} :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    StopsInjAll := by
  have some {s : Kraken.Label} (h1 : s ∈ stopEntries) : (layoutAddr spec lay X s).isSome := by
    have h := List.all_eq_true.mp h s h1
    split at h
    · next a ha => rw [ha]; rfl
    · exact hs s (List.contains_iff_mem.mp h)
  exact fun s h1 l h2 e ↦ stop_unique hX h s h1 (some h1) l (some h2) e

end

end

/-! ## Control: only the shared address makes the check fail -/

/-- The label of a stop entry alone, at the address `a`. -/
private def bareSec (l : Kraken.Label) (a : Nat) : FlatSec Instr ConstExpr := ⟨a, [.label l], [1], 0⟩

/-- Each stop entry at an address of its own. -/
private def apartSecs : List (FlatSec Instr ConstExpr) := stopEntries.zipIdx.map fun e ↦ bareSec e.1 (4096 + 16 * e.2)

/-- The same, but `raw_vec::capacity_overflow` (entry 7) is at the address of `raw_vec::handle_error` (entry 8). -/
private def aliasSecs : List (FlatSec Instr ConstExpr) := stopEntries.zipIdx.map fun e ↦ bareSec e.1 (4096 + 16 * if e.2 = 7 then 8 else e.2)

/-- Each pool end at an address of its own. -/
private def endApartSecs : List (FlatSec Instr ConstExpr) := poolEnds.zipIdx.map fun e ↦ bareSec e.1 (4096 + 16 * e.2)

/-- The same, and another label, `pause`, at the address of the first pool end. -/
private def endAliasSecs : List (FlatSec Instr ConstExpr) := endApartSecs ++ [bareSec "pause" 4096]

public section

/-- **`endsApart` refuses a second label at the address of one of the three pool ends, and `structuralOkExt` does not.** `X` has each of `poolEnds` at an address of its own, and passes both; `Y` has `pause` too, at the address of the first, and
passes `structuralOkExt` only. -/
theorem ends_alias_refused : ∃ (spec : X64ElfSpec) (lay : X64ElfLayout) (X Y : List (FlatSec Instr ConstExpr)),
    (lay.structuralOkExt spec X = true ∧ endsApart spec lay X = true) ∧ (lay.structuralOkExt spec Y = true ∧ endsApart spec lay Y = false) :=
  ⟨⟨[], [], [], [], fun _ ↦ false⟩, ⟨[], [], [], []⟩, endApartSecs, endAliasSecs, by decide +kernel, by decide +kernel⟩

/-- Each of the topology setup's two functions at an address of its own, and `pause` at the first's. -/
private def topoAliasSecs : List (FlatSec Instr ConstExpr) := (topoStd.zipIdx.map fun e ↦ bareSec e.1 (4096 + 16 * e.2)) ++ [bareSec "pause" 4096]

/-- **`apartOf topoStd` refuses a second label at the address of one of the two functions of std at which `TOPOLOGY`'s setup can end.** `Y` has `pause` at the address of the first, passes `structuralOkExt`, and `apartOf` refuses it; without `pause` both hold. -/
theorem topo_alias_refused : ∃ (spec : X64ElfSpec) (lay : X64ElfLayout) (X Y : List (FlatSec Instr ConstExpr)),
    (lay.structuralOkExt spec X = true ∧ apartOf topoStd [] spec lay X = true) ∧ (lay.structuralOkExt spec Y = true ∧ apartOf topoStd [] spec lay Y = false) :=
  ⟨⟨[], [], [], [], fun _ ↦ false⟩, ⟨[], [], [], []⟩, topoAliasSecs.dropLast, topoAliasSecs, by decide +kernel, by decide +kernel⟩

/-- **`stopsApart` refuses two stop entries at one address, and `structuralOkExt` does not.** `X` has each stop entry at an address of its own, and passes both. `Y` has all of them too, each at `X`'s address but one entry `s`, which is at the address of
another entry `l`: it passes `structuralOkExt`, and `stopsApart` refuses it. This says nothing of `proverFileOk`. -/
theorem alias_refused : ∃ (spec : X64ElfSpec) (lay : X64ElfLayout) (X Y : List (FlatSec Instr ConstExpr)), ∃ s ∈ stopEntries, ∃ l ∈ stopEntries, s ≠ l ∧
    (lay.structuralOkExt spec X = true ∧ stopsApart spec lay X = true) ∧ (lay.structuralOkExt spec Y = true ∧ stopsApart spec lay Y = false) ∧
    (∀ e ∈ stopEntries, (layoutAddr spec lay X e).isSome ∧ (layoutAddr spec lay Y e).isSome ∧ (e ≠ s → layoutAddr spec lay Y e = layoutAddr spec lay X e)) ∧ layoutAddr spec lay Y s = layoutAddr spec lay Y l :=
  ⟨⟨[], [], [], [], fun _ ↦ false⟩, ⟨[], [], [], []⟩, apartSecs, aliasSecs, "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec17capacity_overflow", by decide +kernel, rawVecHandleErrorLabel, by decide +kernel, by decide +kernel⟩

end

end ProverAsm.Runtime.X64

#guard_axioms ProverAsm.Runtime.X64.stops_inj_of_layout
#guard_axioms ProverAsm.Runtime.X64.stops_injAll_of_layout
#guard_axioms ProverAsm.Runtime.X64.allocAbort_exact
#guard_axioms ProverAsm.Runtime.X64.AllocExact.all
#guard_axioms ProverAsm.Runtime.X64.exact_on_path
#guard_axioms ProverAsm.Runtime.X64.real_ne
#guard_axioms ProverAsm.Runtime.X64.alias_refused
#guard_axioms ProverAsm.Runtime.X64.ends_alias_refused
#guard_axioms ProverAsm.Runtime.X64.topo_alias_refused
