module

public import ProverAsm.Bus.X64.LayoutOf.Tail.End.Callees
public import ProverAsm.Bus.X64.LayoutOf.Tail.End.Null
public import ProverAsm.Contract.Prove.LayoutStage
import ProverAsm.Heavy
public meta import ProverAsm.Runtime.X64.CommitStage

/-!
# `layout_of` with the cause of each stop

`layoutOf_named`: `layout_of` meets `LayoutOfNamed`. The code's own allocations have the contracts `MallocAt` and `CallocAt`, a null answer in
the stops; `null_run` takes the run from there to the exit. Each callee's contract is tied to its call in the run (`tie`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.End

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.Callees ProverAsm.Statement
open ProverAsm.Bus.X64.LayoutOf.Body (ownMallocs ownCallocs MallocAt CallocAt)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Witness.LayoutLayoutOf

section

variable [Host] {k : Nat} {s0 : MachineState}

/-- The stops of the proof: a named one, a null answer of an own call, or a state that the run from `s0` does not reach. -/
def Ends (k : Nat) (s0 st : MachineState) : Prop :=
  (StageStop (layoutStage k) s0 st ∨
    ∃ l i c, (l = "malloc" ∧ i ∈ ownMallocs ∨ l = "calloc" ∧ i ∈ ownCallocs) ∧ Reaches s0 c ∧ NullBack k l i c st) ∨ ¬ Reaches s0 st

/-- The functions that `layout_of` calls and that may stop. -/
def subs : List Label := (((callsIn code 0 code.length).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).dedup

/-- The callees of `CalL` that may stop, by the names of their contracts. -/
def calls : List Label :=
  [extLabel, RawVec.coreReserveSym, Fn.Off.offLabel, dropPairsLabel, Body.blockGrowOneSym, Bytecode.blockLabel,
    LayoutTables.tablesLabel, fromLabel, dropTableLabel, X64.ReserveVerifier.reserveSym,
    StackOffsets.stackOffsetsLabel, sortLabel, dropMapLabel, dropTablesLabel]

omit [Host] in
theorem calls_mem : ∀ l ∈ calls, l ∈ (callsIn code 0 code.length).filterMap (·.2) := by heavy_decide

omit [Host] in
theorem calls_free : ∀ l ∈ calls, l ∉ stopEntries ∧ '@' ∉ l.toList := by heavy_decide

omit [Host] in
theorem calls_subs (l : Label) (h : l ∈ calls) : l ∈ subs :=
  List.mem_dedup.mpr (List.mem_filter.mpr ⟨calls_mem l h, decide_eq_true (calls_free l h)⟩)

/-- **A callee's stops, tied to its call.** -/
theorem tie {l : Label} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (i : Nat) (hl : calls[i]? = some l)
    (h : Body.SpecTo AllocAbort (Kraken.label! l) P Q) : Body.SpecTo (Ends k s0) (Kraken.label! l) P Q := fun m hm ↦ by
  by_cases hr : Reaches s0 ⟨m, Kraken.label! l⟩
  · exact (eventually_reaches (h m hm)).mono fun st ⟨h1, h2⟩ ↦ h1.imp_right fun h3 ↦
      .inl (.inl (.sub (d := SubSite.place l AllocAbort) (stageOf_sub (calls_subs l (List.mem_of_getElem? hl))) hr rfl ⟨h2, h3⟩))
  · exact .done _ (.inr (.inr hr))

omit [Host] in
/-- The own calls are allocations of the stage. -/
theorem own_sites : (∀ i ∈ ownMallocs, 0 < i ∧ (i - 1, "malloc@GOTPCREL") ∈ (callsIn code 0 code.length).map fun c ↦ (c.1, c.2.getD "")) ∧
    ∀ i ∈ ownCallocs, 0 < i ∧ (i - 1, "calloc@GOTPCREL") ∈ (callsIn code 0 code.length).map fun c ↦ (c.1, c.2.getD "") := by
  heavy_decide

/-- **A null answer, then the exit, is a named stop.** -/
theorem named_null {l : Label} {i : Nat} {c r st : MachineState} (hl : l = "malloc" ∧ i ∈ ownMallocs ∨ l = "calloc" ∧ i ∈ ownCallocs)
    (hc : Reaches s0 c) (h : NullBack k l i c r) (hr : Reaches r st) (hs : AllocStop st) : StageStop (layoutStage k) s0 st := by
  have ha : AnsweredVia s0 l (Host.addrOf (k + i)) (· = 0) (fun _ _ ↦ True) st :=
    ⟨c, r, ⟨hc, h.entry, h.ret⟩, h.run, h.pc, h.rsp, h.null, trivial, hr⟩
  rcases hl with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
  · obtain ⟨h0, hm⟩ := own_sites.1 i hi
    have hm := stageOf_lib (k := k) (f := "malloc") (fails := (· = 0)) rfl hm
    rw [Nat.sub_add_cancel h0] at hm
    exact .lib hm (hs.1.elim (fun h ↦ .inr ⟨h, hs.2⟩) fun h ↦ .inl ⟨h.1, h.2, hs.2⟩) ha
  · obtain ⟨h0, hm⟩ := own_sites.2 i hi
    have hm := stageOf_lib (k := k) (f := "calloc") (fails := (· = 0)) rfl hm
    rw [Nat.sub_add_cancel h0] at hm
    exact .lib hm (hs.1.elim (fun h ↦ .inr ⟨h, hs.2⟩) fun h ↦ .inl ⟨h.1, h.2, hs.2⟩) ha

/-- **The callees' contracts, their stops tied to their calls.** -/
theorem calL_ends {rt : Runtime} {Sc : Nat} (C : CalL AllocAbort rt Sc) : CalL (Ends k s0) rt Sc :=
    { ext := fun a b c d e f g h i ↦ tie 0 rfl (C.ext a b c d e f g h i)
      cc := C.cc
      res := fun a b ↦ tie 1 rfl (C.res a b)
      offs := fun a b c d ↦ tie 2 rfl (C.offs a b c d)
      dropP := fun a ↦ tie 3 rfl (C.dropP a)
      free := C.free
      grow := fun a b c ↦ tie 4 rfl (C.grow a b c)
      bc := fun a b c ↦ tie 5 rfl (C.bc a b c)
      tab := fun a ↦ tie 6 rfl (C.tab a)
      from_ := fun a b c ↦ tie 7 rfl (C.from_ a b c)
      dropT := fun a b c ↦ tie 8 rfl (C.dropT a b c)
      resV := fun a b ↦ tie 9 rfl (C.resV a b)
      stk := fun a b ↦ tie 10 rfl (C.stk a b)
      sort := fun a b ↦ tie 11 rfl (C.sort a b)
      cpy := C.cpy
      mov := C.mov
      dropM := fun a b c d ↦ tie 12 rfl (C.dropM a b c d)
      dropTs := fun a b ↦ tie 13 rfl (C.dropTs a b) }

/-- A call of an allocation that the run does not reach is a stop of the proof, and so is the null answer of one that it reaches. -/
theorem ends_null {l : Label} {Own : List Nat} (ho : ∀ i ∈ Own, l = "malloc" ∧ i ∈ ownMallocs ∨ l = "calloc" ∧ i ∈ ownCallocs)
    (m : MachineData) : Ends k s0 ⟨m, Kraken.label! l⟩ ∨ ∀ i ∈ Own, ∀ st, NullBack k l i ⟨m, Kraken.label! l⟩ st → Ends k s0 st := by
  by_cases hr : Reaches s0 ⟨m, Kraken.label! l⟩
  · exact .inr fun i hi st h ↦ .inl (.inr ⟨l, i, _, ho i hi, hr, h⟩)
  · exact .inl (.inr hr)

/-- **From the stops of the proof to the named ones**: a null answer goes on to its exit. -/
theorem named_run (hp : Placed code k) {R : MachineState → Prop} (h : Eventually (step1 Host.exe) (fun st ↦ R st ∨ Ends k s0 st) s0) :
    Eventually (step1 Host.exe) (fun st ↦ R st ∨ StageStop (layoutStage k) s0 st) s0 := by
  refine (eventually_reaches h).bind fun st ⟨h, hr⟩ ↦ ?_
  rcases h with h | (h | ⟨l, i, c, hl, hc, h⟩) | h
  · exact .done _ (.inl h)
  · exact .done _ (.inr h)
  · have hi : i ∈ ownMallocs ++ ownCallocs := List.mem_append.mpr (hl.imp And.right And.right)
    exact (eventually_reaches (null_run hp hi h)).mono fun _ ⟨hs, hr'⟩ ↦ .inr (named_null hl hc h hr' hs)
  · exact absurd hr h

end

public section

variable [Host] {rt : Runtime} {S Sr Sc : Nat}

/-- **`layout_of` meets `LayoutOfNamed`** for `S` bytes of stack: 912 for its frame, and what its callees take. Open: `tables()`. -/
theorem layoutOf_named_of {k : Nat} (hp : Placed code k) (P : PlacedL) (hmal : MallocSpec rt Sr) (hcal : CallocSpec rt Sr)
    (hre : ReallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hmov : MemmoveSpec rt Sr)
    (htab : ∀ σ, Body.SpecTo AllocAbort (Kraken.label! ProverAsm.Bus.X64.LayoutTables.tablesLabel) (TablesImagePre rt Sc σ)
      (TablesImagePost rt Sc σ)) (h1 : Sr + 22128 ≤ Sc) (h2 : 23408 ≤ Sc) (hS : Sc + 912 ≤ S) : LayoutOfNamed k rt S := by
  intro σ lb lm rows m hpre
  have C := calL P hmal hcal hre hfree hcpy hmov (fun _ h ↦ h) htab h1 h2
  exact named_run hp (layoutOf_format hp hS (mallocAt_of (hmal.up (by omega)) (ends_null fun _ hi ↦ .inl ⟨rfl, hi⟩))
    (callocAt_of (hcal.up (by omega)) (ends_null fun _ hi ↦ .inr ⟨rfl, hi⟩)) (calL_ends C) σ lb lm rows m hpre)

end

#guard_axioms layoutOf_named_of

end ProverAsm.Bus.X64.LayoutOf.Tail.End
