module

public import Bridge.Elf.ElfWitness
public import Bridge.ProverAsm.StatementX64.Rodata
public import Bridge.ProverAsm.Statement.Bus.X64
public import Bridge.ProverAsm.Statement.TranscriptTier.Grind

/-!
# The contracts' vtables in the relocated tables

The contracts state each vtable they read by its label and the function a slot holds (`VtablesAt`,
`TableVtablesAt`, `ClaimOnceVtableAt`), and each jump table by its entries (`RelroRel32`, the
`.rel32` words of `proverRelro`). `proverRelro` (generated from the pinned assembly, its bytes
and words checked against the linked ELF by `check-linked-elf-prover-x64`) holds those words: for each
stated `(vtable, function)`, the table of `proverRelro` labelled `vtable` has a word naming the
function at the slot's offset (`RelroWord`). The kernel decides it list by list (`relroCheck`), comparing
labels by their numbers (`labelKey`), not by `String` equality. The one jump table's entry is found by
`relro_rel32`, which walks `proverRelro` and compares labels by definitional equality of their literals.
-/

namespace ProverAsm.Relro

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Statement ProverAsm.Statement.X64

public section

/-- The symbol of the 8-byte word at byte offset `off` of a relocated table's items, if a word starts
there. -/
def wordAt : List RelroItem → Nat → Option Label
  | [], _ => none
  | .sym s :: rest, off => if off = 0 then some s else if off < 8 then none else wordAt rest (off - 8)
  | .rel32 _ :: rest, off => if off < 4 then none else wordAt rest (off - 4)
  | .bytes bs :: rest, off => if off < bs.length then none else wordAt rest (off - bs.length)

/-- The label of the 4-byte relative word at byte offset `off` of a relocated table's items (`.rel32`,
the label's address minus the table's), if one starts there. -/
def rel32At : List RelroItem → Nat → Option Label
  | [], _ => none
  | .rel32 s :: rest, off => if off = 0 then some s else if off < 4 then none else rel32At rest (off - 4)
  | .sym _ :: rest, off => if off < 8 then none else rel32At rest (off - 8)
  | .bytes bs :: rest, off => if off < bs.length then none else rel32At rest (off - bs.length)

/-- A table of `ts` labelled `l` has, at byte offset `off`, a word naming `s`. -/
def RelroWordIn (ts : List (Label × List RelroItem)) (l s : Label) (off : Nat) : Prop :=
  ∃ t ∈ ts, t.1 = l ∧ wordAt t.2 off = some s

/-- The table of `proverRelro` labelled `l` has, at byte offset `off`, a word naming `s`. -/
abbrev RelroWord (l s : Label) (off : Nat) : Prop := RelroWordIn proverRelro l s off

/-- A table of `ts` labelled `l` has, at byte offset `off`, a 4-byte relative word naming `s`. -/
def RelroRel32In (ts : List (Label × List RelroItem)) (l s : Label) (off : Nat) : Prop :=
  ∃ t ∈ ts, t.1 = l ∧ rel32At t.2 off = some s

/-- The table of `proverRelro` labelled `l` (a jump table) has, at byte offset `off`, a 4-byte word
of `s`'s address minus the table's (`X64ElfLayout.structuralOk_rel32_code`). -/
abbrev RelroRel32 (l s : Label) (off : Nat) : Prop := RelroRel32In proverRelro l s off

theorem RelroRel32In.tail {t : Label × List RelroItem} {ts : List (Label × List RelroItem)} {l s : Label}
    {off : Nat} (h : RelroRel32In ts l s off) : RelroRel32In (t :: ts) l s off := by
  obtain ⟨u, hu, h⟩ := h
  exact ⟨u, List.mem_cons_of_mem _ hu, h⟩

/-- Whether a table of `ts` whose label's number is `l` has, at byte offset `off`, a word naming the label of
number `s`. -/
def relroCheck (l s off : Nat) : List (Label × List RelroItem) → Bool
  | [] => false
  | t :: ts => (labelKey t.1 == l && (wordAt t.2 off).map labelKey == some s) || relroCheck l s off ts

theorem relroWordIn_of_check {l s : Label} {off : Nat} : ∀ {ts : List (Label × List RelroItem)},
    relroCheck (labelKey l) (labelKey s) off ts = true → RelroWordIn ts l s off
  | [], h => absurd h Bool.false_ne_true
  | t :: ts, h => by
    simp only [relroCheck, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.1 h2
      exact ⟨t, List.mem_cons_self, labelKey_inj h1, hu.trans (congrArg some (labelKey_inj he))⟩
    · obtain ⟨u, hu, hw⟩ := relroWordIn_of_check h
      exact ⟨u, List.mem_cons_of_mem _ hu, hw⟩

/-- Whether `proverRelro` has, at the `call` slot of each vtable of `vs`, a word naming its function. -/
def callSlotsOk (vs : List (Label × Label)) : Bool :=
  vs.all fun v ↦ relroCheck (labelKey v.1) (labelKey v.2) Runtime.vtableCall proverRelro

/-- The `call` slot of each vtable of `vs`, by the check. -/
theorem relroWords_of_check {vs : List (Label × Label)} (h : callSlotsOk vs = true) :
    ∀ v ∈ vs, RelroWord v.1 v.2 Runtime.vtableCall :=
  fun v hv ↦ relroWordIn_of_check (List.all_eq_true.1 h v hv)

/-- Proves `RelroRel32 l s off` for literal `l`, `s` and `off`: the first table of `proverRelro` whose
label and relative word match. -/
macro "relro_rel32" : tactic => `(tactic| (
  unfold RelroRel32
  repeat (first | exact ⟨_, List.mem_cons_self .., rfl, rfl⟩ | refine RelroRel32In.tail ?_)))

/-! One kernel check per list, each its own declaration: each walks all of `proverRelro`. -/

private theorem transform_check : callSlotsOk Commit.X64.transformVtables = true := by decide +kernel

private theorem rows_check : callSlotsOk Commit.X64.rowsVtables = true := by decide +kernel

private theorem fillEq_check : callSlotsOk Commit.X64.fillEqVtables = true := by decide +kernel

private theorem mleEval_check : callSlotsOk Commit.X64.mleEvalVtables = true := by decide +kernel

private theorem commit_check : callSlotsOk Commit.X64.commitVtables = true := by decide +kernel

private theorem gkr_check : callSlotsOk Bus.X64.gkrVtables = true := by decide +kernel

private theorem busTable_check : callSlotsOk Bus.X64.tableVtables = true := by decide +kernel

private theorem balance_check : callSlotsOk Bus.X64.balanceVtables = true := by decide +kernel

private theorem whir_check : callSlotsOk Whir.X64.whirVtables = true := by decide +kernel

private theorem open_check : callSlotsOk Whir.X64.openVtables = true := by decide +kernel

private theorem grind_check : callSlotsOk TranscriptTier.grindVtables = true := by decide +kernel

private theorem buildJob_check : callSlotsOk Build.X64.buildJobVtables = true := by decide +kernel

private theorem tableFill_check : callSlotsOk Build.X64.tableFillVtables = true := by decide +kernel

/-- The vtables of `VtablesAt`, each list's `call` slot. -/
theorem vtables_relro :
    ∀ v ∈ Commit.X64.transformVtables ++ Commit.X64.rowsVtables ++ Commit.X64.fillEqVtables ++
      Commit.X64.mleEvalVtables ++ Commit.X64.commitVtables ++ Bus.X64.gkrVtables ++ Bus.X64.tableVtables ++
      Bus.X64.balanceVtables ++ Whir.X64.whirVtables ++ Whir.X64.openVtables ++ TranscriptTier.grindVtables ++
      Build.X64.buildJobVtables ++ Build.X64.tableFillVtables,
      RelroWord v.1 v.2 Runtime.vtableCall := by
  simp only [List.forall_mem_append]
  and_intros
  · exact relroWords_of_check transform_check
  · exact relroWords_of_check rows_check
  · exact relroWords_of_check fillEq_check
  · exact relroWords_of_check mleEval_check
  · exact relroWords_of_check commit_check
  · exact relroWords_of_check gkr_check
  · exact relroWords_of_check busTable_check
  · exact relroWords_of_check balance_check
  · exact relroWords_of_check whir_check
  · exact relroWords_of_check open_check
  · exact relroWords_of_check grind_check
  · exact relroWords_of_check buildJob_check
  · exact relroWords_of_check tableFill_check

/-- The `dyn Table` vtables of `TableVtablesAt`, at their three slots. -/
theorem tableVtables_relro : ∀ v ∈ Build.X64.tableVtables,
    RelroWord v.vtable v.nCommitted Build.X64.tableNCommitted ∧
      RelroWord v.vtable v.padding Build.X64.tablePadding ∧ RelroWord v.vtable v.fill Build.X64.tableFill := by
  have h : Build.X64.tableVtables.all (fun v ↦
      relroCheck (labelKey v.vtable) (labelKey v.nCommitted) Build.X64.tableNCommitted proverRelro &&
        (relroCheck (labelKey v.vtable) (labelKey v.padding) Build.X64.tablePadding proverRelro &&
          relroCheck (labelKey v.vtable) (labelKey v.fill) Build.X64.tableFill proverRelro)) = true := by
    decide +kernel
  intro v hv
  have hv' := List.all_eq_true.1 h v hv
  simp only [Bool.and_eq_true] at hv'
  exact ⟨relroWordIn_of_check hv'.1, relroWordIn_of_check hv'.2.1, relroWordIn_of_check hv'.2.2⟩

/-- The jump table of `leanvm_prover_prove`'s dispatch on `cpu::prove`'s error (`Shim.jumpTableLabel`,
`.LJTI32_0`), its first entry: a relative word of its block. -/
theorem proveJumpTable_relro : RelroRel32 ".LJTI32_0" ".LLeanvmProverProve_26" 0 := by
  relro_rel32

/-- The `call_mut` slot of `ClaimOnceVtableAt`. -/
theorem claimOnce_relro :
    RelroWord Commit.X64.claimOnceVtableLabel Commit.X64.claimOnceClosureLabel Commit.X64.vtableCallMut :=
  relroWordIn_of_check (by decide +kernel)

end

end ProverAsm.Relro
