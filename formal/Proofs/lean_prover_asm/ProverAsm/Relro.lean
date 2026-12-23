module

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
function at the slot's offset (`RelroWord`). Each case is found by `relro_word`, which walks
`proverRelro` and compares labels by definitional equality of their literals, not by `String`
equality in the kernel.
-/

namespace ProverAsm.Relro

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Statement ProverAsm.Statement.X64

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

theorem RelroWordIn.tail {t : Label × List RelroItem} {ts : List (Label × List RelroItem)} {l s : Label}
    {off : Nat} (h : RelroWordIn ts l s off) : RelroWordIn (t :: ts) l s off := by
  obtain ⟨u, hu, h⟩ := h
  exact ⟨u, List.mem_cons_of_mem _ hu, h⟩

/-- Proves `RelroWord l s off` for literal `l`, `s` and `off`: the first table of `proverRelro` whose
label and word match. -/
macro "relro_word" : tactic => `(tactic| (
  unfold RelroWord proverRelro
  repeat (first | exact ⟨_, List.mem_cons_self .., rfl, rfl⟩ | refine RelroWordIn.tail ?_)))

/-- Proves `RelroRel32 l s off` for literal `l`, `s` and `off`, as `relro_word` does. -/
macro "relro_rel32" : tactic => `(tactic| (
  unfold RelroRel32 proverRelro
  repeat (first | exact ⟨_, List.mem_cons_self .., rfl, rfl⟩ | refine RelroRel32In.tail ?_)))

/-- Proves `∀ v ∈ vs, RelroWord v.1 v.2 off` for a vtable list `vs` named by its definitions. -/
macro "relro_words" defs:ident* : tactic => `(tactic| (
  simp only [$[$defs:ident],*, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil,
    false_implies, implies_true, and_true]
  and_intros
  all_goals relro_word))

/-- The vtables of `VtablesAt`, each list's `call` slot. -/
theorem vtables_relro :
    ∀ v ∈ Commit.X64.transformVtables ++ Commit.X64.rowsVtables ++ Commit.X64.fillEqVtables ++
      Commit.X64.mleEvalVtables ++ Commit.X64.commitVtables ++ Bus.X64.gkrVtables ++ Bus.X64.tableVtables ++
      Bus.X64.balanceVtables ++ Whir.X64.whirVtables ++ Whir.X64.openVtables ++ TranscriptTier.grindVtables ++
      Build.X64.buildJobVtables ++ Build.X64.tableFillVtables,
      RelroWord v.1 v.2 Runtime.vtableCall := by
  relro_words Commit.X64.transformVtables Commit.X64.rowsVtables Commit.X64.fillEqVtables
    Commit.X64.mleEvalVtables Commit.X64.commitVtables Bus.X64.gkrVtables Bus.X64.tableVtables
    Bus.X64.balanceVtables Whir.X64.whirVtables Whir.X64.openVtables TranscriptTier.grindVtables
    Build.X64.buildJobVtables Build.X64.tableFillVtables Runtime.vtableCall

/-- The `dyn Table` vtables of `TableVtablesAt`, at their three slots. -/
theorem tableVtables_relro : ∀ v ∈ Build.X64.tableVtables,
    RelroWord v.vtable v.nCommitted Build.X64.tableNCommitted ∧
      RelroWord v.vtable v.padding Build.X64.tablePadding ∧ RelroWord v.vtable v.fill Build.X64.tableFill := by
  relro_words Build.X64.tableVtables Build.X64.arithVtable Build.X64.setVtable Build.X64.derefVtable
    Build.X64.jumpVtable Build.X64.keccakVtable Build.X64.tableNCommitted Build.X64.tablePadding
    Build.X64.tableFill

/-- The jump table of `leanvm_prover_prove`'s dispatch on `cpu::prove`'s error (`Shim.jumpTableLabel`,
`.LJTI32_0`), its first entry: a relative word of its block. -/
theorem proveJumpTable_relro : RelroRel32 ".LJTI32_0" ".LLeanvmProverProve_26" 0 := by
  relro_rel32

/-- The `call_mut` slot of `ClaimOnceVtableAt`. -/
theorem claimOnce_relro :
    RelroWord Commit.X64.claimOnceVtableLabel Commit.X64.claimOnceClosureLabel Commit.X64.vtableCallMut := by
  unfold Commit.X64.claimOnceVtableLabel Commit.X64.claimOnceClosureLabel Commit.X64.vtableCallMut
  relro_word

end

end ProverAsm.Relro
