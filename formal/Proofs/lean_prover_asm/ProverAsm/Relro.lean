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

theorem RelroWordIn.flatten {tss : List (List (Label × List RelroItem))} {l s : Label} {off : Nat}
    (h : ∃ ts ∈ tss, RelroWordIn ts l s off) : RelroWordIn tss.flatten l s off := by
  obtain ⟨ts, hts, t, ht, h⟩ := h
  exact ⟨t, List.mem_flatten.mpr ⟨ts, hts, ht⟩, h⟩

theorem RelroRel32In.flatten {tss : List (List (Label × List RelroItem))} {l s : Label} {off : Nat}
    (h : ∃ ts ∈ tss, RelroRel32In ts l s off) : RelroRel32In tss.flatten l s off := by
  obtain ⟨ts, hts, t, ht, h⟩ := h
  exact ⟨t, List.mem_flatten.mpr ⟨ts, hts, ht⟩, h⟩

theorem exists_mem_tail {α : Type} {p : α → Prop} {a : α} {as : List α} (h : ∃ x ∈ as, p x) :
    ∃ x ∈ a :: as, p x := by
  obtain ⟨x, hx, h⟩ := h
  exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-- Proves `RelroWord l s off` for literal `l`, `s` and `off`: the first table of `proverRelro` whose
label and word match. It walks `proverRelro`'s parts (`proverRelro0`, …) one by one, each a literal
list: walking the `List.flatten` itself re-reduces it at every step. -/
macro "relro_word" : tactic => `(tactic| (
  unfold RelroWord proverRelro
  refine RelroWordIn.flatten ?_
  repeat (first
    | (refine ⟨_, List.mem_cons_self .., ?_⟩
       repeat (first | exact ⟨_, List.mem_cons_self .., rfl, rfl⟩ | refine RelroWordIn.tail ?_)
       done)
    | refine exists_mem_tail ?_)))

/-- Proves `RelroRel32 l s off` for literal `l`, `s` and `off`, as `relro_word` does. -/
macro "relro_rel32" : tactic => `(tactic| (
  unfold RelroRel32 proverRelro
  refine RelroRel32In.flatten ?_
  repeat (first
    | (refine ⟨_, List.mem_cons_self .., ?_⟩
       repeat (first | exact ⟨_, List.mem_cons_self .., rfl, rfl⟩ | refine RelroRel32In.tail ?_)
       done)
    | refine exists_mem_tail ?_)))

/-- Proves `∀ v ∈ vs, RelroWord v.1 v.2 off` for a vtable list `vs` named by its definitions. -/
macro "relro_words" defs:ident* : tactic => `(tactic| (
  simp only [$[$defs:ident],*, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil,
    false_implies, implies_true, and_true]
  and_intros
  all_goals relro_word))

/-! One declaration per list of `vtables_relro`: each `relro_word` walks `proverRelro`, and one
declaration for all of them exceeds the default heartbeats. -/

private theorem transformVtables_relro : ∀ v ∈ Commit.X64.transformVtables, RelroWord v.1 v.2 Runtime.vtableCall := by
  relro_words Commit.X64.transformVtables Runtime.vtableCall

private theorem rowsVtables_relro : ∀ v ∈ Commit.X64.rowsVtables, RelroWord v.1 v.2 Runtime.vtableCall := by
  relro_words Commit.X64.rowsVtables Runtime.vtableCall

private theorem fillEqVtables_relro : ∀ v ∈ Commit.X64.fillEqVtables, RelroWord v.1 v.2 Runtime.vtableCall := by
  relro_words Commit.X64.fillEqVtables Runtime.vtableCall

private theorem mleEvalVtables_relro : ∀ v ∈ Commit.X64.mleEvalVtables, RelroWord v.1 v.2 Runtime.vtableCall := by
  relro_words Commit.X64.mleEvalVtables Runtime.vtableCall

private theorem commitVtables_relro : ∀ v ∈ Commit.X64.commitVtables, RelroWord v.1 v.2 Runtime.vtableCall := by
  relro_words Commit.X64.commitVtables Runtime.vtableCall

private theorem gkrVtables_relro : ∀ v ∈ Bus.X64.gkrVtables, RelroWord v.1 v.2 Runtime.vtableCall := by
  relro_words Bus.X64.gkrVtables Runtime.vtableCall

private theorem busTableVtables_relro : ∀ v ∈ Bus.X64.tableVtables, RelroWord v.1 v.2 Runtime.vtableCall := by
  relro_words Bus.X64.tableVtables Runtime.vtableCall

private theorem balanceVtables_relro : ∀ v ∈ Bus.X64.balanceVtables, RelroWord v.1 v.2 Runtime.vtableCall := by
  relro_words Bus.X64.balanceVtables Runtime.vtableCall

private theorem whirVtables_relro : ∀ v ∈ Whir.X64.whirVtables, RelroWord v.1 v.2 Runtime.vtableCall := by
  relro_words Whir.X64.whirVtables Runtime.vtableCall

private theorem openVtables_relro : ∀ v ∈ Whir.X64.openVtables, RelroWord v.1 v.2 Runtime.vtableCall := by
  relro_words Whir.X64.openVtables Runtime.vtableCall

private theorem grindVtables_relro : ∀ v ∈ TranscriptTier.grindVtables, RelroWord v.1 v.2 Runtime.vtableCall := by
  relro_words TranscriptTier.grindVtables Runtime.vtableCall

private theorem buildJobVtables_relro : ∀ v ∈ Build.X64.buildJobVtables, RelroWord v.1 v.2 Runtime.vtableCall := by
  relro_words Build.X64.buildJobVtables Runtime.vtableCall

private theorem tableFillVtables_relro : ∀ v ∈ Build.X64.tableFillVtables, RelroWord v.1 v.2 Runtime.vtableCall := by
  relro_words Build.X64.tableFillVtables Runtime.vtableCall

/-- The vtables of `VtablesAt`, each list's `call` slot. -/
theorem vtables_relro :
    ∀ v ∈ Commit.X64.transformVtables ++ Commit.X64.rowsVtables ++ Commit.X64.fillEqVtables ++
      Commit.X64.mleEvalVtables ++ Commit.X64.commitVtables ++ Bus.X64.gkrVtables ++ Bus.X64.tableVtables ++
      Bus.X64.balanceVtables ++ Whir.X64.whirVtables ++ Whir.X64.openVtables ++ TranscriptTier.grindVtables ++
      Build.X64.buildJobVtables ++ Build.X64.tableFillVtables,
      RelroWord v.1 v.2 Runtime.vtableCall := by
  simp only [List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨transformVtables_relro, rowsVtables_relro⟩, fillEqVtables_relro⟩,
    mleEvalVtables_relro⟩, commitVtables_relro⟩, gkrVtables_relro⟩, busTableVtables_relro⟩,
    balanceVtables_relro⟩, whirVtables_relro⟩, openVtables_relro⟩, grindVtables_relro⟩,
    buildJobVtables_relro⟩, tableFillVtables_relro⟩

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
