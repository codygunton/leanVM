module

public import ProverAsm.Contract.Bus.Balance
public import ProverAsm.Model.Bus.Balance.Prods
import ProverAsm.Model.Layout.LayoutOf

/-!
# `leaf::prove_balance`: the sides' sizes fit `stack_offsets`

On a layout within the protocol's bounds (`LayoutBounded`) each side's blocks have log-sizes at most `30` and
their sizes sum below `2^64` (`kappas_bounded`), as `leaf::layout`'s contract asks.

`LayoutBounded`'s owners' and coordinates' clause holds of every layout the verifier builds (`buildLayout_shape`):
a bus block's owner and tuple come from the fixed table schema, not from the row counts (`busBlocks_shape`), and each
table's opcode is a table and each flush tuple at most `2^busBits` long (`tables_shape`, checked by the kernel).
-/

namespace ProverAsm.Bus.X64.Balance

open LeanVM.Parameters ProverAsm.Model.Bus.Balance ProverAsm.Contract.Bus.Balance
open LeanVM.Protocol.Verifier (busBits)

@[expose] public section

/-- Blocks of log-size at most `30` sum to at most `2^30` each. -/
theorem sum_pow_le (bs : List Block) (h : ∀ b ∈ bs, b.kappa ≤ 30) :
    (bs.map fun b ↦ 2 ^ b.kappa).sum ≤ bs.length * 2 ^ 30 := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 : 2 ^ b.kappa ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (h b List.mem_cons_self)
    have h2 := ih fun b' hb' ↦ h b' (List.mem_cons_of_mem _ hb')
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Blocks of log-size at most `30`, at most `67` of them, fit `stack_offsets`. -/
theorem fits_of (bs : List Block) (h : ∀ b ∈ bs, b.kappa ≤ 30) (hn : bs.length ≤ 67) :
    (∀ b ∈ bs, b.kappa < 64) ∧ (bs.map fun b ↦ 2 ^ b.kappa).sum < 2 ^ 64 := by
  refine ⟨fun b hb ↦ by have := h b hb; omega, ?_⟩
  have := sum_pow_le bs h
  have : bs.length * 2 ^ 30 ≤ 67 * 2 ^ 30 := Nat.mul_le_mul_right _ hn
  omega

/-- A side's table blocks: log-size their log-height. -/
theorem table_kappa {bbs : List LeanVM.Protocol.Verifier.BusBlock} (h : ∀ b ∈ bbs, b.logRows ≤ 30) :
    ∀ b ∈ bbs.map tableBlock, b.kappa ≤ 30 := by
  intro b hb
  obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
  exact h b' hb'

/-- **A side has at most 67 blocks, each of at most `2^30` rows.** -/
theorem sides_small {L : LeanVM.Protocol.Verifier.Layout} (h : LayoutBounded L) : ∀ bs ∈ [(sidesOf L).1, (sidesOf L).2.1, (sidesOf L).2.2], (∀ b ∈ bs, b.kappa ≤ 30) ∧ bs.length ≤ 67 := by
  obtain ⟨hm, hb, hr, h1, h2, h3, -⟩ := h
  have hm' : L.logMemory ≤ 30 := hm
  have hb' : L.logBytecode ≤ 30 := hb
  have hr' : ∀ b ∈ L.push ++ L.pull ++ L.count, b.logRows ≤ 30 := hr
  have h1' : L.push.length ≤ 64 := h1
  have h2' : L.pull.length ≤ 64 := h2
  have h3' : L.count.length ≤ 64 := h3
  have hfw : ∀ (fw : List Block), (∀ b ∈ fw, b.kappa ≤ 30) → fw.length = 3 →
      ∀ bbs : List LeanVM.Protocol.Verifier.BusBlock, (∀ b ∈ bbs, b.logRows ≤ 30) → bbs.length ≤ 64 →
      (∀ b ∈ fw ++ bbs.map tableBlock, b.kappa ≤ 30) ∧ (fw ++ bbs.map tableBlock).length ≤ 67 :=
    fun fw hk hl bbs hbb hn ↦ .intro (fun b hb ↦ (List.mem_append.mp hb).elim (hk b) (table_kappa hbb b))
      (by rw [List.length_append, List.length_map, hl]; omega)
  intro bs hbs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hbs
  rcases hbs with rfl | rfl | rfl
  · refine hfw _ ?_ rfl _ (fun b hb' ↦ hr' b (by simp [hb'])) h1'
    simp only [frameworkPush, bytecodeBlock, Block.full, List.mem_cons, List.not_mem_nil, or_false]
    rintro b (rfl | rfl | rfl) <;> simp only <;> omega
  · refine hfw _ ?_ rfl _ (fun b hb' ↦ hr' b (by simp [hb'])) h2'
    simp only [frameworkPull, bytecodeBlock, Block.full, List.mem_cons, List.not_mem_nil, or_false]
    rintro b (rfl | rfl | rfl) <;> simp only <;> omega
  · exact .intro (table_kappa fun b hb' ↦ hr' b (by simp [hb']))
      (by show (L.count.map tableBlock).length ≤ 67; rw [List.length_map]; omega)

/-- **Each side of a bounded layout fits `stack_offsets`.** -/
theorem kappas_bounded {L : LeanVM.Protocol.Verifier.Layout} (h : LayoutBounded L) :
    ∀ bs ∈ [(sidesOf L).1, (sidesOf L).2.1, (sidesOf L).2.2],
      (∀ b ∈ bs, b.kappa < 64) ∧ (bs.map fun b ↦ 2 ^ b.kappa).sum < 2 ^ 64 := fun bs hbs ↦
  let ⟨h1, h2⟩ := sides_small h bs hbs
  fits_of bs h1 h2

/-- **The table schema**: each table's opcode is a table, each flush tuple at most `2^busBits` long. -/
theorem tables_shape : ∀ t ∈ LeanVM.Protocol.Verifier.tables, t.opcode < tableSpans.length ∧
    ∀ c ∈ t.flushes.push ++ t.flushes.pull, c.length ≤ 2 ^ busBits := by
  decide +kernel

/-- **A bus block's owner and tuple** come from the schema, for any heights and row counts. -/
theorem busBlocks_shape (heights rows : List Nat) :
    ∀ b ∈ (LeanVM.Protocol.Verifier.busBlocks heights rows).1 ++
      (LeanVM.Protocol.Verifier.busBlocks heights rows).2.1 ++ (LeanVM.Protocol.Verifier.busBlocks heights rows).2.2,
      b.owner < tableSpans.length ∧ b.coordinates.length ≤ 2 ^ busBits := by
  intro b hb
  simp only [LeanVM.Protocol.Verifier.busBlocks, List.mem_append, List.mem_flatMap, List.mem_map] at hb
  rcases hb with (⟨⟨t, h, n⟩, ht, c, hc, rfl⟩ | ⟨⟨t, h, n⟩, ht, c, hc, rfl⟩) | ⟨⟨t, h, n⟩, ht, l, _, rfl⟩
  · have hs := tables_shape t (List.of_mem_zip ht).1
    exact ⟨hs.1, hs.2 c (List.mem_append_left _ hc)⟩
  · have hs := tables_shape t (List.of_mem_zip ht).1
    exact ⟨hs.1, hs.2 c (List.mem_append_right _ hc)⟩
  · exact ⟨(tables_shape t (List.of_mem_zip ht).1).1, by simp [busBits]⟩

/-- **`LayoutBounded`'s owners' and coordinates' clause holds of every layout the verifier builds.** -/
theorem buildLayout_shape {bytecode : List K} {logMemory : Nat} {tableRows : List Nat}
    {L : LeanVM.Protocol.Verifier.Layout}
    (h : LeanVM.Protocol.Verifier.buildLayout bytecode logMemory tableRows = some L) :
    (∀ b ∈ L.push ++ L.pull ++ L.count, b.owner < tableSpans.length) ∧
      ∀ b ∈ L.push ++ L.pull ++ L.count, b.coordinates.length ≤ 2 ^ busBits := by
  obtain ⟨-, -, -, hB, -⟩ := ProverAsm.Model.Layout.buildLayout_some h
  have hs := busBlocks_shape L.tableLogHeights tableRows
  rw [hB] at hs
  exact ⟨fun b hb => (hs b hb).1, fun b hb => (hs b hb).2⟩

/-! ## The forms' products -/

/-- **A script run on the transcript returns a value it can return.** -/
theorem scriptReach_of_run {α : Type} {s : LeanVM.Prover.Script α} {sp : LeanVM.Protocol.Compile.Sponge} {v :
    α × LeanVM.Protocol.Compile.Sponge × List UInt8}
    (h : ProverAsm.Statement.Bus.transcriptRun s sp = some v) : ScriptReach s v.1 := by
  induction s generalizing sp v with
  | ret a =>
    simp only [ProverAsm.Statement.Bus.transcriptRun, Option.some.injEq] at h
    subst h
    exact .ret a
  | send x k ih =>
    simp only [ProverAsm.Statement.Bus.transcriptRun] at h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .send (ih (v := r) hr)
  | sample k ih =>
    simp only [ProverAsm.Statement.Bus.transcriptRun] at h
    exact .sample _ (ih _ h)
  | grind k _ => exact absurd h (by simp [ProverAsm.Statement.Bus.transcriptRun])
  | commit w k _ => exact absurd h (by simp [ProverAsm.Statement.Bus.transcriptRun])
  | query k _ => exact absurd h (by simp [ProverAsm.Statement.Bus.transcriptRun])

/-- A verifier tuple's `Prod` coordinates, as `table_block` makes it. -/
def formsProds (c : List LeanVM.Protocol.Verifier.Form) : Nat := blockProds (tableBlock ⟨0, 0, c, 0⟩)

/-- A table block's `Prod` coordinates are its tuple's, whatever its height, rows and owner. -/
theorem blockProds_tableBlock (b : LeanVM.Protocol.Verifier.BusBlock) :
    blockProds (tableBlock b) = formsProds b.coordinates := by
  simp only [formsProds, blockProds, tableBlock, List.map_map, Function.comp_def, coordProds_offset]

/-- **A table's `Prod` coordinates**: of its pushes, its pulls and its count blocks. -/
def schemaProds (t : LeanVM.Protocol.Verifier.Table) : Nat :=
  ((t.flushes.push ++ t.flushes.pull).map formsProds).sum +
    (t.countColumns.map fun l ↦ formsProds [LeanVM.Protocol.Verifier.Form.col l]).sum

theorem sum_map_le {α : Type} {f g : α → Nat} : ∀ {l : List α}, (∀ x ∈ l, f x ≤ g x) →
    (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    have := h x List.mem_cons_self
    have := sum_map_le (l := l) fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    omega

/-- A tuple's terms. -/
def formsTerms (c : List LeanVM.Protocol.Verifier.Form) : Nat := (c.map fun f ↦ f.terms.length).sum

/-- **A tuple has at most one `Prod` coordinate a term**: `table_block` keeps each form's terms (`FormRs.ofForm`, a
permutation) and `tables::coord` makes at most one `Prod` of each. -/
theorem formsProds_le (c : List LeanVM.Protocol.Verifier.Form) : formsProds c ≤ formsTerms c := by
  simp only [formsProds, formsTerms, blockProds, tableBlock, List.map_map, Function.comp_def, coordProds_offset]
  refine sum_map_le fun f _ ↦ (coordProds_coordOfForm_le _).trans (Nat.le_of_eq ?_)
  exact (ProverAsm.Model.Layout.Verifier.FormRs.ofForm_perm f).length_eq

/-- **A table's count blocks** have at most one `Prod` coordinate a column. -/
theorem countProds_le (t : LeanVM.Protocol.Verifier.Table) :
    (t.countColumns.map fun l ↦ formsProds [LeanVM.Protocol.Verifier.Form.col l]).sum ≤ t.columns.length := by
  have hsum : ∀ ls : List Nat, (ls.map fun l ↦ formsProds [LeanVM.Protocol.Verifier.Form.col l]).sum ≤ ls.length := by
    intro ls
    induction ls with
    | nil => exact Nat.le_refl _
    | cons l ls ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 : formsProds [LeanVM.Protocol.Verifier.Form.col l] ≤ 1 := formsProds_le _
      omega
  refine (hsum _).trans ?_
  unfold LeanVM.Protocol.Verifier.Table.countColumns
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (Nat.le_of_eq List.length_zipIdx)

/-- A bound on a table's `Prod` coordinates that the kernel computes: the terms of its pushes and its pulls, and its
columns for its count blocks (`Table.countColumns` tests names with `String.startsWith`, which the kernel cannot run).
-/
def schemaTerms (t : LeanVM.Protocol.Verifier.Table) : Nat :=
  ((t.flushes.push ++ t.flushes.pull).map formsTerms).sum + t.columns.length

/-- **The schema's terms are few**, checked by the kernel. -/
theorem schema_terms_le : (LeanVM.Protocol.Verifier.tables.map schemaTerms).sum ≤ 2 ^ 20 := by
  decide +kernel

/-- **The schema's `Prod` coordinates are few.** -/
theorem schema_prods_le : (LeanVM.Protocol.Verifier.tables.map schemaProds).sum ≤ 2 ^ 20 :=
  (sum_map_le fun t _ ↦ Nat.add_le_add (sum_map_le fun c _ ↦ formsProds_le c) (countProds_le t)).trans schema_terms_le

theorem map_tableBlock_prods {α : Type} (h n op : Nat) (mk : α → List LeanVM.Protocol.Verifier.Form) (cs : List α) :
    ((cs.map fun c ↦ (⟨h, n, mk c, op⟩ : LeanVM.Protocol.Verifier.BusBlock)).map fun b ↦
      blockProds (tableBlock b)).sum = (cs.map fun c ↦ formsProds (mk c)).sum := by
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun c _ ↦ blockProds_tableBlock _

theorem zip_flatMap_prods {Y : Type} (g : LeanVM.Protocol.Verifier.Table × Y → List LeanVM.Protocol.Verifier.BusBlock)
    (F : LeanVM.Protocol.Verifier.Table → Nat)
    (hF : ∀ t y, ((g (t, y)).map fun b ↦ blockProds (tableBlock b)).sum ≤ F t) :
    ∀ (T : List LeanVM.Protocol.Verifier.Table) (Ys : List Y),
      (((T.zip Ys).flatMap g).map fun b ↦ blockProds (tableBlock b)).sum ≤ (T.map F).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | t :: T, y :: Ys => by
    rw [List.zip_cons_cons, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    have := hF t y
    have := zip_flatMap_prods g F hF T Ys
    omega

theorem blocksProds_append (A B : List Block) : blocksProds (A ++ B) = blocksProds A + blocksProds B := by
  simp only [blocksProds, List.map_append, List.sum_append]

theorem blocksProds_tables (bs : List LeanVM.Protocol.Verifier.BusBlock) :
    blocksProds (bs.map tableBlock) = (bs.map fun b ↦ blockProds (tableBlock b)).sum := by
  simp only [blocksProds, List.map_map, Function.comp_def]

/-- A table's pushes', pulls' and count blocks' `Prod` coordinates, each at most the table's. -/
theorem schema_parts (t : LeanVM.Protocol.Verifier.Table) :
    (t.flushes.push.map formsProds).sum ≤ schemaProds t ∧ (t.flushes.pull.map formsProds).sum ≤ schemaProds t ∧
      (t.countColumns.map fun l ↦ formsProds [LeanVM.Protocol.Verifier.Form.col l]).sum ≤ schemaProds t := by
  unfold schemaProds
  rw [List.map_append, List.sum_append]
  omega

/-- **Each side of a layout of the schema has at most `2^20` `Prod` coordinates.** -/
theorem layout_prods_le {heights rows : List Nat} {L : LeanVM.Protocol.Verifier.Layout}
    (hB : LeanVM.Protocol.Verifier.busBlocks heights rows = (L.push, L.pull, L.count)) :
    blocksProds (sidesOf L).1 ≤ 2 ^ 20 ∧ blocksProds (sidesOf L).2.1 ≤ 2 ^ 20 ∧
      blocksProds (sidesOf L).2.2 ≤ 2 ^ 20 := by
  have hS := schema_prods_le
  have hp : L.push = (LeanVM.Protocol.Verifier.busBlocks heights rows).1 := by rw [hB]
  have hq : L.pull = (LeanVM.Protocol.Verifier.busBlocks heights rows).2.1 := by rw [hB]
  have hc : L.count = (LeanVM.Protocol.Verifier.busBlocks heights rows).2.2 := by rw [hB]
  have side : ∀ sel : LeanVM.Protocol.Verifier.Table → List (List LeanVM.Protocol.Verifier.Form),
      (∀ t, ((sel t).map formsProds).sum ≤ schemaProds t) →
      (((LeanVM.Protocol.Verifier.tables.zip (heights.zip rows)).flatMap fun x ↦
        (sel x.1).map fun c ↦ (⟨x.2.1, x.2.2, c, x.1.opcode⟩ : LeanVM.Protocol.Verifier.BusBlock)).map
          fun b ↦ blockProds (tableBlock b)).sum ≤ 2 ^ 20 := fun sel hsel ↦
    (zip_flatMap_prods _ schemaProds
      (fun t y ↦ (map_tableBlock_prods y.1 y.2 t.opcode (fun c ↦ c) (sel t)).le.trans (hsel t)) _ _).trans hS
  have hfw0 : blocksProds (frameworkPush L.logMemory L.logBytecode) = 0 := rfl
  have hfw1 : blocksProds (frameworkPull L.logMemory L.logBytecode) = 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · show blocksProds (frameworkPush L.logMemory L.logBytecode ++ L.push.map tableBlock) ≤ 2 ^ 20
    rw [blocksProds_append, hfw0, Nat.zero_add, blocksProds_tables, hp]
    exact side (fun t ↦ t.flushes.push) fun t ↦ (schema_parts t).1
  · show blocksProds (frameworkPull L.logMemory L.logBytecode ++ L.pull.map tableBlock) ≤ 2 ^ 20
    rw [blocksProds_append, hfw1, Nat.zero_add, blocksProds_tables, hq]
    exact side (fun t ↦ t.flushes.pull) fun t ↦ (schema_parts t).2.1
  · show blocksProds (L.count.map tableBlock) ≤ 2 ^ 20
    rw [blocksProds_tables, hc]
    exact (zip_flatMap_prods _ schemaProds (fun t y ↦
      (map_tableBlock_prods y.1 y.2 t.opcode (fun l ↦ [LeanVM.Protocol.Verifier.Form.col l]) t.countColumns).le.trans
        (schema_parts t).2.2) _ _).trans hS

/-- **`prove_balance`'s forms on a layout the verifier builds hold at most `2^20` products each**, whatever the
challenges: so `table_inputs`' sum of a table's forms over the `nTrees` trees holds fewer than `2^32`. -/
theorem proveBalance_layout_prods {bytecode : List K} {logMemory : Nat} {tableRows : List Nat}
    {L : LeanVM.Protocol.Verifier.Layout}
    (hL : LeanVM.Protocol.Verifier.buildLayout bytecode logMemory tableRows = some L) {cols : Array (Array K)}
    {stackedBytecode : Array K} {tables : List (Nat × Nat)}
    {buildLeaves : List E → E → Array E × Array E × Array E} {sp sp' : LeanVM.Protocol.Compile.Sponge} {bus : BusProof}
    {bytes : List UInt8}
    (h : ProverAsm.Statement.Bus.transcriptRun (proveBalance (sidesOf L).1 (sidesOf L).2.1 (sidesOf L).2.2 cols
      stackedBytecode (ownersOfLayout L) tables buildLeaves) sp = some (bus, sp', bytes)) :
    ∀ (s t : Nat) (f : BusForm), (bus.forms.getD s #[])[t]? = some f → f.prods.length ≤ 2 ^ 20 := by
  obtain ⟨-, -, -, hB, -⟩ := ProverAsm.Model.Layout.buildLayout_some hL
  obtain ⟨h1, h2, h3⟩ := layout_prods_le hB
  exact proveBalance_prods_le h1 h2 h3 (scriptReach_of_run h)

end

end ProverAsm.Bus.X64.Balance
