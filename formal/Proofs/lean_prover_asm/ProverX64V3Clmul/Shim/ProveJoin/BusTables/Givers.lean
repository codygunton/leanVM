import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Values
import ProverAsm.Model.End.WitnessFits
import ProverAsm.Contract.Prove.ImageListsAll
import ProverAsm.Heavy

/-!
# What the calls of the bus and of the table sumcheck have to give (x86-64)

Two callees of Prove ask for numbers by which no size of an allocation wraps around. The layout of an admitted input gives both:

- **`depth_le`**: the trees of the bus have at most 37 levels. `prove_products_with` asks for at most 56, at its call in `prove_balance`, whose entry has the layout's bounds (`BalanceCall.inputs.bounded`);
- **`tables_small`**: each of the six tables of the sumcheck has fewer than `2 ^ 32` products and fewer than `2 ^ 56` words. `table_sumcheck::prove` asks for both, at its call in `prove_execution`, where the tables are those of the bus (`TablesAt`).

The linked file gives one fact more: **`inTask_off_rc`**, that the `tls_index` of `IN_TASK` and Keccak's round constants are apart.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Model.OrchA.BusFollows (widthOf)
open ProverAsm.Contract.Bus (toInput)

/-- **The trees of an admitted layout have at most 37 levels**: a side has at most 64 blocks of at most `2 ^ 30` rows, the memory, the bytecode and one row more. -/
theorem depth_le {L : Layout} (h : LayoutBounded L) : busDepth L ≤ 37 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  have e : busDepth L = (stackOffsets ([0, L.logMemory, L.logBytecode] ++ L.push.map (·.logRows))).2 := rfl
  rw [e, ProverAsm.Model.End.stackOffsets_snd]
  refine (ProverAsm.Model.End.log2Ceil_le_iff _ _).2 ?_
  have e1 : 2 ^ L.logMemory ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) h1
  have e2 : 2 ^ L.logBytecode ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) h2
  have e3 : (L.push.map fun b ↦ 2 ^ b.logRows).sum ≤ L.push.length * 2 ^ 30 := by
    have := List.sum_le_length_nsmul (L.push.map fun b ↦ 2 ^ b.logRows) (2 ^ 30) fun x hx ↦ by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      exact Nat.pow_le_pow_right (by decide) (h3 b (List.mem_append_left _ (List.mem_append_left _ hb)))
    simpa using this
  have e4 : L.push.length ≤ 64 := h4
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, List.sum_append, List.sum_cons, List.sum_nil, Function.comp_def]
  omega

private theorem widths_small : ∀ t < 6, widthOf t ≤ 2 ^ 10 := by decide +kernel

/-- **The six tables of the sumcheck are small**, where they are the bus's: few products in each, and few words. -/
theorem tables_small {a : BalanceArgs} {s : BusState} {xi : E} {ts : List TableInputData} {rows : List Nat} (hL : LayoutBounded a.L) (hH : a.L.tableLogHeights.length = 6) (hR : rows.length = 6)
    (hB : busBlocks a.L.tableLogHeights rows = (a.L.push, a.L.pull, a.L.count)) (hlen : s.point.length = busDepth a.L) (h : ts.map toInput = busInputs a s xi) :
    (∀ t ∈ ts, t.prods.length < 2 ^ 32) ∧ ∀ t ∈ ts, t.cols.length * 2 ^ t.tau < 2 ^ 56 := by
  have key : ∀ x ∈ ts, ∃ t < 6, toInput x = ⟨a.L.tableLogHeights.getD t 0, (a.colsA.toList.drop (globalColumnBases.getD t 0)).take (widthOf t), ProverAsm.Contract.Bus.TableInputs.tableForm (inputForm a s xi t)⟩ := fun x hx ↦ by
    have hm : toInput x ∈ busInputs a s xi := h ▸ List.mem_map_of_mem hx
    rw [busInputs_eq xi ⟨_, _, hB⟩ hlen] at hm
    obtain ⟨t, ht, e⟩ := List.mem_map.1 hm
    exact ⟨t, List.mem_range.1 ht, e.symm⟩
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;> obtain ⟨t, ht, e⟩ := key x hx
  · have h1 := (sumUp_width (a := a) (s := s) xi ⟨_, _, hB⟩ hlen ht 2 (Nat.le_refl _)).2
    have h2 : x.prods = (inputForm a s xi t).prods := congrArg (fun y ↦ y.form.prods) e
    rw [h2]
    show (sumUp a s xi t 2).prods.length < _
    omega
  · have h1 : x.tau = a.L.tableLogHeights.getD t 0 := congrArg (·.tau) e
    have h2 : x.cols.length = ((a.colsA.toList.drop (globalColumnBases.getD t 0)).take (widthOf t)).length := (List.length_map _).symm.trans (congrArg (fun y ↦ y.cols.length) e)
    have h3 := (heights_le hH hR hB ht).1.trans (depth_le hL)
    have h4 := widths_small t ht
    have h5 : x.cols.length ≤ 2 ^ 10 := by rw [h2, List.length_take]; omega
    rw [h1]
    calc x.cols.length * 2 ^ a.L.tableLogHeights.getD t 0 ≤ 2 ^ 10 * 2 ^ 37 := Nat.mul_le_mul h5 (Nat.pow_le_pow_right (by decide) h3)
      _ < 2 ^ 56 := by decide

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage in
/-- **The `tls_index` of `IN_TASK` and Keccak's round constants are apart**, as the linked file has them. -/
theorem inTask_off_rc [Kraken.Labels] (h : LinkOk proveImageAll) : Apart (addrOf inTaskTlsIndexLabel) 16 TranscriptTier.rcAddr TranscriptTier.rcSize := by
  have hl : inTaskTlsIndexLabel ∈ proveImageAll.tls := by decide +kernel
  have ht : ∃ t ∈ proveImageAll.tables, t.1 = ProverAsm.Statement.Keccak.rcLabel ∧ t.2.length = TranscriptTier.rcSize := by decide +kernel
  obtain ⟨t, ht, e1, e2⟩ := ht
  have := h.tlsOff _ hl (addrOf t.1, t.2.length) (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨t, ht, rfl⟩)))
  rw [e1, e2] at this
  exact this

end ProverX64V3Clmul.Shim.ProveJoin.BusTables

#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.BusTables.depth_le
#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.BusTables.tables_small
#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.BusTables.inTask_off_rc
