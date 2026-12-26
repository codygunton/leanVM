module

public import ProverAsm.Bus.X64.Balance.Bounded
public import ProverAsm.Model.OrchA.Bus
import ProverAsm.Model.End.WitnessFits
import ProverAsm.Model.Layout.LayoutOf
import ProverAsm.Heavy

/-!
# `prove_balance`'s result: a point and products

On a layout the verifier builds, whatever the challenges:

- `proveBalance_point`: the bus's point is not empty. Its last coordinates are the GKR's last step's, one or two
  (`gkrA_point`), and the push side's `μ` is not zero, its three framework blocks having a row each (`push_mu_pos`);
- `proveBalance_prods`: each table's form of the push side has a product. Each table pushes a tuple with one (the
  address `fp·o` of a memory cell, or `JUMP`'s next state: `tables_push_prod`, checked by the kernel), and
  `accumulate_form` adds an entry for each, whatever its weight.

`busProofOf_prods`, `tableInputs_prods`: so each input of the table sumcheck, a sum of its table's three forms, has a
product. These are the
premises `hz` and `hprod` of `Contract.Prove.table_pos`.
-/

namespace ProverAsm.Bus.X64.Balance

open LeanVM.Parameters LeanVM.Prover ProverAsm.Model.Bus.Balance ProverAsm.Contract.Bus.Balance
open LeanVM.Protocol.Verifier (busBits BusBlock ColumnClaim GkrState busBlocks buildLayout globalColumnBases)

public section

/-! ## The point -/

/-- `n` challenges are `n` long. -/
theorem sampleN_length : ∀ (n : Nat) {w : List E}, ScriptReach (Script.sampleN n) w → w.length = n
  | 0, w, h => by
    rw [scriptReach_ret h]
    rfl
  | n + 1, w, h => by
    change ScriptReach (.sample fun x ↦ (Script.sampleN n).bind fun xs ↦ .ret (x :: xs)) w at h
    cases h with
    | sample x h =>
      obtain ⟨xs, hxs, h⟩ := scriptReach_bind h
      rw [scriptReach_ret h, List.length_cons, sampleN_length n hxs]

/-- A step's point ends in its `h` fresh coordinates. -/
theorem gkrStepA_point {t₀ t₁ t₂ : Array E} {h : Nat} (hh : 0 < h) {s a : GkrState}
    (r : ScriptReach (gkrStepA t₀ t₁ t₂ h s) a) : a.point ≠ [] := by
  unfold gkrStepA at r
  obtain ⟨_, -, r⟩ := scriptReach_bind r
  obtain ⟨_, -, r⟩ := scriptReach_bind r
  obtain ⟨_, -, r⟩ := scriptReach_bind r
  obtain ⟨_, -, r⟩ := scriptReach_bind r
  obtain ⟨_, -, r⟩ := scriptReach_bind r
  obtain ⟨y, hy, r⟩ := scriptReach_bind r
  have hl := sampleN_length h hy
  rw [scriptReach_ret r]
  exact List.append_ne_nil_of_left_ne_nil (List.length_pos_iff.mp (by omega)) _

theorem gkrLayersA_point {A₀ A₁ A₂ : List (Array E)} : ∀ (n : Nat) {s a : GkrState}, (0 < n ∨ s.point ≠ []) →
    ScriptReach (gkrLayersA A₀ A₁ A₂ n s) a → a.point ≠ []
  | 0, s, a, h, r => by
    rw [gkrLayersA] at r
    rw [scriptReach_ret r]
    exact h.resolve_left (Nat.lt_irrefl 0)
  | 1, s, a, _, r => by
    rw [gkrLayersA] at r
    obtain ⟨b, hb, r⟩ := scriptReach_bind r
    exact gkrLayersA_point 0 (.inr (gkrStepA_point (by decide) hb)) r
  | n + 2, s, a, _, r => by
    rw [gkrLayersA] at r
    split at r
    · obtain ⟨b, hb, r⟩ := scriptReach_bind r
      exact gkrLayersA_point (n + 1) (.inr (gkrStepA_point (by decide) hb)) r
    · obtain ⟨b, hb, r⟩ := scriptReach_bind r
      exact gkrLayersA_point n (.inr (gkrStepA_point (by decide) hb)) r

/-- **The batched GKR's point is not empty** on trees of a level or more. -/
theorem gkrA_point {D : Nat} (hD : 0 < D) {A₀ A₁ A₂ : List (Array E)} {a : E × List E × List E}
    (h : ScriptReach (gkrA D A₀ A₁ A₂) a) : a.2.1 ≠ [] := by
  unfold gkrA at h
  obtain ⟨_, -, h⟩ := scriptReach_bind h
  obtain ⟨_, -, h⟩ := scriptReach_bind h
  obtain ⟨s, hs, h⟩ := scriptReach_bind h
  rw [scriptReach_ret h]
  exact gkrLayersA_point D (.inl hD) hs

/-- **The push side's `μ` is not zero**: its framework blocks have a row each. -/
theorem push_mu_pos (L : LeanVM.Protocol.Verifier.Layout) : 0 < (layout (sidesOf L).1).mu := by
  have hmu : (layout (sidesOf L).1).mu = LeanVM.log2Ceil (((sidesOf L).1.map (·.kappa)).map (2 ^ ·)).sum :=
    ProverAsm.Model.End.stackOffsets_snd _
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have h := (ProverAsm.Model.End.log2Ceil_le_iff (((sidesOf L).1.map (·.kappa)).map (2 ^ ·)).sum 0).mp (by omega)
  simp only [sidesOf, frameworkPush, bytecodeBlock, Block.full, List.cons_append, List.nil_append, List.map_cons,
    List.sum_cons, pow_zero] at h
  have := Nat.two_pow_pos L.logMemory
  have := Nat.two_pow_pos L.logBytecode
  omega

/-! ## The products -/

/-- Form `t` of `fs` has `n` products or more. -/
abbrev FormProdsGe (n t : Nat) (fs : Array BusForm) : Prop := ∃ f, fs[t]? = some f ∧ n ≤ f.prods.length

section
variable {lay : LeafLayout} {zeta w : List E} {beta : E} {owners : List (Option (Nat × Nat))}
  {claims : List ColumnClaim} {n t : Nat}

/-- A pass of the blocks loop takes no product away. -/
theorem decomposeStep_keep {acc : Array BusForm × List (Nat × Nat)} {bb : Block × Nat} (h : FormProdsGe n t acc.1) :
    FormProdsGe n t (decomposeStep lay zeta w beta owners claims acc bb).1 := by
  obtain ⟨f, hf, hn⟩ := h
  unfold decomposeStep
  split
  · rename_i t' base _
    by_cases ht : t' = t
    · subst ht
      refine ⟨tableBlockForm lay zeta w beta base bb.1 bb.2 f, ?_, by rw [tableBlockForm_prods]; omega⟩
      change (acc.1.modify t' _)[t']? = _
      rw [Array.getElem?_modify, ite_eq_left rfl, hf]
      rfl
    · refine ⟨f, ?_, hn⟩
      change (acc.1.modify t' _)[t]? = _
      rw [Array.getElem?_modify, ite_eq_right ht]
      exact hf
  · exact ⟨f, hf, hn⟩

/-- A pass on a block of table `t` adds its `Prod` coordinates to form `t`. -/
theorem decomposeStep_owned {acc : Array BusForm × List (Nat × Nat)} {bb : Block × Nat} {base : Nat}
    (ho : owners.getD bb.2 none = some (t, base)) (h : FormProdsGe n t acc.1) :
    FormProdsGe (n + blockProds bb.1) t (decomposeStep lay zeta w beta owners claims acc bb).1 := by
  obtain ⟨f, hf, hn⟩ := h
  unfold decomposeStep
  rw [ho]
  refine ⟨tableBlockForm lay zeta w beta base bb.1 bb.2 f, ?_, by rw [tableBlockForm_prods]; omega⟩
  change (acc.1.modify t _)[t]? = _
  rw [Array.getElem?_modify, ite_eq_left rfl, hf]
  rfl

theorem foldl_decomposeStep_keep : ∀ (l : List (Block × Nat)) (acc : Array BusForm × List (Nat × Nat)),
    FormProdsGe n t acc.1 → FormProdsGe n t (l.foldl (decomposeStep lay zeta w beta owners claims) acc).1
  | [], _, h => h
  | _ :: l, _, h => foldl_decomposeStep_keep l _ (decomposeStep_keep h)

theorem foldl_decomposeStep_pos : ∀ (l : List (Block × Nat)) (acc : Array BusForm × List (Nat × Nat)),
    FormProdsGe 0 t acc.1 →
    (∃ bb ∈ l, ∃ base, owners.getD bb.2 none = some (t, base) ∧ 0 < blockProds bb.1) →
    FormProdsGe 1 t (l.foldl (decomposeStep lay zeta w beta owners claims) acc).1
  | [], _, _, h => by
    obtain ⟨_, h, -⟩ := h
    exact absurd h List.not_mem_nil
  | bb :: l, acc, h0, ⟨b, hb, base, ho, hp⟩ => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hb with rfl | hb
    · obtain ⟨f, hf, hn⟩ := decomposeStep_owned (lay := lay) (zeta := zeta) (w := w) (beta := beta)
        (claims := claims) ho h0
      exact foldl_decomposeStep_keep l _ ⟨f, hf, by omega⟩
    · exact foldl_decomposeStep_pos l _ (decomposeStep_keep h0) ⟨b, hb, base, ho, hp⟩

end

/-- **Each table's opcode is its index, and it pushes a tuple with a product**, checked by the kernel. -/
theorem tables_push_prod : ∀ t < 6, (LeanVM.Protocol.Verifier.tables.getD t default).opcode = t ∧
    ∃ c ∈ (LeanVM.Protocol.Verifier.tables.getD t default).flushes.push, 0 < formsProds c := by
  decide +kernel

/-- **A block of table `t` with a product** among the push side's. -/
theorem push_block {heights rows : List Nat} {L : LeanVM.Protocol.Verifier.Layout}
    (hB : busBlocks heights rows = (L.push, L.pull, L.count)) (hh : heights.length = 6) (hr : rows.length = 6)
    {t : Nat} (ht : t < 6) :
    ∃ bb ∈ (sidesOf L).1.zipIdx, ∃ base, ((ownersOfLayout L).getD 0 []).getD bb.2 none = some (t, base) ∧
      0 < blockProds bb.1 := by
  obtain ⟨b, hbm, hbo, hbp⟩ : ∃ b : BusBlock, b ∈ L.push ∧ b.owner = t ∧ 0 < formsProds b.coordinates := by
    obtain ⟨hop, c, hc, hp⟩ := tables_push_prod t ht
    have hl : LeanVM.Protocol.Verifier.tables.length = 6 := rfl
    have ht' : t < LeanVM.Protocol.Verifier.tables.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht', Option.getD_some] at hop hc
    refine ⟨⟨heights[t], rows[t], c, (LeanVM.Protocol.Verifier.tables[t]).opcode⟩, ?_, hop, hp⟩
    rw [show L.push = (busBlocks heights rows).1 by rw [hB]]
    have hz : t < (LeanVM.Protocol.Verifier.tables.zip (heights.zip rows)).length := by
      rw [List.length_zip, List.length_zip, hh, hr, hl]
      omega
    exact List.mem_flatMap.mpr ⟨(LeanVM.Protocol.Verifier.tables[t], heights[t], rows[t]),
      List.mem_iff_getElem.mpr ⟨t, hz, by rw [List.getElem_zip, List.getElem_zip]⟩, List.mem_map.mpr ⟨c, hc, rfl⟩⟩
  obtain ⟨j, hj, hjb⟩ := List.getElem_of_mem hbm
  refine ⟨(tableBlock b, 3 + j), List.mem_zipIdx_iff_getElem?.mpr ?_, globalColumnBases.getD t 0, ?_, ?_⟩
  · change (frameworkPush L.logMemory L.logBytecode ++ L.push.map tableBlock)[3 + j]? = some (tableBlock b)
    have h3 : (frameworkPush L.logMemory L.logBytecode).length = 3 := rfl
    rw [List.getElem?_append_right (by omega), h3, Nat.add_sub_cancel_left, List.getElem?_map,
      List.getElem?_eq_getElem hj, hjb]
    rfl
  · change (List.replicate 3 none ++
      L.push.map fun b : BusBlock ↦ some (b.owner, globalColumnBases.getD b.owner 0)).getD (3 + j) none = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_replicate]; omega),
      List.length_replicate, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hj, hjb,
      Option.map_some, Option.getD_some, hbo]
  · rw [blockProds_tableBlock]
    exact hbp

/-! ## `prove_balance` -/

section
variable {bytecode : List K} {logMemory : Nat} {tableRows : List Nat} {L : LeanVM.Protocol.Verifier.Layout}
  {cols : Array (Array K)} {stackedBytecode : Array K} {buildLeaves : List E → E → Array E × Array E × Array E}
  {sp sp' : LeanVM.Protocol.Compile.Sponge} {bus : BusProof} {bytes : List UInt8}

/-- **`prove_balance`'s point is not empty.** -/
theorem proveBalance_point {tables : List (Nat × Nat)}
    (h : ProverAsm.Statement.Bus.transcriptRun (proveBalance (sidesOf L).1 (sidesOf L).2.1 (sidesOf L).2.2 cols
      stackedBytecode (ownersOfLayout L) tables buildLeaves) sp = some (bus, sp', bytes)) : bus.point ≠ [] := by
  replace h : ScriptReach _ bus := scriptReach_of_run h
  unfold proveBalance at h
  obtain ⟨_, -, h⟩ := scriptReach_bind h
  obtain ⟨_, -, h⟩ := scriptReach_bind h
  obtain ⟨g, hg, h⟩ := scriptReach_bind h
  unfold busDecompose at h
  obtain ⟨_, -, h⟩ := scriptReach_bind h
  obtain ⟨_, -, h⟩ := scriptReach_bind h
  obtain ⟨_, -, h⟩ := scriptReach_bind h
  obtain ⟨_, -, h⟩ := scriptReach_bind h
  obtain rfl := scriptReach_ret h
  exact gkrA_point (push_mu_pos L) hg

/-- **Each table's form of the push side has a product**, on a layout the verifier builds. -/
theorem proveBalance_prods (hL : buildLayout bytecode logMemory tableRows = some L)
    (h : ProverAsm.Statement.Bus.transcriptRun (proveBalance (sidesOf L).1 (sidesOf L).2.1 (sidesOf L).2.2 cols
      stackedBytecode (ownersOfLayout L) tableSpans buildLeaves) sp = some (bus, sp', bytes)) {t : Nat} (ht : t < 6) :
    ∃ f, (bus.forms.getD 0 #[])[t]? = some f ∧ f.prods ≠ [] := by
  obtain ⟨hr, -, hH, hB, -⟩ := ProverAsm.Model.Layout.buildLayout_some hL
  replace hr : tableRows.length = 6 := hr
  have hh : L.tableLogHeights.length = 6 := by
    rw [hH, List.length_zipWith, hr]
    rfl
  have hb := push_block hB hh hr ht
  replace h : ScriptReach _ bus := scriptReach_of_run h
  unfold proveBalance at h
  obtain ⟨_, -, h⟩ := scriptReach_bind h
  obtain ⟨_, -, h⟩ := scriptReach_bind h
  obtain ⟨_, -, h⟩ := scriptReach_bind h
  unfold busDecompose at h
  obtain ⟨r0, h0, h⟩ := scriptReach_bind h
  obtain ⟨_, -, h⟩ := scriptReach_bind h
  obtain ⟨_, -, h⟩ := scriptReach_bind h
  obtain ⟨_, -, h⟩ := scriptReach_bind h
  obtain rfl := scriptReach_ret h
  obtain ⟨c, -, h0⟩ := scriptReach_bind h0
  have hs : t < tableSpans.length := by
    rw [show tableSpans.length = 6 from by decide]
    exact ht
  obtain ⟨f, hf, hn⟩ := foldl_decomposeStep_pos _
    ((tableSpans.map fun t ↦ BusForm.new t.2).toArray, []) ⟨BusForm.new tableSpans[t].2, by
    rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hs]
    rfl, Nat.zero_le _⟩ hb
  refine ⟨f, ?_, List.length_pos_iff.mp hn⟩
  change r0.1[t]? = some f
  rw [scriptReach_ret h0]
  exact hf

end

/-! ## The table sumcheck's inputs -/

/-- The orchestration's form of a table (`busProofOf`) has a product if `prove_balance`'s has one. -/
theorem busProofOf_prods {p : BusProof} {t : Nat} (h : ∃ f, (p.forms.getD 0 #[])[t]? = some f ∧ f.prods ≠ []) :
    (((ProverAsm.Model.OrchA.busProofOf p).forms.getD 0 []).getD t default).prods ≠ [] := by
  obtain ⟨f, hf, hp⟩ := h
  change (((p.forms.map fun fs : Array BusForm ↦ fs.toList.map ProverAsm.Model.OrchA.busFormOf).getD 0 []).getD t
    default).prods ≠ []
  rcases hF : p.forms with _ | ⟨fs, l⟩
  · rw [hF] at hf
    exact absurd hf (by simp)
  · rw [hF] at hf
    change fs[t]? = some f at hf
    change ((fs.toList.map ProverAsm.Model.OrchA.busFormOf).getD t default).prods ≠ []
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList, hf]
    exact hp

open ProverAsm.Model.Orch in
/-- **Each input of the table sumcheck has a product**, when each table's form of the push side has one. -/
theorem tableInputs_prods {taus : List Nat} {b : ProverAsm.Model.Orch.BusProof} {cols : List (Array K)}
    {spans : List (Nat × Nat)} {xi : E} (hs : spans.length ≤ 6)
    (h : ∀ t < 6, ((b.forms.getD 0 []).getD t default).prods ≠ []) :
    ∀ i ∈ tableInputs taus b cols spans xi, i.form.prods ≠ [] := by
  intro i hi
  unfold tableInputs at hi
  obtain ⟨⟨⟨tau, start, n⟩, t⟩, hm, rfl⟩ := List.mem_map.mp hi
  have ht : t < 6 := by
    have h1 := (List.mem_zipIdx hm).2.1
    rw [List.length_zip] at h1
    omega
  change ((((b.forms.getD 0 []).getD t default).prods.map _ ++ _) ++ _) ≠ []
  exact List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil
    (fun e ↦ h t ht (List.map_eq_nil_iff.mp e)) _) _

#guard_axioms proveBalance_point
#guard_axioms proveBalance_prods
#guard_axioms tableInputs_prods

end

end ProverAsm.Bus.X64.Balance
