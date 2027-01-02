import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Values
import ProverAsm.Bus.X64.Balance.Bounded
import ProverAsm.Model.End.WitnessFits
import ProverAsm.Heavy

/-!
# The layout of an honest run is in the bounds of `prove_balance`

`honest_bounded`: the sizes, the heights and the three sides of a witness's layout are in the protocol's bounds (`LayoutBounded`). `honest_built`: its blocks are the verifier's, on the 210 columns (`LayoutBuilt`).
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Balance ProverX64V3Clmul.Shim.ProveJoin.BusTables
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier (BusBlock busBlocks buildLayout tables globalColumnBases tableLogFloors Layout)
open LeanVM ProverAsm.Bus.X64.Balance
open ProverAsm.Model.End (log2Ceil_le_iff stackOffsets_snd)

/-- The bounds that `build_layout` tests. -/
theorem build_bounds {bc : List K} {κ : Nat} {rows : List Nat} {L : Layout} (h : buildLayout bc κ rows = some L) : L.logMemory ≤ 30 ∧ L.logBytecode ≤ 30 ∧ ∀ x ∈ rows, x ≤ 2 ^ 30 := by
  unfold buildLayout at h
  split at h
  · cases h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  exact ⟨hc.2.2.1, hc.2.2.2.2.1, fun x hx ↦ of_decide_eq_true (List.all_eq_true.mp hc.2.2.2.1 x hx)⟩

private theorem floors_small : ∀ f ∈ tableLogFloors, f ≤ 30 := by decide

private theorem counts_le : ∀ t ∈ tables, t.flushes.pull.length = t.flushes.push.length ∧ t.countColumns.length ≤ t.flushes.push.length := by decide +kernel

private theorem rows_kappa {β : Type} (g : LeanVM.Protocol.Verifier.Table → List β) (f : LeanVM.Protocol.Verifier.Table → Nat → Nat → β → BusBlock) (hf : ∀ t h n c, (f t h n c).logRows = h) (rows : List (LeanVM.Protocol.Verifier.Table × Nat × Nat)) :
    (rows.flatMap fun x ↦ (g x.1).map (f x.1 x.2.1 x.2.2)).map (·.logRows) = rows.flatMap fun x ↦ List.replicate (g x.1).length x.2.1 := by
  rw [List.map_flatMap]
  refine List.flatMap_congr fun x _ ↦ ?_
  rw [List.map_map, List.eq_replicate_iff]
  exact ⟨List.length_map _, fun o ho ↦ by obtain ⟨c, -, rfl⟩ := List.mem_map.mp ho; exact hf _ _ _ _⟩

private theorem sum_le {α : Type} (a b : α → Nat) (h : α → Nat) : ∀ rows : List α, (∀ x ∈ rows, a x ≤ b x) → ((rows.flatMap fun x ↦ List.replicate (a x) (h x)).map (2 ^ ·)).sum ≤ ((rows.flatMap fun x ↦ List.replicate (b x) (h x)).map (2 ^ ·)).sum
  | [], _ => Nat.le_refl _
  | x :: rows, hx => by
    have := sum_le a b h rows fun y hy ↦ hx y (List.mem_cons_of_mem _ hy)
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, smul_eq_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (hx x List.mem_cons_self)) this

section
variable {prog : LeanIsaProgram} {input : PublicInput} {e : LeanVM.Semantics.Execution prog} {W : Witness}

/-- **The layout's sizes are in bounds.** -/
theorem honest_bounded (hW : witness? prog input e = some W) : LayoutBounded W.layout := by
  have hL := ProverAsm.Model.Orch.witness_buildLayout hW
  obtain ⟨b1, b2, b3⟩ := build_bounds hL
  obtain ⟨-, -, h6, hh, -⟩ := ProverAsm.Model.Witness.Columns.buildLayout_some hL
  obtain ⟨o1, o2⟩ := buildLayout_shape hL
  obtain ⟨-, -, hB, -⟩ := honest_layout hW
  obtain ⟨l1, l2, l3⟩ := sides_length hW
  have hs : ∀ h ∈ W.layout.tableLogHeights, h ≤ 30 := fun h hm ↦ by
    rw [hh] at hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    rw [List.getElem_zipWith]
    exact Nat.max_le.mpr ⟨(log2Ceil_le_iff _ _).mpr (b3 _ (List.getElem_mem _)), floors_small _ (List.getElem_mem _)⟩
  have e1 : W.layout.push = _ := (congrArg Prod.fst hB).symm
  have e2 : W.layout.pull = _ := (congrArg (·.2.1) hB).symm
  have e3 : W.layout.count = _ := (congrArg (·.2.2) hB).symm
  have k1 := (congrArg (List.map (·.logRows)) e1).trans (rows_kappa (fun t ↦ t.flushes.push) (fun t h n c ↦ ⟨h, n, c, t.opcode⟩) (fun _ _ _ _ ↦ rfl) _)
  have k2 := (congrArg (List.map (·.logRows)) e2).trans (rows_kappa (fun t ↦ t.flushes.pull) (fun t h n c ↦ ⟨h, n, c, t.opcode⟩) (fun _ _ _ _ ↦ rfl) _)
  have k3 := (congrArg (List.map (·.logRows)) e3).trans (rows_kappa (fun t ↦ t.countColumns) (fun t h n l ↦ ⟨h, n, [LeanVM.Protocol.Verifier.Form.col l], t.opcode⟩) (fun _ _ _ _ ↦ rfl) _)
  have hz : ∀ x ∈ List.zip tables (List.zip W.layout.tableLogHeights W.rows), x.1 ∈ tables ∧ x.2.1 ∈ W.layout.tableLogHeights := fun x hx ↦ ⟨(List.of_mem_zip hx).1, (List.of_mem_zip (List.of_mem_zip hx).2).1⟩
  have k2' : W.layout.pull.map (·.logRows) = W.layout.push.map (·.logRows) := by
    rw [k1, k2]
    exact List.flatMap_congr fun x hx ↦ by rw [(counts_le x.1 (hz x hx).1).1]
  have small : ∀ (g : LeanVM.Protocol.Verifier.Table → Nat) (bs : List BusBlock), bs.map (·.logRows) = ((List.zip tables (List.zip W.layout.tableLogHeights W.rows)).flatMap fun x ↦ List.replicate (g x.1) x.2.1) → ∀ b ∈ bs, b.logRows ≤ 30 := fun g bs h b hb ↦ by
    have hm : b.logRows ∈ bs.map (·.logRows) := List.mem_map_of_mem hb
    rw [h] at hm
    obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hm
    rw [(List.mem_replicate.mp hm).2]
    exact hs _ (hz x hx).2
  have mu : ∀ bs : List Block, (layout bs).mu = log2Ceil ((bs.map (·.kappa)).map (2 ^ ·)).sum := fun bs ↦ stackOffsets_snd _
  have kt : ∀ bs : List BusBlock, (bs.map tableBlock).map (·.kappa) = bs.map (·.logRows) := fun bs ↦ List.map_map
  have s1 : ((sidesOf W.layout).1).map (·.kappa) = [0, W.layout.logMemory, W.layout.logBytecode] ++ W.layout.push.map (·.logRows) := by
    show (_ ++ _ : List Block).map _ = _
    rw [List.map_append, kt]
    rfl
  have s2 : ((sidesOf W.layout).2.1).map (·.kappa) = [0, W.layout.logMemory, W.layout.logBytecode] ++ W.layout.push.map (·.logRows) := by
    show (_ ++ _ : List Block).map _ = _
    rw [List.map_append, kt, k2']
    rfl
  have s3 : ((sidesOf W.layout).2.2).map (·.kappa) = W.layout.count.map (·.logRows) := kt _
  have n1 : W.layout.push.length + 3 = 59 := by
    have h := congrArg List.length s1
    simp only [List.length_map, List.length_append, List.length_cons, List.length_nil] at h
    omega
  have n2 : W.layout.pull.length = W.layout.push.length := by simpa only [List.length_map] using congrArg List.length k2'
  have n3 : W.layout.count.length = 49 := by
    have h := congrArg List.length s3
    simp only [List.length_map] at h
    omega
  refine ⟨b1, b2, fun b hb ↦ ?_, show _ ≤ 64 by omega, show _ ≤ 64 by omega, show _ ≤ 64 by omega, ?_, ?_, o1, o2⟩
  · rcases List.mem_append.mp hb with hb | hb
    · exact (List.mem_append.mp hb).elim (small (fun t ↦ t.flushes.push.length) _ k1 b) (small (fun t ↦ t.flushes.pull.length) _ k2 b)
    · exact small (fun t ↦ t.countColumns.length) _ k3 b hb
  · rw [mu, mu, s1, s2]
  · rw [mu, mu, s1, s3, log2Ceil_le_iff]
    have h := (log2Ceil_le_iff _ _).mp (Nat.le_refl (log2Ceil ((([0, W.layout.logMemory, W.layout.logBytecode] ++ W.layout.push.map (·.logRows)).map (2 ^ ·)).sum)))
    refine Nat.le_trans ?_ h
    rw [List.map_append, List.sum_append, k3, k1]
    exact (sum_le (fun x ↦ x.1.countColumns.length) (fun x ↦ x.1.flushes.push.length) (fun x ↦ x.2.1) _ fun x hx ↦ (counts_le x.1 (hz x hx).1).2).trans (Nat.le_add_left _ _)

private theorem ends_le : ∀ t < 6, globalColumnBases.getD t 0 + (tables.getD t default).width ≤ 210 := by decide +kernel

theorem honest_built (hW : witness? prog input e = some W) : LayoutBuilt W.layout 210 :=
  ⟨⟨_, _, (honest_layout hW).2.2.1⟩, fun b hb ↦ ends_le _ ((buildLayout_shape (ProverAsm.Model.Orch.witness_buildLayout hW)).1 b hb)⟩

end

#guard_axioms honest_bounded
#guard_axioms honest_built

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
