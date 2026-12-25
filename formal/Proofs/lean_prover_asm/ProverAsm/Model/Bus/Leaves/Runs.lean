module

public import ProverAsm.Model.Bus.Leaves.Equiv
import ProverAsm.Model.End.WitnessFits

/-!
# `build_leaves`' runs are disjoint, and its leaves fit the push side's depth

- `buildLeaves_ones_apart`: a side's runs of padding leaves are sorted and disjoint, each ending before the next
  starts: two blocks of a side do not overlap (`leafBlocks_apart`), and a run lies in its block.
- `size_busLeaves`: `busFast`'s leaf arrays have `2^D` cells, `D` the push side's depth, when the pull and count
  sides' blocks fit there too; `size_values`: `build_leaves` stores between one and `2^D` leaves of each tree.
- `log2Ceil_values`: the push side's stored leaves give `D` (`prove_products_with`'s `log2_ceil_usize`).
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Leaves

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

/-! ## The runs -/

/-- **Two blocks of a stack do not overlap.** -/
theorem stack_apart (ks : List Nat) {b c : Nat} (hb : b < ks.length) (hc : c < ks.length) (hbc : b ≠ c) :
    off ks b + 2 ^ kOf ks b ≤ off ks c ∨ off ks c + 2 ^ kOf ks c ≤ off ks b := by
  by_contra h
  rw [not_or] at h
  have h1 := Nat.two_pow_pos (kOf ks b)
  have h2 := Nat.two_pow_pos (kOf ks c)
  exact hbc (stack_disjoint ks (p := max (off ks b) (off ks c)) hb hc ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)

/-- Two blocks on one side do not overlap. -/
def BlocksApart (a b : LeafBlock) : Prop :=
  a.side = b.side → a.offset + 2 ^ a.kappa ≤ b.offset ∨ b.offset + 2 ^ b.kappa ≤ a.offset

/-- **Sides laid out by `layout`: no two entries of the block list overlap.** `Tiling.disjoint` says this of two
different blocks; here of two places of the list. -/
theorem leafBlocks_apart (sides : List Side) (pub : Nat)
    (hlay : ∀ (s : Nat) (hs : s < sides.length), sides[s].2.1.offsets = (stackOffsets (kappas sides[s])).1) :
    (leafBlocks sides pub).Pairwise BlocksApart := by
  have hoff : ∀ s (hs : s < sides.length) b, sides[s].2.1.offsets.getD b 0 = off (kappas sides[s]) b := by
    intro s hs b; rw [hlay s hs]; rfl
  unfold leafBlocks
  rw [List.pairwise_flatMap]
  constructor
  · rintro ⟨sd, s⟩ hsd
    have hsd' := List.mem_zipIdx_iff_getElem?.mp hsd
    simp only at hsd'
    obtain ⟨hs, rfl⟩ := List.getElem?_eq_some_iff.mp hsd'
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij _
    have hi' : i < sides[s].1.length := by simpa using hi
    have hj' : j < sides[s].1.length := by simpa using hj
    simp only [List.getElem_zipIdx, leafBlock_offset, leafBlock_kappa, Nat.zero_add]
    rw [← kOf_kappas _ hi', ← kOf_kappas _ hj', hoff s hs, hoff s hs]
    exact stack_apart _ (by simpa using hi') (by simpa using hj') (by omega)
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij x hx y hy hside
    obtain ⟨bx, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨bz, -, rfl⟩ := List.mem_map.mp hy
    simp only [leafBlock_side, List.getElem_zipIdx, Nat.zero_add] at hside
    omega

/-- **A side's runs of padding leaves are disjoint**, each ending before the next starts. -/
theorem onesOf_apart {blocks : List LeafBlock} {lens : Nat → Nat} (ht : Tiling blocks lens)
    (hap : blocks.Pairwise BlocksApart) (s : Nat) :
    (onesOf (blocks.filter fun b ↦ b.side = s)).Pairwise fun r r' ↦ r.2 ≤ r'.1 := by
  have hsep : (onesOf (blocks.filter fun b ↦ b.side = s)).Pairwise
      fun r r' ↦ r.2 ≤ r'.1 ∨ r'.2 ≤ r.1 := by
    unfold onesOf
    refine List.Perm.pairwise (List.mergeSort_perm _ _).symm ?_ fun h ↦ h.symm
    rw [List.pairwise_map, List.pairwise_filter, List.pairwise_filter]
    refine hap.imp fun {a b} hab ha hb hka hkb ↦ ?_
    simp only [decide_eq_true_eq] at ha hb hka hkb
    have := hab (ha.trans hb.symm)
    show a.offset + 2 ^ a.kappa ≤ b.offset + b.rows ∨ b.offset + 2 ^ b.kappa ≤ a.offset + a.rows
    omega
  have hsort := (onesOf_spec (cols := #[]) ht s).2
  refine List.Pairwise.imp_of_mem (fun {r r'} hr hr' h ↦ ?_) (hsep.and hsort)
  have h1 := (onesOf_bounds ht s r hr).1
  have h2 := (onesOf_bounds ht s r' hr').1
  obtain ⟨h3 | h3, h4⟩ := h
  · exact h3
  · omega

/-- **`build_leaves`' runs are disjoint**, each ending before the next starts. -/
theorem buildLeaves_ones_apart (sides : List Side) (cols pub : Array (Array K))
    (hlay : ∀ (s : Nat) (hs : s < sides.length), sides[s].2.1.offsets = (stackOffsets (kappas sides[s])).1)
    (s : Nat) : (buildLeaves sides cols pub s).ones.Pairwise fun r r' ↦ r.2 ≤ r'.1 :=
  onesOf_apart (tiling_leafBlocks sides cols.size hlay) (leafBlocks_apart sides cols.size hlay) s

/-! ## The sizes -/

/-- The stack's log-size is the least that holds its blocks. -/
theorem stackOffsets_log (ks : List Nat) : (stackOffsets ks).2 = LeanVM.log2Ceil (total ks) :=
  ProverAsm.Model.End.stackOffsets_snd ks

theorem total_le (ks : List Nat) : total ks ≤ 2 ^ (stackOffsets ks).2 :=
  (ProverAsm.Model.End.log2Ceil_le_iff _ _).mp (Nat.le_of_eq (stackOffsets_log ks).symm)

/-- **A side's stacked leaves have `2^D` cells** when its blocks fit there. -/
theorem size_stackA (ks : List Nat) (tab : Nat → Array E) (D : Nat)
    (hsz : ∀ b < ks.length, (tab b).size = 2 ^ kOf ks b) (hD : total ks ≤ 2 ^ D) :
    (stackA ks tab D).size = 2 ^ D := by
  have hb : ((blockOrder ks).foldl (fun acc b ↦ acc ++ tab b) #[]).size = total ks := by
    rw [size_foldl_append, ← pre_length]
    unfold pre
    rw [← length_blockOrder, List.take_length]
    simp only [Array.size_empty, Nat.zero_add]
    congr 1
    apply List.map_congr_left
    intro b hb
    exact hsz b (blockOrder_lt ks hb)
  unfold stackA
  dsimp only
  rw [Array.size_append, Array.size_replicate, hb]
  omega

/-- The framework blocks' log-sizes on the push and pull sides. -/
abbrev frameworkLogs (layout : Layout) : List Nat := [0, layout.logMemory, layout.logBytecode]

/-- **`busFast`'s leaf arrays have `2^D` cells**, `D` the push side's depth. -/
theorem size_busLeaves (layout : Layout) (cols : Array (Array K)) (w : List E) (β : E)
    (hpull : total (sideLogs (frameworkLogs layout) layout.pull) ≤
      2 ^ (busLayout (frameworkLogs layout) layout.push).depth)
    (hcount : total (sideLogs [] layout.count) ≤ 2 ^ (busLayout (frameworkLogs layout) layout.push).depth)
    {s : Nat} (hs : s < 3) :
    ((busLeaves layout cols w β).getD s #[]).size = 2 ^ (busLayout (frameworkLogs layout) layout.push).depth := by
  have htab : ∀ (fw : List Nat) (Bs : List BusBlock) (β' : E) (w' : List E) (k : Nat), k < Bs.length →
      (tableTabA cols β' w' (Bs.getD k default)).size = 2 ^ kOf (sideLogs fw Bs) (k + fw.length) :=
    fun fw Bs β' w' k hk ↦ by rw [tableTabA_size]; unfold sideLogs; rw [kOf_tables _ hk]
  match s, hs with
  | 0, _ =>
    refine size_stackA (sideLogs (frameworkLogs layout) layout.push) _ _ (fun b hb ↦ ?_) (total_le _)
    match b with
    | 0 => rfl
    | 1 => simp [pushTabA, memTabA, kOf, sideLogs]
    | 2 => simp [pushTabA, bcTabA, kOf, sideLogs]
    | k + 3 =>
      have hk : k < layout.push.length := by simp [sideLogs] at hb; omega
      exact htab (frameworkLogs layout) _ β w k hk
  | 1, _ =>
    refine size_stackA (sideLogs (frameworkLogs layout) layout.pull) _ _ (fun b hb ↦ ?_) hpull
    match b with
    | 0 => rfl
    | 1 => simp [pullTabA, memTabA, kOf, sideLogs]
    | 2 => simp [pullTabA, bcTabA, kOf, sideLogs]
    | k + 3 =>
      have hk : k < layout.pull.length := by simp [sideLogs] at hb; omega
      exact htab (frameworkLogs layout) _ β w k hk
  | 2, _ =>
    refine size_stackA (sideLogs [] layout.count) _ _ (fun b hb ↦ ?_) hcount
    have hk : b < layout.count.length := by simpa [sideLogs] using hb
    exact htab [] layout.count 0 [1] b hk

/-- A side stores at least one leaf, and at most `2^D` when its blocks fit there. -/
theorem sideLen_bounds (sd : Side) {D : Nat} (h : total (kappas sd) ≤ 2 ^ D) :
    0 < sideLen sd ∧ sideLen sd ≤ 2 ^ D := by
  by_cases he : sd.1 = []
  · have h1 : sideLen sd = 1 := by unfold sideLen; simp [he]
    rw [h1]
    exact ⟨Nat.one_pos, Nat.one_le_two_pow⟩
  · rw [sideLen_eq sd he]
    have hl : 0 < (kappas sd).length := by rw [List.length_map]; exact List.length_pos_iff.mpr he
    have h1 := off_add_le_total (kappas sd) hl
    have h2 := Nat.two_pow_pos (kOf (kappas sd) 0)
    exact ⟨by omega, h⟩

section

variable (layout : Layout) (tp tl tc : List Block) (w : List E) (β : E)

/-- `prove_balance`'s sides are laid out by `layout`. -/
theorem balanceSides_laid : ∀ (s : Nat) (hs : s < (balanceSides layout tp tl tc w β).length),
    (balanceSides layout tp tl tc w β)[s].2.1.offsets =
      (stackOffsets (kappas (balanceSides layout tp tl tc w β)[s])).1 := by
  intro s hs
  match s, hs with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

variable {layout tp tl tc}

/-- **`build_leaves` stores between one and `2^D` leaves of each tree**, `D` the push side's depth. -/
theorem size_values (cols pub : Array (Array K)) (hp : tp.map (·.kappa) = layout.push.map (·.logRows))
    (hl : tl.map (·.kappa) = layout.pull.map (·.logRows)) (hc : tc.map (·.kappa) = layout.count.map (·.logRows))
    (hpull : total (sideLogs (frameworkLogs layout) layout.pull) ≤
      2 ^ (busLayout (frameworkLogs layout) layout.push).depth)
    (hcount : total (sideLogs [] layout.count) ≤ 2 ^ (busLayout (frameworkLogs layout) layout.push).depth)
    {s : Nat} (hs : s < 3) :
    0 < (buildLeaves (balanceSides layout tp tl tc w β) cols pub s).values.size ∧
      (buildLeaves (balanceSides layout tp tl tc w β) cols pub s).values.size ≤
        2 ^ (busLayout (frameworkLogs layout) layout.push).depth := by
  rw [(buildLeaves_target (balanceSides layout tp tl tc w β) cols pub (balanceSides_laid layout tp tl tc w β) s).1]
  apply sideLen_bounds
  match s, hs with
  | 0, _ =>
    have hk : kappas ((balanceSides layout tp tl tc w β).getD 0 default) =
        sideLogs (frameworkLogs layout) layout.push := by
      show (pushFramework layout.logMemory layout.logBytecode ++ tp).map (·.kappa) = _
      rw [List.map_append, hp]; rfl
    rw [hk]; exact total_le _
  | 1, _ =>
    have hk : kappas ((balanceSides layout tp tl tc w β).getD 1 default) =
        sideLogs (frameworkLogs layout) layout.pull := by
      show (pullFramework layout.logMemory layout.logBytecode ++ tl).map (·.kappa) = _
      rw [List.map_append, hl]; rfl
    rw [hk]; exact hpull
  | 2, _ =>
    have hk : kappas ((balanceSides layout tp tl tc w β).getD 2 default) = sideLogs [] layout.count := hc
    rw [hk]; exact hcount

/-- **The push side's stored leaves give the depth.** -/
theorem log2Ceil_values (cols pub : Array (Array K)) (hp : tp.map (·.kappa) = layout.push.map (·.logRows)) :
    (busLayout (frameworkLogs layout) layout.push).depth =
      LeanVM.log2Ceil (buildLeaves (balanceSides layout tp tl tc w β) cols pub 0).values.size := by
  rw [(buildLeaves_target (balanceSides layout tp tl tc w β) cols pub (balanceSides_laid layout tp tl tc w β) 0).1]
  have hk : kappas ((balanceSides layout tp tl tc w β).getD 0 default) =
      sideLogs (frameworkLogs layout) layout.push := by
    show (pushFramework layout.logMemory layout.logBytecode ++ tp).map (·.kappa) = _
    rw [List.map_append, hp]; rfl
  have hne : ((balanceSides layout tp tl tc w β).getD 0 default).1 ≠ [] := by
    show pushFramework layout.logMemory layout.logBytecode ++ tp ≠ []
    simp [pushFramework]
  rw [sideLen_eq _ hne, hk]
  exact stackOffsets_log _

end

end ProverAsm.Model.Bus.Leaves

end
