module

public import ProverAsm.Bus.X64.Balance.Serial.Mdl
public import ProverAsm.Bus.X64.Balance.Leaves.Job
public import ProverAsm.Model.Bus.Leaves.BalanceBlocks
import ProverAsm.Model.Bus.Leaves.Stack
import ProverAsm.Model.End.WitnessFits
import ProverAsm.Heavy

/-!
# What the three trees of `prove_balance` hold

- `HonestRoots`: the push and the pull tree of an honest run have one root. `Proofs/prover_end` proves it (`ProverEnd.honestRoots`): that the bus of an execution balances is a theorem of `lean_vm`, which this project does not import.
- `leavesM`: the specification's `Leaves` of a side, as lists: every slot after the serial pass, and the ranges of ones.
- `leavesOf_tree`: they are the leaves of the product tree of `sideLeaves`, what `prove_products_with` asks (`LeavesOf`).
-/

namespace ProverAsm.Bus.X64.Balance.Trees

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier
open ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Bus.X64.Balance.Serial
open ProverAsm.Model.Bus.Leaves hiding off
open ProverAsm.Model.Bus.Stages (BusState busDepth sideLeaves)
open ProverAsm.Bus.X64.Balance.Decompose (push pull count sideBlks)

@[expose] public section

/-- **The push and the pull tree of an honest run have one root**, at each weights and each `β`. -/
def HonestRoots : Prop := ∀ L cols, HonestBus L cols → ∀ (w : List E) (beta : E), w.length = 16 → rootOf (busDepth L) (sideLeaves L cols w beta 1) = rootOf (busDepth L) (sideLeaves L cols w beta 0)

/-- The scalars of an array all of whose slots are written. -/
def scal (xs : Array (Option E)) : List E := xs.toList.map (·.getD 0)

/-- Side `l`'s `Leaves`. -/
def leavesM (a : BalanceArgs) (s : BusState) (l : Nat) : LeafVecs := ⟨scal (treeM a s l).values, scal (treeM a s l).fours, scal (treeM a s l).sixteens, (treeM a s l).ones⟩

/-- Two ranges with no element in common. -/
def RApart (r r' : Nat × Nat) : Prop := r.2 ≤ r'.1 ∨ r'.2 ≤ r.1

end

public section

/-! ## Scalars and slots -/

theorem scal_length (xs : Array (Option E)) : (scal xs).length = xs.size := by simp [scal]

theorem scal_get {xs : Array (Option E)} {i : Nat} {v : E} (h : xs[i]? = some (some v)) (d : E) : (scal xs).getD i d = v := by
  unfold scal
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList, h]
  rfl

theorem scal_hi {xs : Array (Option E)} {i : Nat} (h : xs.size ≤ i) (d : E) : (scal xs).getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [scal_length]; exact h)]
  rfl

/-- An array all of whose slots are written is its scalars. -/
theorem scal_some {xs : Array (Option E)} (h : ∀ i < xs.size, ∃ v, xs[i]? = some (some v)) : ((scal xs).map some).toArray = xs := by
  apply Array.ext_getElem?
  intro i
  by_cases hi : i < xs.size
  · obtain ⟨v, hv⟩ := h i hi
    rw [hv]
    simp [scal, hv]
  · have hz : ((scal xs).map some).toArray.size = xs.size := by rw [List.size_toArray, List.length_map, scal_length]
    rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

/-! ## The product tree's layers -/

theorem layer_four {P : Array E} {i : Nat} (hi : 4 * i + 3 < P.size) : (mulPairsA (mulPairsA P)).getD i 0 = target4 (fun p ↦ P.getD p 1) i := by
  have h1 := ProverAsm.Model.Gkr.size_mulPairsA P
  have e1 := ProverAsm.Model.Gkr.getD_mulPairsA (mulPairsA P) (i := i) (by omega) 0
  have q1 := ProverAsm.Model.Gkr.getD_mulPairsA P (i := 2 * i) (by omega) 0
  have q2 := ProverAsm.Model.Gkr.getD_mulPairsA P (i := 2 * i + 1) (by omega) 0
  have g : ∀ j, j < P.size → P.getD j 0 = P.getD j 1 := fun j hj ↦ by simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj]
  rw [e1, q1, q2, g _ (by omega), g _ (by omega), g _ (by omega), g _ (by omega)]
  unfold target4
  simp only [show 2 * (2 * i) = 4 * i by omega, show 2 * (2 * i + 1) = 4 * i + 2 by omega, Nat.add_assoc]

theorem layers_two {D : Nat} {P : Array E} (h : 2 ≤ D) : (treeLayers D P).getD 2 #[] = mulPairsA (mulPairsA P) := by
  obtain ⟨D, rfl⟩ : ∃ D', D = D' + 2 := ⟨D - 2, by omega⟩
  cases D <;> rfl

theorem layers_four {D : Nat} {P : Array E} (h : 4 ≤ D) : (treeLayers D P).getD 4 #[] = mulPairsA (mulPairsA (mulPairsA (mulPairsA P))) := by
  obtain ⟨D, rfl⟩ : ∃ D', D = D' + 4 := ⟨D - 4, by omega⟩
  cases D <;> rfl

/-- **The levels of a tree** from its stored cells: leaves, products of four and of sixteen. -/
theorem stores_levels {D n : Nat} {P : Array E} {v f x : Array (Option E)} (hP : P.size = 2 ^ D) (h0 : 0 < n) (hn : n ≤ 2 ^ D) (hv : v.size = n) (gv : ∀ p < n, v[p]? = some (some (P.getD p 1))) (hone : ∀ p, n ≤ p → P.getD p 1 = 1)
    (hf : f.size = (n + 3) / 4) (gf : ∀ q < (n + 3) / 4, f[q]? = some (some (target4 (fun p ↦ P.getD p 1) q))) (hx : x.size = (n + 15) / 16) (gx : ∀ q < (n + 15) / 16, x[q]? = some (some (target4 (target4 fun p ↦ P.getD p 1) q))) :
    StoresLevel (scal v) P ∧ (2 ≤ D → StoresLevel (scal f) ((treeLayers D P).getD 2 #[])) ∧ (4 ≤ D → StoresLevel (scal x) ((treeLayers D P).getD 4 #[])) := by
  have hone4 : ∀ q, (n + 3) / 4 ≤ q → target4 (fun p ↦ P.getD p 1) q = 1 := fun q hq ↦ target4_ones fun j _ ↦ hone _ (by omega)
  have z2 : (mulPairsA (mulPairsA P)).size = P.size / 4 := by rw [ProverAsm.Model.Gkr.size_mulPairsA, ProverAsm.Model.Gkr.size_mulPairsA]; omega
  refine ⟨⟨by rw [scal_length]; omega, by rw [scal_length]; omega, fun i hi ↦ ?_⟩, fun hD ↦ ?_, fun hD ↦ ?_⟩
  · have e : P.getD i 0 = P.getD i 1 := by simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]
    rw [e]
    by_cases h : i < n
    · exact (scal_get (gv i h) 1).symm
    · rw [hone i (by omega), scal_hi (by omega)]
  · have h4 : 4 ∣ 2 ^ D := (Nat.pow_dvd_pow 2 hD : 2 ^ 2 ∣ 2 ^ D)
    rw [layers_two hD]
    refine ⟨by rw [scal_length]; omega, by rw [scal_length, z2]; omega, fun i hi ↦ ?_⟩
    rw [z2] at hi
    rw [layer_four (by omega)]
    by_cases h : i < (n + 3) / 4
    · exact (scal_get (gf i h) 1).symm
    · rw [hone4 i (by omega), scal_hi (by omega)]
  · have h4 : 16 ∣ 2 ^ D := (Nat.pow_dvd_pow 2 hD : 2 ^ 4 ∣ 2 ^ D)
    have z4 : (mulPairsA (mulPairsA (mulPairsA (mulPairsA P)))).size = P.size / 16 := by rw [ProverAsm.Model.Gkr.size_mulPairsA, ProverAsm.Model.Gkr.size_mulPairsA, z2]; omega
    rw [layers_four hD]
    refine ⟨by rw [scal_length]; omega, by rw [scal_length, z4]; omega, fun i hi ↦ ?_⟩
    rw [z4] at hi
    rw [layer_four (by omega)]
    have e : target4 (fun p ↦ (mulPairsA (mulPairsA P)).getD p 1) i = target4 (target4 fun p ↦ P.getD p 1) i := by
      refine target4_congr fun j hj ↦ ?_
      have hs : 4 * i + j < (mulPairsA (mulPairsA P)).size := by omega
      rw [← layer_four (by omega)]
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hs]
    rw [e]
    by_cases h : i < (n + 15) / 16
    · exact (scal_get (gx i h) 1).symm
    · rw [scal_hi (by omega)]
      exact target4_ones fun j _ ↦ hone4 _ (by omega)

/-! ## The ranges of ones -/

/-- **The ranges are pairwise apart**: the blocks tile the side. -/
theorem ones_apart {blocks : List LeafBlock} {lens : Nat → Nat} (ht : Tiling blocks lens) (hnd : blocks.Nodup) (s : Nat) :
    (onesOf (blocks.filter fun b ↦ b.side = s)).Pairwise (fun r r' ↦ r.2 ≤ r'.1) ∧ ∀ r ∈ onesOf (blocks.filter fun b ↦ b.side = s), r.1 < r.2 := by
  have hlt : ∀ r ∈ onesOf (blocks.filter fun b ↦ b.side = s), r.1 < r.2 := fun r hr ↦ by
    unfold onesOf at hr
    rw [List.mem_mergeSort] at hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
    rw [List.mem_filter, decide_eq_true_iff] at hb
    have := hb.2.2
    show _ + _ < _ + _
    omega
  refine ⟨?_, hlt⟩
  have h1 : (onesOf (blocks.filter fun b ↦ b.side = s)).Pairwise RApart := by
    unfold onesOf
    refine (List.Perm.pairwise_iff (fun h ↦ h.symm) (List.mergeSort_perm _ _)).mpr (List.pairwise_map.mpr ?_)
    refine ((hnd.filter _).filter _).imp_of_mem fun {a b} ha hb hne ↦ ?_
    rw [List.mem_filter, List.mem_filter, decide_eq_true_iff, decide_eq_true_iff] at ha hb
    obtain ⟨⟨ha, rfl⟩, -, ha2⟩ := ha
    obtain ⟨⟨hb, hs⟩, -, hb2⟩ := hb
    by_contra hc
    unfold RApart at hc
    simp only [not_or, Nat.not_le] at hc
    refine hne (ht.disjoint a ha b hb (max (a.offset + a.rows) (b.offset + b.rows)) ?_ ?_)
    · rw [LeafBlock.holds_iff]
      exact ⟨rfl, by omega, by omega⟩
    · rw [LeafBlock.holds_iff]
      exact ⟨hs, by omega, by omega⟩
  have h2 := (onesOf_spec (cols := #[]) ht s).2
  refine (h1.and h2).imp_of_mem fun {a b} ha hb h ↦ ?_
  have := hlt b hb
  rcases h.1 with h' | h'
  · exact h'
  · have := h.2
    omega

/-- The blocks of laid-out sides are pairwise different: each has its side and its place. -/
theorem blocks_nodup (sides : List ProverAsm.Model.Bus.Leaves.Side) (pub : Nat) (hlay : ∀ (s : Nat) (hs : s < sides.length), sides[s].2.1.offsets = (stackOffsets (kappas sides[s])).1) : (leafBlocks sides pub).Nodup := by
  have hp : ∀ n, 0 < 2 ^ n := fun n ↦ Nat.two_pow_pos n
  unfold leafBlocks
  rw [List.nodup_flatMap]
  refine ⟨fun sd hsd ↦ ?_, ?_⟩
  · obtain ⟨sd, s⟩ := sd
    have hsd' := List.mem_zipIdx_iff_getElem?.mp hsd
    simp only at hsd'
    obtain ⟨hs, rfl⟩ := List.getElem?_eq_some_iff.mp hsd'
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
    simp only [List.length_map, List.length_zipIdx] at hi hj
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    intro h
    have ho := congrArg LeafBlock.offset h
    have hk := congrArg LeafBlock.kappa h
    simp only [leafBlock_offset, leafBlock_kappa] at ho hk
    rw [hlay s hs] at ho
    have hl : (kappas sides[s]).length = sides[s].1.length := by simp
    have hi' : i < (kappas sides[s]).length := by omega
    have hj' : j < (kappas sides[s]).length := by omega
    have e : ∀ b, (stackOffsets (kappas sides[s])).1.getD b 0 = ProverAsm.Model.Bus.Leaves.off (kappas sides[s]) b := fun b ↦ rfl
    rw [e, e] at ho
    have hpi := hp (kOf (kappas sides[s]) i)
    have hpj := hp (kOf (kappas sides[s]) j)
    have := stack_disjoint (kappas sides[s]) hi' hj' (p := ProverAsm.Model.Bus.Leaves.off (kappas sides[s]) i) ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩
    omega
  · refine List.pairwise_iff_getElem.mpr fun i j hi hj hij x hx hx' ↦ ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, h⟩ := List.mem_map.mp hx'
    have := congrArg LeafBlock.side h
    simp only [leafBlock_side, List.getElem_zipIdx, Nat.zero_add] at this
    omega

/-! ## The sides of an honest run -/

section
variable {a : BalanceArgs} {s : BusState} {l : Nat}

/-- **The number of leaves that a side stores**: one for a side with no block, else its blocks' heights. -/
theorem lenOf_eq (a : BalanceArgs) (s : BusState) (hl : l < 3) : lenOf a s l = if (sideBlks a l).length = 0 then 1 else ((sideBlks a l).map fun b ↦ 2 ^ b.kappa).sum := by
  have key : ∀ (bs : List ProverAsm.Model.Bus.Balance.Block), (if (bs.map ofBalanceBlock).isEmpty then 1 else ((bs.map ofBalanceBlock).map fun blk ↦ 2 ^ blk.kappa).sum) = if bs.length = 0 then 1 else (bs.map fun b ↦ 2 ^ b.kappa).sum := fun bs ↦ by
    cases bs with
    | nil => rfl
    | cons b bs => simp [ofBalanceBlock, Function.comp_def]
  interval_cases l
  · exact key (push a)
  · exact key (pull a)
  · exact key (count a)

end

/-! ## The depth -/

/-- The total of a side's blocks, the framework's log-sizes `fw` first. -/
theorem side_total (fw : List Nat) (Bs : List BusBlock) : ((sideLogs fw Bs).map (2 ^ ·)).sum = (fw.map (2 ^ ·)).sum + (Bs.map fun b ↦ 2 ^ b.logRows).sum := by
  simp [sideLogs, Function.comp_def]

theorem const_sum {α : Type} (xs : List α) (n : Nat) : (xs.map fun _ ↦ n).sum = xs.length * n := by simp

theorem flat_sum {α β : Type} (f : α → List β) (g : β → Nat) : ∀ l : List α, ((l.flatMap f).map g).sum = (l.map fun x ↦ ((f x).map g).sum).sum
  | [] => rfl
  | x :: l => by rw [List.flatMap_cons, List.map_append, List.sum_append, flat_sum f g l]; rfl

theorem sum_le_sum {α : Type} (f f' : α → Nat) : ∀ l : List α, (∀ x ∈ l, f x ≤ f' x) → (l.map f).sum ≤ (l.map f').sum
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    have h1 := h x List.mem_cons_self
    have h2 := sum_le_sum f f' l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A table pushes as often as it pulls, and counts at most as often. -/
theorem flushes_count : ∀ t ∈ tables, t.flushes.pull.length = t.flushes.push.length ∧ t.countColumns.length ≤ t.flushes.push.length := by
  have h1 : (tables.all fun t ↦ Nat.beq t.flushes.pull.length t.flushes.push.length) = true := by decide +kernel
  have h2 : ((tables.zip ProverAsm.Model.Layout.countColumnsRs).all fun x ↦ Nat.ble x.2.length x.1.flushes.push.length) = true := by decide +kernel
  intro t ht
  refine ⟨Nat.eq_of_beq_eq_true (List.all_eq_true.mp h1 t ht), ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  rw [ProverAsm.Model.Layout.countColumnsRs_eq] at h2
  have h3 := List.all_eq_true.mp h2 (tables[i], tables[i].countColumns) (List.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp⟩)
  exact Nat.le_of_ble_eq_true h3

/-- **The pull side has as many leaves as the push side, the count side no more.** -/
theorem blocks_total (heights rows : List Nat) : (((busBlocks heights rows).2.1.map fun b ↦ 2 ^ b.logRows).sum = ((busBlocks heights rows).1.map fun b ↦ 2 ^ b.logRows).sum) ∧
    ((busBlocks heights rows).2.2.map fun b ↦ 2 ^ b.logRows).sum ≤ ((busBlocks heights rows).1.map fun b ↦ 2 ^ b.logRows).sum := by
  simp only [busBlocks, flat_sum, List.map_map, Function.comp_def, const_sum]
  refine ⟨congrArg List.sum (List.map_congr_left fun x hx ↦ ?_), sum_le_sum _ _ _ fun x hx ↦ ?_⟩
  · rw [(flushes_count x.1 (List.of_mem_zip hx).1).1]
  · exact Nat.mul_le_mul_right _ (flushes_count x.1 (List.of_mem_zip hx).1).2

/-- A side's leaves fill the tree. -/
theorem stackA_size {ks : List Nat} {tab : Nat → Array E} {D : Nat} (hsz : ∀ b < ks.length, (tab b).size = 2 ^ kOf ks b) (hD : (ks.map (2 ^ ·)).sum ≤ 2 ^ D) : (stackA ks tab D).size = 2 ^ D := by
  have h1 : ((blockOrder ks).foldl (fun acc b ↦ acc ++ tab b) #[]).size = (ks.map (2 ^ ·)).sum := by
    rw [size_foldl_append]
    have e : (blockOrder ks).map (fun b ↦ (tab b).size) = (blockOrder ks).map fun b ↦ 2 ^ kOf ks b := List.map_congr_left fun b hb ↦ hsz b (blockOrder_lt ks hb)
    rw [e, ((blockOrder_perm ks).map _).sum_nat]
    have e2 : (List.range ks.length).map (fun b ↦ 2 ^ kOf ks b) = ks.map (2 ^ ·) := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      have : i < ks.length := by simpa using h1
      simp [kOf, List.getD_eq_getElem?_getD, this]
    rw [e2]
    simp
  unfold stackA
  simp only [Array.size_append, Array.size_replicate, h1]
  omega

/-- **The sides of an honest run**: its blocks are `busBlocks` of some heights. -/
theorem honest_blocks {L : Layout} {cols : Array (Array K)} (h : HonestBus L cols) : ∃ heights rows, (L.push, L.pull, L.count) = busBlocks heights rows := by
  obtain ⟨prog, input, t, W, hW, rfl, -⟩ := h
  obtain ⟨⟨lm, hb⟩, -⟩ := witness_build hW
  exact ⟨_, _, (ProverAsm.Model.Layout.buildLayout_some hb).2.2.2.1.symm⟩

/-- The push side's leaves, which fix the depth. -/
@[expose] def pushTotal (L : Layout) : Nat := 1 + 2 ^ L.logMemory + 2 ^ L.logBytecode + (L.push.map fun b ↦ 2 ^ b.logRows).sum

theorem busDepth_eq (L : Layout) : busDepth L = LeanVM.log2Ceil (pushTotal L) := by
  have e : busDepth L = (stackOffsets (sideLogs [0, L.logMemory, L.logBytecode] L.push)).2 := rfl
  rw [e, ProverAsm.Model.End.stackOffsets_snd, side_total]
  congr 1
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pushTotal]
  omega

theorem pushTotal_le (L : Layout) : pushTotal L ≤ 2 ^ busDepth L := by
  rw [busDepth_eq]
  exact (ProverAsm.Model.End.log2Ceil_le_iff _ _).mp le_rfl

/-- The trees have a level above the leaves. -/
theorem busDepth_pos (L : Layout) : 0 < busDepth L := by
  have h1 := pushTotal_le L
  have h2 := Nat.two_pow_pos L.logMemory
  by_contra hc
  have : busDepth L = 0 := by omega
  rw [this] at h1
  unfold pushTotal at h1
  have h3 := Nat.two_pow_pos L.logBytecode
  omega

/-- **Each side fits in the tree.** -/
theorem sides_fit {L : Layout} {cols : Array (Array K)} (h : HonestBus L cols) :
    ((sideLogs [0, L.logMemory, L.logBytecode] L.push).map (2 ^ ·)).sum = pushTotal L ∧ ((sideLogs [0, L.logMemory, L.logBytecode] L.pull).map (2 ^ ·)).sum = pushTotal L ∧ ((sideLogs [] L.count).map (2 ^ ·)).sum ≤ pushTotal L := by
  obtain ⟨hs, rs, e⟩ := honest_blocks h
  have hb := blocks_total hs rs
  rw [← e] at hb
  obtain ⟨b1, b2⟩ := hb
  simp only at b1 b2
  simp only [side_total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pushTotal, Nat.pow_zero]
  have p1 := Nat.two_pow_pos L.logMemory
  have p2 := Nat.two_pow_pos L.logBytecode
  exact ⟨by omega, by omega, by omega⟩

theorem sideLeaves_size {L : Layout} {cols : Array (Array K)} (h : HonestBus L cols) (w : List E) (beta : E) : ∀ l : Fin 3, (sideLeaves L cols w beta l).size = 2 ^ busDepth L := by
  obtain ⟨f0, f1, f2⟩ := sides_fit h
  have hd := pushTotal_le L
  have hsz : ∀ (fw : List Nat) (Bs : List BusBlock) (β' : E) (w' : List E) (k : Nat), k < Bs.length → (tableTabA cols β' w' (Bs.getD k default)).size = 2 ^ kOf (sideLogs fw Bs) (k + fw.length) :=
    fun fw Bs β' w' k hk ↦ by rw [tableTabA_size]; unfold sideLogs; rw [kOf_tables _ hk]
  intro l
  match l with
  | 0 =>
    refine stackA_size (ks := sideLogs [0, L.logMemory, L.logBytecode] L.push) (fun b hb ↦ ?_) (show _ ≤ 2 ^ busDepth L by omega)
    match b with
    | 0 => rfl
    | 1 => simp [pushTabA, memTabA, kOf, sideLogs]
    | 2 => simp [pushTabA, bcTabA, kOf, sideLogs]
    | k + 3 => exact hsz [0, L.logMemory, L.logBytecode] _ beta w k (by simp [sideLogs] at hb; omega)
  | 1 =>
    refine stackA_size (ks := sideLogs [0, L.logMemory, L.logBytecode] L.pull) (fun b hb ↦ ?_) (show _ ≤ 2 ^ busDepth L by omega)
    match b with
    | 0 => rfl
    | 1 => simp [pullTabA, memTabA, kOf, sideLogs]
    | 2 => simp [pullTabA, bcTabA, kOf, sideLogs]
    | k + 3 => exact hsz [0, L.logMemory, L.logBytecode] _ beta w k (by simp [sideLogs] at hb; omega)
  | 2 =>
    refine stackA_size (ks := sideLogs [] L.count) (fun b hb ↦ ?_) (show _ ≤ 2 ^ busDepth L by omega)
    exact hsz [] _ 0 [1] b (by simpa [sideLogs] using hb)

/-! ## The leaves of `prove_products_with` -/

section
variable {a : BalanceArgs} {s : BusState} {l : Nat}

/-- **The leaves that a side stores**: the push side's fix the depth, and no side has more. -/
theorem lenOf_fit (h : HonestBus a.L a.colsA) (hl : l < 3) : lenOf a s l ≤ 2 ^ busDepth a.L ∧ LeanVM.log2Ceil (lenOf a s 0) = busDepth a.L := by
  obtain ⟨f0, f1, f2⟩ := sides_fit h
  have hd := pushTotal_le a.L
  rw [side_total] at f0 f1 f2
  have e : ∀ (fb : List ProverAsm.Model.Bus.Balance.Block) (Bs : List BusBlock), ((fb ++ Bs.map ProverAsm.Model.Bus.Balance.tableBlock).map fun b ↦ 2 ^ b.kappa).sum = (fb.map fun b ↦ 2 ^ b.kappa).sum + (Bs.map fun b ↦ 2 ^ b.logRows).sum := fun fb Bs ↦ by
    simp [List.map_map, Function.comp_def, ProverAsm.Model.Bus.Balance.tableBlock]
  have n0 : lenOf a s 0 = pushTotal a.L := by
    rw [lenOf_eq a s (by decide), ite_eq_right (by show ¬ (_ ++ _ : List _).length = 0; rw [List.length_append]; exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (show 0 < 3 by decide) (Nat.le_add_right _ _))), ← f0]
    exact e _ _
  have n1 : lenOf a s 1 = pushTotal a.L := by
    rw [lenOf_eq a s (by decide), ite_eq_right (by show ¬ (_ ++ _ : List _).length = 0; rw [List.length_append]; exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (show 0 < 3 by decide) (Nat.le_add_right _ _))), ← f1]
    exact e _ _
  have n2 : lenOf a s 2 ≤ 2 ^ busDepth a.L := by
    rw [lenOf_eq a s (by decide)]
    split
    · exact Nat.one_le_two_pow
    · refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans f2 hd)
      exact (e [] _)
  refine ⟨?_, by rw [n0, busDepth_eq]⟩
  interval_cases l
  · rw [n0]; exact hd
  · rw [n1]; exact hd
  · exact n2

theorem leaves_getD (L : Layout) (cols : Array (Array K)) (w : List E) (beta : E) (l : Fin 3) : (busLeaves L cols w beta).getD l #[] = sideLeaves L cols w beta l := by
  unfold sideLeaves ProverAsm.Model.Bus.Balance.specLeaves busLeaves
  generalize stackA _ _ _ = x
  generalize stackA _ _ _ = y
  generalize stackA _ _ _ = z
  fin_cases l <;> rfl

theorem sidesM_eq (a : BalanceArgs) (s : BusState) : sidesM a s = busSides
      ((ProverAsm.Model.Bus.Balance.frameworkPush a.L.logMemory a.L.logBytecode ++ a.L.push.map ProverAsm.Model.Bus.Balance.tableBlock).map ofBalanceBlock)
      ((ProverAsm.Model.Bus.Balance.frameworkPull a.L.logMemory a.L.logBytecode ++ a.L.pull.map ProverAsm.Model.Bus.Balance.tableBlock).map ofBalanceBlock)
      ((a.L.count.map ProverAsm.Model.Bus.Balance.tableBlock).map ofBalanceBlock) s.w.toArray s.beta := rfl

/-- **The `Leaves` of side `l` are those of the product tree of the specification's leaves.** -/
theorem leavesOf_tree (h : HonestBus a.L a.colsA) (l : Fin 3) : LeavesOf (sideLeaves a.L a.colsA s.w s.beta l) (busDepth a.L) (leavesM a s l) := by
  have hP := sideLeaves_size h s.w s.beta l
  have hfit := (lenOf_fit (s := s) h l.isLt).1
  have ht := tiling_leafBlocks (sidesM a s) a.cols.length (sides_offsets a s)
  have hsz : (treeM a s l).values.size = lenOf a s l := by rw [show (treeM a s l).values = valsM a s l from tree_vals a s l]; exact valsM_size a s l
  have hones : (treeM a s l).ones = onesOf ((lbsOf a s).filter fun b ↦ b.side = l) := by rw [tree_eq]
  have hap := ones_apart ht (blocks_nodup (sidesM a s) a.cols.length (sides_offsets a s)) l
  obtain ⟨prog, input, t, W, hW, hL, hc⟩ := h
  have eT : treeM a s l = buildLeaves (balanceSides W.layout (tableBlocks W.layout.push) (tableBlocks W.layout.pull) (tableBlocks W.layout.count) s.w s.beta) W.cols (publicCols W.layout.bytecode.toArray) l := by
    rw [← balance_sides_witness hW, ← hL, ← hc, ← sidesM_eq, treeM]
  have e1 : (busLeaves W.layout W.cols s.w s.beta).getD l #[] = sideLeaves a.L a.colsA s.w s.beta l := by
    have e := leaves_getD a.L a.colsA s.w s.beta l
    rw [hL, hc] at e ⊢
    exact e
  have g := buildLeaves_busFast_witness hW s.w s.beta l.isLt
  dsimp only at g
  rw [← eT, e1, hsz] at g
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, -⟩ := g
  obtain ⟨r1, r2, r3⟩ := stores_levels hP (lenOf_pos a s l) hfit hsz g1 g2 g3 g4 g5 g6
  refine ⟨hP, r1, r2, r3, ?_, fun r hr ↦ ⟨?_, g7 r hr⟩⟩
  · show (treeM a s l).ones.Pairwise _
    rw [hones]; exact hap.1
  · have hr : r ∈ (treeM a s l).ones := hr
    rw [hones] at hr
    exact hap.2 r hr

/-- **Each range ends in the tree**: it lies in a block, and the block in the side's leaves. -/
theorem ones_le (h : HonestBus a.L a.colsA) (l : Fin 3) : ∀ r ∈ (leavesM a s l).ones, r.2 ≤ 2 ^ busDepth a.L := fun r hr ↦ by
  have hr : r ∈ (treeM a s l).ones := hr
  rw [tree_eq] at hr
  unfold onesOf at hr
  rw [List.mem_mergeSort] at hr
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
  rw [List.mem_filter, List.mem_filter, decide_eq_true_iff] at hb
  obtain ⟨⟨hb, hs⟩, -⟩ := hb
  have h1 := (tiling_leafBlocks (sidesM a s) a.cols.length (sides_offsets a s)).inside b hb
  have h2 := (lenOf_fit (s := s) h (show b.side < 3 by rw [hs]; exact l.isLt)).1
  exact Nat.le_trans h1 h2

/-- Every slot after the serial pass is a scalar. -/
theorem levels2_scal {k : Nat} (hk : k < 3) : ((scal (levelAt (levels2 a s) k l)).map some).toArray = levelAt (levels2 a s) k l := by
  have hg := buildLeaves_target (sidesM a s) a.colsA (publicCols a.L.bytecode.toArray) (sides_offsets a s) l
  obtain ⟨g1, g2, -, g3, g4, g5, g6, -⟩ := hg
  refine scal_some fun i hi ↦ ?_
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · have hi : i < (treeM a s l).values.size := hi
    exact ⟨_, g2 i (by have e : (treeM a s l).values.size = _ := g1; omega)⟩
  · have hi : i < (treeM a s l).fours.size := hi
    exact ⟨_, g4 i (by have e : (treeM a s l).fours.size = _ := g3; omega)⟩
  · have hi : i < (treeM a s l).sixteens.size := hi
    exact ⟨_, g6 i (by have e : (treeM a s l).sixteens.size = _ := g5; omega)⟩

end

#guard_axioms leavesOf_tree
#guard_axioms levels2_scal
#guard_axioms ones_le

end

end ProverAsm.Bus.X64.Balance.Trees
