module

public import ProverAsm.Contract.Bus.Balance
public import ProverAsm.Model.Bus.Leaves.BalanceBlocks
public import ProverAsm.Model.Bus.Leaves.Runs

/-!
# `build_leaves` forms the leaves `prove_products_with` takes

`prove_balance` hands `prove_products_with` (its call at directive 3466) the three `Leaves` that its inlined
`build_leaves` formed. `ProductsPre` asks of them `LeavesOf` and the first tree's depth. This module proves both of
the model's `buildLeaves`, on the specification's leaves (`specLeaves`, which `BalancePost` names):

- `leavesOf_tree`: levels whose slots hold a tree's leaves and their products of four and sixteen, with disjoint runs
  of ones inside them, are the tree's `LeavesOf`. A run ends inside the stored leaves (`buildLeaves_ones_bounds`:
  a padded block's run ends at the block's end), and the stored leaves are at most `2^D`.
- `leavesOf_build`: on the verifier's table blocks (`busBlocks`), with the pull side's `μ` the push side's and the
  count side's at most it (the Rust's `check_bus_shape`).
- `leavesOf_of_pre`: from `BalancePre` alone. Its clause about the table blocks (`LayoutBuilt`) holds of a layout that
  the verifier builds, on the 210 columns (`layoutBuilt_of_build`); `witness_build` gives both of the prover's witness.
-/

@[expose] public section

namespace ProverAsm.Contract.Bus

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Statement.Bus ProverAsm.Model.Bus.Leaves ProverAsm.Model.Gkr
open ProverAsm.Contract.Bus.Balance (sidesOf BalanceArgs BalancePre LayoutBuilt)

/-! ## Levels as lists -/

/-- The scalars of a level whose slots are all written. -/
def written (a : Array (Option E)) : List E := a.toList.map fun o ↦ o.getD 1

theorem length_written (a : Array (Option E)) : (written a).length = a.size := by
  simp [written]

/-- A written level that holds `f` on its slots, `f` the identity past them, is `f` with the identity as default. -/
theorem getD_written {a : Array (Option E)} {f : Nat → E} (h : ∀ p < a.size, a[p]? = some (some (f p)))
    (hf : ∀ p, a.size ≤ p → f p = 1) (p : Nat) : (written a).getD p 1 = f p := by
  unfold written
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList]
  rcases Nat.lt_or_ge p a.size with hp | hp
  · rw [h p hp]; rfl
  · rw [Array.getElem?_eq_none hp, hf p hp]; rfl

/-- What the `Leaves` of the model's `TreeLeaves` holds. -/
def leafVecs (t : TreeLeaves) : LeafVecs := ⟨written t.values, written t.fours, written t.sixteens, t.ones⟩

/-- **Two levels up, an entry is the product of a four-tuple.** -/
theorem mulPairs_two (T : Array E) {i : Nat} (hi : i < T.size / 4) :
    (mulPairsA (mulPairsA T)).getD i 0 = target4 (fun p ↦ T.getD p 1) i := by
  have h1 : i < (mulPairsA T).size / 2 := by rw [size_mulPairsA]; omega
  have e : ∀ p < T.size, T.getD p 0 = T.getD p 1 := fun p hp ↦ ProverAsm.Model.Gkr.getD_of_lt hp 0 1
  rw [getD_mulPairsA _ h1, getD_mulPairsA T (show 2 * i < T.size / 2 by omega),
    getD_mulPairsA T (show 2 * i + 1 < T.size / 2 by omega), show 2 * (2 * i) = 4 * i by omega,
    show 2 * (2 * i + 1) = 4 * i + 2 by omega, e (4 * i) (by omega), e (4 * i + 1) (by omega),
    e (4 * i + 2) (by omega), e (4 * i + 2 + 1) (by omega)]
  rfl

/-- **Leaves formed as `build_leaves` forms them are the tree's.** -/
theorem leavesOf_tree {L : Array E} {D : Nat} {t : TreeLeaves} (hL : L.size = 2 ^ D) (h0 : 0 < t.values.size)
    (hle : t.values.size ≤ 2 ^ D) (hv : ∀ p < t.values.size, t.values[p]? = some (some (L.getD p 1)))
    (hone : ∀ p, t.values.size ≤ p → L.getD p 1 = 1) (h4s : t.fours.size = (t.values.size + 3) / 4)
    (h4 : ∀ q < (t.values.size + 3) / 4, t.fours[q]? = some (some (target4 (fun p ↦ L.getD p 1) q)))
    (h16s : t.sixteens.size = (t.values.size + 15) / 16)
    (h16 : ∀ q < (t.values.size + 15) / 16,
      t.sixteens[q]? = some (some (target4 (target4 (fun p ↦ L.getD p 1)) q)))
    (hap : t.ones.Pairwise fun r r' ↦ r.2 ≤ r'.1) (hb : ∀ r ∈ t.ones, r.1 < r.2 ∧ r.2 ≤ t.values.size)
    (ho : ∀ r ∈ t.ones, ∀ p, r.1 ≤ p → p < r.2 → L.getD p 1 = 1) : LeavesOf L D (leafVecs t) := by
  have f4 : ∀ q, (t.values.size + 3) / 4 ≤ q → target4 (fun p ↦ L.getD p 1) q = 1 :=
    fun q hq ↦ target4_ones fun j _ ↦ hone _ (by omega)
  have f16 : ∀ q, (t.values.size + 15) / 16 ≤ q → target4 (target4 (fun p ↦ L.getD p 1)) q = 1 :=
    fun q hq ↦ target4_ones fun j _ ↦ f4 _ (by omega)
  have g : ∀ p, (written t.values).getD p 1 = L.getD p 1 := getD_written (f := fun p ↦ L.getD p 1) hv hone
  have g4 := getD_written (a := t.fours) (f := target4 fun p ↦ L.getD p 1) (by rw [h4s]; exact h4)
    (by rw [h4s]; exact f4)
  have g16 := getD_written (a := t.sixteens) (f := target4 (target4 fun p ↦ L.getD p 1)) (by rw [h16s]; exact h16)
    (by rw [h16s]; exact f16)
  have s2 : (mulPairsA (mulPairsA L)).size = 2 ^ D / 2 / 2 := by rw [size_mulPairsA, size_mulPairsA, hL]
  refine ⟨hL, ⟨?_, ?_, fun i hi ↦ ?_⟩, fun hD ↦ ?_, fun hD ↦ ?_, hap,
    fun r hr ↦ ⟨(hb r hr).1, (hb r hr).2.trans hle, ho r hr⟩⟩
  · show 0 < (written t.values).length
    rw [length_written]; exact h0
  · show (written t.values).length ≤ L.size
    rw [length_written, hL]; exact hle
  · show L.getD i 0 = (written t.values).getD i 1
    rw [g i, ProverAsm.Model.Gkr.getD_of_lt hi 0 1]
  · have h4D : 2 ^ D % 4 = 0 := pow_mod_four hD
    rw [ProverAsm.Model.Gkr.getD_treeLayers D L 2 hD]
    show StoresLevel (written t.fours) (mulPairsA (mulPairsA L))
    refine ⟨by rw [length_written, h4s]; omega, by rw [length_written, h4s, s2]; omega, fun i hi ↦ ?_⟩
    rw [s2] at hi
    rw [g4 i, mulPairs_two L (by rw [hL]; omega)]
  · have h16D : 2 ^ D % 16 = 0 := Nat.mod_eq_zero_of_dvd (dvd16_pow hD)
    have s4 : (mulPairsA (mulPairsA (mulPairsA (mulPairsA L)))).size = 2 ^ D / 2 / 2 / 2 / 2 := by
      rw [size_mulPairsA, size_mulPairsA, s2]
    rw [ProverAsm.Model.Gkr.getD_treeLayers D L 4 hD]
    show StoresLevel (written t.sixteens) (mulPairsA (mulPairsA (mulPairsA (mulPairsA L))))
    refine ⟨by rw [length_written, h16s]; omega, by rw [length_written, h16s, s4]; omega, fun i hi ↦ ?_⟩
    rw [s4] at hi
    rw [g16 i, mulPairs_two (mulPairsA (mulPairsA L)) (by rw [s2]; omega)]
    refine target4_congr fun j hj ↦ ?_
    show (mulPairsA (mulPairsA L)).getD (4 * i + j) 1 = target4 (fun p ↦ L.getD p 1) (4 * i + j)
    rw [← mulPairs_two L (by rw [hL]; omega)]
    exact ProverAsm.Model.Gkr.getD_of_lt (by rw [s2]; omega) 1 0

/-! ## `prove_balance`'s trees -/

/-- The sides `prove_balance` hands `build_leaves` on the layout `L`. -/
def leafSides (L : Layout) (w : List E) (β : E) : List Side :=
  busSides ((sidesOf L).1.map ofBalanceBlock) ((sidesOf L).2.1.map ofBalanceBlock)
    ((sidesOf L).2.2.map ofBalanceBlock) w.toArray β

/-- The leaves of tree `t` (push, pull, count) at the fingerprint `(w, β)`: `ProductsArgs.P` at the call. -/
def treeP (L : Layout) (cols : Array (Array K)) (w : List E) (β : E) (t : Fin 3) : Array E :=
  (busLeaves L cols w β).getD t.val #[]

/-- What `build_leaves` stores of tree `t`: `ProductsArgs.leaves` at the call. -/
def treeLeaves (L : Layout) (cols : Array (Array K)) (w : List E) (β : E) (t : Fin 3) : LeafVecs :=
  leafVecs (buildLeaves (leafSides L w β) cols (ProverAsm.Model.Bus.Leaves.publicCols L.bytecode.toArray) t.val)

/-- **The trees are the ones `BalancePost`'s script runs on** (`specLeaves`). -/
theorem treeP_specLeaves (L : Layout) (cols : Array (Array K)) (w : List E) (β : E) :
    treeP L cols w β 0 = (ProverAsm.Model.Bus.Balance.specLeaves L cols w β).1 ∧
      treeP L cols w β 1 = (ProverAsm.Model.Bus.Balance.specLeaves L cols w β).2.1 ∧
      treeP L cols w β 2 = (ProverAsm.Model.Bus.Balance.specLeaves L cols w β).2.2 :=
  ⟨rfl, rfl, rfl⟩

/-- The sides' block log-sizes are the specification's. -/
theorem kappas_sidesOf (L : Layout) :
    (sidesOf L).1.map (·.kappa) = sideLogs (frameworkLogs L) L.push ∧
      (sidesOf L).2.1.map (·.kappa) = sideLogs (frameworkLogs L) L.pull ∧
      (sidesOf L).2.2.map (·.kappa) = sideLogs [] L.count := by
  have h : ∀ bs : List BusBlock,
      (bs.map ProverAsm.Model.Bus.Balance.tableBlock).map (·.kappa) = bs.map (·.logRows) := fun bs ↦ by
    rw [List.map_map]; rfl
  refine ⟨?_, ?_, h _⟩
  · show (ProverAsm.Model.Bus.Balance.frameworkPush L.logMemory L.logBytecode ++
      L.push.map ProverAsm.Model.Bus.Balance.tableBlock).map (·.kappa) = _
    rw [List.map_append, h]; rfl
  · show (ProverAsm.Model.Bus.Balance.frameworkPull L.logMemory L.logBytecode ++
      L.pull.map ProverAsm.Model.Bus.Balance.tableBlock).map (·.kappa) = _
    rw [List.map_append, h]; rfl

/-- **`build_leaves` forms the leaves `prove_products_with` takes**: on the verifier's table blocks and columns
that hold theirs, at any fingerprint, each tree's `Leaves` is `LeavesOf` the specification's `2^D` leaves, its runs of ones
ending at most at `2^D`, with `D` the push side's `μ`, which the first tree's stored leaves give. -/
theorem leavesOf_build {L : Layout} {cols : Array (Array K)} (h5 : 5 ≤ cols.size) (hbl : LayoutBuilt L cols.size)
    (hlen : L.bytecode.length = 2 ^ L.logBytecode * 2 ^ busBits)
    (hzero : ∀ i < 3 * 2 ^ L.logBytecode, L.bytecode.getD i 0 = 0)
    (hpull : (ProverAsm.Model.Bus.Balance.layout (sidesOf L).2.1).mu =
      (ProverAsm.Model.Bus.Balance.layout (sidesOf L).1).mu)
    (hcount : (ProverAsm.Model.Bus.Balance.layout (sidesOf L).2.2).mu ≤
      (ProverAsm.Model.Bus.Balance.layout (sidesOf L).1).mu) (w : List E) (β : E) :
    (∀ t, LeavesOf (treeP L cols w β t) (ProverAsm.Model.Bus.Balance.layout (sidesOf L).1).mu
      (treeLeaves L cols w β t)) ∧
      (ProverAsm.Model.Bus.Balance.layout (sidesOf L).1).mu =
        LeanVM.log2Ceil (treeLeaves L cols w β 0).values.length := by
  obtain ⟨⟨heights, rows, hB⟩, hbase⟩ := hbl
  obtain ⟨k0, k1, k2⟩ := kappas_sidesOf L
  have hD : (ProverAsm.Model.Bus.Balance.layout (sidesOf L).1).mu =
      (busLayout (frameworkLogs L) L.push).depth := by
    show (stackOffsets ((sidesOf L).1.map (·.kappa))).2 = _
    rw [k0]; rfl
  have t1 : total (sideLogs (frameworkLogs L) L.pull) ≤ 2 ^ (busLayout (frameworkLogs L) L.push).depth := by
    rw [← hD, ← hpull, ← k1]; exact total_le _
  have t2 : total (sideLogs [] L.count) ≤ 2 ^ (busLayout (frameworkLogs L) L.push).depth := by
    rw [← hD, ← k2]
    exact (total_le _).trans (Nat.pow_le_pow_right (by omega) hcount)
  have hs : leafSides L w β =
      balanceSides L (tableBlocks L.push) (tableBlocks L.pull) (tableBlocks L.count) w β :=
    balance_sides_layout hB w β
  have hk : ∀ bs : List BusBlock, (tableBlocks bs).map (·.kappa) = bs.map (·.logRows) := fun bs ↦ by
    rw [List.map_map]; rfl
  rw [hD]
  constructor
  · rintro ⟨t, ht⟩
    show LeavesOf ((busLeaves L cols w β).getD t #[]) _ (leafVecs (buildLeaves (leafSides L w β) cols
      (ProverAsm.Model.Bus.Leaves.publicCols L.bytecode.toArray) t))
    rw [hs]
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, -⟩ := buildLeaves_busFast_layout hB h5 hbase hlen hzero w β ht
    have hn := size_values w β cols (ProverAsm.Model.Bus.Leaves.publicCols L.bytecode.toArray) (hk _) (hk _) (hk _)
      t1 t2 ht
    exact leavesOf_tree (size_busLeaves L cols w β t1 t2 ht) hn.1 hn.2 b1 b2 b3 b4 b5 b6
      (buildLeaves_ones_apart _ _ _ (balanceSides_laid _ _ _ _ _ _) t)
      (buildLeaves_ones_bounds _ _ _ (balanceSides_laid _ _ _ _ _ _) t) b7
  · show _ = LeanVM.log2Ceil (written (buildLeaves (leafSides L w β) cols
      (ProverAsm.Model.Bus.Leaves.publicCols L.bytecode.toArray) 0).values).length
    rw [hs, length_written]
    exact log2Ceil_values w β cols _ (hk _)

/-- **A layout the verifier builds is `LayoutBuilt`** on the prover's 210 columns. -/
theorem layoutBuilt_of_build {bytecode : List K} {logMemory : Nat} {rows : List Nat} {L : Layout}
    (h : buildLayout bytecode logMemory rows = some L) {n : Nat} (hn : n = 210) : LayoutBuilt L n :=
  ⟨⟨_, _, (buildLayout_blocks h).1⟩, fun b hb ↦ by subst hn; exact (buildLayout_blocks h).2 b hb⟩

/-- **At `prove_balance`'s call of `prove_products_with`**: `BalancePre` gives `ProductsPre`'s clauses about
the leaves, for the fingerprint sampled. -/
theorem leavesOf_of_pre [Kraken.Labels] {rt : ProverAsm.Runtime.Runtime} {S : Nat}
    {σ : ProverAsm.Runtime.RtState} {T : Nat} {pool wp cell : BitVec 64}
    {sc : ProverAsm.Statement.Commit.X64.Scratches} {a : BalanceArgs} {m : MachineData}
    (h : BalancePre rt S σ T pool wp cell sc a m) (w : List E) (β : E) :
    (∀ t, LeavesOf (treeP a.L a.colsA w β t) (ProverAsm.Model.Bus.Balance.layout (sidesOf a.L).1).mu
      (treeLeaves a.L a.colsA w β t)) ∧
      (ProverAsm.Model.Bus.Balance.layout (sidesOf a.L).1).mu =
        LeanVM.log2Ceil (treeLeaves a.L a.colsA w β 0).values.length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hL, hlen, hzero, ⟨h5, hbl⟩, -⟩ := h
  obtain ⟨-, -, -, -, -, -, hpull, hcount, -⟩ := hL
  have hs : a.colsA.size = a.cols.length := by simp [BalanceArgs.colsA]
  exact leavesOf_build (by rw [hs]; exact h5) (by rw [hs]; exact hbl) hlen hzero hpull hcount w β

end ProverAsm.Contract.Bus

end
