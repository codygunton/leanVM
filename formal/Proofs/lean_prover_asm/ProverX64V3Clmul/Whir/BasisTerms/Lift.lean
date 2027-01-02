module

public import ProverX64V3Clmul.Whir.BasisTerms.Windows

/-!
# `Terms::lift`'s blocks: the new elements are the model's

`basisTerms_new`: on the data that `Terms::lift` gives the job (`datOf`), a new element is the one of `Terms.lift`, for blocks of `2^10` elements. `datOf_shape`: that data has the
shape that the code needs.
-/

namespace ProverX64V3Clmul.Whir.BasisTerms

open ProverAsm.Model ProverAsm.Model.Whir.StackOpen ProverAsm.Model.RingSwitch LeanVM.Parameters

public section

private theorem getD_toList (a : Array E) (i : Nat) : a.toList.getD i 0 = a.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, Array.getD_eq_getD_getElem?]

private theorem map_range {α : Type} [Inhabited α] (l : List α) (f : α → E) : l.map f = (List.range l.length).map fun i ↦ f (l.getD i default) := by
  refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
  have h : i < l.length := by simpa using h1
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- **A ring's value is the weight of `eq`'s table.** -/
theorem ringJ_val (T : Terms) (a : Array E) (r : Ring) (x : Nat) : (ringJ T a splitNLo r).val x =
    if r.xOffset ≤ x ∧ x < r.xOffset + 2 ^ min r.point.length T.laneVars then
      (⟨a.extract r.first (r.first + degreeE), r.point.take (min r.point.length T.laneVars)⟩ : RingWeight).apply
        ((LeanVM.Prover.eqTable (r.point.take (min r.point.length T.laneVars))).getD (x - r.xOffset) 0) else 0 := by
  set v := min r.point.length T.laneVars with hv
  have hpl : (r.point.take v).length = v := by rw [List.length_take]; omega
  have hle := splitNLo_le v
  have hlo : ((r.point.take v).take (splitNLo v)).length = splitNLo v := by rw [List.length_take, hpl, min_eq_left hle]
  unfold RingJ.val
  refine ite_congr rfl (fun h ↦ ?_) fun _ ↦ rfl
  have hx : x - r.xOffset < 2 ^ v := by have : r.xOffset ≤ x ∧ x < r.xOffset + 2 ^ v := h; omega
  have e := eqTable_getD_append ((r.point.take v).take (splitNLo v)) ((r.point.take v).drop (splitNLo v)) (y := x - r.xOffset)
    (by rw [hlo, List.length_drop, hpl, Nat.add_sub_cancel' hle]; exact hx)
  rw [List.take_append_drop, hlo] at e
  rw [e]
  show RingWeight.apply ⟨a.extract r.first (r.first + 192), []⟩ ((LeanVM.Prover.eqTable ((r.point.take v).take (splitNLo v))).toList.getD
      ((x - r.xOffset) % (LeanVM.Prover.eqTable ((r.point.take v).take (splitNLo v))).toList.length) 0 *
    (LeanVM.Prover.eqTable ((r.point.take v).drop (splitNLo v))).toList.getD
      ((x - r.xOffset) / (LeanVM.Prover.eqTable ((r.point.take v).take (splitNLo v))).toList.length) 0) = _
  rw [Array.length_toList, RingSwitch.size_eqTable, hlo, getD_toList, getD_toList]
  rfl

/-- **The new elements are those of `Terms.lift`.** -/
theorem basisTerms_new (T : Terms) (a : Array E) (hlow : T.lowVars = 10) (hlv : 10 ≤ T.laneVars) {x : Nat} (hx : x < 2 ^ T.laneVars) :
    (T.lift a).getD x 0 = (datOf T a splitNLo).elemAt x := by
  have hbl : T.nBlocks * 2 ^ T.lowVars = 2 ^ T.laneVars := by rw [Terms.nBlocks, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hF := fun h ↦ foldl_addRing (2 ^ T.lowVars) h (T.rings.map fun ring ↦
      ((⟨a.extract ring.first (ring.first + degreeE), ring.point.take (min ring.point.length T.laneVars)⟩ : RingWeight), ring.xOffset,
        2 ^ min ring.point.length T.laneVars))
    (Array.ofFn (n := 2 ^ T.lowVars) fun j ↦ liveSum ((List.zip T.patterns
      ((T.patternWeights a).extract (h * T.patterns.length) ((h + 1) * T.patterns.length)).toList).filter (·.2 != 0)) j.val) (by simp)
  have hA := flatMap_range_getD (2 ^ T.lowVars) _ (fun h ↦ (hF h).1) T.nBlocks
  have hblk : 0 < 2 ^ T.lowVars := Nat.two_pow_pos _
  have hh : x / 2 ^ T.lowVars < T.nBlocks := by rw [Nat.div_lt_iff_lt_mul hblk, hbl]; exact hx
  have hj : x % 2 ^ T.lowVars < 2 ^ T.lowVars := Nat.mod_lt _ hblk
  have hxe : x / 2 ^ T.lowVars * 2 ^ T.lowVars + x % 2 ^ T.lowVars = x := Nat.div_add_mod' _ _
  rw [Terms.lift]
  simp only
  conv_lhs => rw [← hxe]
  rw [hA.2 _ hh _ hj, (hF _).2 _ hj, hxe, getD_ofFn _ _ _ hj, liveSum_block T a _ _ hh]
  refine congrArg₂ (· + ·) ?_ ?_
  · show _ = Dat.pat (datOf T a splitNLo) (x / 1024) (x % 1024) (T.patterns.map (·.low)).length
    rw [show (1024 : Nat) = 2 ^ T.lowVars by rw [hlow]; rfl, map_range, Dat.pat, List.length_map]
    refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
    have hp := List.mem_range.1 hp
    have h1 : (datOf T a splitNLo).gs.getD ((datOf T a splitNLo).tabs.length * (x / 2 ^ T.lowVars) + p) 0 =
        (T.patternWeights a).getD (x / 2 ^ T.lowVars * T.patterns.length + p) 0 := by
      show (T.patternWeights a).toList.getD ((T.patterns.map (·.low)).length * _ + p) 0 = _
      rw [getD_toList, List.length_map, Nat.mul_comm]
    have h2 : (datOf T a splitNLo).tabs.getD p #[] = T.patterns[p].low := by
      show (T.patterns.map (·.low)).getD p #[] = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hp]; rfl
    rw [h1, h2, patternWeights_getD T a _ p hh hp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some, mul_comm]
  · show _ = Dat.ring (datOf T a splitNLo) x (T.rings.map (ringJ T a splitNLo)).length
    rw [Dat.ring, show (datOf T a splitNLo).rings = T.rings.map (ringJ T a splitNLo) from rfl, List.take_length, List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun r _ ↦ (ringJ_val T a r x).symm)

/-- **The model's data has the shape that the code needs.** -/
theorem datOf_shape {T : Terms} {a : Array E} {logN nC offset : Nat} {weights : List RingWeight} (hlow : T.lowVars = 10) (hlv : 10 ≤ T.laneVars)
    (htab : ∀ p ∈ T.patterns, p.low.size = 1024) (hrings : T.rings = (List.range weights.length).map fun i ↦ ringOf logN T.laneVars T.lowVars nC offset (weights.getD i default) i)
    (hp : ∀ w ∈ weights, 10 ≤ w.point.length) (hal : ∀ w ∈ weights, 2 ^ w.point.length ∣ offset) (ha : nC + degreeE * weights.length ≤ a.size)
    (hn : 176 * weights.length < 2 ^ 64) : Shape (datOf T a splitNLo) T.nBlocks where
  few := by
    show 176 * (T.rings.map (ringJ T a splitNLo)).length < _
    rwa [List.length_map, hrings, List.length_map, List.length_range]
  tabs i hi := by
    have hi' : i < T.patterns.length := by simpa [datOf] using hi
    show ((T.patterns.map (·.low)).getD i #[]).size = 1024
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi']
    exact htab _ (List.getElem_mem hi')
  gs := by
    show (T.patternWeights a).toList.length = T.nBlocks * (T.patterns.map (·.low)).length
    rw [Array.length_toList, size_patternWeights, List.length_map]
  rings r hr := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (show r ∈ T.rings.map (ringJ T a splitNLo) from hr)
    rw [hrings] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
    have hi := List.mem_range.1 hi
    have hm : weights.getD i default ∈ weights := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
    rw [show 1024 * T.nBlocks = 2 ^ T.laneVars by
      rw [Terms.nBlocks, hlow, show (1024 : Nat) = 2 ^ 10 by rfl, ← pow_add, Nat.add_sub_cancel' hlv]]
    have hs : degreeE * i + degreeE ≤ degreeE * weights.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
    exact ringJ_shape hlv (hp _ hm) (hal _ hm) (by omega)

#guard_axioms basisTerms_new
#guard_axioms datOf_shape

end

end ProverX64V3Clmul.Whir.BasisTerms
