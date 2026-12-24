module

public import ProverX64V3Clmul.KeccakGkr.Skip.SymModel

/-!
# `run_group` on symbolic registers

`runGroupSY` is `SkipBlock.runGroup` on a block of symbolic registers (`SBS`): the same folds, the
register operations the symbolic ones of `SymModel`. `runGroupSY_eval`: its value in an environment
is `runGroup` of the block's value, so that the executor's stored values, compared with
`runGroupSY`'s by `xeq`, are `runGroup`'s.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.KeccakGkr.Clmul

@[expose] public section

/-- `skip_clmul::extend_group` on symbolic registers. -/
def extendGroupSY (v : ℕ → ℕ → SY) : List (ℕ × (ℕ → SY)) :=
  (List.range 9).flatMap fun k ↦
    ((if 4 ≤ k then (List.range 4).map fun l ↦ (4 * (k - 4) + l, fun f ↦ wv SY.xor (v f) k l)
      else []) ++
      (List.range 4).map fun l ↦ (20 + 4 * k + l, fun f ↦ wlow SY.xor (v f) k l)) ++
      [(56 + k, fun f ↦ SY.xor (wlow SY.xor (v f) k 0) (wlow SY.xor (v f) k 1))]

/-- A `SkipBlock` of symbolic registers, without its weights. -/
structure SBS where
  acc : ℕ → ℕ → SY
  packs : ℕ → ℕ → ℕ → Sym
  cofactors : ℕ → ℕ → ℕ → SY
  factors : ℕ → SY × SY

/-- The first pass's step on symbolic registers (`SkipBlock.firstOutput`). -/
def firstOutputSY (half : ℕ) (w : ℕ → ℕ → SY) (st : (ℕ → ℕ → SY) × (ℕ → SY × SY))
    (o : ℕ × (ℕ → SY)) : (ℕ → ℕ → SY) × (ℕ → SY × SY) :=
  let products := SY.unpacklo (SY.clmul 0x00 (o.2 0) (o.2 1)) (SY.clmul 0x11 (o.2 0) (o.2 1))
  let row := st.1 (slot half o.1)
  (Function.update st.1 (slot half o.1) fun k ↦
    if k < 3 then SY.xor (SY.xor (row k) (SY.clmul 0x00 products (w 4 k))) (SY.clmul 0x11 products (w 4 k))
    else row k, Function.update st.2 o.1 (o.2 2, o.2 3))

/-- The second pass's step on symbolic registers (`SkipBlock.secondOutput`). -/
def secondOutputSY (half k : ℕ) (factors : ℕ → SY × SY) (acc : ℕ → ℕ → SY) (o : ℕ × (ℕ → SY)) :
    ℕ → ℕ → SY :=
  let row := acc (slot half o.1)
  Function.update acc (slot half o.1) <| Function.update row k <|
    SY.xor (SY.xor (row k) (SY.xor (SY.clmul 0x00 (factors o.1).1 (o.2 0))
      (SY.clmul 0x11 (factors o.1).1 (o.2 0))))
      (SY.xor (SY.clmul 0x00 (factors o.1).2 (o.2 1)) (SY.clmul 0x11 (factors o.1).2 (o.2 1)))

/-- The cofactors after `run_group`'s first loop, symbolic. -/
def cofsSY (sb : SBS) (half : ℕ) (w : ℕ → ℕ → SY) : ℕ → ℕ → ℕ → SY :=
  let e : ℕ → ℕ → SY := fun x q s ↦ sb.packs x (16 * half + q) s
  (List.range 16).foldl (fun cof q ↦
    let values : ℕ → ℕ → SY := fun c ↦
      if c = 0 then cofactorSY (e 1 q) (w 0) (e 3 q) (w 1) else cofactorSY (e 3 q) (w 2) (e 0 q) (w 3)
    fun c k q' ↦ if c < 2 ∧ k < 4 ∧ q' = q then values c k else cof c k q') sb.cofactors

/-- The first pass, symbolic. -/
def firstSY (sb : SBS) (half : ℕ) (w : ℕ → ℕ → SY) : (ℕ → ℕ → SY) × (ℕ → SY × SY) :=
  (extendGroupSY fun f ↦ fun q s ↦ sb.packs ([0, 1, 2, 4].getD f 0) (16 * half + q) s).foldl
    (firstOutputSY half w) (sb.acc, sb.factors)

/-- **`SkipBlock::run_group`** on symbolic registers. -/
def runGroupSY (sb : SBS) (half : ℕ) (w : ℕ → ℕ → SY) : SBS :=
  let cofactors := cofsSY sb half w
  let st := firstSY sb half w
  let acc := (List.range 4).foldl (fun acc k ↦
    (extendGroupSY fun c ↦ cofactors c k).foldl (secondOutputSY half k st.2) acc) st.1
  { sb with acc, cofactors, factors := st.2 }

end

public section

variable [Kraken.Labels] (env : Env)

/-- An output's value. -/
@[expose] def evalO (o : ℕ × (ℕ → SY)) : ℕ × (ℕ → Ymm) := (o.1, fun f ↦ evalSY env (o.2 f))

/-- The block's value, with the weights `ws`. -/
@[expose] def SBS.eval (b : SBS) (ws : ℕ → Array (BitVec 64)) : SkipBlock where
  acc p k := evalSY env (b.acc p k)
  packs x p s := (b.packs x p s).eval env
  cofactors c k q := evalSY env (b.cofactors c k q)
  factors i := (evalSY env (b.factors i).1, evalSY env (b.factors i).2)
  weights := ws

omit [Kraken.Labels] in
theorem wv_map {α β : Type} (f : α → β) {op : α → α → α} {op' : β → β → β}
    (hf : ∀ x y, f (op x y) = op' (f x) (f y)) (v : ℕ → α) (k l : ℕ) :
    f (wv op v k l) = wv op' (fun q ↦ f (v q)) k l := by
  unfold wv
  split_ifs <;> simp only [hf]

omit [Kraken.Labels] in
theorem wlow_map {α β : Type} (f : α → β) {op : α → α → α} {op' : β → β → β}
    (hf : ∀ x y, f (op x y) = op' (f x) (f y)) (v : ℕ → α) (k l : ℕ) :
    f (wlow op v k l) = wlow op' (fun q ↦ f (v q)) k l := by
  unfold wlow
  split_ifs <;> simp only [hf, wv_map f hf]

theorem extendGroupSY_eval (v : ℕ → ℕ → SY) :
    (extendGroupSY v).map (evalO env) = extendGroup fun f q ↦ evalSY env (v f q) := by
  unfold extendGroupSY extendGroup
  rw [List.map_flatMap]
  congr 1
  funext k
  split_ifs <;>
    simp [evalO, List.map_append, List.map_map, Function.comp_def, evalSY_xor,
      wv_map (evalSY env) (evalSY_xor env), wlow_map (evalSY env) (evalSY_xor env)]

/-- The acc's value. -/
@[expose] def evalAcc (acc : ℕ → ℕ → SY) : ℕ → ℕ → Ymm := fun p k ↦ evalSY env (acc p k)

/-- The factors' value. -/
@[expose] def evalFac (f : ℕ → SY × SY) : ℕ → Ymm × Ymm :=
  fun i ↦ (evalSY env (f i).1, evalSY env (f i).2)

theorem firstOutputSY_eval (half : ℕ) (w : ℕ → ℕ → SY) (st : (ℕ → ℕ → SY) × (ℕ → SY × SY))
    (o : ℕ × (ℕ → SY)) :
    SkipBlock.firstOutput half (fun x k ↦ evalSY env (w x k)) (evalAcc env st.1, evalFac env st.2)
      (evalO env o) =
      (evalAcc env (firstOutputSY half w st o).1, evalFac env (firstOutputSY half w st o).2) := by
  simp only [SkipBlock.firstOutput, firstOutputSY, evalO]
  refine Prod.ext ?_ ?_
  · funext p k
    by_cases hp : p = slot half o.1
    · subst hp
      by_cases hk : k < 3
      · simp [evalAcc, hk, evalSY_xor, evalSY_clmul, evalSY_unpacklo]
      · simp [evalAcc, hk]
    · simp [evalAcc, Function.update_of_ne hp]
  · funext i
    by_cases hi : i = o.1
    · subst hi; simp [evalFac]
    · simp [evalFac, Function.update_of_ne hi]

theorem secondOutputSY_eval (half k : ℕ) (fac : ℕ → SY × SY) (acc : ℕ → ℕ → SY)
    (o : ℕ × (ℕ → SY)) :
    SkipBlock.secondOutput half k (evalFac env fac) (evalAcc env acc) (evalO env o) =
      evalAcc env (secondOutputSY half k fac acc o) := by
  simp only [SkipBlock.secondOutput, secondOutputSY, evalO]
  funext p k'
  by_cases hp : p = slot half o.1
  · subst hp
    by_cases hk : k' = k
    · subst hk; simp [evalAcc, evalFac, evalSY_xor, evalSY_clmul]
    · simp [evalAcc, Function.update_of_ne hk]
  · simp [evalAcc, Function.update_of_ne hp]

/-- **`runGroupSY`'s value is `runGroup`'s.** -/
theorem runGroupSY_eval (sb : SBS) (half : ℕ) (w : ℕ → ℕ → SY) (ws : ℕ → Array (BitVec 64)) :
    (runGroupSY sb half w).eval env ws =
      (sb.eval env ws).runGroup half fun x k ↦ evalSY env (w x k) := by
  -- The cofactors.
  have hcof : (fun c k q ↦ evalSY env (cofsSY sb half w c k q)) =
      (List.range 16).foldl (fun cof q ↦
        let values : ℕ → ℕ → Ymm := fun c ↦
          if c = 0 then cofactor (fun s ↦ (sb.packs 1 (16 * half + q) s).eval env)
            (fun k ↦ evalSY env (w 0 k)) (fun s ↦ (sb.packs 3 (16 * half + q) s).eval env)
            (fun k ↦ evalSY env (w 1 k))
          else cofactor (fun s ↦ (sb.packs 3 (16 * half + q) s).eval env)
            (fun k ↦ evalSY env (w 2 k)) (fun s ↦ (sb.packs 0 (16 * half + q) s).eval env)
            (fun k ↦ evalSY env (w 3 k))
        fun c k q' ↦ if c < 2 ∧ k < 4 ∧ q' = q then values c k else cof c k q')
        (fun c k q ↦ evalSY env (sb.cofactors c k q)) := by
    unfold cofsSY
    refine (List.foldl_hom (fun (cof : ℕ → ℕ → ℕ → SY) c k q ↦ evalSY env (cof c k q))
      fun cof q ↦ ?_).symm
    funext c k q'
    by_cases h0 : c < 2 ∧ k < 4 ∧ q' = q
    · simp only [h0, and_self, ite_true]
      by_cases hc : c = 0
      · simp only [hc, ite_true, evalSY_cofactorSY]; rfl
      · simp only [hc, ite_false, evalSY_cofactorSY]; rfl
    · simp only [h0, ite_false]
  -- The first pass.
  have hfirst : (extendGroup fun f q (s : Fin 4) ↦
      (sb.packs ([0, 1, 2, 4].getD f 0) (16 * half + q) s).eval env).foldl
      (SkipBlock.firstOutput half fun x k ↦ evalSY env (w x k)) (evalAcc env sb.acc, evalFac env sb.factors) =
      (evalAcc env (firstSY sb half w).1, evalFac env (firstSY sb half w).2) := by
    rw [show (fun f q (s : Fin 4) ↦ (sb.packs ([0, 1, 2, 4].getD f 0) (16 * half + q) s).eval env) =
      fun f q ↦ evalSY env (fun (s : Fin 4) ↦ sb.packs ([0, 1, 2, 4].getD f 0) (16 * half + q) s)
      from rfl,
      ← extendGroupSY_eval, List.foldl_map]
    exact List.foldl_hom (g₁ := firstOutputSY half w) (init := (sb.acc, sb.factors))
      (g₂ := fun st o ↦ SkipBlock.firstOutput half (fun x k ↦ evalSY env (w x k)) st (evalO env o))
      (fun st ↦ (evalAcc env st.1, evalFac env st.2))
      fun st o ↦ firstOutputSY_eval env half w st o
  -- The second pass.
  have hsecond : ∀ (fac : ℕ → SY × SY) (cof : ℕ → ℕ → ℕ → SY) (acc : ℕ → ℕ → SY),
      (List.range 4).foldl (fun acc k ↦
        (extendGroup fun c q ↦ evalSY env (cof c k q)).foldl
          (SkipBlock.secondOutput half k (evalFac env fac)) acc) (evalAcc env acc) =
      evalAcc env ((List.range 4).foldl (fun acc k ↦
        (extendGroupSY fun c ↦ cof c k).foldl (secondOutputSY half k fac) acc) acc) := by
    intro fac cof acc
    refine List.foldl_hom (evalAcc env) fun acc k ↦ ?_
    rw [← extendGroupSY_eval, List.foldl_map]
    exact List.foldl_hom (g₁ := secondOutputSY half k fac) (evalAcc env)
      fun acc o ↦ secondOutputSY_eval env half k fac acc o
  simp only [runGroupSY, SkipBlock.runGroup, SBS.eval]
  rw [← hcof, show (fun p k ↦ evalSY env (sb.acc p k), fun i ↦
      (evalSY env (sb.factors i).1, evalSY env (sb.factors i).2)) =
      (evalAcc env sb.acc, evalFac env sb.factors) from rfl, hfirst]
  dsimp only
  rw [hsecond]
  rfl

end

end ProverX64V3Clmul.KeccakGkr.Skip
