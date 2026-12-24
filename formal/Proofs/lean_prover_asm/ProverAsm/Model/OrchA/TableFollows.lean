module

public import ProverAsm.Model.OrchA.Table

/-!
# The table sumcheck's model follows the verifier's

`tableFollowsSpec_of`: `table_sumcheck::prove`'s model (`Table.prove`) makes the moves the
verifier's table sumcheck (`tableVerifier`, `tableSumcheck`) reads until it fails, and where it
returns its evaluations the model returns the same claims. The verifier reads whatever the prover
sends, so this is a matter of shapes: per round the three coefficients `round_polynomial` puts on
the wire (`sumcheckRoundPoly` in plain mode) and a challenge (`rounds_follows`), the challenges
landing reversed in the model's point (`chi`), then per table its columns' evaluations, as many as
the table's width (`terms_follows`). The weights, forms and target enter only the verifier's final
check, after which nothing is read.

`tableFollowsSpec_of_witness`: from a witness, `TableFollowsSpec W`.
-/

namespace ProverAsm.Model.OrchA

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Extraction LeanVM.Protocol.Compile ProverAsm.Model.Orch
open LeanVM.Prover.Script (FollowsUpTo VReturns)

@[expose] public section

/-! ## Reads against sends -/

theorem vbind_assoc {α β γ : Type} (p : VerifierProgram α) (f : α → VerifierProgram β)
    (g : β → VerifierProgram γ) : (p.bind f).bind g = p.bind fun a ↦ (f a).bind g := by
  induction p with
  | ret a => rfl
  | fail => rfl
  | read k ih => exact congrArg VerifierProgram.read (funext ih)
  | sample k ih => exact congrArg VerifierProgram.sample (funext ih)
  | grind b k ih => exact congrArg (VerifierProgram.grind b) ih
  | commit h w r k ih => exact congrArg (VerifierProgram.commit h w r) ih
  | query i ps k ih => exact congrArg (VerifierProgram.query i ps) (funext ih)

/-- **Reading as many scalars as the script sends**, then continuing alike. -/
theorem vret_bind {α β : Type} (a : α) (f : α → VerifierProgram β) :
    (VerifierProgram.ret a).bind f = f a := rfl

theorem readScalars_sendList {α β : Type} {R : α → β → Prop} {k : List E → VerifierProgram α}
    {g : Unit → Script β} : ∀ (l : List E), FollowsUpTo R (k l) (g ()) →
      FollowsUpTo R ((VerifierProgram.readScalars l.length).bind k) ((Script.sendList l).bind g)
  | [], h => h
  | x :: l, h => by
    show FollowsUpTo R (((VerifierProgram.readScalar).bind fun x ↦
        (VerifierProgram.readScalars l.length).bind fun xs ↦ VerifierProgram.ret (x :: xs)).bind k)
      (Script.send x ((Script.sendList l).bind g))
    rw [vbind_assoc]
    refine .read x ?_
    rw [vret_bind, vbind_assoc]
    exact readScalars_sendList (k := fun xs ↦ k (x :: xs)) l h

/-! ## The rounds -/

/-- The tables' heights and columns. -/
def tkey (T : Table.Table) : Nat × List (Array K) := (T.tau, T.cols)

theorem message_tkey (T : Table.Table) (eqr : Array E) (m : Nat) (z w : E) :
    tkey (T.message eqr m z w).2.1 = tkey T := by
  unfold Table.Table.message
  split <;> rfl

theorem nextDriver_tkey (zeta : List E) (m : Nat) (d : Table.Driver) (rk : E) :
    (Table.nextDriver zeta m d rk).tables.map tkey = d.tables.map tkey := by
  simp only [Table.nextDriver, Table.roundMsg, Table.messages_eq, List.map_map]
  refine List.map_congr_left fun T _ ↦ ?_
  simp only [Function.comp_apply]
  obtain ⟨h1, -, h2, -⟩ := Table.bindAll_fields zeta m rk (Table.shrinkEqHigh d.eqr)
    (if m < T.tau then (T.message d.eqr m (zeta.getD m 0) 0).2.1 else T)
  rw [tkey, h1, h2]
  split
  · exact message_tkey T _ _ _ _
  · rfl

/-- The round polynomial on the wire: three coefficients. -/
theorem roundPoly_wire (zeta : List E) (m : Nat) (d : Table.Driver) :
    ∃ x y w, (Table.roundPoly zeta m d).eraseIdx 1 = [x, y, w] := by
  unfold Table.roundPoly Table.roundPolynomial
  split <;> exact ⟨_, _, _, rfl⟩

/-- What the rounds leave: the challenges reversed in the point's first `left` coordinates, the
rest of the point kept, the tables' heights and columns kept. -/
def RoundsRel (d : Table.Driver) (left : Nat) (r : List E × E) (d' : Table.Driver) : Prop :=
  d'.chi.take left = r.1.reverse ∧ d'.chi.drop left = d.chi.drop left ∧
    d'.chi.length = d.chi.length ∧ d'.tables.map tkey = d.tables.map tkey

/-- **The rounds follow the verifier's sumcheck.** -/
theorem rounds_follows (zeta : List E) : ∀ (left : Nat) (d : Table.Driver) (claim : E),
    left ≤ d.chi.length →
    FollowsUpTo (RoundsRel d left) (sumcheck claim 4 (List.replicate left none))
      (Table.rounds zeta left d)
  | 0, d, claim, _ => .ret ⟨by simp, rfl, rfl, rfl⟩
  | m + 1, d, claim, hm => by
    obtain ⟨x, y, w, hw⟩ := roundPoly_wire zeta m d
    have hround : Table.rounds zeta (m + 1) d = Script.send x ((Script.sendList [y, w]).bind
        fun _ ↦ Script.sample fun rk ↦ Table.rounds zeta m (Table.nextDriver zeta m d rk)) := by
      simp only [Table.rounds, Table.round_eq, hw, LeanVM.Prover.Script.bind_assoc]
      rfl
    rw [hround, List.replicate_succ]
    show FollowsUpTo _ (((VerifierProgram.readScalar).bind fun c ↦
        (VerifierProgram.readScalars 2).bind fun tail ↦ VerifierProgram.ret
          (c :: (claim + sumE tail) :: tail)).bind fun msg ↦
        (VerifierProgram.sampleChallenge).bind fun c ↦
          (sumcheck (polyEval msg c) 4 (List.replicate m none)).bind fun r ↦
            VerifierProgram.ret (c :: r.1, r.2)) _
    rw [vbind_assoc]
    refine .read x ?_
    rw [vret_bind, vbind_assoc]
    refine readScalars_sendList [y, w] ?_
    refine .sample fun rk ↦ ?_
    set d1 := Table.nextDriver zeta m d rk
    have hlen1 : d1.chi.length = d.chi.length := by simp [d1, Table.nextDriver]
    rw [← LeanVM.Prover.Script.bind_ret (Table.rounds zeta m d1)]
    refine (rounds_follows zeta m d1 _ (by omega)).bind fun r d' h ↦ .ret ?_
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hchi1 : d1.chi = d.chi.set m rk := rfl
    refine ⟨?_, ?_, by rw [h3, hlen1], by rw [h4, nextDriver_tkey]⟩
    · have hm' : m < d'.chi.length := by rw [h3, hlen1]; omega
      rw [List.take_add_one, h1, List.reverse_cons, List.getElem?_eq_getElem hm']
      have : d'.chi[m] = rk := by
        have e := congrArg (fun l ↦ l[0]?) h2
        simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hm'] at e
        rw [hchi1, List.getElem?_set_self (by omega)] at e
        exact Option.some.inj e
      simp [this]
    · rw [show m + 1 = m + 1 from rfl, ← List.drop_drop, h2, hchi1, List.drop_drop,
        List.drop_set_of_lt (by omega)]

/-! ## The claims -/

/-- **The claims follow the verifier's reads of the evaluations**, table by table. -/
theorem terms_follows (fp point : List E) :
    ∀ (rows : List (LeanVM.Protocol.Verifier.Table × Nat × List Form × E)) (ts : List Table.Table)
      (final : E),
    List.Forall₂ (fun r T ↦ T.cols.length = r.1.width ∧ T.tau = r.2.1) rows ts →
    FollowsUpTo (fun (x : E × List (List E × List E)) cs ↦ cs.map claimsOrch = claimsOf x.2)
      (tableTerms fp point rows final) (Table.claimsOf point ts)
  | [], [], _, _ => .ret rfl
  | (table, height, forms, weight) :: rest, T :: ts, final, .cons ⟨hw, ht⟩ h => by
    have hl : (Table.evalsOf point T).length = table.width := by
      simp [Table.evalsOf, hw]
    show FollowsUpTo _ ((VerifierProgram.readScalars table.width).bind fun evs ↦
        (tableTerms fp point rest
          (final + weight * dot fp (forms.map (·.evaluate (evs.getD · 0))))).bind fun r ↦
          VerifierProgram.ret (r.1, (point.take height, evs) :: r.2))
      ((Script.sendList (Table.evalsOf point T)).bind fun _ ↦
        (Table.claimsOf point ts).bind fun cs ↦
          Script.ret (⟨point.take T.tau, Table.evalsOf point T⟩ :: cs))
    rw [← hl]
    refine readScalars_sendList _ ?_
    refine (terms_follows fp point rest ts _ h).bind fun r cs hr ↦ .ret ?_
    simp only [List.map_cons, claimsOf, claimsOrch, hr, ht]

/-! ## The table sumcheck -/

theorem tableWeights_length (heights : List Nat) (eq point : List E) :
    (tableWeights heights eq point).length = heights.length := by
  unfold tableWeights
  generalize point.zipIdx = L
  have : ∀ (ws : List E), ws.length = heights.length →
      (L.foldl (fun weights (x : E × Nat) ↦ List.zipWith (fun weight height ↦ weight *
        if x.2 < height then 1 + eq.getD x.2 0 + x.1 else x.1) weights heights) ws).length =
        heights.length := by
    induction L with
    | nil => intro ws h; exact h
    | cons x L ih => intro ws h; exact ih _ (by simp [h])
  exact this _ (by simp)

/-- The model's tables' heights are the layout's. -/
theorem tableInputs_taus (taus : List Nat) (htaus : taus.length = 6)
    (forms : List (List Table.BusForm)) (cols : Array (Array K)) (xi : E) :
    (Table.tableInputs taus forms cols xi).map (·.tau) = taus := by
  apply List.ext_getElem (by simp [Table.tableInputs, htaus])
  intro i h1 h2
  simp [Table.tableInputs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- **The table sumcheck's model follows the verifier's**, at six heights, on columns holding the
tables' and a bus result with a row of forms per table. -/
theorem prove_follows (taus : List Nat) (htaus : taus.length = 6) (cols : Array (Array K))
    (hcols : Table.ColsOk cols taus) (forms : List (List Table.BusForm)) (xi : E)
    (busForms : List (List Form)) (hforms : busForms.length = 6) (fp eqPoint : List E)
    (target : E) (zeta : List E) :
    FollowsUpTo (fun ev cs ↦ cs.map claimsOrch = claimsOf ev)
      (tableSumcheck taus busForms fp eqPoint target)
      (Table.prove (Table.tableInputs taus forms cols xi) zeta) := by
  set inputs := Table.tableInputs taus forms cols xi
  have hn : (inputs.map (·.tau)).foldl max 0 = taus.foldl max 0 := by
    rw [tableInputs_taus taus htaus]
  unfold Table.prove tableSumcheck
  simp only [hn]
  set n := taus.foldl max 0
  set d0 : Table.Driver := ⟨Table.initTables inputs, eqTable (zeta.take (n - 1)),
    List.replicate n 0, 1, 0, 0⟩
  refine (rounds_follows zeta n d0 target (by simp [d0])).bind fun r d' h ↦ ?_
  obtain ⟨h1, -, h3, h4⟩ := h
  have hchi : d'.chi = r.1.reverse := by
    rw [← h1, List.take_of_length_le (by rw [h3]; simp [d0])]
  obtain ⟨challenges, claim⟩ := r
  simp only at hchi ⊢
  rw [← hchi, ← LeanVM.Prover.Script.bind_ret (Table.claimsOf d'.chi d'.tables)]
  -- the rows the verifier reads, against the model's tables
  have hkey : d'.tables.map tkey = inputs.map fun i ↦ (i.tau, i.cols) := by
    rw [h4]; simp [d0, Table.initTables, tkey]
  have hlen6 : d'.tables.length = 6 := by
    have := congrArg List.length hkey
    simpa [inputs, Table.tableInputs] using this
  have hrows : List.Forall₂ (fun r T ↦ T.cols.length = r.1.width ∧ T.tau = r.2.1)
      (List.zip tables (List.zip taus (List.zip busForms (tableWeights taus eqPoint d'.chi))))
      d'.tables := by
    refine List.forall₂_iff_get.2 ⟨by simp [htaus, hforms, tableWeights_length, hlen6]; rfl,
      fun i h1 h2 ↦ ?_⟩
    have hi : i < 6 := by rw [hlen6] at h2; exact h2
    have hi' : i < inputs.length := by simp [inputs, Table.tableInputs, hi]
    have hT : tkey d'.tables[i] = ((inputs.getD i default).tau, (inputs.getD i default).cols) := by
      have := congrArg (fun l ↦ l[i]?) hkey
      simp only [List.getElem?_map, List.getElem?_eq_getElem h2, List.getElem?_eq_getElem hi',
        Option.map_some, Option.some.injEq] at this
      rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    have hcolsT : d'.tables[i].cols = (inputs.getD i default).cols := congrArg Prod.snd hT
    have htauT : d'.tables[i].tau = (inputs.getD i default).tau := congrArg Prod.fst hT
    simp only [List.get_eq_getElem, List.getElem_zip]
    obtain ⟨hsz, -⟩ := hcols i hi
    have hw : tables[i].width = (tables.getD i default).width := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
    refine ⟨?_, ?_⟩
    · rw [hcolsT]
      simp only [inputs, Table.getD_tableInputs _ _ _ _ hi]
      rw [List.length_take, List.length_drop, Array.length_toList]
      generalize hW1 : tables[i].width = W1 at *
      generalize hW2 : (tables.getD i default).width = W2 at *
      omega
    · rw [htauT]
      simp only [inputs, Table.getD_tableInputs _ _ _ _ hi]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  refine (terms_follows fp d'.chi _ d'.tables 0 hrows).bind fun x cs hx ↦ ?_
  obtain ⟨final, evaluations⟩ := x
  simp only at hx ⊢
  by_cases hf : final = claim
  · simp only [VerifierProgram.require, hf, ↓reduceIte]
    exact .ret hx
  · simp only [VerifierProgram.require, hf, ↓reduceIte]
    exact .fail _

/-- **`TableFollowsSpec`** at a layout of six heights whose columns hold the tables'. -/
theorem tableFollowsSpec_of {W : LeanVM.Prover.Witness} (hH : W.layout.tableLogHeights.length = 6)
    (hcols : Table.ColsOk W.cols W.layout.tableLogHeights) : TableFollowsSpec W := by
  intro a b ha _ xi
  have h6 : a.forms.length = 6 := (verifyBusBalance_returns ha).2.2.1
  exact prove_follows _ hH W.cols hcols (formsTab b) xi a.forms h6 _ _ _ a.point

/-- **`TableFollowsSpec`** of a witness. -/
theorem tableFollowsSpec_of_witness {prog : LeanIsaProgram} {input : PublicInput}
    {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness}
    (hW : witness? prog input t = some W) : TableFollowsSpec W := by
  have hH : W.layout.tableLogHeights.length = 6 :=
    (buildLayout_placements (witness_buildLayout hW)).2
  obtain ⟨κ, img, acc, hW'⟩ := witness_cols hW
  exact tableFollowsSpec_of hH (by rw [hW']; exact Table.ColsOk_colsOf img acc _)

end

end ProverAsm.Model.OrchA
