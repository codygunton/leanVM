import ProverAsm.Contract.Bus.Equiv
import ProverAsm.Model.Bus.Stages
import ProverAsm.Model.KeccakGkr.Open.Reduction
import ProverAsm.Model.KeccakGkr.Stage.Adapter
import ProverAsm.Model.Transcript.Prover
import ProverAsm.Heavy

/-!
# Scripts that only send and draw have a run

`Runs s`: from each sponge the script `s` has a run (`transcriptRun`). It holds of a script with no grind, no commitment and no query. Here: the bus (`busAt`), the table sumcheck (`tableSumcheckA`) and the Keccak reduction (`Witness::prove` with
`stageLayer`). Nothing is evaluated, so these hold for columns of any size.

`play_holds`: where such a script runs, the prover's state beside it still holds the sponge.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.Examples

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Statement.Bus ProverAsm.Model.Bus.Stages
open ProverAsm.Contract.Bus (transcriptRun_bind)
open ProverAsm.Model.Transcript (Holds holds_observe holds_sample)
open ProverAsm.Statement.Transcript (observed sampled)

/-- The script `s` has a run from each sponge. -/
def Runs {α : Type} (s : Script α) : Prop := ∀ sp, ∃ r, transcriptRun s sp = some r

section
variable {α β : Type}

theorem runs_ret (a : α) : Runs (.ret a) := fun _ ↦ ⟨_, rfl⟩

theorem Runs.bind {s : Script α} {f : α → Script β} (h : Runs s) (hf : ∀ a, Runs (f a)) : Runs (s.bind f) := fun sp ↦ by
  obtain ⟨r, h⟩ := h sp
  obtain ⟨q, h'⟩ := hf r.1 r.2.1
  rw [transcriptRun_bind, h, Option.bind_some, h']
  exact ⟨_, rfl⟩

theorem runs_sample : Runs Script.sampleE := fun _ ↦ ⟨_, rfl⟩

theorem runs_send (x : E) : Runs (Script.sendE x) := fun _ ↦ ⟨_, rfl⟩

theorem runs_sendList : ∀ xs : List E, Runs (Script.sendList xs)
  | [] => runs_ret _
  | x :: xs => (runs_send x).bind fun _ ↦ runs_sendList xs

theorem runs_sampleN : ∀ n : Nat, Runs (Script.sampleN n)
  | 0 => runs_ret _
  | n + 1 => runs_sample.bind fun _ ↦ (runs_sampleN n).bind fun _ ↦ runs_ret _

theorem runs_sumcheck {σ : Type} (round : σ → List E) (fold : σ → E → σ) : ∀ (ms : List (Option E)) (st : σ), Runs (sumcheckBy round fold ms st)
  | [], _ => runs_ret _
  | _ :: ms, _ => (runs_sendList _).bind fun _ ↦ runs_sample.bind fun _ ↦ (runs_sumcheck round fold ms _).bind fun _ ↦ runs_ret _

end

/-! ## The bus -/

theorem runs_gkrStep (t₀ t₁ t₂ : Array E) (h : Nat) (s : GkrState) : Runs (gkrStepA t₀ t₁ t₂ h s) :=
  runs_sample.bind fun _ ↦ (runs_sumcheck _ _ _ _).bind fun _ ↦ (runs_sendList _).bind fun _ ↦ (runs_sendList _).bind fun _ ↦ (runs_sendList _).bind fun _ ↦ (runs_sampleN _).bind fun _ ↦ runs_ret _

theorem runs_gkrLayers (A₀ A₁ A₂ : List (Array E)) : ∀ (n : Nat) (s : GkrState), Runs (gkrLayersA A₀ A₁ A₂ n s)
  | 0, s => by unfold gkrLayersA; exact runs_ret _
  | 1, s => by unfold gkrLayersA; exact (runs_gkrStep _ _ _ _ _).bind (runs_gkrLayers A₀ A₁ A₂ 0)
  | n + 2, s => by
    unfold gkrLayersA
    split
    · exact (runs_gkrStep _ _ _ _ _).bind (runs_gkrLayers A₀ A₁ A₂ (n + 1))
    · exact (runs_gkrStep _ _ _ _ _).bind (runs_gkrLayers A₀ A₁ A₂ n)

theorem runs_products (D : Nat) (L : Fin 3 → Array E) : Runs (productsA D L) :=
  ((runs_send _).bind fun _ ↦ (runs_send _).bind fun _ ↦ (runs_gkrLayers _ _ _ _ _).bind fun _ ↦ runs_ret _).bind fun _ ↦ runs_ret _

theorem runs_share (w : List E) (slots : Array E) : Runs (bytecodeShareA w slots) :=
  (runs_send _).bind fun _ ↦ (runs_sumcheck _ _ _ _).bind fun _ ↦ runs_send _

/-- **The bus has a run from each sponge.** -/
theorem runs_bus (L : Layout) (cols : Array (Array K)) : Runs (busAt L cols 3) :=
  ((((runs_sampleN _).bind fun _ ↦ runs_sample.bind fun _ ↦ runs_ret _).bind fun _ ↦ (runs_products _ _).bind fun _ ↦ runs_ret _).bind fun _ ↦ (runs_sendList _).bind fun _ ↦ runs_ret _).bind fun _ ↦
    (runs_share _ _).bind fun _ ↦ runs_ret _

/-! ## The table sumcheck -/

/-- **The table sumcheck has a run from each sponge.** -/
theorem runs_table (zeta : List E) (ts : List TableInputData) : Runs (tableSumcheckA zeta ts) :=
  (runs_sumcheck _ _ _ _).bind fun _ ↦ (runs_sendList _).bind fun _ ↦ runs_ret _

/-- **The values that the table sumcheck sends are those of the columns** at the point that it binds (`tableClaim`), for six tables whose columns have their table's height. -/
theorem table_claims (zeta : List E) (ts : List TableInputData) (hlen : ts.length = 6)
    (hshape : ∀ t ∈ ts, (∀ c ∈ t.cols, c.length = 2 ^ t.tau) ∧ ∀ p ∈ t.prods, p.1 < t.coeffs.length ∧ p.2.1 < t.coeffs.length)
    (hn : (ts.map (·.tau)).foldl max 0 ≤ zeta.length) :
    tableSumcheckA zeta ts = (tableSumcheckA zeta ts).bind fun r ↦ .ret (r.1, ts.flatMap fun t ↦ (tableClaim r.1 t).2) := by
  obtain ⟨hS, hI⟩ := ProverAsm.Contract.Bus.setupOf_ok zeta ts hlen hshape hn
  have key : ∀ (K' : List E × TableState → Script (List E × List E)),
      (∀ (cs : List E) (st' : TableState), (∃ d' : ProverAsm.Model.Table.Driver, ProverAsm.Model.Table.Rel (ProverAsm.Contract.Bus.setupOf zeta ts) 0 d' st' ∧ d'.chi = cs.reverse) →
        K' (cs, st') = (Script.sendList (ts.flatMap fun t ↦ (tableClaim cs.reverse t).2)).bind fun _ ↦ .ret (cs.reverse, ts.flatMap fun t ↦ (tableClaim cs.reverse t).2)) →
      (ProverAsm.Model.Table.rounds zeta (ProverAsm.Contract.Bus.setupOf zeta ts).n ⟨ProverAsm.Model.Table.initTables (ts.map ProverAsm.Contract.Bus.toInput),
        eqTable (zeta.take ((ProverAsm.Contract.Bus.setupOf zeta ts).n - 1)), List.replicate (ProverAsm.Contract.Bus.setupOf zeta ts).n 0, 1, 0, 0⟩).bind
          (fun d ↦ (Script.sendList (ts.flatMap fun t ↦ (tableClaim d.chi t).2)).bind fun _ ↦ .ret (d.chi, ts.flatMap fun t ↦ (tableClaim d.chi t).2)) =
        (tableRounds zeta (ts.map (·.tau)) (ts.map busFormTerms).toArray (tableColsA ts)).bind K' := fun K' hK ↦
    ProverAsm.Contract.Bus.rounds_eq_chi hS _ _ _ [] (ProverAsm.Model.Table.rel_init hS hI) (List.append_nil _).symm _ K' fun d' st' cs h hc ↦ by
      rw [List.append_nil] at hc
      rw [hK cs st' ⟨d', h, hc⟩, hc]
  have e : ∀ (cs : List E) (st' : TableState), (∃ d' : ProverAsm.Model.Table.Driver, ProverAsm.Model.Table.Rel (ProverAsm.Contract.Bus.setupOf zeta ts) 0 d' st' ∧ d'.chi = cs.reverse) →
      tableEvals st' = ts.flatMap fun t ↦ (tableClaim cs.reverse t).2 := by
    rintro cs st' ⟨d', h, hc⟩
    rw [← ProverAsm.Model.Table.claims_eq hS h, hc]
    have h6 : d'.tables.length = ts.length := by rw [h.length, hlen]
    rw [List.flatMap_def, List.flatMap_def]
    refine congrArg List.flatten (List.ext_getElem (by simp [h6]) fun i h1 h2 ↦ ?_)
    have hi : i < 6 := by simpa [hlen] using h2
    have hT := h.table i hi
    have h1' : i < d'.tables.length := by simpa using h1
    have hd : d'.tables[i] = d'.tables.getD i default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1']; rfl
    have ht : ts[i]'(by omega) = ts.getD i default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    simp only [List.getElem_map, hd, ht, ProverAsm.Model.Table.evalsOf, tableClaim, hT.tau, hT.cols]
    simp [ProverAsm.Contract.Bus.setupOf, ProverAsm.Model.Table.Setup.h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < ts.length by omega), List.map_map, Function.comp_def]
  have h1 := key (fun r ↦ (Script.sendList (tableEvals r.2)).bind fun _ ↦ .ret (r.1.reverse, tableEvals r.2)) fun cs st' h ↦ by rw [e cs st' h]
  have h2 := key (fun r ↦ (Script.sendList (tableEvals r.2)).bind fun _ ↦ .ret (r.1.reverse, ts.flatMap fun t ↦ (tableClaim r.1.reverse t).2)) fun cs st' h ↦ by rw [e cs st' h]
  refine (h1.symm.trans h2).trans ?_
  unfold tableSumcheckA
  simp only [ProverAsm.Model.Gkr.script_bind_assoc, ProverAsm.Model.Gkr.script_ret_bind]

/-! ## The Keccak reduction -/

section
open ProverAsm.Model.KeccakGkr ProverAsm.Model.KeccakGkr.Layer

theorem runs_bindRound (cs : List E) : Runs (bindRound cs) := (runs_sendList _).bind fun _ ↦ runs_sample.bind fun _ ↦ runs_ret _

theorem runs_skip (point : List E) : ∀ (is : List Nat) (st : Array E × E × List E), Runs (skipRounds point is st)
  | [], _ => runs_ret _
  | _ :: is, (_, _, _) => (runs_bindRound _).bind fun _ ↦ runs_skip point is _

theorem runs_tail (rd : RoundData) (pads : Array Row) : ∀ (rs : List E) (st : TailState), Runs (tailRounds rd pads rs st)
  | [], _ => runs_ret _
  | r :: rest, st => by
    unfold tailRounds
    refine (runs_bindRound _).bind fun _ ↦ ?_
    dsimp only
    split
    · split
      · exact runs_tail rd pads rest _
      · exact runs_tail rd pads rest _
    · exact runs_tail rd pads rest _

theorem runs_local (kappa : E) : ∀ (n : Nat) (t : Array LocalEntry) (acc : List E), Runs (localRounds kappa n t acc)
  | 0, _, _ => runs_ret _
  | n + 1, _, _ => (runs_sendList _).bind fun _ ↦ runs_sample.bind fun _ ↦ runs_local kappa n _ _

theorem runs_layer (W : LayerWitness) (pads : Array Row) (step : Nat) (claim : KeccakClaim) : Runs (proveLayer W pads step claim) :=
  (runs_sendList _).bind fun _ ↦ runs_sample.bind fun _ ↦ ((runs_skip _ _ _).bind fun _ ↦ (runs_tail _ _ _ _).bind fun _ ↦ runs_ret _).bind fun _ ↦
    (runs_local _ _ _ _).bind fun _ ↦ (runs_sendList _).bind fun _ ↦ runs_sample.bind fun _ ↦ runs_ret _

theorem runs_layers {f : Nat → KeccakClaim → Script KeccakClaim} (h : ∀ s c, Runs (f s c)) : ∀ (steps : List Nat) (c : KeccakClaim), Runs (layersM f steps c)
  | [], _ => runs_ret _
  | s :: steps, c => (h s c).bind fun _ ↦ runs_layers h steps _

theorem runs_steps : ∀ (fuel : Nat) (rows : Array E) (sums : E × E) (point : List E), Runs (stepSumcheckGo fuel rows sums point)
  | 0, _, _, _ => runs_ret _
  | fuel + 1, _, _, _ => by
    unfold stepSumcheckGo
    split
    · exact (runs_sendList _).bind fun _ ↦ runs_sample.bind fun _ ↦ runs_steps fuel _ _ _
    · exact runs_ret _

theorem runs_slots : ∀ (fuel : Nat) (a b : Array E) (point : List E), Runs (slotSumcheckGo fuel a b point)
  | 0, _, _, _ => runs_ret _
  | fuel + 1, _, _, _ => by
    unfold slotSumcheckGo
    split
    · exact (runs_sendList _).bind fun _ ↦ runs_sample.bind fun _ ↦ runs_slots fuel _ _ _
    · exact runs_ret _

/-- **The Keccak reduction has a run from each sponge.** -/
theorem runs_keccak (w : Witness.WitnessM) (col : Array K) (o : OutputClaim) : Runs (w.prove Stage.stageLayer col o) :=
  (runs_sampleN _).bind fun _ ↦ (runs_send _).bind fun _ ↦ (runs_layers (fun _ _ ↦ runs_layer _ _ _ _) _ _).bind fun _ ↦
    runs_sample.bind fun _ ↦ (runs_steps _ _ _ _).bind fun _ ↦ (runs_slots _ _ _ _).bind fun _ ↦ (runs_sendList _).bind fun _ ↦ runs_ret _

end

/-! ## The prover's state -/

/-- **The prover's state holds the sponge of a run**, where the script only sends and draws. -/
theorem play_holds {α : Type} (s : Script α) : ∀ (ps : ProverAsm.Model.Transcript.ProverState) (sp : Sponge), Holds ps.fs sp → (∃ r, transcriptRun s sp = some r) →
    ∀ {r}, ProverAsm.Model.Whir.Recursive.play keccakF1600 s ps = some r → ∃ sp', Holds r.2.fs sp' := by
  induction s with
  | ret a =>
    intro _ sp h _ _ e
    obtain rfl := Option.some.inj e
    exact ⟨sp, h⟩
  | send x k ih =>
    rintro ps sp h ⟨r, hr⟩ _ e
    obtain ⟨q, hq, -⟩ := Option.map_eq_some_iff.1 (show (transcriptRun k (observed sp x)).map _ = some r from hr)
    refine ih (ps.addScalar keccakF1600 x) (observed sp x) ?_ ⟨q, hq⟩ e
    rw [ProverAsm.Model.Transcript.addScalar_fs]
    exact holds_observe keccakF1600 h x
  | sample k ih =>
    rintro ps sp h ⟨r, hr⟩ _ e
    have hs := holds_sample keccakF1600 h
    have e1 : (ps.sample keccakF1600).1 = (sampled sp).1 := (ProverAsm.Model.Transcript.sample_fst keccakF1600 ps).trans hs.1
    refine ih (ps.sample keccakF1600).1 (ps.sample keccakF1600).2 (sampled sp).2 ?_ ⟨r, by rw [e1]; exact hr⟩ e
    rw [ProverAsm.Model.Transcript.sample_fs]
    exact hs.2
  | grind k _ => exact fun _ _ _ ⟨_, hr⟩ ↦ nomatch (show none = some _ from hr)
  | commit w k _ => exact fun _ _ _ ⟨_, hr⟩ ↦ nomatch (show none = some _ from hr)
  | query k _ => exact fun _ _ _ ⟨_, hr⟩ ↦ nomatch (show none = some _ from hr)

theorem addScalars_holds (xs : List E) : ∀ (ps : ProverAsm.Model.Transcript.ProverState) (sp : Sponge), Holds ps.fs sp → ∃ sp', Holds (ps.addScalars keccakF1600 xs).fs sp' := by
  unfold ProverAsm.Model.Transcript.ProverState.addScalars
  induction xs with
  | nil => exact fun _ sp h ↦ ⟨sp, h⟩
  | cons x xs ih =>
    intro ps sp h
    rw [List.foldl_cons]
    refine ih (ps.addScalar keccakF1600 x) (observed sp x) ?_
    rw [ProverAsm.Model.Transcript.addScalar_fs]
    exact holds_observe keccakF1600 h x

/-- **Where the bus starts, the prover's state holds a sponge.** -/
theorem opened_holds {W : Witness} {ρ ht : Nat} {iv pi : LeanVM.Protocol.Digest256} {r} (h : opened keccakF1600 W ρ ht (.new keccakF1600 iv pi) = some r) : ∃ sp, Holds r.2.fs sp := by
  obtain ⟨sp, h1⟩ := addScalars_holds (W.announce ρ) (.new keccakF1600 iv pi) _ (ProverAsm.Model.Transcript.holds_new keccakF1600 iv pi)
  unfold opened at h
  generalize (stackTreeOf keccakF1600 W ρ ht).root = root at h
  refine play_holds (oodFast W.layout.stackLog W.stack) _ (observed (observed sp (LeanVM.Protocol.KeccakHash.digestHalves root).1) (LeanVM.Protocol.KeccakHash.digestHalves root).2) ?_
    (((runs_sampleN _).bind fun _ ↦ (runs_send _).bind fun _ ↦ runs_ret _) _) h
  rw [ProverAsm.Model.Transcript.addRoot_fs]
  exact holds_observe keccakF1600 (holds_observe keccakF1600 h1 _) _

#guard_axioms runs_bus
#guard_axioms runs_table
#guard_axioms table_claims
#guard_axioms runs_keccak
#guard_axioms opened_holds

end ProverX64V3Clmul.Shim.ProveJoin.Examples
