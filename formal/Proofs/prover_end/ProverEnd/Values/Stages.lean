import ProverEnd.Values.Inst
import ProverAsm.Model.OrchA.FormsDeg2
import ProverAsm.Model.OrchA.TableFollows
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Values
import ProverAsm.Heavy

/-!
# The bus, the table sumcheck and the public input beside the verifier

Each theorem takes the run of one stage in the code's own form, and gives the verifier's result there: what it is in terms of the code's values, what completeness says of it, and that the specification's run goes through the stage (`Reaches`).

- `bus_run`: the bus. The verifier's result has the claims and the point of `prove_balance`, and it is true of the stack (`BusGood`);
- `table_run`: the draw of `ξ` and the table sumcheck. The verifier's evaluations are the tables' claims;
- `public_run`: the public input's challenge.
-/

namespace ProverEnd.Values

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open LeanVM.Prover.Script (FollowsUpTo VReturns)
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open ProverAsm.Statement.Bus (transcriptRun TableInputData tableSumcheckA tableClaim)
open ProverAsm.Statement.Transcript (sampled)
open ProverAsm.Contract.Bus.Balance (BalanceArgs)
open ProverAsm.Model.Bus.Stages (BusState busAt)
open ProverAsm.Bus.X64.Stages (busInputs)
open ProverAsm.Model.OrchA (busRelA)

/-- What the verifier's bus phase returns at a run of the prover's: its claims and its point are the prover's, and they are true of the honest stack. -/
structure BusAt (x : ProverAsm.Statement.Input) (W : Witness) (s : Sizes) (q : Column (leanIsaμ x.prog s)) (a : BalanceArgs) (st : BusState) (b : BusResult) : Prop where
  rel : busRelA b (ProverAsm.Model.OrchA.busProofOf (ProverAsm.Bus.X64.Stages.busProofOf a st))
  returns : VReturns (verifyBusBalance W.layout) b
  good : BusGood x.prog s q b
  ok : Claims.BusOk b
  columns : ∀ c ∈ b.claims, c.column < 6

theorem ofSpec_inj {c d : LeanVM.Protocol.Verifier.ColumnClaim} (h : ProverAsm.Model.Orch.ColumnClaim.ofSpec c = .ofSpec d) : c = d := by
  obtain ⟨a1, a2, a3⟩ := c
  obtain ⟨b1, b2, b3⟩ := d
  simpa [ProverAsm.Model.Orch.ColumnClaim.ofSpec] using h

/-- The verifier's claims are those that `prove_balance` returns. -/
theorem BusAt.claims {x : ProverAsm.Statement.Input} {W : Witness} {s : Sizes} {q : Column (leanIsaμ x.prog s)} {a : BalanceArgs} {st : BusState} {b : BusResult} (h : BusAt x W s q a st b) :
    (ProverAsm.Bus.X64.Stages.busProofOf a st).claims = b.claims :=
  List.map_injective_iff.2 (fun _ _ h ↦ ofSpec_inj h) h.rel.1

section
variable {x : ProverAsm.Statement.Input} {W : Witness} {s : Sizes} {q : Column (leanIsaμ x.prog s)}

open ProverAsm.Model.Gkr (script_bind_assoc script_ret_bind) in
/-- **The model of `prove_balance` is the bus's states**, then what it makes of the last one. -/
theorem specBalance_eq (a : BalanceArgs) (hsize : a.L.bytecode.length = 2 ^ a.L.logBytecode * 2 ^ busBits) (hzero : ∀ i < 3 * 2 ^ a.L.logBytecode, a.L.bytecode.getD i 0 = 0) :
    ProverAsm.Model.OrchA.specBalance a.L a.colsA (ProverAsm.Model.Bus.Balance.specLeaves a.L a.colsA) = (busAt a.L a.colsA 3).map (ProverAsm.Bus.X64.Stages.busProofOf a) := by
  refine (ProverAsm.Bus.X64.Balance.Decompose.proveBalance_split a).trans ?_
  have hD : (ProverAsm.Model.Bus.Balance.layout (ProverAsm.Bus.X64.Balance.Decompose.push a)).mu = ProverAsm.Model.Bus.Stages.busDepth a.L := ProverAsm.Model.Bus.Balance.layout_mu _ _ _
  unfold ProverAsm.Bus.X64.Balance.Decompose.prefixScript Script.map
  simp only [busAt, ProverAsm.Model.Bus.Stages.busStep, ProverAsm.Statement.Bus.productsA, script_bind_assoc, script_ret_bind, hD]
  refine ProverAsm.Model.Bus.Balance.sampleN_bind_congr _ _ _ fun w hw ↦ congrArg _ (funext fun beta ↦ congrArg _ (funext fun g ↦ ?_))
  have h := ProverAsm.Bus.X64.Stages.sidesRun_eq a ⟨w, beta, g.2.1, g.2.2⟩
  dsimp only at h
  rw [ProverAsm.Bus.X64.Balance.Decompose.rest_eq, h, script_bind_assoc]
  refine congrArg _ (funext fun _ ↦ ?_)
  rw [script_ret_bind]
  exact congrArg (Script.bind · _) (ProverAsm.Model.Bus.Balance.proveBytecodeShare_eq _ _ _ _ _ _ hw hsize hzero)

open LeanVM.Protocol.Whir.Complete (Follows) in
attribute [local irreducible] Follows Corr busFast hBus verifyBusBalance in
/-- **The bus beside `verifyBusBalance`.** -/
theorem bus_run (I : Inst x W s q) {a : BalanceArgs} (hL : a.L = W.layout) (hc : a.colsA = W.cols) {st : BusState} {sp sp' spT : Sponge} {bs : List UInt8} (hr : transcriptRun (busAt W.layout W.cols 3) sp = some (st, sp', bs))
    (hs : Same sp spT) :
    ∃ b spT', BusAt x W s q a st b ∧ Same sp' spT' ∧ Reaches (verifyBusBalance W.layout) (Script.alongside (verifyBusBalance W.layout) (busFast W.layout W.cols)) spT bs spT' b b := by
  obtain ⟨t, ht, hW⟩ := I.witness
  have hr' : transcriptRun (ProverAsm.Model.OrchA.specBalance W.layout W.cols (ProverAsm.Model.Bus.Balance.specLeaves W.layout W.cols)) sp = some (ProverAsm.Bus.X64.Stages.busProofOf a st, sp', bs) := by
    have h := specBalance_eq a (by rw [hL]; exact ProverAsm.Model.Bus.Balance.witness_bytecode_length hW) (by rw [hL]; exact ProverAsm.Model.Bus.Balance.witness_bytecode_zero hW)
    rw [hL, hc] at h
    rw [h, transcriptRun_map, hr]
    rfl
  have hf : Follows (fun cs b b' ↦ ((cs = [] ∧ b = b' ∧ BusGood x.prog s q b') ∧ ∀ c ∈ b'.claims, c.column < 6) ∧ Claims.BusOk b') (hBus x.prog s q) (verifyBusBalance W.layout) [] := by
    rw [I.layout]
    exact follows_and_allRet _ _ _ (follows_retOK _ _ _ ((leanVmPhases_honest I.honest).bus []) (retOK_busColumns _)) (Claims.allRet_verifyBusBalance _)
  have hcorr : Corr (fun _ _ ↦ True) (busFast W.layout W.cols) (hBus x.prog s q) := by rw [I.layout]; exact corr_busFast I.cols
  obtain ⟨b, spT', h1, h2, ⟨b', -, ⟨⟨-, rfl, h3⟩, h4⟩, h5⟩, h6, h7⟩ :=
    stage (ProverAsm.Model.OrchA.busFollowsSpec_of_witness hW) (ProverAsm.Model.Bus.Balance.proveBalance_eq_busFast_witness hW) (follows_of_corr _ _ _ _ hcorr hf) hr' hs
  exact ⟨_, spT', ⟨h1, h2, h3, h5, h4⟩, h6, h7⟩

/-- What the verifier's table phase returns: true claims, those on the virtual columns the honest ones. -/
structure TableAt (x : ProverAsm.Statement.Input) (s : Sizes) (q : Column (leanIsaμ x.prog s)) (b : BusResult) (ev : List (List E × List E)) : Prop where
  rows : Claims.RowsOk ev
  true_ : TrueClaims x.prog s q (b.claims ++ tableColumnClaims ev)
  count : (tableColumnClaims ev).length = 204
  virt : ∃ z : Vector E (s.τ 5), (tableColumnClaims ev).filter (fun c ↦ c.column ∈ keccakVirtualColumns) = honestVirt x.prog s q z

/-- The run of the tables' model: the code's run, its result the tables' claims. -/
theorem prove_run {a : BalanceArgs} {st : BusState} (I : Inst x W s q) (hL : a.L = W.layout) (hc : a.colsA = W.cols) (hlen : st.point.length = ProverAsm.Model.Bus.Stages.busDepth a.L) {xi : E} {ts : List TableInputData}
    (hts : ts.map ProverAsm.Contract.Bus.toInput = busInputs a st xi) {chi evs : List E} {sp sp' : Sponge} {bs : List UInt8} (hr : transcriptRun (tableSumcheckA st.point ts) sp = some ((chi, evs), sp', bs)) :
    transcriptRun (ProverAsm.Model.Table.prove (busInputs a st xi) st.point) sp = some (ts.map fun t ↦ ⟨(tableClaim chi t).1, (tableClaim chi t).2⟩, sp', bs) := by
  obtain ⟨t, -, hW⟩ := I.witness
  have hB := ProverAsm.Model.Layout.buildLayout_some (ProverAsm.Model.Orch.witness_buildLayout hW)
  rw [← hL] at hB
  have hblk : ∃ hs rs, busBlocks hs rs = (a.L.push, a.L.pull, a.L.count) := ⟨_, _, hB.2.2.2.1⟩
  have hH : a.L.tableLogHeights.length = 6 := by rw [hL]; exact (ProverAsm.Model.OrchA.buildLayout_placements (ProverAsm.Model.Orch.witness_buildLayout hW)).2
  have hin := ProverX64V3Clmul.Shim.ProveJoin.BusTables.busInputs_eq xi hblk hlen
  have hmem : ∀ d ∈ ts, ∃ n < 6, ProverAsm.Contract.Bus.toInput d = ⟨a.L.tableLogHeights.getD n 0, (a.colsA.toList.drop (globalColumnBases.getD n 0)).take (ProverAsm.Model.OrchA.BusFollows.widthOf n),
      ProverAsm.Contract.Bus.TableInputs.tableForm (ProverX64V3Clmul.Shim.ProveJoin.BusTables.inputForm a st xi n)⟩ := fun d hd ↦ by
    have h : ProverAsm.Contract.Bus.toInput d ∈ busInputs a st xi := hts ▸ List.mem_map_of_mem hd
    rw [hin] at h
    obtain ⟨n, hn, h⟩ := List.mem_map.1 h
    exact ⟨n, List.mem_range.1 hn, h.symm⟩
  have h6 : ts.length = 6 := by simpa [hin] using congrArg List.length hts
  have hshape : ∀ d ∈ ts, (∀ c ∈ d.cols, c.length = 2 ^ d.tau) ∧ ∀ p ∈ d.prods, p.1 < d.coeffs.length ∧ p.2.1 < d.coeffs.length := fun d hd ↦ by
    obtain ⟨n, hn, h⟩ := hmem d hd
    have h1 : d.tau = _ := congrArg ProverAsm.Model.Table.TableInput.tau h
    have h2 : d.cols.map List.toArray = (a.colsA.toList.drop (globalColumnBases.getD n 0)).take (ProverAsm.Model.OrchA.BusFollows.widthOf n) := congrArg ProverAsm.Model.Table.TableInput.cols h
    have h3 : d.coeffs = (ProverX64V3Clmul.Shim.ProveJoin.BusTables.inputForm a st xi n).coeffs.toList := congrArg (fun i ↦ i.form.coeffs) h
    have h4 : d.prods = (ProverX64V3Clmul.Shim.ProveJoin.BusTables.inputForm a st xi n).prods := congrArg (fun i ↦ i.form.prods) h
    refine ⟨fun c hm ↦ ?_, fun p hp ↦ ?_⟩
    · have hm : c.toArray ∈ (W.cols.toList.drop (globalColumnBases.getD n 0)).take (ProverAsm.Model.OrchA.BusFollows.widthOf n) := by
        rw [← hc, ← h2]
        exact List.mem_map_of_mem hm
      obtain ⟨i, hi, e⟩ := List.getElem_of_mem hm
      have hi' : i < ProverAsm.Model.OrchA.BusFollows.widthOf n := by rw [List.length_take] at hi; omega
      have hj : globalColumnBases.getD n 0 + i < W.cols.size := by rw [List.length_take, List.length_drop, Array.length_toList] at hi; omega
      have := (ProverX64V3Clmul.Shim.ProveJoin.BusTables.honest_cols hW n hn).2 i hi'
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some] at this
      rw [List.getElem_take, List.getElem_drop, Array.getElem_toList] at e
      rw [h1, hL, ← List.size_toArray, ← e]
      exact this
    · have hwd := (ProverX64V3Clmul.Shim.ProveJoin.BusTables.sumUp_width xi hblk hlen hn 2 (Nat.le_refl 2)).1
      rw [h4] at hp
      rw [h3, Array.length_toList]
      unfold ProverX64V3Clmul.Shim.ProveJoin.BusTables.inputForm at hp ⊢
      rw [hwd.1]
      exact hwd.2 p hp
  have hzeta : (ts.map (·.tau)).foldl max 0 ≤ st.point.length := by
    refine ProverAsm.Model.OrchA.foldl_max_le _ _ _ (Nat.zero_le _) fun h hh ↦ ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hh
    obtain ⟨n, hn, h⟩ := hmem d hd
    have h1 : d.tau = _ := congrArg ProverAsm.Model.Table.TableInput.tau h
    rw [hlen, h1]
    exact (ProverX64V3Clmul.Shim.ProveJoin.BusTables.heights_le hH (hB.1.trans rfl) hB.2.2.2.1 hn).1
  rw [← hts, ProverAsm.Contract.Bus.prove_spec st.point ts h6 hshape hzeta, ProverAsm.Contract.Bus.transcriptRun_bind, hr]
  simp [transcriptRun]

open LeanVM.Protocol.Whir.Complete (Follows) in
attribute [local irreducible] Follows Corr tableFast hTable hBus verifyBusBalance in
/-- **The draw of `ξ` and the table sumcheck beside `tablePhase`.** -/
theorem table_run (I : Inst x W s q) {a : BalanceArgs} (hL : a.L = W.layout) (hc : a.colsA = W.cols) {st : BusState} (hlen : st.point.length = ProverAsm.Model.Bus.Stages.busDepth a.L) {b : BusResult} (hb : BusAt x W s q a st b)
    {ts : List TableInputData} {sp sp' spT : Sponge} (hts : ts.map ProverAsm.Contract.Bus.toInput = busInputs a st (sampled sp).1) {chi evs : List E} {bs : List UInt8}
    (hr : transcriptRun (tableSumcheckA st.point ts) (sampled sp).2 = some ((chi, evs), sp', bs)) (hs : Same sp spT) :
    ∃ spT', TableAt x s q b (ts.map (tableClaim chi)) ∧ Same sp' spT' ∧
      Reaches (tablePhase W.layout b) (Script.alongside (tablePhase W.layout b) (tableFast W.cols W.layout.tableLogHeights b)) spT bs spT' (ts.map (tableClaim chi)) (ts.map (tableClaim chi)) := by
  obtain ⟨t, ht, hW⟩ := I.witness
  have hpt : st.point = b.point := hb.rel.2.1
  have hH : W.layout.tableLogHeights.length = 6 := (ProverAsm.Model.OrchA.buildLayout_placements (ProverAsm.Model.Orch.witness_buildLayout hW)).2
  let forms := ProverAsm.Model.OrchA.formsTab (ProverAsm.Model.OrchA.busProofOf (ProverAsm.Bus.X64.Stages.busProofOf a st))
  have hin : ∀ xi, busInputs a st xi = ProverAsm.Model.Table.tableInputs W.layout.tableLogHeights forms W.cols xi := fun xi ↦ by
    unfold busInputs
    rw [hL, hc]
    simp [forms, ProverAsm.Model.OrchA.formsTab, ProverAsm.Model.OrchA.busProofOf, ProverAsm.Model.OrchA.busFormOf, ProverAsm.Model.OrchA.formTab, List.map_map, Function.comp_def]
  have hM : FollowsUpTo (fun ev cs ↦ cs.map ProverAsm.Model.OrchA.claimsOrch = ProverAsm.Model.Orch.claimsOf ev) (tablePhase W.layout b) (ProverAsm.Model.Table.tablePhase W.cols W.layout.tableLogHeights forms b.point) :=
    .sample fun xi ↦ ProverAsm.Model.OrchA.tableFollowsSpec_of_witness hW b _ hb.returns hb.rel xi
  have hmoves := ProverAsm.Model.Table.tablePhase_eq W.cols W.layout.tableLogHeights forms b hH (ProverAsm.Model.OrchA.heights_le_point hW hb.returns) (ProverX64V3Clmul.Shim.ProveJoin.BusTables.honest_cols hW)
    (ProverAsm.Model.OrchA.formsOk_of_busRelA (ProverAsm.Model.OrchA.verifyBusBalance_forms_deg2 hW) hb.returns hb.rel)
  have hl : Claims.LayoutOk W.layout := by rw [I.layout]; exact layoutOk_verifierLayout ⟨I.adm.1, I.adm.2.1, I.adm.2.2.1⟩
  have htab := (leanVmPhases_honest I.honest).table b hb.good []
  rw [Claims.tablePhaseClaims_eq] at htab
  have hf := follows_and_allRet _ _ _ (follows_of_bind_ret _ _ _ htab) (Claims.allRet_tablePhase (I.layout ▸ hl) hb.ok)
  have hcorr : Corr (fun _ _ ↦ True) (tableFast W.cols W.layout.tableLogHeights b) (hTable x.prog s q b) := by
    rw [I.layout]; exact corr_tableFast W.cols I.cols _ (verifierLayout_tableLogHeights s) b hb.good
  have hrun : transcriptRun (ProverAsm.Model.Table.tablePhase W.cols W.layout.tableLogHeights forms b.point) sp = some (ts.map fun t ↦ ⟨(tableClaim chi t).1, (tableClaim chi t).2⟩, sp', bs) := by
    have h := prove_run I hL hc hlen hts hr
    rw [hin, hpt] at h
    exact h
  rw [← I.layout] at hf
  obtain ⟨ev, spT', h1, -, ⟨b', -, ⟨-, rfl, h3, tc, h4, h5, z, h6⟩, h7⟩, h8, h9⟩ := stage hM hmoves (follows_of_corr _ _ _ _ hcorr hf) hrun hs
  obtain rfl : tc = tableColumnClaims ev := (List.append_cancel_left h4).symm
  obtain rfl : ev = ts.map (tableClaim chi) := by
    have h1' : (ev.map fun e : List E × List E ↦ (⟨e.1, e.2⟩ : ProverAsm.Model.Orch.TableClaims)) = (ts.map (tableClaim chi)).map fun e : List E × List E ↦ ⟨e.1, e.2⟩ := by
      rw [List.map_map] at h1 ⊢
      exact h1.symm
    refine List.map_injective_iff.2 (fun e e' h ↦ ?_) h1'
    injection h with h h'
    exact Prod.ext h h'
  exact ⟨spT', ⟨h7, h3, h5, z, h6⟩, h8, h9⟩

/-- What the public input's phase returns. -/
structure PublicAt (x : ProverAsm.Statement.Input) (s : Sizes) (q : Column (leanIsaμ x.prog s)) (pub : List LeanVM.Protocol.Verifier.ColumnClaim) : Prop where
  true_ : TrueClaims x.prog s q pub
  count : pub.length = 3
  columns : ∀ c ∈ pub, c.column < 6
  memory : ∀ c ∈ pub, c.column ∈ [memory0, memory1, memory2]

open LeanVM.Protocol.Whir.Complete (Follows) in
/-- **The public input's challenge beside `publicInputPhase`.** -/
theorem public_run (I : Inst x W s q) {sp spT : Sponge} (hs : Same sp spT) :
    let pub := ProverAsm.Model.Orch.publicClaimsAt W.layout (publicInputDigest x.input) (sampled sp).1
    ∃ spT', PublicAt x s q pub ∧ Same (sampled sp).2 spT' ∧
      Reaches (publicInputPhase W.layout (publicInputDigest x.input)) (Script.alongside (publicInputPhase W.layout (publicInputDigest x.input)) Script.sampleE) spT [] spT' pub pub := by
  have hM : FollowsUpTo (fun pub r ↦ pub = ProverAsm.Model.Orch.publicClaimsAt W.layout (publicInputDigest x.input) r) (publicInputPhase W.layout (publicInputDigest x.input)) Script.sampleE := .sample fun r ↦ .ret rfl
  have hf : Follows (fun cs a b ↦ ((cs = [] ∧ a = b ∧ TrueClaims x.prog s q b ∧ b.length = 3) ∧ ∀ c ∈ b, c.column < 6) ∧ ∀ c ∈ b, c.column ∈ [memory0, memory1, memory2]) (hPub x.prog s q)
      (publicInputPhase W.layout (publicInputDigest x.input)) [] := by
    rw [I.layout]
    exact follows_and_allRet _ _ _ (follows_retOK _ _ _ (follows_publicInputPhase I.honest.1 []) (retOK_publicColumns _ _)) (Claims.allRet_publicInputPhase _ _)
  have hcorr : Corr (fun _ _ ↦ True) (Script.sampleE.map fun _ ↦ ()) (hPub x.prog s q) := fun _ ↦ trivial
  obtain ⟨b, spT', rfl, -, ⟨b', -, ⟨⟨-, rfl, h1, h2⟩, h3⟩, h4⟩, h5, h6⟩ := stage (sp := sp) hM rfl (follows_of_corr _ _ _ _ hcorr hf) rfl hs
  exact ⟨spT', ⟨h1, h2, h3, h4⟩, h5, h6⟩

end

#guard_axioms bus_run
#guard_axioms table_run
#guard_axioms public_run

end ProverEnd.Values
