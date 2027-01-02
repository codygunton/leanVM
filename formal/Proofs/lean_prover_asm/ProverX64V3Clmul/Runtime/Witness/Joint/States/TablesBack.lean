import ProverX64V3Clmul.Runtime.Witness.Joint.States.TablesCut
import ProverX64V3Clmul.Runtime.Witness.Joint.States.TablesBackValues
import ProverX64V3Clmul.Runtime.Witness.Joint.States.StepState
import ProverX64V3Clmul.Shim.ProveJoin.Rows.Stages
import ProverAsm.Heavy

/-!
# `prove_execution` at the return of the table sumcheck, with two threads

**`tables_back_two`**: the state of `TablesCut.lean` is a call of `table_sumcheck::prove`, and here is a state at its return: all clauses of `TableBack` hold of the two together. The callee allocated 13 blocks (`newR`): the array of the six tables'
claims, and a point and the values for each. The transcript is that of the specification's run (`table_run`); the proof stays in its block.

**What it does not show**: that the callee's run from the call comes to this state. Both states are built.
-/

namespace ProverAsm.Witness.TablesCut

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Model.Bus.Balance (BusForm)
open ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Model.OrchA.BusFollows (widthOf)
open ProverAsm.Contract.Bus.Callees (fieldOf_of_usizeAt)
open ProverAsm.Model.End (fieldOf)
open ProverX64V3Clmul.DropGlue (vecFree ptrOf arrayFree)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Witness.BodyState ProverAsm.Witness.CommitTwo ProverAsm.Witness.SmallInput ProverAsm.Witness.EntryProve ProverAsm.Witness.BusCut
open ProverAsm.Witness.BusTwo hiding At
open ProverAsm.Witness.BusEntry (hdr HdrOk length_hdr length_w vecAt_of holdsAt_append es)
open ProverAsm.Witness.Commit (Ent w LayOk usizeAt_of noWrap_of)
open ProverAsm.Witness.LaterCall (σL)
open ProverAsm.Witness.Grown hiding At
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverX64V3Clmul.Shim.ProveJoin.Rows ProverX64V3Clmul.Shim.ProveJoin.Examples
open ProverAsm.Witness.StepState
open ProverX64V3Clmul.Runtime.Witness.Joint (blocksAt nexts)
open ProverX64V3Clmul.Shim.ProveJoin.BusTables hiding fw
open XmssAsm.Witness (HoldsAt)

set_option maxRecDepth 100000

/-! ## The result -/

/-- The claims' array, and the blocks of the points and of the values. -/
def aR : BitVec 64 := 0x11684ed0#64
def rP (i : Nat) : BitVec 64 := BitVec.ofNat 64 (0x11685000 + 0x1010 * i)
def sizesR : List Nat := 288 :: List.replicate 12 0x1000
def newR : List (BitVec 64 × Nat) := (aR, 288) :: (List.range 12).map fun i ↦ (rP i, 0x1000)

theorem newR_eq : blocksAt 0x11684ec0 sizesR = newR ∧ nexts 0x11684ec0 sizesR = 0x116910b0 ∧ (∀ n ∈ sizesR, 0 < n) ∧ LayOk newR ∧ ∀ r ∈ newR, 0 < r.2 ∧ 0x11684ec0 ≤ r.1.toNat := by decide +kernel

theorem nextT : nexts hp0 sizesT = 0x11684ec0 := by
  unfold sizesT
  rw [(blocksAt_append _ _ _).2, nextD_eq]
  decide +kernel

theorem rP_ok : ∀ i < 12, rP i ≠ 0 ∧ (rP i).toNat % 8 = 0 ∧ (rP i).toNat = 0x11685000 + 0x1010 * i ∧ (rP i, 0x1000) ∈ newR := by decide +kernel

section
variable (a : BalanceArgs) (s : BusState) (xi : E) (chi : List E)

/-- Table `t`'s claims. -/
abbrev claimT (t : Nat) : List E × List E := tableClaim chi (tabP a s xi t)

/-- **The result.** -/
def resE : List Ent := (fA 1712, 24, hdr 6 aR 6) :: (aR, 288, chunks 6 fun t ↦ hdr 170 (rP (2 * t)) (claimT a s xi chi t).1.length ++ hdr 170 (rP (2 * t + 1)) (claimT a s xi chi t).2.length) ::
  (List.range 6).flatMap fun t ↦ [(rP (2 * t), 0x1000, pad 0x1000 (es (claimT a s xi chi t).1)), (rP (2 * t + 1), 0x1000, pad 0x1000 (es (claimT a s xi chi t).2))]

/-- Its regions. -/
def regsR : List (BitVec 64 × Nat) := (fA 1712, 24) :: (aR, 288) :: (List.range 6).flatMap fun t ↦ [(rP (2 * t), 0x1000), (rP (2 * t + 1), 0x1000)]

end

theorem regsR_ok : LayOk regsR ∧ (∀ r ∈ regsR, r = (fA 1712, 24) ∨ r ∈ newR) ∧ LayOk ((fA 1712, 24) :: regsN) := by decide +kernel

section
variable {d : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {q : List K} {a : BalanceArgs} {s : BusState} {xi : E} {chi : List E} {sp sp2 : Sponge} {pf : List UInt8} {ret : Nat} {own : List (BitVec 64 × Nat)}

theorem places_res : (resE a s xi chi).map (fun e ↦ (e.1, e.2.1)) = regsR := rfl

/-- Two headers in each of six elements. -/
theorem hdrs_len (p p' : Nat → BitVec 64) (n n' : Nat → Nat) : (chunks 6 fun t ↦ hdr 170 (p t) (n t) ++ hdr 170 (p' t) (n' t)).length = 288 :=
  chunks_len (s := 48) 6 fun _ _ ↦ (List.length_append).trans (congrArg₂ (· + ·) (length_hdr _ _ _) (length_hdr _ _ _))

theorem hdrs_at {d : DataMem} {b : BitVec 64} {p p' : Nat → BitVec 64} {n n' : Nat → Nat} (h : HoldsAt d b (chunks 6 fun t ↦ hdr 170 (p t) (n t) ++ hdr 170 (p' t) (n' t))) {t : Nat} (ht : t < 6) :
    HoldsAt d (off b (48 * t)) (hdr 170 (p t) (n t)) ∧ HoldsAt d (off (off b (48 * t)) 24) (hdr 170 (p' t) (n' t)) := by
  have g := chunks_at (s := 48) 6 (fun _ _ ↦ (List.length_append).trans (congrArg₂ (· + ·) (length_hdr _ _ _) (length_hdr _ _ _))) h t ht
  obtain ⟨g1, g2⟩ := holdsAt_append g
  rw [length_hdr] at g2
  exact ⟨g1, g2⟩

/-- The claims' lengths: a point of at most 9 coordinates, and a value for each column. -/
theorem claim_len (h : Honest W) (hc : a.colsA = W.cols) (hx : chi.length = 9) {t : Nat} (ht : t < 6) : (claimT a s xi chi t).1.length ≤ 9 ∧ (claimT a s xi chi t).2.length ≤ 140 := by
  refine ⟨(List.length_take_le' _ _).trans (Nat.le_of_eq hx), ?_⟩
  show (List.map _ _).length ≤ _
  rw [List.length_map, (tab_col (a := a) (s := s) (xi := xi) h hc ht).1]
  exact (widths_ok t ht).2.2.2

theorem res_len (h : Honest W) (hc : a.colsA = W.cols) (hx : chi.length = 9) : ∀ e ∈ resE a s xi chi, e.2.2.length = e.2.1 := by
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  · exact length_hdr _ _ _
  rcases List.mem_cons.1 he with rfl | he
  · exact hdrs_len (fun t ↦ rP (2 * t)) (fun t ↦ rP (2 * t + 1)) (fun t ↦ (claimT a s xi chi t).1.length) fun t ↦ (claimT a s xi chi t).2.length
  obtain ⟨t, ht, he⟩ := List.mem_flatMap.1 he
  obtain ⟨h1, h2⟩ := claim_len (s := s) (xi := xi) h hc hx (List.mem_range.1 ht)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact pad_len (by rw [length_es]; omega)
  · exact pad_len (by rw [length_es]; omega)

/-- **The blocks and the bytes at the return.** -/
theorem partsR (V : Vals W z ps sp q) (hL : a.L = W.layout) (hc : a.colsA = W.cols) (hs : s.point.length = busD) (hg : Good sp2) (hp : pf.length ≤ 0x100000) (hx : chi.length = 9) :
    Parts W (sizesT ++ sizesR) (ownT ++ newR) (restT W z ps q a s xi ret sp2 pf ++ resE a s xi chi) := by
  refine (partsT (ret := ret) V hL hs hg hp).grow nextT newR_eq.1 (by rw [newR_eq.2.1]; decide) newR_eq.2.2.1 ⟨newR_eq.2.2.2.1, fun r h ↦ (newR_eq.2.2.2.2 r h).1⟩ (res_len V.honest hc hx) (by rw [places_res]; exact regsR_ok.1) fun e he ↦ ?_
  have h : (e.1, e.2.1) ∈ regsR := by rw [← places_res (a := a) (s := s) (xi := xi) (chi := chi)]; exact List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he
  refine (regsR_ok.2.1 _ h).imp (fun h ↦ ?_) id
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  rw [h1, h2]
  have off1 : ∀ r ∈ regsN, Apart r.1 r.2 (fA 1712) 24 := fun r hr ↦ Or.symm ((List.pairwise_cons.1 regsR_ok.2.2.2).1 r hr)
  refine ⟨by decide, fun e' he' ↦ ?_⟩
  have h' : (e'.1, e'.2.1) ∈ regsFix ++ (ownC ++ (regsLive ++ (regsCall ++ (regsBus ++ regsIn)))) := by
    rw [← places_rest (W := W) (z := z) (ps := ps) (q := q) (a := a) (s := s) (xi := xi) (ret := ret) (sp1 := sp2) (pf := pf)]
    exact List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he'
  rcases List.mem_append.1 h' with h' | h'
  · exact .inr (off1 _ (List.mem_append_right _ (List.mem_append_left _ h')))
  rcases List.mem_append.1 h' with h' | h'
  · exact .inl ((ownT_iff _).2 (.inl (List.mem_append_left _ h')))
  · exact .inr (off1 _ (List.mem_append_right _ (List.mem_append_right _ h')))

/-! ## What the bytes say -/

section
variable (H : ∀ e ∈ resE a s xi chi, HoldsAt d e.1 e.2.2)
include H

theorem res_vec : VecAt d (fA 1712) aR 6 ∧ UsizeAt d (fA 1712) 6 := vecAt_of (H _ List.mem_cons_self) ⟨by decide, by decide, by decide, by decide⟩

omit H in
/-- A `Vec` of scalars in a new block. -/
theorem vecR_in {p : BitVec 64} {i : Nat} {xs : List E} (hi : i < 12) (h1 : HoldsAt d p (hdr 170 (rP i) xs.length)) (h2 : HoldsAt d (rP i) (pad 0x1000 (es xs))) (hl : xs.length ≤ 170) (ho : ∀ b ∈ newR, b ∈ own) :
    VecEAt d p (rP i) xs ∧ ProverAsm.Contract.Prove.Cut.Held own (rP i) (24 * xs.length) ∧ UsizeAt d p 170 := by
  obtain ⟨k1, k2, k3, k4⟩ := rP_ok i hi
  obtain ⟨g1, g2⟩ := vecAt_of h1 ⟨hl, by decide, k1, k2⟩
  exact ⟨⟨g1, es_in h2 (by omega)⟩, .inr ⟨_, ho _ k4, rfl, by show 24 * xs.length ≤ 0x1000; omega⟩, g2⟩

theorem res_claim (h : Honest W) (hc : a.colsA = W.cols) (hx : chi.length = 9) (ho : ∀ b ∈ newR, b ∈ own) {t : Nat} (ht : t < 6) :
    (VecEAt d (off aR (48 * t)) (rP (2 * t)) (claimT a s xi chi t).1 ∧ ProverAsm.Contract.Prove.Cut.Held own (rP (2 * t)) (24 * (claimT a s xi chi t).1.length) ∧ UsizeAt d (off aR (48 * t)) 170) ∧
      VecEAt d (off (off aR (48 * t)) 24) (rP (2 * t + 1)) (claimT a s xi chi t).2 ∧ ProverAsm.Contract.Prove.Cut.Held own (rP (2 * t + 1)) (24 * (claimT a s xi chi t).2.length) ∧ UsizeAt d (off (off aR (48 * t)) 24) 170 := by
  obtain ⟨h1, h2⟩ := claim_len (s := s) (xi := xi) h hc hx ht
  obtain ⟨g1, g2⟩ := hdrs_at (p := fun t ↦ rP (2 * t)) (p' := fun t ↦ rP (2 * t + 1)) (n := fun t ↦ (claimT a s xi chi t).1.length) (n' := fun t ↦ (claimT a s xi chi t).2.length) (H _ (List.mem_cons_of_mem _ List.mem_cons_self)) ht
  have blk : ∀ {e : Ent}, e ∈ [(rP (2 * t), 0x1000, pad 0x1000 (es (claimT a s xi chi t).1)), (rP (2 * t + 1), 0x1000, pad 0x1000 (es (claimT a s xi chi t).2))] → HoldsAt d e.1 e.2.2 := fun he ↦
    H _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht, he⟩)))
  exact ⟨vecR_in (by omega) g1 (blk List.mem_cons_self) (by omega) ho, vecR_in (by omega) g2 (blk (List.mem_cons_of_mem _ List.mem_cons_self)) (by omega) ho⟩

/-- **The six claims.** -/
theorem res_held (h : Honest W) (hc : a.colsA = W.cols) (hx : chi.length = 9) (ho : ∀ b ∈ newR, b ∈ own) : TableClaimsHeld own d (fA 1712) chi (tablesOf a s xi) := by
  refine ⟨aR, (res_vec H).1, .inr ⟨_, ho _ List.mem_cons_self, rfl, by decide⟩, fun t ht ↦ ?_⟩
  rw [show (tablesOf a s xi).getD t default = tabP a s xi t from getD_range _ ht]
  obtain ⟨⟨k1, k2, -⟩, k3, k4, -⟩ := res_claim H h hc hx ho ht
  rw [show off (off aR (48 * t)) 24 = off aR (claimsBytes * t + 24) by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at k3
  exact ⟨⟨_, k1, k2⟩, _, k3, k4⟩

theorem res_free [Kraken.Labels] (h : Honest W) (hc : a.colsA = W.cols) (hx : chi.length = 9) : claimsFree d (fA 1712) = ((List.range 6).flatMap fun t ↦ [rP (2 * t), rP (2 * t + 1)]) ++ [aR] := by
  obtain ⟨c1, c2, c3⟩ := free_hdr (res_vec H) (by decide)
  unfold claimsFree vecsFree arrayFree
  rw [c1, c2, c3]
  refine congrArg (· ++ [aR]) (List.flatMap_congr fun t ht ↦ ?_)
  obtain ⟨⟨k1, -, k2⟩, k3, -, k4⟩ := res_claim H h hc hx (own := newR) (fun _ h ↦ h) (List.mem_range.1 ht)
  show List.flatMap (fun o ↦ vecFree d (off (off aR (48 * t)) o)) [0, 24] = _
  rw [List.flatMap_cons, List.flatMap_singleton, show off (off aR (48 * t)) 0 = off aR (48 * t) from BitVec.add_zero _]
  exact congrArg₂ (· ++ ·) (free_hdr ⟨k1.1, k2⟩ (by decide)).1 (free_hdr ⟨k3.1, k4⟩ (by decide)).1

end

/-- What the drop of the transcript's proof frees. -/
theorem proof_free [Kraken.Labels] (H : ∀ e ∈ callE ret sp2 pf, HoldsAt d e.1 e.2.2) : proofFree d (fA 960) = [aPf] := by
  have hw : ∀ {i o v : Nat}, (trE sp2 0x100000 aPf pf.length)[i]? = some (fA o, 8, w v) → v < 2 ^ 64 → WordAt d (fA o) 8 v := fun hi hv ↦
    ProverAsm.Bus.X64.wordAt_of_usizeAt (usizeAt_of (H _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_getElem? hi)))) hv)
  unfold proofFree
  rw [fo, show 960 + TranscriptTier.proofOff = 1200 from rfl, vecFree_at (cap := 0x100000) (ptr := aPf) (hw (i := 1) rfl (by decide)) (by rw [fo]; exact hw (i := 2) rfl (by decide))]
  rfl

end

theorem named_ok : ((aPf, 0x100000) :: ((List.range 6).flatMap fun t ↦ [(rP (2 * t), 0x1000), (rP (2 * t + 1), 0x1000)]) ++ [(aR, 288)]).Nodup ∧
    (∀ b ∈ (aPf, 0x100000) :: ((List.range 6).flatMap fun t ↦ [(rP (2 * t), 0x1000), (rP (2 * t + 1), 0x1000)]) ++ [(aR, 288)], b ∈ (aPf, 0x100000) :: newR) ∧
    LayOk ((aPf, 0x100000) :: newR) ∧ ∀ b ∈ (aPf, 0x100000) :: newR, 0x400000 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x40000000 ∧ 0 < b.2 := by decide +kernel

/-- The columns, as the slices have them. -/
theorem colsR_at {d : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {sp : Sponge} {q : List K} (V : Vals W z ps sp q) (H : InMem d W z ps q) (K' : InLive d W) : ColsAt d aSlices (bufsP W) (colsP W) :=
  cols_in V (K' (aSlices, 3360, slicesD W) (List.mem_of_getElem? (i := 5) rfl)) (big H (e := (aQ, 409600, q.flatMap K.toBytes)) 0 rfl) fun _ hi ↦ col_at H V.honest hi

/-! ## The state -/

/-- The registers at the return. -/
def regsB : Reg64s := { rsp := 0x3FE490, r14 := ⟨aIn⟩ }

section
variable [Host] [End] {G C : Label → Nat} {σ σ2 : RtState} {d d2 : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {sp sp1 sp2 : Sponge} {q : List K} {s : BusState} {xi : E} {bytes b2 : List UInt8} {ret : Nat} {chi : List E}

/-- The bytes at the return. -/
abbrev restR (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) (s : BusState) (xi : E) (sp2 : Sponge) (pf : List UInt8) (ret : Nat) (chi : List E) : List Ent :=
  restT W z ps q (argsE W ps sp) s xi ret sp2 pf ++ resE (argsE W ps sp) s xi chi

/-- **The state at the return**, from the call's state `P`. -/
structure Later (G C : Label → Nat) (σ σ2 : RtState) (d d2 : DataMem) (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) (s : BusState) (xi : E) (sp1 : Sponge) (bytes : List UInt8) (ret : Nat) (sp2 : Sponge) (b2 : List UInt8) (chi : List E) : Prop where
  call : Now G C σ d W z ps sp q s xi sp1 bytes ret
  run : transcriptRun (tableSumcheckA s.point (tablesOf (argsE W ps sp) s xi)) sp1 = some ((chi, (tablesOf (argsE W ps sp) s xi).flatMap fun t ↦ (tableClaim chi t).2), sp2, b2)
  len : b2.length = tabN
  point : chi.length = 9
  good : Good sp2
  more : More σ σ2 d d2 sizesT sizesR
  proc : Proc G C σ2 d2 W (sizesT ++ sizesR) (ownT ++ newR) (restR W z ps sp q s xi sp2 (ps.proof ++ bytes ++ b2) ret chi)

omit [Host] [End] in
theorem proof_le2 (V : TVals W z ps sp q s xi sp1 bytes) (h : b2.length = tabN) : (ps.proof ++ bytes ++ b2).length ≤ 0x100000 := by
  rw [List.length_append, List.length_append, V.base.proof, V.len, h]
  decide +kernel

theorem later_exists (P : Now G C σ d W z ps sp q s xi sp1 bytes ret) : ∃ σ2 d2 sp2 b2 chi, Later G C σ σ2 d d2 W z ps sp q s xi sp1 bytes ret sp2 b2 chi := by
  have hc := colsA_E W ps sp
  obtain ⟨chi, sp2, b2, h1, h2, h3, h4⟩ := table_run (a := argsE W ps sp) (xi := xi) P.vals.base.honest rfl hc P.vals.point P.vals.good
  obtain ⟨σ2, d2, h5, h6⟩ := step_exists P.proc (partsR (a := argsE W ps sp) (xi := xi) (ret := ret) P.vals.base rfl hc P.vals.point h4 (proof_le2 P.vals h2) h3)
  exact ⟨σ2, d2, sp2, b2, chi, P, h1, h2, h3, h4, h5, h6⟩

variable (L : Later G C σ σ2 d d2 W z ps sp q s xi sp1 bytes ret sp2 b2 chi)
include L

local notation "dN" => dmB d2 W (restR W z ps sp q s xi sp2 (ps.proof ++ bytes ++ b2) ret chi)

theorem Later.holds {e : Ent} (he : e ∈ restT W z ps q (argsE W ps sp) s xi ret sp2 (ps.proof ++ bytes ++ b2)) : HoldsAt dN e.1 e.2.2 := L.proc.holds (List.mem_append_left _ he)

theorem Later.inMem : InMem dN W z ps q := fun _ he ↦ L.proc.now.holds ((List.mem_append.1 he).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ h)))

theorem Later.inLive : InLive dN W := fun _ he ↦ L.holds (List.mem_append_right _ (List.mem_append_left _ he))

theorem Later.inCall {e : Ent} (he : e ∈ callE ret sp2 (ps.proof ++ bytes ++ b2)) : HoldsAt dN e.1 e.2.2 := L.holds (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ he)))

theorem Later.inInputs : ∀ e ∈ inputE (argsE W ps sp) s xi, HoldsAt dN e.1 e.2.2 := fun _ he ↦ L.holds (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ he))))

theorem Later.inRes : ∀ e ∈ resE (argsE W ps sp) s xi chi, HoldsAt dN e.1 e.2.2 := fun _ he ↦ L.proc.holds (List.mem_append_right _ he)

theorem Later.psPre : PsPre (held σ2) (fA 960) (psT sp2 (ps.proof ++ bytes ++ b2)) dN :=
  ps_in L.inMem (cap := 0x100000#64) (p := aPf) (fun _ he ↦ L.inCall (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))) (pad_at (L.inCall (e := (aPf, 0x100000, _)) (List.mem_cons_of_mem _ List.mem_cons_self))) L.good.2 L.good.1
    ⟨proof_le2 L.call.vals L.len, by decide, by decide, by decide⟩ (L.proc.live.2 (.inl (List.mem_append_left _ ((ownT_iff _).2 (.inr (by decide +kernel)))))) (L.proc.mapped (by decide)) (L.proc.now.file.table _ ProverAsm.Witness.TwoState.rc_table).1

local notation "m1" => mB regsT (dmT d W z ps sp q s xi sp1 bytes ret)
local notation "tA" => argsT W ps sp s xi sp1 bytes (dmT d W z ps sp q s xi sp1 bytes ret)

omit [Host] [End] L in
/-- What the call writes of the lists: the transcript, the result. -/
theorem written_in {sp' : Sponge} {pf : List UInt8} {e : Ent} (he : e ∈ callE ret sp' pf) : e = (0x3FE488#64, 8, w ret) ∨ ∀ p, InRange e.1 e.2.1 p → InRegions [(fA 1712, 24), (fA 960, 288), (aPf, 0x100000)] p := by
  have h : e = (0x3FE488#64, 8, w ret) ∨ (e.1, e.2.1) ∈ [(aPf, 0x100000), (fA 960, 240), (fA 1200, 8), (fA 1208, 8), (fA 1216, 8)] := (List.mem_cons.1 he).imp_right fun h ↦
    List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) h
  refine h.imp_right fun h p hp ↦ ?_
  have sub : ∀ r ∈ [(aPf, 0x100000), (fA 960, 240), (fA 1200, 8), (fA 1208, 8), (fA 1216, 8)], r = (aPf, 0x100000) ∨ ((fA 960).toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (fA 960).toNat + 288) := by decide
  rcases sub _ h with h | h
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [h1, h2] at hp
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hp⟩
  · have hN : (fA 960).toNat = 0x3FE850 := by decide
    dsimp only at h
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).1 hp
    exact ⟨(fA 960, 288), List.mem_cons_of_mem _ List.mem_cons_self, (NativeRustcX64.Sym.inRange_iff (by rw [hN]; decide)).2 (by dsimp only at *; omega)⟩

/-- **The callee returned.** -/
theorem Later.back : Back ProverAsm.Witness.States.holeLib (sC - 2944) (held σ) 2 pE wE tbP cellW (scW C) (tA).ps.proofBlock ((tA).written m1) m1 (held σ2) ((aPf, 0x100000) :: newR) ⟨mB regsB dN, retOf m1⟩ := by
  have wr : (tA).written m1 = [(fA 1712, 24), (fA 960, 288), (aPf, 0x100000)] := rfl
  have fr : (tA).ps.proofBlock = [(aPf, 0x100000)] := rfl
  rw [wr, fr]
  have low : LowStack.At G C (sC - 2944) σ d sizesT (progE W ++ restT W z ps q (argsE W ps sp) s xi ret sp1 (ps.proof ++ bytes)) (mgC (dmT d W z ps sp q s xi sp1 bytes ret)) m1 := ⟨L.call.proc.now, rfl, rfl, by decide⟩
  have common : ∀ {sp' sp'' : Sponge} {pf pf' : List UInt8} {e : Ent}, e ∈ restT W z ps q (argsE W ps sp) s xi ret sp' pf → e ∈ restT W z ps q (argsE W ps sp) s xi ret sp'' pf' ∨ ∀ p, InRange e.1 e.2.1 p → InRegions [(fA 1712, 24), (fA 960, 288), (aPf, 0x100000)] p := fun {_ _ _ _ e} he ↦ by
    rcases List.mem_append.1 he with he | he
    · exact .inl (List.mem_append_left _ he)
    rcases List.mem_append.1 he with he | he
    · exact .inl (List.mem_append_right _ (List.mem_append_left _ he))
    rcases List.mem_append.1 he with he | he
    · refine (written_in he).imp_left fun h ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
      rw [h]
      exact List.mem_cons_self
    · exact .inl (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ he)))
  have hM := L.more.from'
  rw [nextT, newR_eq.1] at hM
  refine step_back L.call.proc L.proc L.more (fun e he ↦ (common he).imp (List.mem_append_left _) fun h p hp ↦ .inl (h p hp)) (fun e he ↦ ?_) (by decide) (fun r hr ↦ ?_) (fun b hb ↦ ?_) (fun b hb h1 ↦ ?_) named_ok.2.2.1.2 fun b hb ↦ ?_
  · rcases List.mem_append.1 he with he | he
    · exact (common he).imp_right fun h p hp ↦ .inl (h p hp)
    · refine .inr fun p hp ↦ ?_
      have h : (e.1, e.2.1) ∈ regsR := by rw [← places_res (a := argsE W ps sp) (s := s) (xi := xi) (chi := chi)]; exact List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he
      rcases regsR_ok.2.1 _ h with h | h
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        rw [h1, h2] at hp
        exact .inl ⟨_, List.mem_cons_self, hp⟩
      · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hp
        exact .inr (hM _ h i hi)
  · cases r <;> first | exact absurd hr (by decide) | exact Eq.trans (b := 0#64) rfl rfl | exact Eq.trans (b := aIn) rfl rfl
  · rcases List.mem_cons.1 hb with rfl | hb
    · exact List.mem_append_left _ ((ownT_iff _).2 (.inr (by decide +kernel)))
    · exact List.mem_append_right _ hb
  · rcases List.mem_cons.1 hb with rfl | hb
    · exact List.mem_cons_self
    · have h2 := (blocksAt_at sizesT hp0 (by rw [nextT]; decide) b ((L.call.proc.parts.blocks b).2 h1)).2
      have h3 := (newR_eq.2.2.2.2 b hb)
      rw [nextT] at h2
      omega
  · obtain ⟨h1, h2, h3⟩ := named_ok.2.2.2 b hb
    refine low.offStack (by unfold NoWrap; omega) h3 fun p hp ↦ .inr ?_
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).1 hp
    omega

omit [Host] [End] L in
/-- A table of the call is the run's. -/
theorem call_tab (a : BalanceArgs) (t : Nat) : callTable a s xi t = tabP a s xi t := by
  unfold callTable tabP BalanceArgs.colsA
  rw [List.map_take, List.map_drop, List.map_map, show (Array.toList ∘ List.toArray : List K → List K) = id from rfl, List.map_id]

omit [Host] [End] L in
/-- The call's tables are the run's. -/
theorem args_ts {dx : DataMem} : (argsT W ps sp s xi sp1 bytes dx).ts = tablesOf (argsE W ps sp) s xi ∧ (argsT W ps sp s xi sp1 bytes dx).zeta = s.point ∧ (argsT W ps sp s xi sp1 bytes dx).ps = psT sp1 (ps.proof ++ bytes) := ⟨List.map_congr_left fun t _ ↦ call_tab _ t, rfl, rfl⟩

/-- The transcript at the return. -/
theorem Later.now : TranscriptNow ((aPf, 0x100000) :: newR) (held σ2) dN (fA 960) (psT sp1 (ps.proof ++ bytes)) sp2 b2 := by
  refine ⟨L.good.1, ⟨0x100000#64, aPf⟩, L.psPre.1, fun b hb ↦ ?_⟩
  obtain rfl := List.mem_singleton.1 (show b ∈ [(aPf, 0x100000)] from hb)
  exact List.mem_cons_self

/-- The inputs are as they were. -/
theorem Later.inputs {dx : DataMem} : ∀ t < 6, TableInputAt dN (off aIn (tableInputBytes * t)) ((argsT W ps sp s xi sp1 bytes dx).bufs.getD t default) ((argsT W ps sp s xi sp1 bytes dx).ts.getD t default) := by
  intro t ht
  have V := L.call.vals.base
  rw [show (argsT W ps sp s xi sp1 bytes dx).bufs.getD t default = callBufs (argsE W ps sp) (liveE dx) gP t from getD_range _ ht, show (argsT W ps sp s xi sp1 bytes dx).ts.getD t default = callTable (argsE W ps sp) s xi t from getD_range _ ht]
  refine input_at L.call.values xi ht (inputs_in V.honest rfl L.call.vals.point L.inInputs (b := liveE dx) rfl) ?_ (by show aSlices.toNat % 8 = 0; decide) (by show aSlices ≠ 0; decide) ?_ (by decide)
  · exact colsR_at V L.inMem L.inLive
  · show aSlices.toNat + 16 * (colsP W).length < 2 ^ 64
    rw [(colsP_ok V.honest).1]
    decide

/-- What the caller frees is named once. -/
theorem Later.named : Named ((aPf, 0x100000) :: newR) (proofFree dN (fA 960) ++ claimsFree dN (fA 1712)) := by
  rw [proof_free (fun _ h ↦ L.inCall h), res_free L.inRes L.call.vals.base.honest (colsA_E W ps sp) L.point]
  exact ⟨_, rfl, named_ok.1, named_ok.2.1⟩

/-- **All clauses of `TableBack` hold.** -/
theorem Later.tableBack : TableBack ProverAsm.Witness.States.holeLib (sC - 2944) (held σ) 2 pE wE tbP cellW (scW C) (argsT W ps sp s xi sp1 bytes (dmT d W z ps sp q s xi sp1 bytes ret)) m1 ⟨mB regsB dN, retOf m1⟩ := by
  obtain ⟨e1, e2, e3⟩ := args_ts (W := W) (ps := ps) (sp := sp) (s := s) (xi := xi) (sp1 := sp1) (bytes := bytes) (dx := dmT d W z ps sp q s xi sp1 bytes ret)
  have hR : ∀ b ∈ newR, b ∈ (aPf, 0x100000) :: newR := fun _ h ↦ List.mem_cons_of_mem _ h
  have h1 := L.back
  have h2 := L.inputs (dx := dmT d W z ps sp q s xi sp1 bytes ret)
  unfold TableBack
  generalize argsT W ps sp s xi sp1 bytes (dmT d W z ps sp q s xi sp1 bytes ret) = A at *
  rw [e1, e2, e3]
  rw [e1] at h2
  rw [e3] at h1
  exact ⟨held σ2, (aPf, 0x100000) :: newR, chi, sp2, b2, h1, L.run, L.now, res_held L.inRes L.call.vals.base.honest (colsA_E W ps sp) L.point hR, h2, L.named⟩

end

/-! ## On the host -/

open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallHost ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **`table_sumcheck::prove` can have returned**: a state where `TablesAt` holds, and one where `TableBack` holds of it, with a ready pool of two threads at both. -/
theorem tables_back_two : ∃ cd S σ pool wp tb cell off sc mx W z ps sp0 σ' pool' wp' sc' own a s xi sp bytes ta q stack bufs zb st st', Placed execCode cd ∧
    TablesAt cd sInput ProverAsm.Witness.States.holeLib S σ none 2 pool wp tb cell off sc [] [] mx W z ps sp0 σ' 2 pool' wp' sc' own a s xi sp bytes ta q stack bufs zb st ∧
    TableBack ProverAsm.Witness.States.holeLib (S - 2944) σ' 2 pool' wp' tb cell sc' ta st.data st' ∧ PoolReady σ' 2 pool' wp' cell sc' st.data.dmem ∧ σ'.tls 1 ≠ 0 := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨cd, hc⟩ : ∃ cd, Placed execCode cd := execution2
  obtain ⟨σ, d, W, z, ps, sp, q, s, xi, sp1, bytes, P⟩ := now_exists (retW cd)
  obtain ⟨σ2, d2, sp2, b2, chi, L⟩ := later_exists P
  exact ⟨cd, _, _, _, _, _, _, _, _, _, W, z, ps, sp, _, _, _, _, _, _, s, xi, sp1, bytes, _, _, _, _, _, _, _, hc, P.tablesAt cd, L.tableBack, P.proc.now.ready, P.proc.now.second⟩

/-- **The place `TablesReturned` is met** by an execution that has the two states. -/
theorem tables_returned_two : ∃ cd S σ pool wp tb cell off sc mx r i j, Placed execCode cd ∧ TablesReturned cd sInput ProverAsm.Witness.States.holeLib S σ none 2 pool wp tb cell off sc [] [] mx r i j := by
  obtain ⟨cd, S, σ, pool, wp, tb, cell, off, sc, mx, W, z, ps, sp0, σ', pool', wp', sc', own, a, s, xi, sp, bytes, ta, q, stack, bufs, zb, st, st', hc, h1, h2, -⟩ := tables_back_two
  exact ⟨cd, S, σ, pool, wp, tb, cell, off, sc, mx, fun n ↦ if n = 0 then st else st', 0, 1, hc, W, z, ps, sp0, σ', 2, pool', wp', sc', own, a, s, xi, sp, bytes, ta, q, stack, bufs, zb, 0, Nat.le_refl _, Nat.zero_le _, h1, h2⟩

#guard_axioms tables_back_two
#guard_axioms tables_returned_two

end ProverAsm.Witness.TablesCut
