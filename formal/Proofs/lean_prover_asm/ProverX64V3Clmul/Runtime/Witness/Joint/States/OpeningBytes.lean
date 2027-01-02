import ProverX64V3Clmul.Runtime.Witness.Joint.States.OpeningValues
import ProverAsm.Heavy

/-!
# The bytes at the call of `pcs::open`, for the cut's state

- `cw`, `committed_to`, `backing_to`: the commitment, moved to 1344 of the frame, with the buffers that it had at 2192;
- `callP`: what the call has in addition: that copy, the stack's `Vec` at 720, the ring claim at 848 with its one claim in a block `aRc` of its own;
- `partsP`: the blocks and the bytes;
- `ring_at`, `psState_at`, `claims_at`: what the bytes say.
-/

namespace ProverAsm.Witness.OpeningCut

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir (ProverDataAt StackClaimAt RingOpenAt ringBlock VecBytesAt)
open ProverAsm.Contract.Whir (CommittedAt)
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Contract.Prove.Cut
open ProverAsm.Witness.BodyState ProverAsm.Witness.CommitTwo ProverAsm.Witness.SmallInput ProverAsm.Witness.BusCut
open ProverAsm.Witness.BusTwo hiding At
open ProverAsm.Witness.BusEntry (hdr length_hdr length_w vecAt_of holdsAt_append es)
open ProverAsm.Witness.Commit (Ent w LayOk usizeAt_of noWrap_of)
open ProverAsm.Witness.StepState ProverAsm.Witness.TablesCut ProverAsm.Witness.RebuildCut ProverAsm.Witness.ReductionCut
open ProverX64V3Clmul.Runtime.Witness.Joint (blocksAt nexts)
open XmssAsm.Witness (HoldsAt)

set_option maxRecDepth 100000

/-! ## The commitment's copy -/

/-- The words of the commitment's copy. -/
def cw : List (Nat × Nat) := [
  (1344, 0), (1352, 11), (1360, 56), (1368, 1), (1376, 1), (1384, 11), (1392, 114688), (1400, aCw.toNat), (1408, 114688), (1416, 66), (1424, aEv.toNat), (1432, 66), (1440, 11), (1448, aTb.toNat), (1456, 11), (1464, 4095), (1472, aNodes.toNat), (1480, 4095), (1488, 0), (1496, 2048), (1504, 56), (1512, 16), (1520, aZ.toNat), (1528, 16), (1536, 0), (1568, 16), (1576, 1)]

def copyE (z : List E × E) : List Ent := cw.map (fun p ↦ (fA p.1, 8, w p.2)) ++ [(fA 1544, 24, z.2.toBytes)]

theorem cw_lt : ∀ p ∈ cw, p.2 < 2 ^ 64 := by decide

section
variable {d : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {sp : Sponge} {q : List K} (H : InMem d W z ps q) (Hc : ∀ e ∈ copyE z, HoldsAt d e.1 e.2.2)

include Hc in
theorem wordC {o v : Nat} (h : (o, v) ∈ cw) : UsizeAt d (fA o) v := usizeAt_of (Hc (fA o, 8, w v) (List.mem_append_left _ (List.mem_map.2 ⟨_, h, rfl⟩))) (cw_lt _ h)

include Hc in
theorem vecC {o n : Nat} {p : BitVec 64} (h : (o, n) ∈ cw ∧ (o + 8, p.toNat) ∈ cw ∧ (o + 16, n) ∈ cw) (hp : n < 2 ^ 63 ∧ p ≠ 0 ∧ p.toNat % 8 = 0) : VecAt d (fA o) p n :=
  ⟨n, wordC Hc h.1, by rw [fo]; exact wordC Hc h.2.1, by rw [fo]; exact wordC Hc h.2.2, Nat.le_refl _, hp.1, hp.2.1, hp.2.2⟩

include H Hc

theorem data_to (V : Vals W z ps sp q) : ProverDataAt d (fA 1344) ⟨aEv, aTb, aNodes⟩ 16 1 q := by
  have cwq : VecKAt d (fA 1392) aCw (List.ofFn (n := 2 ^ 11 * 56) fun i ↦ codewordAt 11 1 (laneMsg q 50 56 1024) (i.val / 56) (i.val % 56)) := by
    rw [cw_eq]
    exact ⟨by rw [cw_len]; exact vecC Hc (by decide) (by decide), noWrap_of (by rw [cw_len]; decide), big H (e := (aCw, 917504, (cwQ q).flatMap K.toBytes)) 4 rfl⟩
  have ev : VecKAt d (fA 1416) aEv (nttEvals 11) :=
    ⟨by rw [evals_len]; exact vecC Hc (by decide) (by decide), noWrap_of (by rw [evals_len]; decide), big H (e := (aEv, 528, (nttEvals 11).flatMap K.toBytes)) 1 rfl⟩
  have tb : KsAt d aTb (nttTables 11) := ⟨noWrap_of (by rw [ProverAsm.Contract.Commit.length_nttTables]; decide), big H (e := (aTb, 67584, (nttTables 11).flatMap K.toBytes)) 2 rfl⟩
  have nd : VecAt d (fA 1464) aNodes (cutNodes 11 0 (wordQ q)).length ∧ DigestsAt d aNodes (cutNodes 11 0 (wordQ q)) :=
    ⟨by rw [nodes_len]; exact vecC Hc (by decide) (by decide), noWrap_of (by rw [nodes_len]; decide), big H (e := (aNodes, 131040, (cutNodes 11 0 (wordQ q)).flatMap KeccakHash.digestBytes)) 3 rfl⟩
  have c0 : cutOf 11 = 0 := by decide
  unfold ProverDataAt
  rw [V.len, word_eq]
  simp only [show 16 - 6 + 1 = 11 from rfl, show rowWordsOf 50 = 56 by decide, show 2 ^ (16 - 6) = 1024 by decide]
  unfold CodewordAt NttAt CutTreeAt
  simp only [fo, c0, Nat.reduceAdd]
  exact ⟨⟨wordC Hc (by decide), wordC Hc (by decide), wordC Hc (by decide), 1, 11, wordC Hc (by decide), wordC Hc (by decide), Nat.le_refl _, by decide,
      .inl ⟨wordC Hc (by decide), aCw, cwq⟩⟩, ⟨ev, vecC Hc (by decide) (by decide), tb⟩, ⟨nd.1, nd.2, wordC Hc (by decide), wordC Hc (v := 2 ^ 11) (by decide)⟩, wordC Hc (by decide)⟩

omit H in
/-- **The copy has the plan that the commitment was made with**, for two threads. -/
theorem backing_to (V : Vals W z ps sp q) : Deployment.C4.Target.DataBacking d (fA 1344) 2 16 1 q := by
  have h1 : planDeepStart 2 11 56 1 = 1 := by decide
  have h2 : planFit (2 ^ 17) 56 = 11 := by decide
  unfold Deployment.C4.Target.DataBacking Deployment.C4.Target.L0RowsBacking
  rw [V.len, show 16 - 6 + 1 = 11 from rfl, show rowWordsOf (51200 / 2 ^ (16 - 6)) = 56 by decide, h1, h2, fo, fo]
  exact ⟨wordC Hc (by decide), wordC Hc (by decide), .inl (wordC Hc (by decide))⟩

/-- **The commitment's copy.** -/
theorem committed_to (V : Vals W z ps sp q) (hm : Mapped d (fA 1344) 240) : CommittedAt d (fA 1344) ⟨aEv, aTb, aNodes⟩ 16 1 q aZ z.1 z.2 := by
  unfold CommittedAt StackClaimAt ProverAsm.Statement.Whir.VecEAt ProverAsm.Statement.Whir.EsAt
  simp only [fo, Nat.reduceAdd, V.point]
  exact ⟨hm, data_to H Hc V, ⟨⟨vecC Hc (by decide) (by decide), noWrap_of (by decide), big H (e := (aZ, 384, z.1.flatMap E.toBytes)) 5 rfl⟩, wordC Hc (by decide), Hc (fA 1544, 24, z.2.toBytes) (List.mem_append_right _ List.mem_cons_self)⟩,
    wordC Hc (by decide), wordC Hc (by decide)⟩

end

/-! ## The blocks and the bytes -/

/-- The ring claim's block. -/
def aRc : BitVec 64 := 0x119510c0#64
def sizesR : List Nat := [48]
def newR : List (BitVec 64 × Nat) := [(aRc, 48)]

theorem newR_eq : nexts 0x11950690 sizesV = 0x119510b0 ∧ blocksAt 0x119510b0 sizesR = newR ∧ nexts 0x119510b0 sizesR ≤ 0x1c000000 ∧ (∀ n ∈ sizesR, 0 < n) ∧ LayOk newR ∧ ∀ r ∈ newR, 0 < r.2 := by decide +kernel

/-- **What the call has in addition.** -/
def callP (z : List E × E) (op : ProverAsm.Model.KeccakGkr.Opening) (rb : Nat) : List Ent :=
  copyE z ++ [(fA 720, 24, hdr 51200 aQ 51200), (fA 848, 32, hdr 1 aRc 1 ++ w rb), (aRc, 48, hdr 42 aOp op.point.length ++ hdr 64 aSl op.slices.length)]

def regsP : List (BitVec 64 × Nat) := (cw.map fun p ↦ (fA p.1, 8)) ++ [(fA 1544, 24), (fA 720, 24), (fA 848, 32), (aRc, 48)]

/-- The places of the frame that the copies take. -/
def frameP : List (BitVec 64 × Nat) := [(fA 720, 24), (fA 848, 32), (fA 1344, 240)]

section
variable {z : List E × E} {op : ProverAsm.Model.KeccakGkr.Opening} {rb : Nat}

theorem places_p : (callP z op rb).map (fun e ↦ (e.1, e.2.1)) = regsP := rfl

theorem p_len : ∀ e ∈ callP z op rb, e.2.2.length = e.2.1 := by
  intro e he
  simp only [callP, copyE, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with (⟨p, -, rfl⟩ | rfl) | rfl | rfl | rfl
  · exact length_w _
  · exact length_E _
  · exact length_hdr _ _ _
  · dsimp only
    rw [List.length_append, length_hdr, length_w]
  · dsimp only
    rw [List.length_append, length_hdr, length_hdr]

theorem regsP_ok : LayOk regsP ∧ ∀ r ∈ regsP, (∃ r' ∈ frameP, r'.1.toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ r'.1.toNat + r'.2) ∨ r ∈ newR := by decide +kernel

theorem frameP_ok : ∀ r ∈ frameP, (0x3FE480 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x3FF008) ∧ (∀ r' ∈ regsFix ++ (regsLive ++ (regsCall ++ (regsIn ++ regsO))), r' ∈ moreB ++ newB ∨ r' ∈ newO ∨ r'.1.toNat + r'.2 ≤ r.1.toNat ∨ r.1.toNat + r.2 ≤ r'.1.toNat) ∧
    ∀ r' ∈ regsX ++ regsV, r' ∈ newX ++ newV ∨ r'.1.toNat + r'.2 ≤ r.1.toNat ∨ r.1.toNat + r.2 ≤ r'.1.toNat := by decide +kernel

end

abbrev sizesP : List Nat := (sizesK ++ sizesV) ++ sizesR
abbrev ownP : List (BitVec 64 × Nat) := (ownK ++ newV) ++ newR

/-- A place of the frame that is free. -/
theorem free_p {r : BitVec 64 × Nat} (hr : r ∈ frameP) : ∀ r' ∈ regsU ++ regsX ++ regsV, r' ∈ ownK ++ newV ∨ r'.1.toNat + r'.2 ≤ r.1.toNat ∨ r.1.toNat + r.2 ≤ r'.1.toNat := fun r' h' ↦ by
  rw [List.append_assoc] at h'
  rcases List.mem_append.1 h' with h' | h'
  · have key : r' ∈ regsFix ++ (regsLive ++ (regsCall ++ (regsIn ++ regsO))) ∨ r' ∈ ownC := by
      unfold regsU at h'
      simp only [List.mem_append] at h' ⊢
      tauto
    rcases key with h | h
    · rcases (frameP_ok r hr).2.1 r' h with h | h | h
      · refine .inl (List.mem_append_left _ (ownT_K ((ownT_iff _).2 ?_)))
        exact (List.mem_append.1 h).imp (List.mem_append_right _) id
      · exact .inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
      · exact .inr h
    · exact .inl (List.mem_append_left _ (ownT_K ((ownT_iff _).2 (.inl (List.mem_append_left _ h)))))
  · refine ((frameP_ok r hr).2.2 r' h').imp_left fun h ↦ ?_
    exact (List.mem_append.1 h).elim (fun h ↦ List.mem_append_left _ (List.mem_append_right _ h)) (List.mem_append_right _)

theorem next_v : nexts 0x10100750 (sizesK ++ sizesV) = 0x119510b0 := by rw [(blocksAt_append _ _ _).2, next_x]; exact newR_eq.1

/-- **The blocks and the bytes of the cut.** -/
theorem partsP {W : Witness} {z : List E × E} {ps : ProverState} {q : List K} {a : BalanceArgs} {s : BusState} {xi : E} {ret rb : Nat} {sp5 : Sponge} {pf : List UInt8} {cs : List ProverAsm.Statement.Whir.StackPoint} {o : ProverAsm.Model.Orch.OutputClaim}
    {g : Nat → UInt64} {op : ProverAsm.Model.KeccakGkr.Opening} (P : Parts W (sizesK ++ sizesV) (ownK ++ newV) ((restU W z ps q a s xi ret sp5 pf cs o ++ witE g) ++ opE op)) :
    Parts W sizesP ownP (((restU W z ps q a s xi ret sp5 pf cs o ++ witE g) ++ opE op) ++ callP z op rb) := by
  refine P.grow next_v newR_eq.2.1 newR_eq.2.2.1 newR_eq.2.2.2.1 newR_eq.2.2.2.2 p_len (by rw [places_p]; exact regsP_ok.1) fun e he ↦ ?_
  have h : (e.1, e.2.1) ∈ regsP := List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he
  refine (regsP_ok.2 _ h).imp (fun ⟨r, hr, h1, h2⟩ ↦ ?_) id
  have h0 := (frameP_ok r hr).1
  dsimp only at h1 h2
  refine ⟨by omega, fun e' he' ↦ ?_⟩
  have h' : (e'.1, e'.2.1) ∈ regsU ++ regsX ++ regsV := by
    rw [← places_u (W := W) (z := z) (ps := ps) (q := q) (a := a) (s := s) (xi := xi) (ret := ret) (sp4 := sp5) (pf := pf) (cs := cs) (o := o), ← places_wit (g := g), ← places_op (op := op), ← List.map_append, ← List.map_append]
    exact List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he'
  refine (free_p hr _ h').imp_right fun h ↦ ?_
  dsimp only at h
  exact h.imp (fun h ↦ by omega) fun h ↦ by omega

/-! ## What they say -/

section
variable {d : DataMem} {z : List E × E} {op : ProverAsm.Model.KeccakGkr.Opening} {rb : Nat}

/-- **The ring claim.** -/
theorem ring_at (H : ∀ e ∈ callP z op rb, HoldsAt d e.1 e.2.2) (Ho : ∀ e ∈ opE op, HoldsAt d e.1 e.2.2) (h1 : op.point.length = 15) (h2 : op.slices.length = 64) (hr : rb < 2 ^ 64) :
    RingOpenAt d (fA 848) ⟨aRc, aOp, aSl⟩ rb op.point op.slices := by
  have m : ∀ e ∈ [(fA 720, 24, hdr 51200 aQ 51200), (fA 848, 32, hdr 1 aRc 1 ++ w rb), (aRc, 48, hdr 42 aOp op.point.length ++ hdr 64 aSl op.slices.length)], HoldsAt d e.1 e.2.2 := fun e he ↦ H e (List.mem_append_right _ he)
  obtain ⟨g1, g2⟩ := holdsAt_append (m (fA 848, 32, hdr 1 aRc 1 ++ w rb) (by simp))
  obtain ⟨g3, g4⟩ := holdsAt_append (m (aRc, 48, hdr 42 aOp op.point.length ++ hdr 64 aSl op.slices.length) (by simp))
  rw [length_hdr] at g2 g4
  have e1 : aOp.toNat = 0x119506a0 := rfl
  have e2 : aSl.toNat = 0x11950ab0 := rfl
  have i1 := es_in (Ho (aOp, 0x400, pad 0x400 (es op.point)) (by simp [opE])) (by show aOp.toNat + _ ≤ _; omega)
  have i2 := es_in (Ho (aSl, 1536, pad 1536 (es op.slices)) (by simp [opE])) (by show aSl.toNat + _ ≤ _; omega)
  exact ⟨(vecAt_of g1 ⟨by decide, by decide, by decide, by decide⟩).1, usizeAt_of g2 hr, ⟨(vecAt_of g3 ⟨by omega, by decide, by decide, by decide⟩).1, i1⟩, ⟨(vecAt_of g4 ⟨by omega, by decide, by decide, by decide⟩).1, i2⟩⟩

theorem stack_to {W : Witness} {ps : ProverState} {sp : Sponge} {q : List K} (H : ∀ e ∈ callP z op rb, HoldsAt d e.1 e.2.2) (Hm : InMem d W z ps q) (V : Vals W z ps sp q) : VecKAt d (fA 720) aQ q :=
  ⟨by rw [V.len]; exact (vecAt_of (H (fA 720, 24, hdr 51200 aQ 51200) (List.mem_append_right _ List.mem_cons_self)) ⟨by decide, by decide, by decide, by decide⟩).1, (stack_at Hm V).2⟩

/-- **The transcript**, as `pcs::open` states it. -/
theorem psState_at {W : Witness} {ps : ProverState} {q : List K} {ret : Nat} {sp5 : Sponge} {pf : List UInt8} (Hm : InMem d W z ps q) (T : ∀ e ∈ callE ret sp5 pf, HoldsAt d e.1 e.2.2) (hg : Good sp5) (hl : pf.length ≤ 0x100000) :
    ProverAsm.Statement.Whir.ProverStateAt d (fA 960) sp5 pf [] ⟨(aPf, 0x100000), (8, 0), []⟩ := by
  have u : ∀ {o v : Nat}, (fA o, 8, w v) ∈ trE sp5 0x100000 aPf pf.length → v < 2 ^ 64 → UsizeAt d (fA o) v := fun h hv ↦ usizeAt_of (T _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) hv
  unfold ProverAsm.Statement.Whir.ProverStateAt VecBytesAt
  simp only [fo, Nat.reduceAdd]
  refine ⟨⟨spB sp5, spB_state hg.2 hg.1, T (fA 960, 240, spB sp5) (by simp [callE, trE])⟩, ⟨u (v := 0x100000) (by simp [trE]) (by decide), u (v := aPf.toNat) (by simp [trE]) (by decide), u (v := pf.length) (by simp [trE]) (by omega), hl, by decide, by decide,
      noWrap_of (by have : aPf.toNat = 0x11245be0 := by decide
                    omega), pad_at (T (aPf, 0x100000, pad 0x100000 pf) (by simp [callE]))⟩,
    word Hm (v := 0) (by decide +kernel), word Hm (v := 8) (by decide +kernel), word Hm (v := 0) (by decide +kernel), Nat.le_refl _, by decide, by decide, by decide, noWrap_of (by decide), rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

end

#guard_axioms partsP
#guard_axioms committed_to
#guard_axioms psState_at

end ProverAsm.Witness.OpeningCut
