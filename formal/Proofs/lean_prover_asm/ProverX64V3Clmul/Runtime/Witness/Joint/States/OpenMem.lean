module

public import ProverX64V3Clmul.Runtime.Witness.Joint.States.OpenData
public import ProverAsm.Commit.X64.Rows.Backing
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The small opening's data in its memory

What the contracts of the opening say of the arguments (`ps_at`, `stack_at`, `data_at`, `committed_at`, `config_at`, `claims_at`, `ring_at`) holds in each memory `Mem`.
-/

namespace ProverAsm.Witness.TwoState.OpenTwo

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile
open XmssAsm.Witness ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness.Two (End)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Contract.Whir
open ProverAsm.Model.Whir.StackOpen
open ProverAsm.Witness.Commit (Ent w z usizeAt_of sponge spongeBytes spongeBytes_state noWrap_of)
open ProverAsm.Contract.Commit (length_nttTables)
open ProverAsm.Witness.WhirPre (levels nttEvals_len length_flatMap_E)

set_option maxRecDepth 100000

public section

/-! ## Parts of held bytes -/

section
variable {d : DataMem} {a : BitVec 64}

theorem holds_mid {x y t : List UInt8} (h : HoldsAt d a (x ++ y ++ t)) : HoldsAt d (off a x.length) y := ProverAsm.Contract.Layout.bytes_mid h

theorem holds_left {x y : List UInt8} (h : HoldsAt d a (x ++ y)) : HoldsAt d a x := fun i hi ↦ by
  have := h i (by rw [List.length_append]; omega)
  rwa [List.getElem_append_left hi] at this

theorem holds_right {x y : List UInt8} (h : HoldsAt d a (x ++ y)) : HoldsAt d (off a x.length) y :=
  holds_mid (t := []) (by rwa [List.append_nil])

/-- An element of a list whose elements have `k` bytes each. -/
theorem elem_at {α : Type} {f : α → List UInt8} {k : Nat} (hf : ∀ x, (f x).length = k) {xs : List α} (h : HoldsAt d a (xs.flatMap f)) (i : Nat)
    (hi : i < xs.length) : HoldsAt d (off a (k * i)) (f xs[i]) := by
  have hs : xs.flatMap f = (xs.take i).flatMap f ++ f xs[i] ++ (xs.drop (i + 1)).flatMap f := by
    conv_lhs => rw [← List.take_append_drop i xs, List.drop_eq_getElem_cons hi, List.flatMap_append, List.flatMap_cons, ← List.append_assoc]
  rw [hs] at h
  have := holds_mid h
  rwa [ProverAsm.Witness.WhirPre.length_flatMap_const f k hf, List.length_take, Nat.min_eq_left hi.le, Nat.mul_comm] at this

end

/-! ## The words -/

theorem wsA_lt : ∀ p ∈ wsA, p.2 < 2 ^ 64 := by decide +kernel

section
variable [Kraken.Labels] [End] {G C : Label → Nat} {rt : Runtime} {σ : RtState} {d : DataMem}

theorem Mem.u (hM : Mem G C rt σ d) {a : BitVec 64} {n : Nat} (h : (a, n) ∈ wsA) : UsizeAt d a n :=
  usizeAt_of (hM.near.holds (a, 8, w n) (List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩))) (wsA_lt _ h)

theorem Mem.e (hM : Mem G C rt σ d) (i : Nat) (h : i < osA.length) : HoldsAt d (osA[i]'h).1 (osA[i]'h).2.2 :=
  hM.near.holds _ (List.mem_append_right _ (List.getElem_mem h))

theorem Mem.eh (hM : Mem G C rt σ d) (i : Nat) (h : i < csW.length) : HoldsAt d (csW[i]'h).1 (csW[i]'h).2.2 :=
  hM.heap _ (List.getElem_mem h)

theorem Mem.word (hM : Mem G C rt σ d) {a : BitVec 64} {n : Nat} (h : (a, n) ∈ wsA) : wordOf d a 8 = n :=
  (ProverAsm.Bus.X64.wordAt_of_usizeAt (hM.u h)).2

/-- A `Vec`'s header in the free bytes. -/
theorem Mem.vec (hM : Mem G C rt σ d) {a p : BitVec 64} {n : Nat} (h : ∀ x ∈ vecW a p n, x ∈ wsA)
    (hn : n < 2 ^ 63 ∧ p ≠ 0 ∧ p.toNat % 8 = 0) : VecAt d a p n :=
  ⟨n, hM.u (h _ (by simp [vecW])), hM.u (h _ (by simp [vecW])), hM.u (h _ (by simp [vecW])), Nat.le_refl _, hn.1, hn.2.1, hn.2.2⟩

/-! ## The arguments -/

theorem ps_at (hM : Mem G C rt σ d) : ProverStateAt d aPs sponge proofW [] ⟨(aProof, 32), (8, 0), []⟩ :=
  ⟨⟨spongeBytes, spongeBytes_state, hM.e 0 (by decide)⟩,
    ⟨hM.u (by decide +kernel), hM.u (by decide +kernel), hM.u (n := 24) (by decide +kernel), by decide, by decide, by decide, noWrap_of (by decide),
      hM.eh 6 (by decide)⟩,
    hM.u (by decide +kernel), hM.u (by decide +kernel), hM.u (by decide +kernel), Nat.le_refl _, by decide, by decide, by decide,
    noWrap_of (by decide), rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

theorem stack_at (hM : Mem G C rt σ d) : VecKAt d aStackVec aStackBuf stackW :=
  ⟨by rw [stackW_len]; exact hM.vec (by decide +kernel) (by decide), noWrap_of (by rw [stackW_len]; decide), hM.eh 0 (by decide)⟩

omit [Kraken.Labels] [End] in
theorem word_eq : committedWord 16 1 stackW = wordW := by
  unfold wordW
  rfl

omit [Kraken.Labels] [End] in
theorem cw_eq : (List.ofFn (n := 2 ^ 11 * 8) fun i ↦ codewordAt 11 1 (laneMsg stackW 2 8 1024) (i.val / 8) (i.val % 8)) = cwW := by
  unfold cwW
  rfl

theorem data_at (hM : Mem G C rt σ d) : ProverDataAt d aData ⟨aEv, aTb, aNodes⟩ 16 1 stackW := by
  unfold ProverDataAt
  rw [stackW_len, word_eq]
  refine ⟨⟨hM.u (n := 11) (by decide +kernel), hM.u (n := 8) (by decide +kernel), hM.u (by decide +kernel), 1, 14, hM.u (by decide +kernel), hM.u (by decide +kernel),
      Nat.le_refl _, by decide, .inl ⟨hM.u (by decide +kernel), aCw, ?_⟩⟩,
    ⟨⟨by rw [show (nttEvals (16 - 6 + 1)).length = 66 from nttEvals_len]; exact hM.vec (by decide +kernel) (by decide),
        noWrap_of (by rw [show (nttEvals (16 - 6 + 1)).length = 66 from nttEvals_len]; decide), hM.eh 1 (by decide)⟩,
      hM.vec (n := 11) (by decide +kernel) (by decide),
      noWrap_of (by rw [length_nttTables]; decide), hM.eh 2 (by decide)⟩,
    ⟨by rw [show (cutNodes (16 - 6 + 1) (cutOf (16 - 6 + 1)) wordW).length = 4095 from nodesW_len]
        exact hM.vec (by decide +kernel) (by decide),
      ⟨noWrap_of (by
        rw [show (cutNodes (16 - 6 + 1) (cutOf (16 - 6 + 1)) wordW).length = 4095 from nodesW_len]
        decide), hM.eh 3 (by decide)⟩, hM.u (n := 0) (by decide +kernel), hM.u (n := 2048) (by decide +kernel)⟩, hM.u (n := 8) (by decide +kernel)⟩
  have key : VecKAt d (off aData 48) aCw (List.ofFn (n := 2 ^ 11 * 8) fun i ↦ codewordAt 11 1 (laneMsg stackW 2 8 1024) (i.val / 8) (i.val % 8)) := by
    rw [cw_eq]
    exact ⟨by rw [cwW_len]; exact hM.vec (by decide +kernel) (by decide), noWrap_of (by rw [cwW_len]; decide), hM.eh 4 (by decide)⟩
  exact key

/-- **The commitment has its plan**, for two threads. -/
theorem backing_at (hM : Mem G C rt σ d) : Deployment.C4.Target.DataBacking d aData 2 16 1 stackW := by
  have h1 : planDeepStart 2 11 8 1 = 1 := by decide
  have h2 : planFit (2 ^ 17) 8 = 14 := by decide
  unfold Deployment.C4.Target.DataBacking Deployment.C4.Target.L0RowsBacking
  rw [stackW_len, show 16 - 6 + 1 = 11 from rfl, show rowWordsOf (2048 / 2 ^ (16 - 6)) = 8 by decide, h1, h2]
  exact ⟨hM.u (by decide +kernel), hM.u (by decide +kernel), .inl (hM.u (by decide +kernel))⟩

theorem z_at (hM : Mem G C rt σ d) : EsAt d aZ zW := ⟨noWrap_of (by decide), hM.eh 5 (by decide)⟩

theorem committed_at (hM : Mem G C rt σ d) : CommittedAt d aData ⟨aEv, aTb, aNodes⟩ 16 1 stackW aZ zW vW :=
  ⟨hM.near.mapped (by decide) (by decide), data_at hM,
    ⟨⟨hM.vec (n := 16) (by decide +kernel) (by decide), z_at hM⟩, hM.u (by decide +kernel), hM.e 1 (by decide)⟩, hM.u (by decide +kernel), hM.u (by decide +kernel)⟩

theorem config_at (hM : Mem G C rt σ d) : WhirConfigAt d aConfig ⟨aRates, aFolds, aQueries⟩ levels := by
  refine ⟨⟨hM.vec (n := 3) (by decide +kernel) (by decide), noWrap_of (by decide), fun i h ↦ ?_⟩,
    ⟨hM.vec (n := 3) (by decide +kernel) (by decide), noWrap_of (by decide), fun i h ↦ ?_⟩,
    hM.u (by decide +kernel), hM.u (by decide +kernel), by decide, by decide, noWrap_of (by decide), fun i h ↦ ?_⟩
  all_goals
    have h : i < 3 := h
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · exact hM.u (n := 1) (by decide +kernel)
  · exact hM.u (n := 4) (by decide +kernel)
  · exact hM.u (n := 7) (by decide +kernel)
  · exact hM.u (n := 6) (by decide +kernel)
  · exact hM.u (n := 4) (by decide +kernel)
  · exact hM.u (n := 4) (by decide +kernel)
  · exact hM.u (n := 223) (by decide +kernel)
  · exact hM.u (n := 56) (by decide +kernel)
  · exact hM.u (n := 30) (by decide +kernel)

omit [Kraken.Labels] [End] in
theorem ring_block : ringBlock 16 layoutW = 0 := by decide +kernel
omit [Kraken.Labels] [End] in
theorem ring_offset : ringOffset 16 layoutW = 0 := by decide +kernel

theorem ring_at (hM : Mem G C rt σ d) : RingOpenAt d aRing ⟨aRingClaim, aPoint, aSlices⟩ (ringBlock 16 layoutW) pointW slicesW := by
  rw [ring_block]
  exact ⟨hM.vec (by decide +kernel) (by decide), hM.u (by decide +kernel),
    ⟨hM.vec (n := 10) (by decide +kernel) (by decide), noWrap_of (by decide), hM.e 3 (by decide)⟩,
    ⟨hM.vec (n := 64) (by decide +kernel) (by decide), noWrap_of (by decide), hM.e 2 (by decide)⟩⟩

/-! ### The claims -/

/-- The one coordinate of claim `i`. -/
theorem pts_at (hM : Mem G C rt σ d) (i : Nat) (h : i < ccsW.length) : EsAt d (off aPts (24 * i)) ccsW[i].point := by
  have h3 := (ccs_ok _ (List.getElem_mem h)).2.2
  have hi := ccs_len ▸ h
  have hb : HoldsAt d (off aPts (24 * i)) (coordB (ccsW[i]'h)) := elem_at (f := coordB) (k := 24) (fun _ ↦ rfl) (hM.e 5 (by decide)) i h
  refine ⟨noWrap_of ?_, ?_⟩
  · rw [h3]
    have : (off aPts (24 * i)).toNat = 0x200C0000 + 24 * i := ProverAsm.Witness.EntryLoaded.nat_add (A := 0x200C0000) (by omega)
    omega
  · obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h3
    rw [coordB, hx] at hb
    rw [hx]
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact hb

omit [Kraken.Labels] [End] in
/-- A claim from its bytes. -/
theorem claim_of {a p : BitVec 64} {c : StackPoint} (h : HoldsAt d a (claimB (p, c))) (hl : c.lowPoint.length < 2 ^ 63) (ho : c.offset < 2 ^ 64)
    (hp : p ≠ 0 ∧ p.toNat % 8 = 0) (he : EsAt d p c.lowPoint) : StackClaimAt d a p c := by
  have hw : ∀ n, (w n).length = 8 := fun n ↦ NativeRustc.length_wordBytes _
  have h4 := holds_right h
  have h := holds_left h
  have h3 := holds_right h
  have h := holds_left h
  have h2 := holds_right h
  have h := holds_left h
  have h1 := holds_right h
  have h0 := holds_left h
  simp only [List.length_append, hw] at h1 h2 h3 h4
  exact ⟨⟨⟨_, usizeAt_of h0 (Nat.lt_trans hl (by decide)), usizeAt_of h1 p.isLt, usizeAt_of h2 (Nat.lt_trans hl (by decide)), Nat.le_refl _, hl, hp.1, hp.2⟩, he⟩, usizeAt_of h3 ho, h4⟩

theorem claims_at (hM : Mem G C rt σ d) : StackClaimsAt d aClaims allPtrs spW := by
  refine ⟨noWrap_of (by rw [sp_len]; decide), by rw [allPtrs_len, sp_len], fun i h h' ↦ ?_⟩
  have hz : i < (List.zip allPtrs spW).length := by rw [List.length_zip]; omega
  have hb : HoldsAt d (off aClaims (56 * i)) (claimB ((List.zip allPtrs spW)[i]'hz)) := elem_at claimB_len (hM.e 4 (by decide)) i hz
  rw [List.getElem_zip] at hb
  have hi : i < 146 := sp_len ▸ h
  by_cases h1 : i < 145
  · have hc : i < ccsW.length := by rw [ccs_len]; exact h1
    obtain ⟨c1, c2, c3⟩ := ccs_ok _ (List.getElem_mem hc)
    obtain ⟨c4, c5, -⟩ := places_ok _ c1 c2
    have e1 : spW[i]'h = pointOf 16 (descW ccsW[i]) := by
      have : i < restW.length := by rw [rest_len]; exact h1
      simp only [spW, List.getElem_map]
      rw [show allW[i]'(by rw [all_len]; exact hi) = restW[i] from List.getElem_append_left this]
      simp only [restW, List.getElem_map]
    have e2 : allPtrs[i]'h' = off aPts (24 * i) := by
      have : i < ptrsW.length := by rw [ptrs_len]; exact h1
      rw [show allPtrs[i]'h' = ptrsW[i] from List.getElem_append_left this]
      simp only [ptrsW, List.getElem_map, List.getElem_range]
      exact BitVec.ofNat_add _ _
    rw [e1, e2] at hb ⊢
    have e3 : (off aPts (24 * i)).toNat = 0x200C0000 + 24 * i := ProverAsm.Witness.EntryLoaded.nat_add (A := 0x200C0000) (by omega)
    refine claim_of hb ?_ ?_ ⟨fun h ↦ ?_, by omega⟩ (pts_at hM i hc)
    · show ccsW[i].point.length < _
      rw [c3]
      decide
    · exact Nat.lt_of_lt_of_le c5 (by decide)
    · rw [h] at e3
      exact absurd e3 (by show ¬ 0 = _; omega)
  · obtain rfl : i = 145 := by omega
    have e1 : spW[145]'h = ⟨0, zW, vW⟩ := by
      simp only [spW, List.getElem_map]
      have : allW[145]'(by rw [all_len]; exact hi) = .ood zW vW := by
        have hr := rest_len
        simp only [allW]
        rw [List.getElem_append_right (by omega)]
        simp only [hr]
        rfl
      rw [this]
      rfl
    have e2 : allPtrs[145]'h' = aZc := (by decide : allPtrs[145]'(by decide) = aZc)
    rw [e1, e2] at hb ⊢
    exact claim_of hb (by decide) (by decide) (by decide) ⟨noWrap_of (by decide), hM.e 6 (by decide)⟩

omit [Kraken.Labels] [End] in
/-- All claims but the last. -/
theorem claims_init {a p : BitVec 64} {ps : List (BitVec 64)} {cs : List StackPoint} {c : StackPoint} (h : StackClaimsAt d a (ps ++ [p]) (cs ++ [c])) :
    StackClaimsAt d a ps cs := by
  obtain ⟨h1, h2, h3⟩ := h
  have hl : ps.length = cs.length := by simpa using h2
  refine ⟨Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by rw [List.length_append]; omega)) _) h1, hl, fun i h h' ↦ ?_⟩
  have := h3 i (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
  rwa [List.getElem_append_left h, List.getElem_append_left h'] at this

theorem claims_rest (hM : Mem G C rt σ d) : StackClaimsAt d aClaims ptrsW (restW.map (pointOf 16)) := by
  have h := claims_at hM
  rw [spW, allW, List.map_append] at h
  exact claims_init h

end

end

#guard_axioms claims_at
#guard_axioms backing_at

end ProverAsm.Witness.TwoState.OpenTwo
