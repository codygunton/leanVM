module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.SumsHead
public import ProverX64V3Clmul.KeccakGkr.OpenFn.SumSite
public import ProverX64V3Clmul.KeccakGkr.StepSums.Slots
import ProverX64V3Clmul.KeccakGkr.OpenFn.EqCall
import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanModel
import ProverAsm.Heavy

/-!
# `open`'s dispatch of the step sums (x86-64)

The claims write the chunks of the sums' buffer; they read the groups, the folds and the committed column.

- `sumY`, `SumRd`: the job's layout, and where the bytes that it reads lie; `At559.env`, `At559.inv`: the job's memory at the head;
- `At692`, `sums_run`: the dispatch, to directive `692`: the buffer has the model's sums. Nothing is refused.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement (F192At)
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.OpenOpen
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt FoldAt ConstAt permLabel permValue)
open ProverX64V3Clmul.KeccakGkr.OpenFolds (Lay)
open ProverX64V3Clmul.KeccakGkr.StepSums (Layout JobEnv Inv Reads Bytes RdG sumsQ sums_use sums_claims sums_end FoldsPlaced stackRoom L1 claimRun1)
open ProverAsm.Model.KeccakGkr (slotsUpto splitGroups stepGroups weightedSlots lt_of_mem_slotsUpto)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- **The sums' layout**: the job's words in the frame, the sums' buffer, the groups, their slots and their folds, the column. -/
def sumY (c : OCall) (inP : BitVec 64) (hs hd ho : VecHdr) (tn : Nat → BitVec 64 × BitVec 64) (gs : List (List Nat)) (suP : BitVec 64) : Layout where
  e := c.l + BitVec.ofNat 64 416
  pr := c.l + BitVec.ofNat 64 344
  fr := c.l + BitVec.ofNat 64 696
  f := c.l + BitVec.ofNat 64 272
  view := c.l + BitVec.ofNat 64 192
  np := c.l + BitVec.ofNat 64 592
  buf := suP
  sh := c.shape
  gv := c.l + BitVec.ofNat 64 104
  gp := hd.ptr
  gs := gs.map fun g ↦ (0, g)
  sps := (foldY c inP hs hd ho gs).sps
  fv := c.l + BitVec.ofNat 64 512
  fp := ho.ptr
  tns := (List.range gs.length).map tn
  wts := [c.inputsT]
  cp := c.colP
  committed := c.col
  vt := sumK.vt
  tramp := sumK.tramp

/-- The frame's ranges that the claims read. -/
def sumFr : List (Nat × Nat) := [(416, 8), (344, 16), (696, 8), (272, 40), (192, 24), (592, 8), (104, 24), (512, 24)]

/-- **Where a byte that the claims read lies.** -/
def SumRd [Kraken.Labels] (c : OCall) (inP : BitVec 64) (hs hd ho : VecHdr) (tn : Nat → BitVec 64 × BitVec 64) (gs : List (List Nat)) (q : BitVec 64) : Prop :=
  (∃ p ∈ sumFr, InRange (c.l + BitVec.ofNat 64 p.1) p.2 q) ∨ InRegions (sumBl c inP hs hd ho tn gs) q ∨ RoB c q

/-- **The frees** at directive `j`, with the blocks `bl`: what `SumS` has, but R15. -/
structure FreS [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP : BitVec 64) (hs hd ho : VecHdr) (tn : Nat → BitVec 64 × BitVec 64) (gs : List (List Nat)) (bl : List Region) (j : Nat) (σc : RtState) (st : MachineState) : Prop where
  in_ : InAt k c lines (bl ++ sumBl c inP hs hd ho tn gs) inP σc j st
  ws : FWs c st.data.dmem (sumWs c hs hd ho gs.length)
  r13 : reg st.data .r13 = c.ea
  rbp : reg st.data .rbp = c.ia
  dat : FoldD c inP hs hd ho tn gs st.data.dmem

/-- **The sums are made** (directive `692`). -/
structure At692 [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP : BitVec 64) (hs hd ho : VecHdr) (tn : Nat → BitVec 64 × BitVec 64) (gs : List (List Nat)) (suP : BitVec 64) (σc : RtState) (st : MachineState) : Prop where
  s : FreS k c lines inP hs hd ho tn gs [(suP, 24 * c.n)] 692 σc st
  rbx : reg st.data .rbx = BitVec.ofNat 64 c.n
  ws : FWs c st.data.dmem [(56, suP), (144, BitVec.ofNat 64 c.n), limW]
  size : c.inSums.size = c.n
  sums : ∀ x < c.n, F192At (fun _ ↦ True) st.data.dmem (suP + BitVec.ofNat 64 (24 * x)) (c.inSums.getD x 0)

end

public section

/-! ## The tables -/

theorem perm_table : ∃ t ∈ proveImageAll.tables, t.1 = permLabel ∧ t.2.length = 512 ∧ ProverX64V3Clmul.Mle.MleEval.bytesVal t.2 = permValue := by decide +kernel
theorem mask_tables : ∀ N ∈ FoldGroup.chunkCounts, ∃ t ∈ proveImageAll.tables, t.1 = FoldGroup.maskLabel N ∧ t.2.length = 1 ∧ ProverX64V3Clmul.Mle.MleEval.bytesVal t.2 = 15 := by decide +kernel

/-- The groups of the one table. -/
theorem stepGroups_one {w : Array E} (h : w.size = 4096) : stepGroups [w] = (splitGroups (slotsUpto w 64).length (slotsUpto w 64)).map fun g ↦ (0, g) := by
  have e : weightedSlots w = slotsUpto w 64 := by rw [ProverAsm.Model.KeccakGkr.weightedSlots_eq, h]
  unfold stepGroups
  simp only [List.length_cons, List.length_nil, Nat.zero_add, List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getD_cons_zero, e]

section
variable [Kraken.Labels] {c : OCall} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {d : MachineData} {bl : List Region} {q : BitVec 64}

theorem RoB.of_rd1 (he : OEntry c) (hm : (c.m0.dmem.get? q).isSome) (h : c.Rd q) : RoB c q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := he.rd q h
  exact ⟨hm, h2, he.rd_notWr h, he.rd_notProv h hm, fun h ↦ h6 (Prove.used_shared h), h7⟩

/-- The column's bytes are read only. -/
theorem col_ro (he : OEntry c) (hq : InRange c.colP (8 * c.col.size) q) : RoB c q := by
  have hcomL : c.col.toList.length = c.col.size := Array.length_toList
  obtain ⟨-, -, hnw', hel⟩ := he.colAt
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
  obtain ⟨-, hb, hR⟩ := hel (j / 8) (by rw [hcomL]; omega)
  have h1 := hR (j % 8) (Nat.mod_lt _ (by decide))
  have h2 := hb (j % 8) (by simpa [ProverAsm.Statement.leBytes] using Nat.mod_lt j (by decide : 0 < 8))
  have e : BitVec.ofNat 64 (c.colP.toNat + 8 * (j / 8)) + BitVec.ofNat 64 (j % 8) = c.colP + BitVec.ofNat 64 j := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, Prove.add_add_ofNat, Nat.div_add_mod]
  change c.Rd (BitVec.ofNat 64 (c.colP.toNat + 8 * (j / 8)) + BitVec.ofNat 64 (j % 8)) at h1
  rw [e] at h1 h2
  exact .of_rd1 he (by rw [h2]; rfl) h1

/-- A table of the linked file as the job asks for it. -/
theorem ORun.constAt {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) {l : Label} {n v : Nat} (ht : ∃ t ∈ proveImageAll.tables, t.1 = l ∧ t.2.length = n ∧ ProverX64V3Clmul.Mle.MleEval.bytesVal t.2 = v) :
    ConstAt (fun _ ↦ True) d.dmem l n v := by
  obtain ⟨t, ht, rfl, rfl, rfl⟩ := ht
  exact ⟨(h.table_word he ht).1, (h.table he ht).2, fun _ _ ↦ trivial⟩

theorem tab_ro (he : OEntry c) (hf : ImgFree c) {l : Label} {n v : Nat} (ht : ∃ t ∈ proveImageAll.tables, t.1 = l ∧ t.2.length = n ∧ ProverX64V3Clmul.Mle.MleEval.bytesVal t.2 = v) (hq : InRange (addrOf l) n q) : RoB c q := by
  obtain ⟨t, ht, rfl, rfl, rfl⟩ := ht
  exact .of_img he hf ⟨_, table_fixed ht, hq⟩

end

section
variable [Host] {k S : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {st : MachineState} {inP suP : BitVec 64} {hs hd ho : VecHdr} {gs : List (List Nat)} {tn : Nat → BitVec 64 × BitVec 64}

omit [Host] in
theorem sumY_len : (sumY c inP hs hd ho tn gs suP).gs.length = gs.length := List.length_map _
omit [Host] in
theorem sumY_N : (sumY c inP hs hd ho tn gs suP).N = c.n := Nat.one_mul _
omit [Host] in
theorem sumY_sp {t : Nat} (ht : t < gs.length) : (sumY c inP hs hd ho tn gs suP).sps.getD t 0 = hs.ptr + BitVec.ofNat 64 (8 * gst gs t) := by
  show ((List.range gs.length).map _).getD t 0 = _
  simp [List.getD_eq_getElem?_getD, ht]
omit [Host] in
theorem sumY_tn {t : Nat} (ht : t < gs.length) : (sumY c inP hs hd ho tn gs suP).tns.getD t (0, 0) = tn t := by
  show ((List.range gs.length).map _).getD t (0, 0) = _
  simp [List.getD_eq_getElem?_getD, ht]
omit [Host] in
theorem sumY_row {t : Nat} (ht : t < gs.length) : (sumY c inP hs hd ho tn gs suP).row ((sumY c inP hs hd ho tn gs suP).gs.getD t (0, [])) = (foldY c inP hs hd ho gs).row t := by
  show ProverAsm.Model.KeccakGkr.groupRow ([c.inputsT].getD ((gs.map fun g ↦ (0, g)).getD t (0, [])).1 #[]) ((gs.map fun g ↦ (0, g)).getD t (0, [])).2 = ProverAsm.Model.KeccakGkr.groupRow c.inputsT ((gs.map fun g ↦ (0, g)).getD t (0, [])).2
  rw [gs_get ht, List.getD_cons_zero]

omit [Host] in
/-- The folds' blocks. -/
theorem sumY_fold {b : Region} (hb : b ∈ (sumY c inP hs hd ho tn gs suP).foldBls) : b ∈ foldNb (foldY c inP hs hd ho gs) tn := by
  obtain ⟨x, hx, hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.length_zip, sumY_len] at ht
  have h1 : t < gs.length := by omega
  rw [List.getElem_zip] at hb
  have e1 : (sumY c inP hs hd ho tn gs suP).gs[t]'(by rw [sumY_len]; exact h1) = (sumY c inP hs hd ho tn gs suP).gs.getD t (0, []) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
  have e2 : (sumY c inP hs hd ho tn gs suP).tns[t]'(by omega) = tn t := by rw [← sumY_tn (tn := tn) (c := c) (inP := inP) (hs := hs) (hd := hd) (ho := ho) (suP := suP) h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
  dsimp only at hb
  rw [e1, e2, sumY_row h1] at hb
  exact List.mem_flatMap.mpr ⟨t, List.mem_range.mpr (by rw [show (foldY c inP hs hd ho gs).gs.length = gs.length from List.length_map _]; exact h1), hb⟩

/-- The chunks' number. -/
theorem sumY_tasks (he : OEntry c) : (sumY c inP hs hd ho tn gs suP).tasks = c.n / 512 ∧ (sumY c inP hs hd ho tn gs suP).w = 512 := by
  obtain ⟨⟨m, hm⟩, hn5, -⟩ := he.n_ge
  have e : (sumY c inP hs hd ho tn gs suP).w = 512 := Nat.min_eq_left hn5
  refine ⟨?_, e⟩
  show (c.n + (sumY c inP hs hd ho tn gs suP).w - 1) / (sumY c inP hs hd ho tn gs suP).w = _
  rw [e]
  omega

theorem FoldD.cap_eq {d : DataMem} (D : FoldD c inP hs hd ho tn gs d) : ho.cap.toNat = gs.length := by
  have := D.le; have := D.capS
  rw [D.cap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem FoldD.slot {d : DataMem} (D : FoldD c inP hs hd ho tn gs d) {t : Nat} (ht : t < gs.length) {x : Nat} (hx : x < (gs.getD t []).length) : gst gs t + x < c.sl.length ∧ c.sl.getD (gst gs t + x) 0 = (gs.getD t []).getD x 0 := by
  have := gst_le ht
  have e := gst_get ht hx
  rw [D.join] at this e
  exact ⟨by omega, e⟩

omit [Host] in
theorem getD_lt {l : List Nat} {n i : Nat} (h : ∀ s ∈ l, s < n) (hi : i < l.length) : l.getD i 0 < n := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact h _ (List.getElem_mem hi)

theorem FoldD.slot64 {d : DataMem} (D : FoldD c inP hs hd ho tn gs d) {t : Nat} (ht : t < gs.length) {x : Nat} (hx : x < (gs.getD t []).length) : (gs.getD t []).getD x 0 < 64 := by
  obtain ⟨a1, a2⟩ := D.slot ht hx
  rw [← a2]; exact getD_lt (fun _ h ↦ lt_of_mem_slotsUpto h) a1

theorem sumY_gs {d : DataMem} (D : FoldD c inP hs hd ho tn gs d) : (sumY c inP hs hd ho tn gs suP).gs = stepGroups (sumY c inP hs hd ho tn gs suP).wts := by
  have h := stepGroups_one (inputsT_size c)
  rw [show splitGroups (slotsUpto c.inputsT 64).length (slotsUpto c.inputsT 64) = gs from D.split] at h
  exact h.symm

theorem sumY_slots (he : OEntry c) {d : DataMem} (D : FoldD c inP hs hd ho tn gs d) {g : Nat × List Nat} (hg : g ∈ (sumY c inP hs hd ho tn gs suP).gs) {s : Nat} (hs' : s ∈ g.2) : (s + 1) * (sumY c inP hs hd ho tn gs suP).n ≤ (sumY c inP hs hd ho tn gs suP).committed.size := by
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  have hm : s ∈ c.sl := by rw [← D.join]; exact List.mem_flatten.mpr ⟨g', hg', hs'⟩
  have h64 : s < 64 := lt_of_mem_slotsUpto hm
  show (s + 1) * c.n ≤ c.col.size
  rw [he.facts.column]
  exact Nat.mul_le_mul_right _ h64

/-- The blocks of the run at the head. -/
theorem SumS.run {bl : List Region} {j : Nat} (H : SumS k c lines inP hs hd ho tn gs bl j σc st) : ORun c lines (bl ++ (sumBl c inP hs hd ho tn gs ++ inB inP :: c.mv.taken)) c.sp1 c.pf c.h.proof σc st.data := by
  rw [← List.append_assoc]; exact H.in_.at_.run

/-- A byte that the claims read. -/
theorem sum_reads (he : OEntry c) (hf : ImgFree c) (D : FoldD c inP hs hd ho tn gs st.data.dmem) {q : BitVec 64} (hq : StepSums.Reads (sumY c inP hs hd ho tn gs suP) q) : SumRd c inP hs hd ho tn gs q := by
  have hcp : ho.cap.toNat = gs.length := D.cap_eq
  have bl3 : ∀ {h : VecHdr} {n m : Nat}, m ≤ n * h.cap.toNat → (∀ b ∈ h.block n, b ∈ foldBlk hs hd ho) → InRange h.ptr m q → SumRd c inP hs hd ho tn gs q := fun {h n m} hm hb hq ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    obtain ⟨b, h1, h2⟩ := vec_in hm hi
    exact .inr (.inl ⟨b, List.mem_append_right _ (hb b h1), h2⟩)
  have fr : ∀ p ∈ sumFr, InRange (c.l + BitVec.ofNat 64 p.1) p.2 q → SumRd c inP hs hd ho tn gs q := fun p hp h ↦ .inl ⟨p, hp, h⟩
  unfold StepSums.Reads at hq
  rw [sumY_len] at hq
  rcases hq with h | h | h | h | h | h | h | h | ⟨t, ht, h⟩ | h | h | ⟨b, hb, h⟩ | h | h | ⟨N, hN, h⟩
  · exact fr (416, 8) (by decide) h
  · exact fr (344, 16) (by decide) h
  · exact fr (696, 8) (by decide) h
  · exact fr (272, 40) (by decide) h
  · exact fr (192, 24) (by decide) h
  · exact fr (592, 8) (by decide) h
  · exact fr (104, 24) (by decide) h
  · exact bl3 (Nat.mul_le_mul_left 24 D.capG) (fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)) h
  · rw [sumY_sp ht, show (sumY c inP hs hd ho tn gs suP).gs.getD t (0, []) = (0, gs.getD t []) from gs_get ht] at h
    dsimp only at h
    have hle := gst_le ht
    rw [D.join] at hle
    exact bl3 (Nat.mul_le_mul_left 8 D.capS.1) (fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ hb)) (inRange_sub h (by omega))
  · exact fr (512, 24) (by decide) h
  · exact bl3 (Nat.mul_le_mul_left 56 (Nat.le_of_eq hcp.symm)) (fun b hb ↦ List.mem_append_left _ hb) h
  · exact .inr (.inl ⟨b, List.mem_append_left _ (sumY_fold hb), h⟩)
  · exact .inr (.inr (col_ro he h))
  · exact .inr (.inr (tab_ro he hf perm_table h))
  · exact .inr (.inr (tab_ro he hf (mask_tables N hN) (by rw [h]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)))

/-- It is a byte that the site keeps. -/
theorem sumRd_site {q : BitVec 64} (h : SumRd c inP hs hd ho tn gs q) : SiteG sumK c ((suP, 24 * c.n) :: (sumBl c inP hs hd ho tn gs ++ inB inP :: c.mv.taken)) q := by
  rcases h with ⟨p, hp, hq⟩ | ⟨b, hb, hq⟩ | h
  · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    refine .inl ⟨p.1 + i, ?_, ?_, fun s hs ↦ ?_, Prove.add_add_ofNat ..⟩
    · have : 16 ≤ p.1 := (by decide : ∀ p ∈ sumFr, 16 ≤ p.1) p hp
      omega
    · have : p.1 + p.2 ≤ 840 := (by decide : ∀ p ∈ sumFr, p.1 + p.2 ≤ 840) p hp
      omega
    · have : p.1 + p.2 ≤ s.1 ∨ s.1 + s.2.1 ≤ p.1 := (by decide : ∀ p ∈ sumFr, ∀ s ∈ [(504, 8), (152, 4)], p.1 + p.2 ≤ s.1 ∨ s.1 + s.2 ≤ p.1) p hp (s.1, s.2.1) (by
        simp only [sumK, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> simp)
      omega
  · exact .inr (.inl (.inr ⟨b, List.mem_cons_of_mem _ (List.mem_append_left _ hb), hq⟩))
  · exact .inr (.inr h)

/-- The sums' buffer is none of it. -/
theorem sumRd_off (he : OEntry c) (hR : ORun c lines ((suP, 24 * c.n) :: (sumBl c inP hs hd ho tn gs ++ inB inP :: c.mv.taken)) c.sp1 c.pf c.h.proof σc st.data) {q : BitVec 64} (h : SumRd c inP hs hd ho tn gs q) : ¬InRange suP (24 * c.n) q := fun hq' ↦ by
  have ho' : Ours c ((suP, 24 * c.n) :: (sumBl c inP hs hd ho tn gs ++ inB inP :: c.mv.taken)) q := .inr ⟨_, List.mem_cons_self .., hq'⟩
  rcases h with ⟨p, hp, hq⟩ | ⟨b, hb, hq⟩ | h
  · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    have : p.1 + p.2 ≤ 840 := (by decide : ∀ p ∈ sumFr, p.1 + p.2 ≤ 840) p hp
    refine ours_stk he hR ho' (he.stk_ret ?_)
    rw [Prove.add_add_ofNat]
    exact he.frameOk.1.frame_stack (o := p.1 + i) (show p.1 + i < 840 by omega)
  · exact hR.head_off he (List.mem_append_left _ hb) hq hq'
  · exact h.not_ours hR ho'

/-- **The job's memory at the head.** -/
theorem At559.env (he : OEntry c) (hf : ImgFree c) (H : At559 k c lines inP hs hd ho tn gs suP σc st) : JobEnv (sumY c inP hs hd ho tn gs suP) st.data.dmem := by
  obtain ⟨hn9, hn5, hn56⟩ := he.n_ge
  have hR : ORun c lines ((suP, 24 * c.n) :: (sumBl c inP hs hd ho tn gs ++ inB inP :: c.mv.taken)) c.sp1 c.pf c.h.proof σc st.data := H.s.run
  have D := H.s.dat
  have hn64 : gs.length ≤ 64 := Nat.le_trans D.le (Nat.le_trans D.capS.1 D.capS.2)
  have tN : ∀ {n : Nat}, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun h ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have hw := (sumY_tasks (inP := inP) (hs := hs) (hd := hd) (ho := ho) (tn := tn) (gs := gs) (suP := suP) he).2
  have hcs : c.col.size < 2 ^ 64 := by rw [he.facts.column]; omega
  have w8 : ∀ {o : Nat} {v : BitVec 64} (o' : Nat), WordAt st.data.dmem (c.l + BitVec.ofNat 64 o) 8 v.toNat → o = o' + 8 → WordAt st.data.dmem (c.l + BitVec.ofNat 64 o' + 8#64) 8 v.toNat := fun o' h e ↦ by
    subst e; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Prove.add_add_ofNat]; exact h
  have wo : ∀ {o m : Nat} {v : BitVec 64} (o' : Nat), WordAt st.data.dmem (c.l + BitVec.ofNat 64 o) 8 v.toNat → o = o' + m → WordAt st.data.dmem (c.l + BitVec.ofNat 64 o' + BitVec.ofNat 64 m) 8 v.toNat := fun o' h e ↦ by
    subst e; rw [Prove.add_add_ofNat]; exact h
  have nwOf : ∀ {h : VecHdr} {n m : Nat}, m ≤ n * h.cap.toNat → 0 < m → (∀ b ∈ h.block n, b ∈ foldBlk hs hd ho) → h.ptr.toNat + m ≤ 2 ^ 64 := fun {h n m} hm h0 hb ↦ by
    rw [block_of fun e ↦ by rw [e] at hm; change _ ≤ n * 0 at hm; omega] at hb
    have := (hR.block_reg he (b := (h.ptr, n * h.cap.toNat)) (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (hb _ (List.mem_singleton_self _)))))).2.2.1
    unfold NoWrap at this
    dsimp only at this
    omega
  have nw0 : ∀ {h : VecHdr} {n m : Nat}, m ≤ n * h.cap.toNat → (∀ b ∈ h.block n, b ∈ foldBlk hs hd ho) → h.ptr.toNat + m ≤ 2 ^ 64 := fun {h n m} hm hb ↦ by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := h.ptr.isLt; omega
    · exact nwOf hm h0 hb
  have hgN : hd.ptr.toNat + 24 * gs.length ≤ 2 ^ 64 := nw0 (Nat.mul_le_mul_left 24 D.capG) fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)
  have hsN : hs.ptr.toNat + 8 * c.sl.length ≤ 2 ^ 64 := nw0 (Nat.mul_le_mul_left 8 D.capS.1) fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ hb)
  have hoN : ho.ptr.toNat + 56 * gs.length ≤ 2 ^ 64 := nw0 (Nat.mul_le_mul_left 56 (Nat.le_of_eq D.cap_eq.symm)) fun b hb ↦ List.mem_append_left _ hb
  have hlt := fun t ht x hx ↦ D.slot (t := t) ht (x := x) hx
  have hfr : ∀ p ∈ sumFr, NoWrap (c.l + BitVec.ofNat 64 p.1) p.2 := fun p hp ↦ by
    have hfr := he.frameOk.1
    have hb : p.1 + p.2 ≤ 840 := (by decide : ∀ p ∈ sumFr, p.1 + p.2 ≤ 840) p hp
    have hb0 : 0 < p.2 := (by decide : ∀ p ∈ sumFr, 0 < p.2) p hp
    have hl : c.dc.base = c.l := rfl
    have hba := hfr.base_add (o := p.1) (show p.1 < 840 by omega)
    have htop := hfr.top
    rw [hl] at hba htop
    have e74 : openK.fsz = 840 := rfl
    unfold NoWrap; omega
  have jw : ∀ {o : Nat} {v : BitVec 64} (i : Nat), (sumJw c suP)[i]? = some (o, v) → WordAt st.data.dmem (c.l + BitVec.ofNat 64 o) 8 v.toNat := fun i h ↦ H.jw.get i h
  have sw : ∀ {o : Nat} {v : BitVec 64} (i : Nat), (sumWs c hs hd ho gs.length)[i]? = some (o, v) → WordAt st.data.dmem (c.l + BitVec.ofNat 64 o) 8 v.toNat := fun i h ↦ H.s.ws.get i h
  exact
    { e := jw 2 rfl
      pr := ⟨jw 0 rfl, w8 344 (jw 1 rfl) rfl⟩
      fr := jw 10 rfl
      f := ⟨jw 5 rfl, w8 272 (jw 6 rfl) rfl, wo (m := 16) 272 (jw 7 rfl) rfl, by have := wo (m := 24) 272 (jw 8 rfl) rfl; rw [tN hcs] at this; exact this, wo (m := 32) 272 (jw 9 rfl) rfl⟩
      view := by
        rw [hw]
        refine ⟨jw 11 rfl, w8 192 (jw 12 rfl) rfl, ?_⟩
        have := wo (m := 16) 192 (jw 13 rfl) rfl
        rw [tN (by omega)] at this
        exact this
      np := by have : WordAt st.data.dmem (c.l + BitVec.ofNat 64 592) 8 (BitVec.ofNat 64 c.n).toNat := H.s.in_.ws.get 8 rfl; rw [tN (by omega)] at this; exact this
      n_pos := Nat.two_pow_pos _
      gv := ⟨w8 104 (sw 3 rfl) rfl, by have := wo (m := 16) 104 (sw 4 rfl) rfl; rw [tN (by omega)] at this; rw [sumY_len]; exact this⟩
      gs := by
        exact sumY_gs D
      sps := by rw [sumY_len]; show ((List.range gs.length).map _).length = _; rw [List.length_map, List.length_range]
      groups := by
        rw [sumY_len]
        refine ⟨hgN, fun t ht ↦ ?_⟩
        obtain ⟨a1, a2, a3⟩ := D.grp t ht
        have hle := gst_le ht
        rw [D.join] at hle
        have hc := D.capS
        rw [sumY_sp ht, show (sumY c inP hs hd ho tn gs suP).gs.getD t (0, []) = (0, gs.getD t []) from gs_get ht]
        refine ⟨ProverAsm.Bus.X64.usizeAt_of_wordAt a1 (Nat.two_pow_pos 64), ProverAsm.Bus.X64.usizeAt_of_wordAt a2 (BitVec.isLt _), ProverAsm.Bus.X64.usizeAt_of_wordAt a3 (by show (gs.getD t []).length < 2 ^ 64; omega), ?_, fun x hx ↦ ?_⟩
        · show (hs.ptr + BitVec.ofNat 64 (8 * gst gs t)).toNat + 8 * (gs.getD t []).length ≤ 2 ^ 64
          rcases Nat.eq_zero_or_pos (gs.getD t []).length with h | h
          · have := (hs.ptr + BitVec.ofNat 64 (8 * gst gs t)).isLt; omega
          · rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega
        · obtain ⟨b1, b2⟩ := hlt t ht x hx
          have hv : WordAt st.data.dmem (hs.ptr + BitVec.ofNat 64 (8 * (gst gs t + x))) 8 (c.sl.getD (gst gs t + x) 0) := D.vals _ b1
          have h64 := D.slot64 ht hx
          rw [b2] at hv
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some] at hv h64
          rw [Prove.add_add_ofNat, ← Nat.mul_add]
          exact ProverAsm.Bus.X64.usizeAt_of_wordAt hv (by omega)
      fv := ⟨w8 512 (sw 7 rfl) rfl, by have := wo (m := 16) 512 (sw 8 rfl) rfl; rw [tN (by omega)] at this; rw [sumY_len]; exact this⟩
      tns := by rw [sumY_len]; show ((List.range gs.length).map _).length = _; rw [List.length_map, List.length_range]
      folds := by
        rw [sumY_len]
        refine ⟨hoN, fun t ht ↦ ?_⟩
        rw [sumY_row ht, sumY_tn ht]
        exact D.fold t ht
      committed := by
        obtain ⟨a1, a2, a3, a4⟩ := he.colAt
        refine ⟨a1, a2, a3, fun i hi ↦ ?_⟩
        obtain ⟨k1, k2, k3⟩ := a4 i hi
        have hcomL : c.col.toList.length = c.col.size := Array.length_toList
        refine ⟨k1, fun j hj ↦ Eq.trans ?_ (k2 j hj), fun _ _ ↦ trivial⟩
        have hj' : j < 8 := by simpa [ProverAsm.Statement.leBytes] using hj
        have e : BitVec.ofNat 64 (c.colP.toNat + 8 * i) + BitVec.ofNat 64 j = c.colP + BitVec.ofNat 64 (8 * i + j) := by
          rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, Prove.add_add_ofNat]
        show st.data.dmem.get? (BitVec.ofNat 64 (c.colP.toNat + 8 * i) + BitVec.ofNat 64 j) = _
        rw [e]
        exact (hR.ro_get he (col_ro he (inRange_of_lt _ (by have hi : i < c.col.toList.length := hi; rw [hcomL] at hi; omega)))).1
      foldNw := fun b hb ↦ (hR.block_reg he (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (sumY_fold hb))))).2.2.1
      slots := fun g hg s hs' ↦ sumY_slots he D hg hs'
      nLog9 := Nat.add_le_add_right he.facts.steps 4
      perm := hR.constAt he perm_table
      masks := fun N hN ↦ hR.constAt he (mask_tables N hN)
      nw := ⟨hfr (416, 8) (by decide), hfr (344, 16) (by decide), hfr (192, 24) (by decide), hfr (696, 8) (by decide), hfr (272, 40) (by decide), hfr (104, 24) (by decide), hfr (512, 24) (by decide), hfr (592, 8) (by decide)⟩
      slAp := by
        rw [sumY_len]
        intro t ht q hq
        rw [sumY_sp ht, show (sumY c inP hs hd ho tn gs suP).gs.getD t (0, []) = (0, gs.getD t []) from gs_get ht] at hq
        dsimp only at hq
        have hle := gst_le ht
        rw [D.join] at hle
        have hq := inRange_sub (n := 8 * c.sl.length) hq (by omega)
        obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
        obtain ⟨b, hb, hin⟩ := vec_in (n := 8) (Nat.mul_le_mul_left 8 D.capS.1) hi
        have hbB : b ∈ sumBl c inP hs hd ho tn gs := List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hb))
        have hbb := List.mem_cons_of_mem (suP, 24 * c.n) (List.mem_append_left (inB inP :: c.mv.taken) hbB)
        have hours : Ours c ((suP, 24 * c.n) :: (sumBl c inP hs hd ho tn gs ++ inB inP :: c.mv.taken)) (hs.ptr + BitVec.ofNat 64 i) := .inr ⟨b, hbb, hin⟩
        have hap : ∀ r, r ∈ foldNb (foldY c inP hs hd ho gs) tn ∨ r ∈ ho.block 56 → ¬InRange r.1 r.2 (hs.ptr + BitVec.ofNat 64 i) := fun r hr ↦ by
          have h1 := (List.pairwise_append.mp (List.pairwise_cons.mp hR.blApart).2).1
          have hA : Apart r.1 r.2 b.1 b.2 := by
            rcases hr with hr | hr
            · exact (List.pairwise_append.mp h1).2.2 r hr b (List.mem_append_right _ (List.mem_append_right _ hb))
            · exact (List.pairwise_append.mp (List.pairwise_append.mp h1).2.1).2.2 r hr b (List.mem_append_right _ hb)
          have hr' : r ∈ sumBl c inP hs hd ho tn gs := hr.elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_left _ h)
          exact ProverX64V3Clmul.Runtime.not_inRange_of_apart hA (hR.block_reg he (List.mem_cons_of_mem _ (List.mem_append_left _ hr'))).2.2.1 (hR.block_reg he hbb).2.2.1 hin
        rintro (h | ⟨r, hr, h⟩ | h | ⟨N, hN, h⟩ | h)
        · obtain ⟨j, hj, e⟩ := eq_add_of_inRange h
          obtain ⟨r, hr, hx⟩ := vec_in (h := ho) (n := 56) (Nat.mul_le_mul_left 56 (Nat.le_of_eq D.cap_eq.symm)) hj
          exact hap r (.inr hr) (e ▸ hx)
        · exact hap r (.inl (sumY_fold hr)) h
        · exact (col_ro he h).not_ours hR hours
        · exact (tab_ro he hf (mask_tables N hN) (by rw [h]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)).not_ours hR hours
        · obtain ⟨j, hj, e⟩ := eq_add_of_inRange h
          refine (ours_off he hR hours).2.2.2 "memset" (by simp [runtimeSyms]) j hj ?_
          rw [← e]
          exact ProverX64V3Clmul.Mle.FillTab.inRange_self _ }

/-- **The job's invariant at the head.** -/
theorem At559.inv (he : OEntry c) (hf : ImgFree c) (hK : SiteFit sumK) (H : At559 k c lines inP hs hd ho tn gs suP σc st) : Inv (sumY c inP hs hd ho tn gs suP) st.data.dmem := by
  have hR : ORun c lines ((suP, 24 * c.n) :: (sumBl c inP hs hd ho tn gs ++ inB inP :: c.mv.taken)) c.sp1 c.pf c.h.proof σc st.data := H.s.run
  have D := H.s.dat
  refine ⟨H.env he hf, fun q hq ↦ ?_, ?_, fun q hq h ↦ ?_⟩
  · rcases hq with hq | hq
    · exact ((sumRd_site (suP := suP) (sum_reads he hf D hq)).byte hK he hR).map
    · rw [sumY_N] at hq
      exact (site_ours hK he hR (.inr ⟨_, List.mem_cons_self .., hq⟩)).map
  · rw [sumY_N]; exact (hR.block_reg he (List.mem_cons_self ..)).2.2.1
  · rw [sumY_N] at hq
    rcases h with h | h
    · exact sumRd_off he hR (sum_reads he hf D h) hq
    · obtain ⟨j, hj, e⟩ := eq_add_of_inRange h
      refine (ours_off he hR (.inr ⟨_, List.mem_cons_self .., hq⟩)).2.2.2 "memset" (by simp [runtimeSyms]) j hj ?_
      rw [← e]
      exact ProverX64V3Clmul.Mle.FillTab.inRange_self _

theorem sumFit (hvt : NoWrap (addrOf sumK.vt) (vtableCall + 8)) : SiteFit sumK := ⟨by decide, by decide, by decide +kernel, hvt⟩

omit [Host] in
theorem sum_tramp : OpenStepSumsClosure03.code[0]? = some (.label sumK.tramp) := by decide +kernel

/-- **The job at the head.** -/
theorem At559.job (he : OEntry c) (hf : ImgFree c) (hK : SiteFit sumK) {k3 : Nat} (hp3 : Placed OpenStepSumsClosure03.code k3) (hF : FoldsPlaced) (hS : stackRoom L1 c.rt.budget S) (H : At559 k c lines inP hs hd ho tn gs suP σc st) :
    SiteJobB sumK c ((suP, 24 * c.n) :: (sumBl c inP hs hd ho tn gs ++ inB inP :: c.mv.taken)) st.data (sumY c inP hs hd ho tn gs suP).tasks S False Slots.none (Bytes (sumY c inP hs hd ho tn gs suP)) (StepSums.Reads (sumY c inP hs hd ho tn gs suP))
      (InRange suP (24 * c.n)) (regionsW (sumY c inP hs hd ho tn gs suP).reg (sumY c inP hs hd ho tn gs suP).tasks) (sumsQ (sumY c inP hs hd ho tn gs suP) st.data.dmem) [] := by
  obtain ⟨-, hn5, hn56⟩ := he.n_ge
  have hinv := H.inv he hf hK
  have h9 : 24 * (sumY c inP hs hd ho tn gs suP).N + 8 ≤ 2 ^ 64 := by rw [sumY_N]; omega
  have hbuf : ∀ {q}, InRange (sumY c inP hs hd ho tn gs suP).buf (24 * (sumY c inP hs hd ho tn gs suP).N) q → InRange suP (24 * c.n) q := fun {q} h ↦ by rw [sumY_N] at h; exact h
  have hours : ∀ {q}, InRange suP (24 * c.n) q → Ours c ((suP, 24 * c.n) :: (sumBl c inP hs hd ho tn gs ++ inB inP :: c.mv.taken)) q := fun hq ↦ .inr ⟨_, List.mem_cons_self .., hq⟩
  have hsrc : ∀ q, Bytes (sumY c inP hs hd ho tn gs suP) q → SiteG sumK c ((suP, 24 * c.n) :: (sumBl c inP hs hd ho tn gs ++ inB inP :: c.mv.taken)) q := fun q hq ↦
    hq.elim (fun h ↦ sumRd_site (sum_reads he hf H.s.dat h)) fun h ↦ .inr (.inl (hours (hbuf h)))
  exact
    { lt := by rw [(sumY_tasks he).1]; omega
      use := fun e _ ↦ sums_use hinv h9
      post := fun cl bs d d' _ hQ hd ↦ ⟨hQ.1, fun q hq ↦ (hd q (.inl hq)).trans (hQ.2 q hq)⟩
      run := ⟨_, fun e hag ↦ sums_claims (claimRun1 hp3 hF c.rt hS _ rfl sum_tramp c.X.cell) hinv h9 fun q hq ↦ hag q (hsrc q hq)⟩
      reads := fun _ h ↦ .inl h
      src := hsrc
      line := fun _ _ _ h ↦ h.elim
      wr := fun cl x _ h ↦ hbuf ((sumY c inP hs hd ho tn gs suP).regionsW_buf h)
      out := fun x hx ↦ ⟨.inr (by rw [sumY_N]; exact hx), hours hx⟩
      calls := fun s hs ↦ absurd hs List.not_mem_nil }

/-- **The site's conditions at the head.** -/
theorem At559.head (he : OEntry c) (hf : ImgFree c) (hK : SiteFit sumK) (H : At559 k c lines inP hs hd ho tn gs suP σc st) : AtHeadK sumK k c.dc σc lines (sumY c inP hs hd ho tn gs suP).tasks st := by
  obtain ⟨-, hn5, hn56⟩ := he.n_ge
  have hR := H.s.in_.at_.run
  have hw := hR.arg_words he
  have arg : ∀ (o : Nat) (v : BitVec 64), WordAt st.data.dmem (c.argP + BitVec.ofNat 64 o) 8 v.toNat → BitVec.ofNat 64 (wordOf st.data.dmem (c.l + BitVec.ofNat 64 (896 + o)) 8) = v := fun o v h ↦ by
    have e := argAl_ok c o
    rw [BitVec.ofInt_natCast, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at e
    rw [e, h.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact
    { pc := H.s.in_.at_.pc
      rsp := H.s.in_.at_.rsp
      it := H.s.r15
      cnt := by rw [(sumY_tasks he).1]; exact H.r14
      nLt := by rw [(sumY_tasks he).1]; omega
      inv := hR.headInv hK he hf
      df := H.s.in_.at_.df
      regs := fun p hp ↦ by
        simp only [sumK, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact H.s.r13.trans (arg 8 _ hw.2.1).symm
        · exact H.s.rbp.trans (arg 16 _ hw.2.2).symm
      itW := .inr (.inr (.inl (H.s.ws.get 5 rfl)))
      zt := .inl rfl }

/-- **The sums are made.** -/
theorem sums_run (hp : Placed code k) (he : OEntry c) (hvt : NoWrap (addrOf sumK.vt) (vtableCall + 8)) (L : SiteLib c S) {k3 : Nat} (hp3 : Placed OpenStepSumsClosure03.code k3) (hF : FoldsPlaced) (hS : stackRoom L1 c.rt.budget S)
    (H : At559 k c lines inP hs hd ho tn gs suP σc st) : Eventually (step1 Host.exe) (fun st' ↦ ∃ lines' σ', At692 k c lines' inP hs hd ho tn gs suP σ' st') st := by
  obtain ⟨-, hn5, hn56⟩ := he.n_ge
  have hK := sumFit hvt
  have hR : ORun c lines ((suP, 24 * c.n) :: (sumBl c inP hs hd ho tn gs ++ inB inP :: c.mv.taken)) c.sp1 c.pf c.h.proof σc st.data := H.s.run
  have hinv := H.inv he L.free hK
  have h9 : 24 * (sumY c inP hs hd ho tn gs suP).N + 8 ≤ 2 ^ 64 := by rw [sumY_N]; omega
  refine (job_runB sumKit hp he hK L hR (H.head he L.free hK) (H.job he L.free hK hp3 hF hS) (.inl (by rw [(sumY_tasks he).1]; omega))).mono fun s hs' ↦ ?_
  rcases hs' with ⟨a, ha, -⟩ | ⟨σ', lines', cs, E⟩
  · exact absurd ha List.not_mem_nil
  obtain ⟨cs', bs, hC⟩ := E.post
  have hz : ∀ q, InRange (sumY c inP hs hd ho tn gs suP).buf (24 * (sumY c inP hs hd ho tn gs suP).N) q → st.data.dmem.get? q = some 0 := fun q hq ↦ by
    rw [sumY_N] at hq
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    exact H.zero i hi
  obtain ⟨e1, e2⟩ := sums_end hinv h9 hz hC.tiles fun cl hcl ↦ (hC.holds cl hcl).1
  have hBf : ∀ q, InRange suP (24 * c.n) q → Ours c ((suP, 24 * c.n) :: (sumBl c inP hs hd ho tn gs ++ inB inP :: c.mv.taken)) q := fun q hq ↦ .inr ⟨_, List.mem_cons_self .., hq⟩
  obtain ⟨R', K⟩ := hR.siteO hK he L.free H.s.in_.at_.rsp H.s.in_.at_.df E.site hBf E.keep E.newLive (nb := []) (fun b hb ↦ absurd hb List.not_mem_nil) List.Pairwise.nil
  have hsh : ∀ q, LineB c lines q ∨ c.X.W lines st.data.dmem q → c.X.Shared lines st.data.dmem q := fun q hq ↦ hq.elim (fun hq ↦ .inl (.inr (.inr hq))) fun hq ↦ .inl hq
  have hsv := saved_keep he hR H.s.in_.at_.saved K fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact fun h ↦ hR.stackX q (.inl h) (hsh q (.inl hq))
    · exact fun h ↦ hR.stackX q (.inl h) (hsh q (.inr hq))
    · exact ours_stk he hR (hBf q hq)
  have e13 : reg s.data .r13 = reg st.data .r13 := (E.regs (.r13, .word 904) (by simp [sumK])).trans ((H.head he L.free hK).regs (.r13, .word 904) (by simp [sumK])).symm
  have ebp : reg s.data .rbp = reg st.data .rbp := (E.regs (.rbp, .word 912) (by simp [sumK])).trans ((H.head he L.free hK).regs (.rbp, .word 912) (by simp [sumK])).symm
  have ebx : reg s.data .rbx = reg st.data .rbx := E.regs (.rbx, .kept .rbx) (by simp [sumK])
  have KK : Ke c [.rbx, .r13, .rbp] (siteDr sumK) (LineB c lines) (fun q ↦ c.X.W lines st.data.dmem q ∨ InRange suP (24 * c.n) q) σc σ' st s := ⟨fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> assumption, K⟩
  have hsum : (sumY c inP hs hd ho tn gs suP).sums = c.inSums := rfl
  rw [hsum, sumY_N] at e1
  rw [hsum, sumY_N] at e2
  have hoff : ∀ b ∈ sumBl c inP hs hd ho tn gs ++ inB inP :: c.mv.taken, ∀ q, InRange b.1 b.2 q → ¬LineB c lines q ∧ ¬(c.X.W lines st.data.dmem q ∨ InRange suP (24 * c.n) q) := fun b hb q hq ↦ by
    have ho' := (hR.blOff b (List.mem_cons_of_mem _ hb) q hq).1
    exact ⟨fun h ↦ ho' (hsh q (.inl h)), fun h ↦ h.elim (fun h ↦ ho' (hsh q (.inr h))) (hR.head_off he hb hq)⟩
  exact ⟨lines', σ', ⟨H.s.in_.keep he KK (bl' := [(suP, 24 * c.n)] ++ sumBl c inP hs hd ho tn gs) ⟨⟨E.site.rsp, E.site.df, hsv, R'⟩, E.pc⟩ fun b hb ↦ hoff b (List.mem_append_right _ hb), KK.fw H.s.ws, e13.trans H.s.r13, ebp.trans H.s.rbp,
    H.s.dat.agree (KK.blk he hR (fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hb)) fun b hb ↦ hoff b (List.mem_append_left _ hb))⟩, ebx.trans H.rbx, KK.fw (H.jw.sub (by simp [sumJw, sumJ0])), e1, e2⟩

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.sums_run
