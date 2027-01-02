module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.FoldHead
public import ProverX64V3Clmul.KeccakGkr.OpenFn.FoldSite
public import ProverX64V3Clmul.KeccakGkr.OpenFolds.Dispatch
import ProverX64V3Clmul.KeccakGkr.StepSums.Steps3
import ProverAsm.Heavy

/-!
# `open`'s dispatch of the folds (x86-64)

Each claim makes the `BitFold`s of its groups' rows, in the groups' places in the outputs' buffer, and keeps two blocks for each.

- `foldY`, `FoldRd`: the job's layout in the frame and the blocks, and the bytes that the claims read; `At123.lay`: the job's memory at the head;
- `foldNb`, `FoldsOut`, `foldsOut_of`: the blocks of all `BitFold`s, named by the group, from the claims' ends;
- `At431`, `folds_run`: the dispatch, to directive `431`, or a claim's allocation is refused.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Contract.Prove.Cut (allocsOf allocOf sitesOf RefusedExit)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.OpenOpen
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt FoldAt)
open ProverX64V3Clmul.KeccakGkr.OpenFolds (Lay JobIn outW foldsQ folds_claims folds_use foldCalls FoldsAt blks_mem blks_pair)
open ProverAsm.Model.KeccakGkr (slotsUpto splitGroups lt_of_mem_slotsUpto slotsUpto_length_le)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- **The folds' layout**: the job's words in the frame, the one table of weights, the groups and their slots, the outputs' buffer. -/
def foldY (c : OCall) (inP : BitVec 64) (hs hd ho : VecHdr) (gs : List (List Nat)) : Lay 1 where
  e := c.l + BitVec.ofNat 64 416
  clo := c.l + BitVec.ofNat 64 160
  bp := c.l + BitVec.ofNat 64 696
  f := c.l + BitVec.ofNat 64 344
  gv := c.l + BitVec.ofNat 64 104
  gp := hd.ptr
  wa := c.l + BitVec.ofNat 64 456
  wp _ := inP
  buf := ho.ptr
  gs := gs.map fun g ↦ (0, g)
  sps := (List.range gs.length).map fun t ↦ hs.ptr + BitVec.ofNat 64 (8 * gst gs t)
  wt _ := c.inputsT

/-- The frame's ranges that the claims read. -/
def foldFr : List (Nat × Nat) := [(104, 24), (160, 16), (344, 16), (416, 8), (456, 16), (696, 8)]

/-- **Where a byte that the claims read lies.** -/
def FoldRd (c : OCall) (inP : BitVec 64) (hs hd : VecHdr) (q : BitVec 64) : Prop :=
  (∃ p ∈ foldFr, InRange (c.l + BitVec.ofNat 64 p.1) p.2 q) ∨ InRegions ((hd.block 24 ++ hs.block 8) ++ [inB inP]) q

/-- The blocks of the `BitFold`s, whose places `tn` says, group by group. -/
def foldNb {K : Nat} (y : Lay K) (tn : Nat → BitVec 64 × BitVec 64) : List Region := (List.range y.gs.length).flatMap fun t ↦ [y.tB t (tn t).1, y.nB t (tn t).2]

/-- **What the dispatch's claims leave** in memory `d`, from the head's `d0`: each group's `BitFold` in the output, its blocks new blocks of the run, none empty, pairwise apart. -/
structure FoldsOut [Kraken.Labels] (c : OCall) {K : Nat} (y : Lay K) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (d0 : DataMem) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (tn : Nat → BitVec 64 × BitVec 64) (d : DataMem) : Prop where
  fold : ∀ t < y.gs.length, FoldAt d (y.outA t) (y.row t) (tn t).1 (tn t).2
  new : ∀ b ∈ foldNb y tn, b ∈ σ'.live ∧ 0 < b.2 ∧ ∀ q, InRange b.1 b.2 q → (Born σc d0 q ∨ LineB c lines q) ∧ ¬LineB c lines' q
  apart : (foldNb y tn).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2

/-- **The folds are made** (directive `431`): RBX their number, R15 `IN_TASK`'s address. -/
structure At431 [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP : BitVec 64) (hs hd ho : VecHdr) (tn : Nat → BitVec 64 × BitVec 64) (gs : List (List Nat)) (σc : RtState) (st : MachineState) : Prop where
  s : FoldS k c lines inP hs hd ho (foldNb (foldY c inP hs hd ho gs) tn) gs 431 σc st
  jw : FWs c st.data.dmem (foldJw c ho)
  r15 : reg st.data .r15 = c.X.it
  rcx : reg st.data .rcx = BitVec.ofNat 64 384307168202282326
  it : FWs c st.data.dmem [(64, c.X.it)]
  fold : ∀ t < gs.length, FoldAt st.data.dmem ((foldY c inP hs hd ho gs).outA t) ((foldY c inP hs hd ho gs).row t) (tn t).1 (tn t).2

/-- **The places of the code that the jobs of `open` run** and that may allocate. -/
structure JobsAt [Host] (kf kn kg ks : Nat) : Prop where
  folds : Placed OpenStepSumsClosure0.code kf
  new : Placed ProverX64V3Clmul.Field.BitFoldNew.code kn
  grow : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow2.code kg
  slices : Placed SlotSlicesClosure0Closure1.code ks

end

public section

/-! ## The groups -/

theorem gst_split {gs : List (List Nat)} {t : Nat} (ht : t < gs.length) : ∃ B, gs.flatten = (gs.take t).flatten ++ (gs.getD t [] ++ B) := by
  refine ⟨(gs.drop (t + 1)).flatten, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some, ← List.flatten_cons, ← List.drop_eq_getElem_cons ht, ← List.flatten_append, List.take_append_drop]

/-- A group's slots lie among all. -/
theorem gst_le {gs : List (List Nat)} {t : Nat} (ht : t < gs.length) : gst gs t + (gs.getD t []).length ≤ gs.flatten.length := by
  obtain ⟨B, e⟩ := gst_split ht
  rw [e]; unfold gst; simp only [List.length_append]; omega

theorem gst_get {gs : List (List Nat)} {t x : Nat} (ht : t < gs.length) (hx : x < (gs.getD t []).length) : gs.flatten.getD (gst gs t + x) 0 = (gs.getD t []).getD x 0 := by
  obtain ⟨B, e⟩ := gst_split ht
  rw [e]; unfold gst
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hx, ← List.getD_eq_getElem?_getD]

theorem gs_get {gs : List (List Nat)} {t : Nat} (ht : t < gs.length) : (gs.map fun g ↦ (0, g)).getD t (0, []) = (0, gs.getD t []) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ht]

section
variable [Kraken.Labels] {c : OCall} {lines lines' : Nat → BitVec 64 × Nat} {σc σ' : RtState}

/-! ## The claims' blocks, named by the group -/

/-- **The groups' `BitFold`s from the claims' ends**: each claim of a tiling kept its blocks, live in `σ'`, in no worker's line, new or an old line's; no block is two claims'. -/
theorem foldsOut_of {K : Nat} {y : Lay K} {d0 d : DataMem} {cs : List Claim} {bs : Claim → List Region} (H : ClaimsKept c (foldsQ y) y.gs.length σc lines σ' lines' cs bs d) (hla : LiveApart σ' d)
    (hln : ∀ w < c.X.T, 0 < (lines' w).2 → lineBlock (lines' w) ∈ σ'.live) (hborn : ∀ b ∈ σ'.live, b ∉ σc.live → ∀ p, InRange b.1 b.2 p → RtMem σc c.X.T lines d0 p) :
    ∃ tn, FoldsOut c y σc lines d0 σ' lines' tn d := by
  have hRB : ∀ {x}, RtMem σc c.X.T lines d0 x → Born σc d0 x ∨ LineB c lines x := fun hx ↦ hx.elim (fun h ↦ .inl (.inl h)) fun hx ↦ hx.elim (fun h ↦ .inl (.inr h)) .inr
  have hF : ∀ cl, ∃ f : Nat → BitVec 64 × BitVec 64, cl ∈ cs → bs cl = y.blks f cl.start (cl.stop - cl.start) ∧
      (∀ u < cl.stop - cl.start, FoldAt d (y.outA (cl.start + u)) (y.row (cl.start + u)) (f (cl.start + u)).1 (f (cl.start + u)).2) ∧
      (∀ b ∈ bs cl, 0 < b.2) ∧ (bs cl).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := fun cl ↦ by
    by_cases h : cl ∈ cs
    · obtain ⟨⟨f, e, h1, h2, h3⟩, -⟩ := H.holds cl h
      exact ⟨f, fun _ ↦ ⟨e, h1, fun b hb ↦ (h2 b hb).2.2, h3⟩⟩
    · exact ⟨fun _ ↦ (0, 0), fun h' ↦ absurd h' h⟩
  choose F hF using hF
  have hC : ∀ t, ∃ cl : Claim, t < y.gs.length → cl ∈ cs ∧ cl.start ≤ t ∧ t < cl.stop := fun t ↦ by
    by_cases h : t < y.gs.length
    · obtain ⟨cl, h1, h2, h3⟩ := OpenFolds.tiles_cover H.tiles (Nat.zero_le t) h
      exact ⟨cl, fun _ ↦ ⟨h1, h2, h3⟩⟩
    · exact ⟨⟨0, 0, 0⟩, fun h' ↦ absurd h' h⟩
  choose C hC using hC
  have hm : ∀ t < y.gs.length, ∀ b ∈ [y.tB t (F (C t) t).1, y.nB t (F (C t) t).2], b ∈ bs (C t) ∧ (b = y.nB t (F (C t) t).2 ∨ b = y.tB t (F (C t) t).1) := fun t h b hb ↦ by
    obtain ⟨h1, h2, h3⟩ := hC t h
    have hx := blks_mem y (F (C t)) (C t).start (n := (C t).stop - (C t).start) (u := t - (C t).start) (by omega)
    rw [show (C t).start + (t - (C t).start) = t by omega, ← (hF _ h1).1] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨hx.1, .inr rfl⟩
    · exact ⟨hx.2, .inl rfl⟩
  have hmem : ∀ {b}, b ∈ foldNb y (fun t ↦ F (C t) t) → ∃ t < y.gs.length, b ∈ [y.tB t (F (C t) t).1, y.nB t (F (C t) t).2] := fun hb ↦ by
    obtain ⟨t, ht, hb⟩ := List.mem_flatMap.1 hb
    exact ⟨t, List.mem_range.1 ht, hb⟩
  refine ⟨fun t ↦ F (C t) t, fun t h ↦ ?_, fun b hb ↦ ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hC t h
    have := (hF _ h1).2.1 (t - (C t).start) (by omega)
    rwa [show (C t).start + (t - (C t).start) = t by omega] at this
  · obtain ⟨t, h, hb⟩ := hmem hb
    obtain ⟨h1, -⟩ := hm t h b hb
    obtain ⟨b1, b2, b3⟩ := (H.holds _ (hC t h).1).2 b h1
    have hnw := (hla.2.2 b b1).2.1
    refine ⟨b1, (hF _ (hC t h).1).2.2.1 b h1, fun p hp ↦ ⟨?_, fun ⟨i, hi, hin⟩ ↦ ?_⟩⟩
    · rcases b3 with b3 | ⟨w, hw, b3⟩
      · exact hRB (hborn b b1 b3 p hp)
      · exact .inr ⟨w, hw, (mem_lineTok.mp b3).1 ▸ hp⟩
    · have h0 : 0 < (lines' i).2 := by
        by_contra h0
        have : (lineBlock (lines' i)).2 = 0 := by show lineBytes * (lines' i).2 = 0; rw [Nat.le_zero.mp (Nat.not_lt.mp h0), Nat.mul_zero]
        unfold InRange at hin
        omega
      have hl := hln i hi h0
      have hne : b ≠ lineBlock (lines' i) := fun e ↦ b2 i hi (mem_lineTok.mpr ⟨e, h0⟩)
      exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (live_apart hla.2.1 b b1 _ hl hne) hnw (hla.2.2 _ hl).2.1 hin hp
  · refine List.pairwise_flatMap.2 ⟨fun t h ↦ ?_, List.pairwise_lt_range.imp_of_mem fun {t t'} h h' hlt a ha b hb ↦ ?_⟩
    · have h := List.mem_range.1 h
      obtain ⟨h1, h2, h3⟩ := hC t h
      have hp := (hF _ h1).2.2.2
      rw [(hF _ h1).1] at hp
      have := (blks_pair y hp).1 (t - (C t).start) (by omega)
      rw [show (C t).start + (t - (C t).start) = t by omega] at this
      exact List.pairwise_cons.2 ⟨fun x hx ↦ by rw [List.mem_singleton.1 hx]; exact Or.symm this, List.pairwise_singleton _ _⟩
    · have h := List.mem_range.1 h
      have h' := List.mem_range.1 h'
      obtain ⟨a1, a2⟩ := hm t h a ha
      obtain ⟨b1, b2⟩ := hm t' h' b hb
      obtain ⟨h1, h2, h3⟩ := hC t h
      obtain ⟨h1', h2', h3'⟩ := hC t' h'
      by_cases e : C t = C t'
      · have hp := (hF _ h1').2.2.2
        rw [(hF _ h1').1] at hp
        rw [e] at a2 h2 h3
        refine Or.symm ((blks_pair y hp).2 (t' - (C t').start) (by omega) (t - (C t').start) (by omega) b a ?_ ?_)
        · rwa [show (C t').start + (t' - (C t').start) = t' by omega]
        · rwa [show (C t').start + (t - (C t').start) = t by omega]
      · exact live_apart hla.2.1 a ((H.holds _ h1).2 a a1).1 b ((H.holds _ h1').2 b b1).1 fun e' ↦ H.apart _ h1 _ h1' e a a1 (e' ▸ b1)

end

/-! ## The job's memory -/

/-- A byte of an element in memory. -/
theorem eB_bytes {d : DataMem} {a : BitVec 64} {x : E} (h : BytesAt d a x.toBytes) {o : Nat} (ho : o < 24) : d.get? (a + BitVec.ofNat 64 o) = some (OpenFolds.eB x o) := by
  have hl : o < x.toBytes.length := by rw [StepSums.toBytes_length]; exact ho
  rw [h o hl]
  unfold OpenFolds.eB
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]

section
variable [Host] {k S S' kf kn kg ks : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {st : MachineState} {inP : BitVec 64} {hs hd ho : VecHdr} {gs : List (List Nat)}

omit [Host] in
/-- A byte of a vector's block. -/
theorem vec_in {h : VecHdr} {n m i : Nat} (hm : m ≤ n * h.cap.toNat) (hi : i < m) : InRegions (h.block n) (h.ptr + BitVec.ofNat 64 i) := by
  rw [block_of fun e ↦ by rw [e] at hm; change _ ≤ n * 0 at hm; omega]
  exact ⟨_, List.mem_singleton_self _, inRange_of_lt _ (show i < n * h.cap.toNat by omega)⟩

/-- There are at most `64` groups. -/
theorem FoldS.n_le {xb : List Region} {j : Nat} (H : FoldS k c lines inP hs hd ho xb gs j σc st) : gs.length ≤ 64 := Nat.le_trans H.le (slotsUpto_length_le _ _)

theorem FoldS.cap_eq {xb : List Region} {j : Nat} (H : FoldS k c lines inP hs hd ho xb gs j σc st) : ho.cap.toNat = gs.length := by
  rw [H.cap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := H.n_le; omega)]

/-- A byte that the claims read is data memory; the frame's ranges do not wrap around. -/
theorem foldRd_at (he : OEntry c) {xb : List Region} {j : Nat} (H : FoldS k c lines inP hs hd ho xb gs j σc st) {p : Nat × Nat} (hp : p ∈ foldFr) :
    NoWrap (c.l + BitVec.ofNat 64 p.1) p.2 ∧ ∀ i < p.2, FoldRd c inP hs hd (c.l + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) ∧ (st.data.dmem.get? (c.l + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i)).isSome := by
  have hfr := he.frameOk.1
  have hb : p.1 + p.2 ≤ 840 := (by decide : ∀ p ∈ foldFr, p.1 + p.2 ≤ 840) p hp
  have hb0 : 0 < p.2 := (by decide : ∀ p ∈ foldFr, 0 < p.2) p hp
  have hl : c.dc.base = c.l := rfl
  have hba := hfr.base_add (o := p.1) (show p.1 < 840 by omega)
  have htop := hfr.top
  rw [hl] at hba htop
  have e74 : openK.fsz = 840 := rfl
  refine ⟨by unfold NoWrap; omega, fun i hi ↦ ⟨.inl ⟨p, hp, inRange_of_lt _ hi⟩, ?_⟩⟩
  rw [Prove.add_add_ofNat]
  exact H.in_.at_.run.stackMapped he (he.stk_ret (hfr.frame_stack (o := p.1 + i) (show p.1 + i < 840 by omega)))

/-- A group's slots are slots of the weights. -/
theorem foldFit_slot {xb : List Region} {j t x : Nat} (H : FoldS k c lines inP hs hd ho xb gs j σc st) (ht : t < gs.length) (hx : x < (gs.getD t []).length) :
    64 * (foldY c inP hs hd ho gs).slot t x + 64 ≤ ((foldY c inP hs hd ho gs).wt ((foldY c inP hs hd ho gs).win t)).size := by
  have hle := gst_le ht
  have e : (foldY c inP hs hd ho gs).slot t x = gs.flatten.getD (gst gs t + x) 0 := by
    unfold Lay.slot Lay.sl
    rw [show (foldY c inP hs hd ho gs).gs = gs.map fun g ↦ (0, g) from rfl, gs_get ht, gst_get ht hx]
  have hm : gs.flatten.getD (gst gs t + x) 0 ∈ gs.flatten := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
  rw [← e, H.join] at hm
  have h64 := lt_of_mem_slotsUpto hm
  generalize (foldY c inP hs hd ho gs).slot t x = z at h64 ⊢
  exact Nat.le_trans (by omega : 64 * z + 64 ≤ 4096) (Nat.le_of_eq (inputsT_size c).symm)

/-- **The job's memory at the head.** -/
theorem At123.lay (he : OEntry c) (H : At123 k c lines inP hs hd ho gs σc st) : (foldY c inP hs hd ho gs).In (FoldRd c inP hs hd) st.data.dmem := by
  have hR := H.s.in_.at_.run
  have hn := H.s.n_le
  have hnT : (BitVec.ofNat 64 gs.length).toNat = gs.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  have fr := fun {p : Nat × Nat} (hp : p ∈ foldFr) ↦ foldRd_at he H.s hp
  have hz : (foldY c inP hs hd ho gs).gs.length = gs.length := List.length_map _
  have hwin : ∀ t, t < gs.length → (foldY c inP hs hd ho gs).win t = 0 := fun t ht ↦ congrArg Prod.fst (gs_get ht)
  have hsl : ∀ t, t < gs.length → (foldY c inP hs hd ho gs).sl t = gs.getD t [] := fun t ht ↦ congrArg Prod.snd (gs_get ht)
  have hsp : ∀ t, t < gs.length → (foldY c inP hs hd ho gs).sp t = hs.ptr + BitVec.ofNat 64 (8 * gst gs t) := fun t ht ↦ by
    show ((List.range gs.length).map _).getD t 0 = _
    simp [List.getD_eq_getElem?_getD, ht]
  have hgB : ∀ i < 24 * gs.length, InRegions (hd.block 24) (hd.ptr + BitVec.ofNat 64 i) := fun i hi ↦ vec_in (Nat.mul_le_mul_left 24 H.s.capG) hi
  have hsB : ∀ i < 8 * c.sl.length, InRegions (hs.block 8) (hs.ptr + BitVec.ofNat 64 i) := fun i hi ↦ vec_in (Nat.mul_le_mul_left 8 H.s.capS.1) hi
  have bR : ∀ {q}, InRegions ((hd.block 24 ++ hs.block 8) ++ [inB inP]) q → FoldRd c inP hs hd q ∧ (st.data.dmem.get? q).isSome := fun {q} h ↦ ⟨.inr h, by
    obtain ⟨b, hb, hq⟩ := h
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    refine (hR.block_reg he (b := b) ?_).2.1 i hi
    rcases List.mem_append.mp hb with hb | hb
    · exact List.mem_append_left _ (show b ∈ foldBlk hs hd ho from List.mem_append_right _ hb)
    · rw [List.mem_singleton.mp hb]; simp⟩
  have bG : ∀ i < 24 * gs.length, FoldRd c inP hs hd (hd.ptr + BitVec.ofNat 64 i) ∧ (st.data.dmem.get? (hd.ptr + BitVec.ofNat 64 i)).isSome := fun i hi ↦
    bR (by obtain ⟨b, hb, h⟩ := hgB i hi; exact ⟨b, List.mem_append_left _ (List.mem_append_left _ hb), h⟩)
  have bS : ∀ i < 8 * c.sl.length, FoldRd c inP hs hd (hs.ptr + BitVec.ofNat 64 i) ∧ (st.data.dmem.get? (hs.ptr + BitVec.ofNat 64 i)).isSome := fun i hi ↦
    bR (by obtain ⟨b, hb, h⟩ := hsB i hi; exact ⟨b, List.mem_append_left _ (List.mem_append_right _ hb), h⟩)
  have nwOf : ∀ {h : VecHdr} {n m : Nat}, m ≤ n * h.cap.toNat → 0 < m → (∀ b ∈ h.block n, b ∈ foldBlk hs hd ho) → h.ptr.toNat + m ≤ 2 ^ 64 := fun {h n m} hm h0 hb ↦ by
    rw [block_of fun e ↦ by rw [e] at hm; change _ ≤ n * 0 at hm; omega] at hb
    have := (hR.block_reg he (b := (h.ptr, n * h.cap.toNat)) (List.mem_append_left _ (hb _ (List.mem_singleton_self _)))).2.2.1
    unfold NoWrap at this
    dsimp only at this
    omega
  have hgN : 0 < gs.length → hd.ptr.toNat + 24 * gs.length ≤ 2 ^ 64 := fun h ↦ nwOf (Nat.mul_le_mul_left 24 H.s.capG) (by omega) fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)
  have hsN : 0 < c.sl.length → hs.ptr.toNat + 8 * c.sl.length ≤ 2 ^ 64 := fun h ↦ nwOf (Nat.mul_le_mul_left 8 H.s.capS.1) (by omega) fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ hb)
  have hiN : inP.toNat + 98304 ≤ 2 ^ 64 := (hR.block_reg he (b := inB inP) (by simp)).2.2.1
  have hcnt : ∀ t, t < gs.length → (gs.getD t []).length = 1 ∨ (gs.getD t []).length = 2 ∨ (gs.getD t []).length = 4 ∨ (gs.getD t []).length = 8 := fun t ht ↦ by
    refine StepSums.splitGroups_len c.sl.length c.sl _ ?_
    rw [H.s.split, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
    exact List.getElem_mem ht
  have hlt : ∀ t, t < gs.length → ∀ x < (gs.getD t []).length, gst gs t + x < c.sl.length ∧ c.sl.getD (gst gs t + x) 0 = (gs.getD t []).getD x 0 := fun t ht x hx ↦ by
    have := gst_le ht
    rw [← H.s.join]
    exact ⟨by omega, gst_get ht hx⟩
  exact {
    words := fun p hp ↦ by
      simp only [Lay.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [h0]; exact H.jw.get 6 rfl
      · rw [h0]; exact H.jw.get 4 rfl
      · show WordAt _ (c.l + BitVec.ofNat 64 160 + BitVec.ofNat 64 8) 8 _
        rw [Prove.add_add_ofNat]; exact H.jw.get 5 rfl
      · rw [h0]; exact H.jw.get 3 rfl
      · rw [h0]; exact H.s.ws.get 5 rfl
      · show WordAt _ (c.l + BitVec.ofNat 64 344 + BitVec.ofNat 64 8) 8 _
        rw [Prove.add_add_ofNat]; exact H.s.ws.get 6 rfl
      · show WordAt _ (c.l + BitVec.ofNat 64 104 + BitVec.ofNat 64 8) 8 _
        rw [Prove.add_add_ofNat]; exact H.s.ws.get 3 rfl
      · show WordAt _ (c.l + BitVec.ofNat 64 104 + BitVec.ofNat 64 16) 8 (foldY c inP hs hd ho gs).gs.length
        rw [Prove.add_add_ofNat, hz, ← hnT]; exact H.s.ws.get 4 rfl
    obj := fun r hr ↦ by
      simp only [Lay.objs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact ⟨(fr (p := (416, 8)) (by decide)).1, fun i hi ↦ ((fr (p := (416, 8)) (by decide)).2 i hi).1⟩
      · exact ⟨(fr (p := (160, 16)) (by decide)).1, fun i hi ↦ ((fr (p := (160, 16)) (by decide)).2 i hi).1⟩
      · exact ⟨(fr (p := (696, 8)) (by decide)).1, fun i hi ↦ ((fr (p := (696, 8)) (by decide)).2 i hi).1⟩
      · exact ⟨(fr (p := (344, 16)) (by decide)).1, fun i hi ↦ ((fr (p := (344, 16)) (by decide)).2 i hi).1⟩
      · exact ⟨(fr (p := (104, 24)) (by decide)).1, fun i hi ↦ ((fr (p := (104, 24)) (by decide)).2 i hi).1⟩
    map := fun r hr ↦ by
      simp only [Lay.objs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact fun i hi ↦ ((fr (p := (416, 8)) (by decide)).2 i hi).2
      · exact fun i hi ↦ ((fr (p := (160, 16)) (by decide)).2 i hi).2
      · exact fun i hi ↦ ((fr (p := (696, 8)) (by decide)).2 i hi).2
      · exact fun i hi ↦ ((fr (p := (344, 16)) (by decide)).2 i hi).2
      · exact fun i hi ↦ ((fr (p := (104, 24)) (by decide)).2 i hi).2
    ent := fun t ht ↦ by
      rw [hz] at ht
      obtain ⟨a1, a2, a3⟩ := H.s.grp t ht
      have hN := hgN (by omega)
      rw [hwin t ht, hsp t ht, hsl t ht]
      refine ⟨by rw [h0]; exact a1, ?_, ?_, ?_, fun i hi ↦ ?_⟩
      · show WordAt _ (hd.ptr + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 8) 8 _
        rw [Prove.add_add_ofNat]; exact a2
      · show WordAt _ (hd.ptr + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 16) 8 _
        rw [Prove.add_add_ofNat]; exact a3
      · show (hd.ptr + BitVec.ofNat 64 (24 * t)).toNat + 24 ≤ 2 ^ 64
        rw [Sym.toNat_add_ofNat _ _ (by omega)]
        omega
      · show FoldRd c inP hs hd (hd.ptr + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 i)
        rw [Prove.add_add_ofNat]; exact (bG _ (by omega)).1
    entMap := fun t ht i hi ↦ by
      rw [hz] at ht
      show (st.data.dmem.get? (hd.ptr + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 i)).isSome
      rw [Prove.add_add_ofNat]; exact (bG _ (by omega)).2
    count := fun t ht ↦ by
      rw [hz] at ht
      rw [hsl t ht]
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using hcnt t ht
    win := fun t ht ↦ by rw [hz] at ht; rw [hwin t ht]; exact Nat.one_pos
    slices := by
      refine ⟨(fr (p := (456, 16)) (by decide)).1, fun k hk ↦ ?_⟩
      obtain rfl : k = 0 := by omega
      refine ⟨⟨?_, ?_⟩, fun i hi ↦ ?_⟩
      · show WordAt _ (c.l + BitVec.ofNat 64 456 + BitVec.ofNat 64 (16 * 0) + BitVec.ofNat 64 0) 8 inP.toNat
        rw [Prove.add_add_ofNat, Prove.add_add_ofNat]; exact H.s.in_.ws.get 4 rfl
      · show WordAt _ (c.l + BitVec.ofNat 64 456 + BitVec.ofNat 64 (16 * 0) + BitVec.ofNat 64 8) 8 c.inputsT.size
        rw [Prove.add_add_ofNat, Prove.add_add_ofNat, inputsT_size]; exact H.s.in_.ws.get 5 rfl
      · show FoldRd c inP hs hd (c.l + BitVec.ofNat 64 456 + BitVec.ofNat 64 (16 * 0) + BitVec.ofNat 64 i)
        rw [Nat.mul_zero, h0]; exact ((fr (p := (456, 16)) (by decide)).2 i hi).1
    slots := fun t ht ↦ by
      rw [hz] at ht
      rw [hsp t ht, hsl t ht]
      have hle := gst_le ht
      rw [H.s.join] at hle
      have h1 := hcnt t ht
      have hN := hsN (by omega)
      refine ⟨by unfold NoWrap; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega, fun x hx ↦ ⟨?_, fun i hi ↦ ?_⟩⟩
      · obtain ⟨a1, a2⟩ := hlt t ht x hx
        have : WordAt st.data.dmem (hs.ptr + BitVec.ofNat 64 (8 * (gst gs t + x))) 8 (c.sl.getD (gst gs t + x) 0) := H.s.vals (gst gs t + x) a1
        rw [a2] at this
        show WordAt _ _ 8 (((foldY c inP hs hd ho gs).sl t).getD x 0)
        rw [hsl t ht, Prove.add_add_ofNat, ← Nat.mul_add]
        exact this
      · rw [Prove.add_add_ofNat, Prove.add_add_ofNat]; exact (bS _ (by omega)).1
    fit := fun t ht x hx ↦ foldFit_slot H.s (hz ▸ ht) (hsl t (hz ▸ ht) ▸ hx)
    wt := fun k hk ↦ by
      have hsz : ((foldY c inP hs hd ho gs).wt k).size = 4096 := inputsT_size c
      rw [hsz]
      refine ⟨by show inP.toNat + 24 * 4096 ≤ 2 ^ 64; omega, fun i hi o ho' ↦ ⟨?_, (bR ⟨inB inP, by simp, inRange_of_lt inP (show 24 * i + o < 98304 by omega)⟩).1⟩⟩
      have hw1 : NoWrap (inP + BitVec.ofNat 64 (24 * i)) 24 := by
        unfold NoWrap
        rw [Sym.toNat_add_ofNat _ _ (by omega)]
        omega
      have := eB_bytes (Mle.MleEval.bytes_of_eAt hw1 (H.s.in_.ins i hi)) ho'
      rwa [Prove.add_add_ofNat] at this }

/-- A byte that the claims read, where the site asks for it. -/
theorem foldRd_site {q : BitVec 64} (h : FoldRd c inP hs hd q) : SiteG foldK c (foldBlk hs hd ho ++ inB inP :: c.mv.taken) q := by
  rcases h with ⟨p, hp, hq⟩ | ⟨b, hb, hq⟩
  · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    refine .inl ⟨p.1 + i, ?_, ?_, fun s hs ↦ ?_, Prove.add_add_ofNat ..⟩
    · have : 16 ≤ p.1 := (by decide : ∀ p ∈ foldFr, 16 ≤ p.1) p hp
      omega
    · have : p.1 + p.2 ≤ 840 := (by decide : ∀ p ∈ foldFr, p.1 + p.2 ≤ 840) p hp
      omega
    · have : p.1 + p.2 ≤ s.1 ∨ s.1 + s.2.1 ≤ p.1 := (by decide : ∀ p ∈ foldFr, ∀ s ∈ [(64, 8), (144, 8), (56, 4)], p.1 + p.2 ≤ s.1 ∨ s.1 + s.2 ≤ p.1) p hp (s.1, s.2.1) (by
        simp only [foldK, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> simp)
      omega
  · refine .inr (.inl (.inr ⟨b, ?_, hq⟩))
    rcases List.mem_append.mp hb with hb | hb
    · exact List.mem_append_left _ (List.mem_append_right _ hb)
    · rw [List.mem_singleton.mp hb]; simp

/-- The outputs' buffer. -/
abbrev foldBf (ho : VecHdr) (n : Nat) (q : BitVec 64) : Prop := InRange ho.ptr (56 * n) q

theorem FoldS.out_mem {xb : List Region} {j : Nat} {q : BitVec 64} (H : FoldS k c lines inP hs hd ho xb gs j σc st) (hq : foldBf ho gs.length q) : (ho.ptr, 56 * gs.length) ∈ ho.block 56 := by
  have h0 : 0 < 56 * gs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
  have e := H.cap_eq
  rw [block_of (n := 56) fun e' ↦ by rw [e'] at e; change 0 = _ at e; omega, e]
  exact List.mem_singleton_self _

/-- **The outputs' buffer is off the other blocks.** -/
theorem FoldS.out_off (he : OEntry c) {j : Nat} {q : BitVec 64} (H : FoldS k c lines inP hs hd ho [] gs j σc st) (hq : foldBf ho gs.length q) : ∀ b ∈ (hd.block 24 ++ hs.block 8) ++ inB inP :: c.mv.taken, ¬InRange b.1 b.2 q := fun b hb hq' ↦ by
  have hR := H.in_.at_.run
  have h0 : 0 < 56 * gs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
  have e := H.cap_eq
  have hB : ho.block 56 = [(ho.ptr, 56 * gs.length)] := by rw [block_of (n := 56) fun e' ↦ by rw [e'] at e; change 0 = _ at e; omega, e]
  rw [show ([] ++ foldBlk hs hd ho) ++ inB inP :: c.mv.taken = (ho.ptr, 56 * gs.length) :: ((hd.block 24 ++ hs.block 8) ++ inB inP :: c.mv.taken) by unfold foldBlk; rw [hB]; simp] at hR
  exact hR.head_off he hb hq' hq

omit [Host] in
theorem foldOut_sub {t : Nat} {q : BitVec 64} (ht : t < (foldY c inP hs hd ho gs).gs.length) (h : InRange ((foldY c inP hs hd ho gs).outA t) 56 q) : foldBf ho gs.length q := by
  rw [show (foldY c inP hs hd ho gs).gs.length = gs.length from List.length_map _] at ht
  exact inRange_sub h (by omega)

/-- **The job at the head.** -/
theorem At123.job (he : OEntry c) (hK : SiteFit foldK) (J : JobsAt kf kn kg ks) (hS : 216 + ProverX64V3Clmul.BitFold.newStack S' ≤ S) (hb : c.rt.budget ≤ S') (H : At123 k c lines inP hs hd ho gs σc st) :
    SiteJobB foldK c (foldBlk hs hd ho ++ inB inP :: c.mv.taken) st.data gs.length S False Slots.none (fun q ↦ FoldRd c inP hs hd q ∨ foldBf ho gs.length q) (FoldRd c inP hs hd) (foldBf ho gs.length) (outW (foldY c inP hs hd ho gs))
      (foldsQ (foldY c inP hs hd ho gs)) (foldCalls kf kn) := by
  have hR : ORun c lines (foldBlk hs hd ho ++ inB inP :: c.mv.taken) c.sp1 c.pf c.h.proof σc st.data := H.s.in_.at_.run
  have hz : (foldY c inP hs hd ho gs).gs.length = gs.length := List.length_map _
  have hours : ∀ {q}, foldBf ho gs.length q → Ours c (foldBlk hs hd ho ++ inB inP :: c.mv.taken) q := fun hq ↦ .inr ⟨_, List.mem_append_left _ (List.mem_append_left _ (H.s.out_mem hq)), hq⟩
  have hsrc : ∀ q, FoldRd c inP hs hd q ∨ foldBf ho gs.length q → SiteG foldK c (foldBlk hs hd ho ++ inB inP :: c.mv.taken) q := fun q hq ↦ hq.elim foldRd_site fun h ↦ .inr (.inl (hours h))
  have hent : Kraken.label! foldK.tramp = Host.addrOf (kf + 0) := J.folds.label (j := 0) (by decide +kernel)
  have hsep : ∀ q, FoldRd c inP hs hd q → ¬foldBf ho gs.length q := fun q hq ho' ↦ by
    rcases hq with ⟨p, hp, hq⟩ | ⟨b, hb, hq⟩
    · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
      have : p.1 + p.2 ≤ 840 := (by decide : ∀ p ∈ foldFr, p.1 + p.2 ≤ 840) p hp
      refine ours_stk he hR (hours ho') (he.stk_ret ?_)
      rw [Prove.add_add_ofNat]
      exact he.frameOk.1.frame_stack (o := p.1 + i) (show p.1 + i < 840 by omega)
    · refine H.s.out_off he ho' b ?_ hq
      rcases List.mem_append.mp hb with hb | hb
      · exact List.mem_append_left _ hb
      · rw [List.mem_singleton.mp hb]; simp
  have hin : ∀ e : DataMem, (∀ x, SiteG foldK c (foldBlk hs hd ho ++ inB inP :: c.mv.taken) x → e.get? x = st.data.dmem.get? x) →
      JobIn kf (foldY c inP hs hd ho gs) c.rt S S' (FoldRd c inP hs hd) (foldK.job c.dc gs.length) (fun q ↦ FoldRd c inP hs hd q ∨ foldBf ho gs.length q) e := fun e hag ↦
    { data := rfl
      entry := hent
      tasks := hz.symm
      room := hS
      budget := hb
      lay := (H.lay he).agree (fun _ h ↦ h) fun q hq ↦ hag q (foldRd_site hq)
      outNw := by
        rw [hz]
        show ho.ptr.toNat + 56 * gs.length ≤ 2 ^ 64
        rcases Nat.eq_zero_or_pos gs.length with h | h
        · have := ho.ptr.isLt; omega
        · have hm := H.s.out_mem (q := ho.ptr + BitVec.ofNat 64 0) (inRange_of_lt _ (by omega))
          exact (hR.block_reg he (List.mem_append_left _ (List.mem_append_left _ hm))).2.2.1
      read := fun q hq ↦ ⟨.inl hq, fun t ht h ↦ hsep q hq (foldOut_sub ht h)⟩
      out := fun t ht q h ↦ ⟨.inr (foldOut_sub ht h), fun ⟨l, hl, _, hg⟩ ↦ by
        obtain ⟨i, hi, e⟩ := eq_add_of_inRange hg
        refine ((hsrc q (.inr (foldOut_sub ht h))).byte hK he hR).got l hl i hi ?_
        rw [← e]
        exact ProverX64V3Clmul.Mle.FillTab.inRange_self _⟩ }
  exact
    { lt := Nat.lt_of_le_of_lt H.s.n_le (by decide)
      use := fun e hag ↦ folds_use (hin e hag)
      post := fun cl bs d d' hcl hQ hd ↦ by
        have hc2 := hcl.2.1
        refine FoldsAt.agree hQ (fun u hu i hi ↦ hd _ (.inl ⟨cl.start + u, Nat.le_add_right _ _, by omega, inRange_of_lt _ hi⟩)) fun b hb i hi ↦ hd _ (.inr ⟨b, hb, inRange_of_lt _ hi⟩)
      run := ⟨_, fun e hag ↦ folds_claims J.folds J.new (fun _ h ↦ h) (hin e hag)⟩
      reads := fun _ h ↦ .inl h
      src := hsrc
      line := fun _ _ _ h ↦ h.elim
      wr := fun cl x hcl ⟨t, h1, h2, h3⟩ ↦ foldOut_sub (by rw [hz]; have : cl.stop ≤ gs.length := hcl.2.1; omega) h3
      out := fun x hx ↦ ⟨.inr hx, hours hx⟩
      calls := fun s hs st h ↦ by
        unfold foldCalls at hs
        rcases List.mem_cons.1 hs with rfl | hs
        · exact .inr h
        · rcases List.mem_cons.1 hs with rfl | hs
          · exact .inr h
          · exact ProverX64V3Clmul.BitFold.nullCalls_exits s hs st h }

/-! ## The dispatch -/

/-- A claim's refused allocation is one of the jobs' calls. -/
theorem folds_refused {s st' : MachineState} (J : JobsAt kf kn kg ks) (h : ClaimNull (foldCalls kf kn) st') : OpenRefused k s st' := by
  refine .inr ⟨_, ⟨[kf, kn, kg, ks], .cons J.folds (.cons J.new (.cons J.grow (.cons J.slices .nil))), rfl⟩, ?_⟩
  have key : ∀ {F : List Directive} {k' i : Nat} {l f : Label} {fails : BitVec 64 → Prop}, (F, k') ∈ List.zip openJobCodes [kf, kn, kg, ks] → (i, some l) ∈ callsIn F 0 F.length → allocOf.lookup l = some (f, fails) →
      (⟨f, Host.addrOf (k' + (i + 1)), fails, RefusedExit, fun _ _ ↦ True⟩ : LibSite) ∈ (List.zip openJobCodes [kf, kn, kg, ks]).flatMap fun (F, k) ↦ allocsOf F k 0 F.length := fun h1 h2 h3 ↦
    List.mem_flatMap.mpr ⟨_, h1, mem_libs (F := _) h2 h3⟩
  obtain ⟨a, ha, r, h1, h2, h3, h4⟩ := h
  unfold foldCalls ProverX64V3Clmul.BitFold.nullCalls at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨_, key (F := OpenStepSumsClosure0.code) (k' := kf) (i := 50) (l := "malloc@GOTPCREL") (by simp [openJobCodes]) (by decide +kernel) rfl, r, h1, h2, h3, .inl h4⟩
  · exact ⟨_, key (F := OpenStepSumsClosure0.code) (k' := kf) (i := 140) (l := "realloc@GOTPCREL") (by simp [openJobCodes]) (by decide +kernel) rfl, r, h1, h2, h3, .inl h4⟩
  · exact ⟨_, key (F := ProverX64V3Clmul.Field.BitFoldNew.code) (k' := kn) (i := 37) (l := "malloc@GOTPCREL") (by simp [openJobCodes]) (by decide +kernel) rfl, r, h1, h2, h3, .inl h4⟩
  · exact ⟨_, key (F := ProverX64V3Clmul.Field.BitFoldNew.code) (k' := kn) (i := 88) (l := "malloc@GOTPCREL") (by simp [openJobCodes]) (by decide +kernel) rfl, r, h1, h2, h3, .inl h4⟩

theorem foldFit (hvt : NoWrap (addrOf foldK.vt) (vtableCall + 8)) : SiteFit foldK := ⟨by decide, by decide, by decide +kernel, hvt⟩

/-- **The site's conditions at the head.** -/
theorem At123.head (he : OEntry c) (hf : ImgFree c) (hK : SiteFit foldK) (H : At123 k c lines inP hs hd ho gs σc st) : AtHeadK foldK k c.dc σc lines gs.length st := by
  have hR := H.s.in_.at_.run
  have hdisp := hR.disp
  have hit : (foldK.itS).eval (foldK.headEnv c.dc st.data) = c.X.it := by
    show BinOp.apply .add .W64 (reg st.data .rax) (addrOf inTaskDtpoffLabel) = _
    rw [H.rax]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  have hw := hR.arg_words he
  have arg : ∀ (o : Nat) (v : BitVec 64), WordAt st.data.dmem (c.argP + BitVec.ofNat 64 o) 8 v.toNat → BitVec.ofNat 64 (wordOf st.data.dmem (c.l + BitVec.ofNat 64 (896 + o)) 8) = v := fun o v h ↦ by
    have e := argAl_ok c o
    rw [BitVec.ofInt_natCast, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at e
    rw [e, h.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact
    { pc := H.s.in_.at_.pc
      rsp := H.s.in_.at_.rsp
      it := hit
      cnt := H.s.rbx
      nLt := Nat.lt_of_le_of_lt H.s.n_le (by decide)
      inv := hR.headInv hK he hf
      df := H.s.in_.at_.df
      regs := fun p hp ↦ by
        simp only [foldK, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact H.s.r13.trans (arg 8 _ hw.2.1).symm
        · exact H.s.rbp.trans (arg 16 _ hw.2.2).symm
      itW := .inl (by decide)
      zt := .inl rfl }

/-- **The folds are made**, or a claim's allocation is refused. -/
theorem folds_run (hp : Placed code k) (he : OEntry c) (hvt : NoWrap (addrOf foldK.vt) (vtableCall + 8)) (L : SiteLib c S) (J : JobsAt kf kn kg ks) (hS : 216 + ProverX64V3Clmul.BitFold.newStack S' ≤ S) (hb : c.rt.budget ≤ S')
    (H : At123 k c lines inP hs hd ho gs σc st) : Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ lines' σ' tn, At431 k c lines' inP hs hd ho tn gs σ' st') st := by
  have hK := foldFit hvt
  have hR : ORun c lines (foldBlk hs hd ho ++ inB inP :: c.mv.taken) c.sp1 c.pf c.h.proof σc st.data := H.s.in_.at_.run
  have hz : (foldY c inP hs hd ho gs).gs.length = gs.length := List.length_map _
  refine (job_runB foldKit hp he hK L hR (H.head he L.free hK) (H.job he hK J hS hb) (.inr rfl)).mono fun s hs' ↦ ?_
  rcases hs' with h | ⟨σ', lines', cs, E⟩
  · exact .inr (folds_refused J h)
  obtain ⟨cs', bs, hC⟩ := E.post
  rw [← hz] at hC
  obtain ⟨tn, hF⟩ := foldsOut_of hC E.site.rt.2.1 (fun w hw ↦ (E.site.tls w hw).2.1) E.born
  have hBf : ∀ q, foldBf ho gs.length q → Ours c (foldBlk hs hd ho ++ inB inP :: c.mv.taken) q := fun q hq ↦ .inr ⟨_, List.mem_append_left _ (List.mem_append_left _ (H.s.out_mem hq)), hq⟩
  obtain ⟨R', K⟩ := hR.siteO hK he L.free H.s.in_.at_.rsp H.s.in_.at_.df E.site hBf E.keep E.newLive hF.new hF.apart
  have hsh : ∀ q, LineB c lines q ∨ c.X.W lines st.data.dmem q → c.X.Shared lines st.data.dmem q := fun q hq ↦ hq.elim (fun hq ↦ .inl (.inr (.inr hq))) fun hq ↦ .inl hq
  have hsv := saved_keep he hR H.s.in_.at_.saved K fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact fun h ↦ hR.stackX q (.inl h) (hsh q (.inl hq))
    · exact fun h ↦ hR.stackX q (.inl h) (hsh q (.inr hq))
    · exact ours_stk he hR (hBf q hq)
  have e13 : reg s.data .r13 = reg st.data .r13 := (E.regs (.r13, .word 904) (by simp [foldK])).trans ((H.head he L.free hK).regs (.r13, .word 904) (by simp [foldK])).symm
  have ebp : reg s.data .rbp = reg st.data .rbp := (E.regs (.rbp, .word 912) (by simp [foldK])).trans ((H.head he L.free hK).regs (.rbp, .word 912) (by simp [foldK])).symm
  have ebx : reg s.data .rbx = reg st.data .rbx := E.regs (.rbx, .kept .rbx) (by simp [foldK])
  have KK : Ke c [.rbx, .r13, .rbp] (siteDr foldK) (LineB c lines) (fun q ↦ c.X.W lines st.data.dmem q ∨ foldBf ho gs.length q) σc σ' st s := ⟨fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> assumption, K⟩
  refine .inl ⟨lines', σ', tn, H.s.keep he KK (fun _ h ↦ h) (xb' := foldNb (foldY c inP hs hd ho gs) tn) ⟨⟨E.site.rsp, E.site.df, hsv, by rw [List.append_assoc]; exact R'⟩, E.pc⟩ (fun b hb q hq ↦ ?_), KK.fw H.jw, E.regs (.r15, .it) (by simp [foldK]), E.regs (.rcx, .sym (.lit 384307168202282326)) (by simp [foldK]),
    FWs.cons (E.words (64, 8, .it) (by simp [foldK]) rfl) FWs.nil, fun t ht ↦ hF.fold t (by rw [hz]; exact ht)⟩
  have ho' := (hR.blOff b (by
    rcases List.mem_append.mp hb with hb | hb
    · exact List.mem_append_left _ (List.mem_append_right _ hb)
    · exact List.mem_append_right _ hb) q hq).1
  exact ⟨fun h ↦ ho' (hsh q (.inl h)), fun h ↦ h.elim (fun h ↦ ho' (hsh q (.inr h))) fun h ↦ H.s.out_off he h b hb hq⟩

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.foldsOut_of
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.folds_run
