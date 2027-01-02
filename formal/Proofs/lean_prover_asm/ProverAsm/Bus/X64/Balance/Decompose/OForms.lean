module

public import ProverAsm.Bus.X64.Balance.Decompose.OConst
public import ProverAsm.Bus.X64.Balance.Decompose.KClaimSlot
public import ProverAsm.Bus.X64.Balance.Decompose.KClaimW
import ProverAsm.Bus.X64.Balance.LayoutsPre
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Forms.StepA
import ProverAsm.Contract.Layout.ArgsUnique

/-!
# `decompose_prove`'s owned blocks: one form changes

A pass over an owned block changes the form of one table `t` of side `s`: its constant, its coefficients, its products, whose buffer may move. By `Exact` the blocks `L` are the forms' block of side `s`, the
form's two buffers and the rest (`restL`), each once. `form_change`: in a memory that agrees on the rest, on the claims' buffer and on the side's other forms, the claims, the other sides' forms and the side's
other forms are as they were, and the blocks are again exact with the products' new buffer.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Balance ProverAsm.Bus.X64
open ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier
open ProverAsm.Bus.X64.Balance.CutState (vb FormBufs formBlocks)
open ProverAsm.Contract.Layout (usize_unique)

@[expose] public section

theorem hdr_unique {d : DataMem} {p : BitVec 64} {b b' : BitVec 64 × Nat} (h : HdrAt d p b) (h' : HdrAt d p b') : b = b' :=
  Prod.ext (BitVec.eq_of_toNat_eq (usize_unique h.2 h'.2)) (usize_unique h.1 h'.1)

/-- The buffer that a header names, of `n` elements of `k` bytes. -/
theorem vb_in {k n : Nat} {c : BitVec 64 × Nat} (h : n ≤ c.2) : InBlks (vb k c) c.1 (k * n) := by
  by_cases h0 : c.2 = 0
  · exact .inl (by rw [show n = 0 by omega, Nat.mul_zero])
  · exact .inr ⟨(c.1, k * c.2), by unfold vb; rw [ite_eq_right h0]; exact List.mem_singleton_self _, le_rfl, Nat.add_le_add_left (Nat.mul_le_mul_left k h) _⟩

theorem vec_hdr {d : DataMem} {p q : BitVec 64} {n : Nat} {c : BitVec 64 × Nat} (h : VecAt d p q n) (hc : HdrAt d p c) : q = c.1 ∧ n ≤ c.2 := by
  obtain ⟨cap, h0, h8, -, hn, -⟩ := h
  exact ⟨BitVec.eq_of_toNat_eq (usize_unique h8 hc.2), usize_unique h0 hc.1 ▸ hn⟩

/-- **A form's two buffers are those that its headers name.** -/
theorem FormIn.fix {d : DataMem} {L : List (BitVec 64 × Nat)} {p : BitVec 64} {f : BusForm} {c pr : BitVec 64 × Nat} (h : FormIn d L p f) (hc : HdrAt d p c) (hp : HdrAt d (off p 24) pr) : FormIn d (vb 24 c ++ vb 40 pr) p f := by
  obtain ⟨⟨q, hv, -⟩, ⟨q', hv', hps, -⟩, hk⟩ := h
  obtain ⟨rfl, hn⟩ := vec_hdr hv.1 hc
  obtain ⟨rfl, hn'⟩ := vec_hdr hv' hp
  rw [Array.length_toList] at hn
  exact ⟨⟨_, hv, (vb_in hn).mono fun _ hx => List.mem_append_left _ hx⟩, ⟨_, hv', hps, (vb_in hn').mono fun _ hx => List.mem_append_right _ hx⟩, hk⟩

/-- **A form within blocks** on which the memories agree. -/
theorem FormIn.stay {d d' : DataMem} {L : List (BitVec 64 × Nat)} (hnw : ∀ x ∈ L, NoWrap x.1 x.2) (hag : ∀ q, InBlk L q → d'.get? q = d.get? q) {p : BitVec 64} (hB : InBlks L p 72) {f : BusForm} (h : FormIn d L p f) :
    FormIn d' L p f := by
  have hl := inBlks_lt hnw hB (by decide)
  have ha : ∀ k, k < 72 → (off p k).toNat = p.toNat + k := fun k hk => toNat_off (by omega)
  obtain ⟨⟨pc, ⟨hv, he⟩, hpc⟩, ⟨pp, hvp, ⟨hnp, hps⟩, hpp⟩, hc⟩ := h
  refine ⟨⟨pc, ⟨vec_in hnw hag hB (o := 0) rfl (by omega) hv, es_in hnw hag (by simpa using hpc) he⟩, hpc⟩,
    ⟨pp, vec_in hnw hag hB (ha 24 (by decide)) (by omega) hvp, ⟨hnp, fun i hi => ?_⟩, hpp⟩,
    bytes_in hnw hag hB (ha 48 (by decide)) (by rw [E_toBytes_length]) hc.1, usize_in hnw hag hB (o := 0) rfl (by omega) hc.2⟩
  have hlt := inBlks_lt hnw hpp (by omega)
  obtain ⟨h1, h2, h3⟩ := hps i hi
  exact ⟨usize_in hnw hag hpp (o := 40 * i) (toNat_off (by omega)) (by omega) h1,
    usize_in hnw hag hpp (o := 40 * i + 8) (toNat_off (by omega)) (by omega) h2,
    bytes_in hnw hag hpp (o := 40 * i + 16) (toNat_off (by omega)) (by rw [E_toBytes_length]; omega) h3⟩

/-- The two buffers of form `t`. -/
def ftB (B : FormBufs) (t : Nat) : List (BitVec 64 × Nat) := vb 24 (B.coeffs t) ++ vb 40 (B.prods t)

theorem ftB_mem {B : FormBufs} {t : Nat} (ht : t < 6) {x : BitVec 64 × Nat} (hx : x ∈ ftB B t) : x ∈ B.blocks :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, hx⟩)

/-- **The headers of a side's forms.** -/
def SideHdr (d : DataMem) (B : FormBufs) : Prop := ∀ t < 6, HdrAt d (off B.buf (72 * t)) (B.coeffs t) ∧ HdrAt d (off B.buf (72 * t + 24)) (B.prods t)

/-- A side's forms are in the blocks that their headers name. -/
theorem FormsIn.fix {d : DataMem} {L : List (BitVec 64 × Nat)} {B : FormBufs} {fs : Array BusForm} (h : FormsIn d L B.buf fs) (hB : SideHdr d B) : FormsIn d B.blocks B.buf fs := by
  refine ⟨List.mem_cons_self, h.2.1, fun t ht => ?_⟩
  have ht6 : t < 6 := by have := h.2.1; omega
  obtain ⟨h1, h2⟩ := hB t ht6
  exact ((h.2.2 t ht).fix h1 (by rw [off_off']; exact h2)).mono fun x hx => ftB_mem ht6 hx

theorem SideOk.fix {d : DataMem} {L : List (BitVec 64 × Nat)} (hpos : ∀ x ∈ L, 0 < x.2) {B : FormBufs} (h : SideOk d L B.buf) (hB : SideHdr d B) : SideOk d B.blocks B.buf := by
  refine ⟨List.mem_cons_self, h.2.1, fun t ht => ?_⟩
  obtain ⟨p, hc, hf⟩ := h.2.2 t ht
  have he : B.coeffs t = (p, wd t) := hdr_unique (hB t ht).1 ⟨hf.1, by rw [off_off']; exact hf.2.1⟩
  have h0 := hpos _ hc.1
  refine ⟨p, ⟨ftB_mem ht (List.mem_append_left _ ?_), hc.2⟩, hf⟩
  rw [he, vb, ite_eq_right (by dsimp only at h0 ⊢; omega)]
  exact List.mem_singleton_self _

/-- The blocks but the forms' block of side `s` and the two buffers of its form `t`. -/
def restL (Fs : Nat → FormBufs) (pts : Nat → BitVec 64) (cs : List ColumnClaim) (s t : Nat) : List (BitVec 64 × Nat) :=
  ((List.range 6).erase t).flatMap (ftB (Fs s)) ++ (((List.range 3).erase s).flatMap (fun l => (Fs l).blocks) ++ pointBlocks pts cs)

/-- **The exact blocks, the changed form's first**: the forms `Fs'` are `Fs` but for the products' buffer of form `t` of side `s`. -/
theorem formBlocks_split {Fs Fs' : Nat → FormBufs} {pts : Nat → BitVec 64} {cs : List ColumnClaim} {s t : Nat} (hs : s < 3) (ht : t < 6) (h1 : ∀ l, l ≠ s → Fs' l = Fs l) (h2 : (Fs' s).buf = (Fs s).buf) (h3 : (Fs' s).coeffs = (Fs s).coeffs)
    (h4 : ∀ t', t' ≠ t → (Fs' s).prods t' = (Fs s).prods t') : (formBlocks Fs' 3 ++ pointBlocks pts cs).Perm (((Fs s).buf, 432) :: (vb 24 ((Fs s).coeffs t) ++ (vb 40 ((Fs' s).prods t) ++ restL Fs pts cs s t))) := by
  have e1 : ((List.range 3).erase s).flatMap (fun l => (Fs' l).blocks) = ((List.range 3).erase s).flatMap (fun l => (Fs l).blocks) :=
    List.flatMap_congr fun l hl => by rw [h1 l ((List.nodup_range.mem_erase_iff.mp hl).1)]
  have e2 : ((List.range 6).erase t).flatMap (ftB (Fs' s)) = ((List.range 6).erase t).flatMap (ftB (Fs s)) :=
    List.flatMap_congr fun l hl => by rw [ftB, ftB, h3, h4 l ((List.nodup_range.mem_erase_iff.mp hl).1)]
  have p1 : (formBlocks Fs' 3).Perm ((Fs' s).blocks ++ ((List.range 3).erase s).flatMap (fun l => (Fs' l).blocks)) :=
    (List.perm_cons_erase (List.mem_range.mpr hs)).flatMap_right _
  have p2 : ((List.range 6).flatMap (ftB (Fs' s))).Perm (ftB (Fs' s) t ++ ((List.range 6).erase t).flatMap (ftB (Fs' s))) :=
    (List.perm_cons_erase (List.mem_range.mpr ht)).flatMap_right _
  have p3 : (Fs' s).blocks.Perm (((Fs s).buf, 432) :: (ftB (Fs' s) t ++ ((List.range 6).erase t).flatMap (ftB (Fs s)))) := by
    rw [← e2, ← h2]
    exact p2.cons _
  rw [e1] at p1
  have := (p1.trans (p3.append_right _)).append_right (pointBlocks pts cs)
  refine this.trans (List.Perm.of_eq ?_)
  simp only [ftB, h3, restL, List.cons_append, List.append_assoc]

section
variable {d d' : DataMem} {L : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} {cs : List ColumnClaim} {s t : Nat}

/-- **One form changes**: `L` split at form `t` of side `s`, `c` its coefficients' buffer and `pr` its products'; `R` the rest. In a memory that agrees on the claims' buffer, `R` and the side's other forms' headers, the
form's own headers again `c` and some `pr'`, the other facts hold with the products' buffer `pr'`. -/
theorem form_change (hnw : ∀ x ∈ claimsW g ++ L, NoWrap x.1 x.2) (hpos : ∀ x ∈ L, 0 < x.2) (hs : s < 3) (ht : t < 6) (hE : Exact d L g cs) (hcl : ClaimsInP d (claimsW g ++ L) L g cs) : ∃ c pr R,
    L.Perm ((g (78 + s), 432) :: (vb 24 c ++ (vb 40 pr ++ R))) ∧ HdrAt d (off (g (78 + s)) (72 * t)) c ∧ HdrAt d (off (g (78 + s)) (72 * t + 24)) pr ∧
    ∀ (d' : DataMem) (g' : Nat → BitVec 64) (pr' : BitVec 64 × Nat) (L' : List (BitVec 64 × Nat)), (∀ q, InBlk (claimsW g ++ R) q → d'.get? q = d.get? q) →
      (∀ i < 432, ¬(72 * t ≤ i ∧ i < 72 * t + 72) → d'.get? (g (78 + s) + BitVec.ofNat 64 i) = d.get? (g (78 + s) + BitVec.ofNat 64 i)) →
      HdrAt d' (off (g (78 + s)) (72 * t)) c → HdrAt d' (off (g (78 + s)) (72 * t + 24)) pr' → (∀ j < 81, 34 ≤ j → g' j = g j) →
      L'.Perm ((g (78 + s), 432) :: (vb 24 c ++ (vb 40 pr' ++ R))) →
      Exact d' L' g' cs ∧ ClaimsInP d' (claimsW g' ++ L') L' g' cs ∧
      (∀ l < 3, l ≠ s → ∀ fs, FormsIn d L (g (78 + l)) fs → FormsIn d' L' (g' (78 + l)) fs) ∧ (∀ l < 3, l ≠ s → SideOk d L (g (78 + l)) → SideOk d' L' (g' (78 + l))) ∧
      ∀ fs F, FormsIn d L (g (78 + s)) fs → (∀ h : t < fs.size, FormIn d' (vb 24 c ++ vb 40 pr') (off (g (78 + s)) (72 * t)) (F fs[t])) → FormsIn d' L' (g' (78 + s)) (fs.modify t F) := by
  obtain ⟨Fs, pts, hL, hF, hP, hAl⟩ := hE
  have hhdr : ∀ l < 3, SideHdr d (Fs l) := fun l hl t' ht' => by rw [(hF l hl).1]; exact (hF l hl).2 t' ht'
  have hp0 := formBlocks_split (Fs' := Fs) (pts := pts) (cs := cs) hs ht (fun _ _ => rfl) rfl rfl fun _ _ => rfl
  rw [(hF s hs).1] at hp0
  refine ⟨(Fs s).coeffs t, (Fs s).prods t, restL Fs pts cs s t, hL.trans hp0, ((hF s hs).2 t ht).1, ((hF s hs).2 t ht).2, fun d' g' pr' L' hag hag1 hc hpr hg hL' => ?_⟩
  have hLmem : ∀ {x}, x ∈ restL Fs pts cs s t → x ∈ L := fun hx => (hL.trans hp0).mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hx)))
  have hR' : ∀ {x}, x ∈ restL Fs pts cs s t → x ∈ L' := fun hx => hL'.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hx)))
  have hbufL : (g (78 + s), 432) ∈ L := (hL.trans hp0).mem_iff.mpr List.mem_cons_self
  have hbw := hnw _ (List.mem_append_right _ hbufL)
  unfold NoWrap at hbw
  dsimp only at hbw
  have hpb : ∀ {x}, x ∈ pointBlocks pts cs → x ∈ restL Fs pts cs s t := fun hx => List.mem_append_right _ (List.mem_append_right _ hx)
  have hside : ∀ l < 3, l ≠ s → ∀ {x}, x ∈ (Fs l).blocks → x ∈ restL Fs pts cs s t := fun l hl hls x hx =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, List.nodup_range.mem_erase_iff.mpr ⟨hls, List.mem_range.mpr hl⟩, hx⟩))
  have hform : ∀ t' < 6, t' ≠ t → ∀ {x}, x ∈ ftB (Fs s) t' → x ∈ restL Fs pts cs s t := fun t' ht' hne x hx =>
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨t', List.nodup_range.mem_erase_iff.mpr ⟨hne, List.mem_range.mpr ht'⟩, hx⟩)
  have hnR : ∀ x ∈ restL Fs pts cs s t, NoWrap x.1 x.2 := fun x hx => hnw x (List.mem_append_right _ (hLmem hx))
  have hagR : ∀ q, InBlk (restL Fs pts cs s t) q → d'.get? q = d.get? q := fun q hq => hag q hq.right
  have hCW : ∀ x ∈ claimsW g ++ pointBlocks pts cs, x ∈ claimsW g ++ restL Fs pts cs s t := fun x hx => (List.mem_append.mp hx).elim (List.mem_append_left _) fun hx => List.mem_append_right _ (hpb hx)
  have hnC : ∀ x ∈ claimsW g ++ pointBlocks pts cs, NoWrap x.1 x.2 := fun x hx => hnw x ((List.mem_append.mp hx).elim (List.mem_append_left _) fun hx => List.mem_append_right _ (hLmem (hpb hx)))
  have hagC : ∀ q, InBlk (claimsW g ++ pointBlocks pts cs) q → d'.get? q = d.get? q := fun q hq => hag q (InBlk.mono hCW hq)
  -- the side's other forms: their headers, their buffers
  have h72 : ∀ t' < 6, t' ≠ t → (∀ x ∈ (off (g (78 + s)) (72 * t'), 72) :: ftB (Fs s) t', NoWrap x.1 x.2) ∧ ∀ q, InBlk ((off (g (78 + s)) (72 * t'), 72) :: ftB (Fs s) t') q → d'.get? q = d.get? q := fun t' ht' hne => by
    have e : (off (g (78 + s)) (72 * t')).toNat = (g (78 + s)).toNat + 72 * t' := toNat_off (by omega)
    refine ⟨fun x hx => ?_, fun q ⟨x, hx, h1, h2⟩ => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · unfold NoWrap; dsimp only; omega
      · exact hnR x (hform t' ht' hne hx)
    · rcases List.mem_cons.mp hx with rfl | hx
      · dsimp only at h1 h2
        obtain ⟨i, hi, rfl⟩ := addr_of_range (a := q) (b := g (78 + s)) (n := 432) (by omega) (by omega)
        rw [show (g (78 + s) + BitVec.ofNat 64 i).toNat = _ from toNat_off (a := g (78 + s)) (k := i) (by omega)] at h1 h2
        exact hag1 i hi (by omega)
      · exact hagR q ⟨x, hform t' ht' hne hx, h1, h2⟩
  have hgs : ∀ l < 3, g' (78 + l) = g (78 + l) := fun l hl => hg _ (by omega) (by omega)
  have hClaims : ClaimsInP d (claimsW g ++ pointBlocks pts cs) (pointBlocks pts cs) g cs := by
    obtain ⟨h36, h34, -, hc, h8⟩ := hcl
    refine ⟨h36, h34, ?_, fun i hi => ?_, h8⟩
    · by_cases h0 : g 34 = 0
      · exact .inl (by have : cs.length ≤ 0 := by simpa [h0] using h34
                       omega)
      · exact .inr ⟨(g 35, 56 * (g 34).toNat), List.mem_append_left _ (by unfold claimsW; rw [ite_eq_right h0]; exact List.mem_singleton_self _), le_rfl, by dsimp only; omega⟩
    · obtain ⟨⟨q, hv, -⟩, hr⟩ := hc i hi
      obtain ⟨rfl, hn⟩ := vec_hdr hv.1 (hP i hi)
      have e : cs.getD i default = cs[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      rw [e] at hn
      refine ⟨⟨_, hv, (vb_in (c := (pts i, cs[i].point.length)) hn).mono fun x hx => List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by rw [e]; exact hx⟩⟩, hr⟩
  refine ⟨?_, ?_, fun l hl hls fs hf => ?_, fun l hl hls hf => ?_, fun fs F hf hnew => ?_⟩
  · -- the blocks are exact
    refine ⟨fun l => if l = s then { Fs s with prods := fun t' => if t' = t then pr' else (Fs s).prods t' } else Fs l, pts, ?_, fun l hl => ?_, fun i hi => ?_, fun l hl => by rw [hg (78 + l) (by omega) (by omega)]; exact hAl.1 l hl, by rw [hg 35 (by decide) (by decide)]; exact hAl.2⟩
    · have := formBlocks_split (Fs := Fs) (Fs' := fun l => if l = s then { Fs s with prods := fun t' => if t' = t then pr' else (Fs s).prods t' } else Fs l) (pts := pts) (cs := cs) hs ht
        (fun l hl => by simp [hl]) (by simp) (by simp) fun t' ht' => by simp [ht']
      refine hL'.trans (.symm (this.trans (List.Perm.of_eq ?_)))
      simp [(hF s hs).1]
    · rw [hgs l hl]
      by_cases hls : l = s
      · subst hls
        simp only [ite_true]
        refine ⟨(hF l hl).1, fun t' ht' => ?_⟩
        by_cases htt : t' = t
        · subst htt; simp only [ite_true]; exact ⟨hc, hpr⟩
        · obtain ⟨hn2, ha2⟩ := h72 t' ht' htt
          have hB : InBlks ((off (g (78 + l)) (72 * t'), 72) :: ftB (Fs l) t') (off (g (78 + l)) (72 * t')) 72 := .inr ⟨_, List.mem_cons_self, le_rfl, le_rfl⟩
          have h1 := ((hF l hl).2 t' ht').1
          have h2 := ((hF l hl).2 t' ht').2
          simp only [htt, ite_false]
          refine ⟨by have := HdrAt.keep hn2 ha2 hB (o := 0) (by decide) (b := (Fs l).coeffs t') (by rw [off_off']; exact h1)
                     rwa [off_off'] at this, ?_⟩
          have := HdrAt.keep hn2 ha2 hB (o := 24) (by decide) (b := (Fs l).prods t') (by rw [off_off']; exact h2)
          rwa [off_off'] at this
      · simp only [hls, ite_false]
        refine ⟨(hF l hl).1, fun t' ht' => ?_⟩
        have hB : InBlks (restL Fs pts cs s t) (g (78 + l)) 432 := .inr ⟨(g (78 + l), 432), hside l hl hls (by rw [← (hF l hl).1]; exact List.mem_cons_self), le_rfl, le_rfl⟩
        exact ⟨((hF l hl).2 t' ht').1.keep hnR hagR hB (by omega), ((hF l hl).2 t' ht').2.keep hnR hagR hB (by omega)⟩
    · rw [hg 35 (by decide) (by decide)]
      exact (hP i hi).keep hnC hagC hClaims.2.2.1 (by omega)
  · have := hClaims.keep hnC hagC fun x hx => List.mem_append_right _ hx
    rw [claimsW_ghosts (hg 34 (by decide) (by decide)) (hg 35 (by decide) (by decide))]
    exact (this.ghosts (hg 34 (by decide) (by decide)) (hg 35 (by decide) (by decide)) (hg 36 (by decide) (by decide))).mono
      (fun x hx => (List.mem_append.mp hx).elim (List.mem_append_left _) fun hx => List.mem_append_right _ (hR' (hpb hx))) fun x hx => hR' (hpb hx)
  · rw [hgs l hl, ← (hF l hl).1]
    rw [← (hF l hl).1] at hf
    exact ((hf.fix (hhdr l hl)).keep (fun x hx => hnR x (hside l hl hls hx)) fun q hq => hagR q (InBlk.mono (fun x hx => hside l hl hls hx) hq)).mono fun x hx => hR' (hside l hl hls hx)
  · rw [hgs l hl, ← (hF l hl).1]
    rw [← (hF l hl).1] at hf
    exact SideOk.mono (fun x hx => hR' (hside l hl hls hx)) (SideOk.keep (fun x hx => hnR x (hside l hl hls hx)) (fun q hq => hagR q (InBlk.mono (fun x hx => hside l hl hls hx) hq)) (SideOk.fix hpos hf (hhdr l hl)))
  · rw [hgs s hs]
    refine ⟨hL'.mem_iff.mpr List.mem_cons_self, by rw [Array.size_modify]; exact hf.2.1, fun t' ht' => ?_⟩
    rw [Array.size_modify] at ht'
    have ht6 : t' < 6 := by have := hf.2.1; omega
    rw [Array.getElem_modify]
    split
    · rename_i he
      subst he
      exact (hnew ht').mono fun x hx => hL'.mem_iff.mpr (List.mem_cons_of_mem _ (by rw [← List.append_assoc]; exact List.mem_append_left _ hx))
    · rename_i hne
      obtain ⟨hn2, ha2⟩ := h72 t' ht6 (Ne.symm hne)
      obtain ⟨h1, h2⟩ := (hF s hs).2 t' ht6
      have h3 : FormIn d ((off (g (78 + s)) (72 * t'), 72) :: ftB (Fs s) t') (off (g (78 + s)) (72 * t')) fs[t'] := ((hf.2.2 t' ht').fix h1 (by rw [off_off']; exact h2)).mono fun x hx => List.mem_cons_of_mem _ hx
      have h4 := FormIn.stay hn2 ha2 (.inr ⟨_, List.mem_cons_self, le_rfl, le_rfl⟩) h3
      have h5 : FormIn d' (ftB (Fs s) t') (off (g (78 + s)) (72 * t')) fs[t'] := h4.fix (by
          have := HdrAt.keep hn2 ha2 (.inr ⟨_, List.mem_cons_self, le_rfl, le_rfl⟩) (p := off (g (78 + s)) (72 * t')) (n := 72) (o := 0) (by decide) (b := (Fs s).coeffs t') (by rw [off_off']; exact h1)
          rwa [off_off'] at this) (HdrAt.keep hn2 ha2 (.inr ⟨_, List.mem_cons_self, le_rfl, le_rfl⟩) (p := off (g (78 + s)) (72 * t')) (n := 72) (o := 24) (by decide) (by rw [off_off']; exact h2))
      exact h5.mono fun x hx => hR' (hform t' ht6 (Ne.symm hne) hx)

end

end

end ProverAsm.Bus.X64.Balance.Decompose
