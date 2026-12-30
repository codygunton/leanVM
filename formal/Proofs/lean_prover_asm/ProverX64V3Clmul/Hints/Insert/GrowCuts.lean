module

public import ProverX64V3Clmul.Hints.Insert.GrowMal

/-!
# `Index::insert`'s growth: the cuts' regions (x86-64)

The growth's cuts have the regions `base5` (the frame, the `Index`, the GOT slots of `malloc`,
`calloc` and `free`), and some a sixth: a window into a block the function owns. `base5_ghosts`:
the regions' bases. `base5_apart`: a byte of a tracked block is no byte of the five. `win_fresh`:
a window into a tracked block as a cut's new region (`Fresh2`).
-/

namespace ProverX64V3Clmul.Hints.Insert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Hints
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.KeccakGkr LeanVM.Parameters
open ProverX64V3Clmul.Execute.IndexInsert

public section

variable [Host] {C : RunCfg} {rt : Runtime} {S : Nat} {σ : RtState} {hc : IndexHdr} {t : Index}
  {m0 : MachineData} {k : Nat} {Q : RtState → Prop} {bs : List Region}

/-- The bases of `base5`'s regions at a cut with `labs`. -/
structure B5 (m0 : MachineData) (g : Nat → BitVec 64) : Prop where
  f : g 17 = rspOf m0 - 80#64
  a : g Reg64.rdi.idx = aOf m0
  m : g 18 = gotAddr "malloc"
  c : g 19 = gotAddr "calloc"
  r : g 20 = gotAddr "free"

theorem base5_ghosts {rel : Option (BitVec 64 → Prop)} {c : Cut2} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 Out H c P g st rel) (hrs : c.rs.take 5 = base5) (hl : c.S.labels = labs) :
    B5 m0 g := by
  have hb : ∀ r < 5, (c.envAt k g st.data).base r = g (base5[r]!).1 := fun r hr ↦ by
    show (((c.regions g)[r]?).map (·.1)).getD 0 = _
    rw [Cut.regions_get, ← List.getElem?_take_of_lt hr, hrs]
    interval_cases r <;> rfl
  have hlab : ∀ l r, labs.lookup l = some r → (c.envAt k g st.data).base r =
      (Kraken.Labels.label! l).toBitVec := fun l r h ↦ hA.m.labels l r (by rw [hl]; exact h)
  refine ⟨?_, hA.fixed.regs .rdi, ?_, ?_, ?_⟩
  · rw [← hA.fixed.base, BitVec.add_sub_cancel]
  · exact (hb 2 (by decide)).symm.trans (hlab _ 2 rfl)
  · exact (hb 3 (by decide)).symm.trans (hlab _ 3 rfl)
  · exact (hb 4 (by decide)).symm.trans (hlab _ 4 rfl)

/-- `base5`'s regions at a cut. -/
theorem base5_regions {c : Cut2} {g : Nat → BitVec 64} {d : MachineData} (hrs : c.rs.take 5 = base5)
    (hB : B5 m0 g) {r : Nat} (hr : r < 5) {b : BitVec 64} {n : Nat}
    (h : (c.envAt k g d).regions[r]? = some (b, n)) :
    (r = 0 ∧ b = rspOf m0 - 80#64 ∧ n = 88) ∨ (r = 1 ∧ b = aOf m0 ∧ n = 56) ∨
      (2 ≤ r ∧ n = 8 ∧ ∃ l ∈ syms, b = gotAddr l) := by
  have h' : ((c.rs.take 5)[r]?).map (fun p ↦ (g p.1, p.2)) = some (b, n) := by
    rw [List.getElem?_take_of_lt hr, ← Cut.regions_get]; exact h
  rw [hrs] at h'
  interval_cases r <;> simp [base5, gotRs] at h'
  · exact .inl ⟨rfl, by rw [← h'.1, hB.f], h'.2.symm⟩
  · exact .inr (.inl ⟨rfl, by rw [← h'.1, hB.a], h'.2.symm⟩)
  · exact .inr (.inr ⟨by decide, h'.2.symm, "malloc", by simp [syms], by rw [← h'.1, hB.m]⟩)
  · exact .inr (.inr ⟨by decide, h'.2.symm, "calloc", by simp [syms], by rw [← h'.1, hB.c]⟩)
  · exact .inr (.inr ⟨by decide, h'.2.symm, "free", by simp [syms], by rw [← h'.1, hB.r]⟩)

/-- **A growth cut's regions are the run's**: the frame, the `Index`, the GOT slots (read only), and a window (region `5`)
whose bytes are. -/
theorem cut_in (hC : C.OkW) (hac : InsIn C S m0) (hpre : BasePre rt S σ hc t m0) {c : Cut2} {g : Nat → BitVec 64} {d : DataMem}
    (hrs : c.rs.take 5 = base5) (hlen : c.rs.length ≤ 6) (hro : ∀ r, 2 ≤ r → r < 5 → r ∈ c.ro) (hB : B5 m0 g)
    (h5 : ∀ b n, (c.regions g)[5]? = some (b, n) → ∀ i < n, C.Rd d (b + BitVec.ofNat 64 i) ∧ C.Wr d (b + BitVec.ofNat 64 i)) :
    c.In (C.Rd d) (C.Wr d) g := by
  intro r b n hb i hi
  by_cases hr : r < 5
  · rcases base5_regions (k := 0) (d := m0) hrs hB hr hb with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨h2, rfl, l, hl, rfl⟩
    · exact (hac.frame hC hpre.1.1.1 hpre.1.1.2.1 hi d).imp_right fun h _ ↦ h
    · exact (hac.idx _ (inRange_off0 hi) d).imp_right fun h _ ↦ h
    · exact ⟨hC.got d l (syms_rt hl) (fun h ↦ by subst h; exact absurd hl (by decide)) _ (inRange_off0 hi),
        fun h ↦ absurd (hro r h2 hr) h⟩
  · have := regions_lt (B := c.toCut) hb
    obtain rfl : r = 5 := by omega
    exact (h5 b n hb i hi).imp_right fun h _ ↦ h

/-- **The run may read and write the tracked blocks.** -/
theorem GC.blk_rw (hC : C.OkW) {d : MachineData} (gc : GC C.rt S σ hc t m0 Q bs d) {q : BitVec 64} (hq : InRegions bs q) :
    C.Rd d.dmem q ∧ C.Wr d.dmem q := by
  obtain ⟨σc, -, hF, hbl, -⟩ := gc.run
  obtain ⟨b, hb, hqb⟩ := hq
  exact hC.live_rw hF.2.1 hF.2.2.1 (hbl b hb).1 hqb

/-- The ranges of a walk's writes the growth allows: the frame's first `80` bytes, the `Index`, a
window (region `5`) of `w` bytes. -/
@[expose] def limOk (w : Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ 80)) || (q.1 == 1 && decide (q.2.2 ≤ 56)) ||
    (q.1 == 5 && decide (q.2.2 ≤ w))

/-- **A walk's write in the growth**: in the function's stack, the `Index` or a tracked block, never
in the old slots. -/
theorem lim_mine {c : Cut2} {g : Nat → BitVec 64} {d : MachineData} (hrs : c.rs.take 5 = base5)
    (hB : B5 m0 g) (G : Geo (rspOf m0).toNat S (aOf m0).toNat hc.slots.toNat hc.tags.toNat t.slots.size)
    {w : Nat}
    (h5 : ∀ b n, (c.envAt k g d).regions[5]? = some (b, n) → ∀ q, InRange b w q →
      InRegions bs q ∧ ¬ InRange hc.slots (16 * t.slots.size) q)
    {lim : List (Nat × Nat × Nat)} (hl : limOk w lim = true) {q : BitVec 64}
    (hq : InLim (c.envAt k g d) lim q) :
    (WrI S m0 q ∨ InRange (aOf m0) indexBytes q ∨ InRegions bs q) ∧
      ¬ InRange hc.slots (16 * t.slots.size) q := by
  obtain ⟨pr, hpr, b, sz, hb, hlo, hhi⟩ := hq
  have hpc := List.all_eq_true.mp hl pr hpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpc
  have hIF : insertFrame = 80 := rfl
  have := G.rs; have := G.r8; have := G.a; have := G.sl
  have hst : (rspOf m0 - BitVec.ofNat 64 (S + insertFrame)).toNat =
      (rspOf m0).toNat - (S + insertFrame) := toNat_sub_of_le (by omega)
  have hsl : ¬ InRange hc.slots (16 * t.slots.size) q ↔
      ¬ (hc.slots.toNat ≤ q.toNat ∧ q.toNat < hc.slots.toNat + 16 * t.slots.size) :=
    not_congr (Runtime.inRange_iff G.sl)
  rcases hpc with (⟨h0, hh⟩ | ⟨h0, hh⟩) | ⟨h0, hh⟩
  · rw [h0] at hb
    rcases base5_regions hrs hB (by decide) hb with ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · have h80 : (rspOf m0 - 80#64).toNat = (rspOf m0).toNat - 80 := toNat_sub_of_le (by omega)
      rw [h80] at hlo hhi
      refine ⟨.inl ?_, hsl.mpr ?_⟩
      · show InRange _ _ q
        rw [Runtime.inRange_iff (by rw [hst]; omega), hst]; omega
      · have := G.sl_st; omega
    · omega
    · omega
  · rw [h0] at hb
    rcases base5_regions hrs hB (by decide) hb with ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩
    · omega
    · refine ⟨.inr (.inl ?_), hsl.mpr ?_⟩
      · show InRange _ 56 q
        rw [Runtime.inRange_iff G.a]; omega
      · have := G.a_sl; omega
    · omega
  · rw [h0] at hb
    have hin : InRange b w q := by
      unfold InRange
      rw [BitVec.toNat_sub]
      have := q.isLt; have := b.isLt
      have : (2 ^ 64 - b.toNat + q.toNat) % 2 ^ 64 = q.toNat - b.toNat := by
        rw [show 2 ^ 64 - b.toNat + q.toNat = (q.toNat - b.toNat) + 2 ^ 64 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨h1, h2⟩ := h5 b sz hb q hin
    exact ⟨.inr (.inr h1), h2⟩

/-- **The growth's context after a walk** whose writes `limOk` allows. -/
theorem GC.walk {rel : Option (BitVec 64 → Prop)} {c : Cut2} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 80 Out H c P g st rel) (gc : GC rt S σ hc t m0 Q bs st.data)
    (hrs : c.rs.take 5 = base5) (hB : B5 m0 g) {w : Nat}
    (h5 : ∀ b n, (c.envAt k g st.data).regions[5]? = some (b, n) → ∀ q, InRange b w q →
      InRegions bs q ∧ ¬ InRange hc.slots (16 * t.slots.size) q)
    {S' : SState} (hm : Match (c.envAt k g st.data) S' st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S' lim = true) (hl : limOk w lim = true) :
    GC rt S σ hc t m0 Q bs st'.data :=
  gc.step (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hw)
    (fun _ hq ↦ (lim_mine hrs hB gc.geo h5 hl hq).1) (fun _ hq ↦ (lim_mine hrs hB gc.geo h5 hl hq).2)
    (hm.df.trans gc.df) (holeKept_of_match hA.wf rfl hm)

omit [Host] in
/-- A byte of a range inside a tracked block. -/
theorem inRegions_of_win {blk : BitVec 64} {N o w : Nat} (hbk : (blk, N) ∈ bs)
    (hnw : blk.toNat + N ≤ 2 ^ 64) (how : o + w ≤ N) {q : BitVec 64}
    (hq : InRange (blk + BitVec.ofNat 64 o) w q) : InRegions bs q := by
  have hw : 0 < w := by unfold InRange at hq; omega
  refine ⟨_, hbk, ?_⟩
  show InRange blk N q
  rw [Runtime.inRange_iff (by rw [toNat_off (by omega)]; omega), toNat_off (by omega)] at hq
  rw [Runtime.inRange_iff hnw]; omega

/-- **A window into a tracked block as a cut's new region `5`**. -/
theorem win_fresh {B : Cut2} {g' : Nat → BitVec 64} {d' : MachineData}
    (hrs : B.rs.take 5 = base5) (hlen : B.rs.length = 6) (hborn : 5 ∈ B.born) (hB : B5 m0 g')
    (gc : GC rt S σ hc t m0 Q bs d') {blk : BitVec 64} {N o w : Nat} (hbk : (blk, N) ∈ bs)
    (hw : 0 < w) (how : o + w ≤ N)
    (h5 : (B.regions g')[5]? = some (blk + BitVec.ofNat 64 o, w)) :
    Fresh2 m0 d' (OutI S σ m0 (hc.blocks t.slots.size)) B g' 5 := by
  obtain ⟨σc, -, hF, hbl, -, -⟩ := gc.run
  obtain ⟨hlive, hmap, hnw0⟩ := hbl _ hbk
  have hnw : blk.toNat + N ≤ 2 ^ 64 := hnw0
  have G := gc.geo
  have hIF : insertFrame = 80 := rfl
  have := G.rs; have := G.r8; have := G.a
  have hw' := hw
  have hbo : (blk + BitVec.ofNat 64 o).toNat = blk.toNat + o := toNat_off (by omega)
  have hIB : indexBytes = 56 := rfl
  -- The block is apart from the entry's stack and the `Index`.
  obtain ⟨hdnw, hpw⟩ := gc.apart
  have hst : (rspOf m0 - BitVec.ofNat 64 (S + insertFrame)).toNat =
      (rspOf m0).toNat - (S + insertFrame) := toNat_sub_of_le (by omega)
  have hsA : Apart (stackRegion m0 (S + insertFrame)).1 (stackRegion m0 (S + insertFrame)).2 blk N :=
    (List.pairwise_cons.mp hpw).1 _ (List.mem_cons_of_mem _ hbk)
  have hiA : Apart (aOf m0) indexBytes blk N :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 _ hbk
  unfold Apart stackRegion at hsA
  unfold Apart at hiA
  rw [hst] at hsA
  have hmap' : Mapped d'.dmem blk N := hmap
  refine fresh2_new hlen hborn h5 (hmap'.shift how)
    (by unfold NoWrap; rw [hbo]; omega) (fun r2 b2 n2 hne h2 _ ↦ ?_) fun i hi ↦ ?_
  · have hr2 : r2 < 5 := by
      have := regions_lt (B := B.toCut) h2
      rw [hlen] at this; omega
    rcases base5_regions (k := 0) (d := d') hrs hB hr2 h2 with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
      ⟨-, rfl, l, hl, rfl⟩
    · have h80 : (rspOf m0 - 80#64).toNat = (rspOf m0).toNat - 80 := toNat_sub_of_le (by omega)
      unfold Apart
      rw [hbo, h80]; omega
    · unfold Apart
      rw [hbo]; omega
    · by_contra hc
      obtain ⟨q, ⟨h1, h2'⟩, h3, h4⟩ := common_of_not_apart (b2 := gotAddr l) (n2 := 8) hw
        (by decide) hc
      rw [hbo] at h1 h2'
      obtain ⟨j, hj, rfl⟩ := addr_of_range (n := 8) h3 h4
      exact hF.2.2.2.2.2.1.2.1 _ hlive l (syms_rt hl) j hj (by
        rw [Runtime.inRange_iff hnw]; omega)
  · have hq : InRegions bs (blk + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
      inRegions_of_win hbk hnw how (inRange_off0 hi)
    rcases gc.src _ hq with h | h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)
    · exact .inl (.inr (.inr h))

end

end ProverX64V3Clmul.Hints.Insert
