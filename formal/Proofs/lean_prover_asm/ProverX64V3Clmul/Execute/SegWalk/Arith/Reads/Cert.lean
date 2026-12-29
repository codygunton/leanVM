module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Leaf
public import ProverX64V3Clmul.Execute.SegWalk.Ranges

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `reads` under a run: the cuts' regions

Each cut is within the bytes of the run `ρ`: the frame, the segment and the lookup (`cut0`); the page table's slot (`cut_slot`), the own cell (`cut_own`), the
overlay cell (`cut_over`), the pending count's slot (`cut_push`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.ReadK (afterOver)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-- `read c`'s `over` keeps the ranges. -/
theorem afterOver_ranges (s : SegMem GPow) (c : Nat) : SegMem.SameRanges s (afterOver s c) := by
  have h := (SegMem.ensure_ranges s c).trans (SegMem.over_ranges (s.ensure c) c)
  unfold afterOver
  dsimp only
  split
  · exact h.trans (SegMem.abandon_ranges _)
  · exact h

variable [Host] {ρ : RunCfg} {k : Nat} {r : RC}

namespace RC

omit [Host] in
theorem s2_ranges : SegMem.SameRanges r.s r.s2 := SegMem.read_ranges r.s r.aa

/-- **A cut of the piece is within the run's bytes**: region `3 + j` is `more[j]`, which the run may read, and write unless the cut reads it only. -/
theorem Hyp.cut (H : r.Hyp ρ k) {A : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k A Q g st)
    {more : List (Nat × Nat)} (hrs : A.rs = rsFS ++ more) (h2 : 2 ∈ A.ro)
    (hm : ∀ j q, more[j]? = some q → ∀ i < q.2, ρ.Rd st.data.dmem (g q.1 + BitVec.ofNat 64 i) ∧ (3 + j ∉ A.ro → ρ.Wr st.data.dmem (g q.1 + BitVec.ofNat 64 i))) :
    A.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g := by
  intro j b n hb i hi
  have hb' : (A.envAt 0 g r.m).regions[j]? = some (b, n) := hb
  rw [regions_gh hrs hA.p.1] at hb'
  match j with
  | 0 =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb'
    have := H.ok.stk st.data.dmem _ (H.hin.frame _ (inRange_at _ hi))
    exact ⟨this.1, fun _ ↦ this.2⟩
  | 1 =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb'
    have := H.hin.seg st.data.dmem _ (inRange_at _ hi)
    exact ⟨this.1, fun _ ↦ this.2⟩
  | 2 =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb'
    exact ⟨H.hin.pools _ _ ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ lk_mem), inRange_at _ hi⟩, fun h ↦ absurd h2 h⟩
  | j + 3 =>
    obtain ⟨q, hq, he⟩ : ∃ q, more[j]? = some q ∧ (g q.1, q.2) = (b, n) := by simpa using hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [Nat.add_comm j 3]
    exact hm j q hq i hi

section

variable {A : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- The frame, the segment and the lookup. -/
theorem Hyp.cut0 (H : r.Hyp ρ k) (hA : r.At k A Q g st) (hrs : A.rs = rsFS ++ []) (h2 : 2 ∈ A.ro := by decide) :
    A.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g := H.cut hA hrs h2 fun _ _ h ↦ by simp at h

/-- One more region, which the run may write. -/
theorem Hyp.cut_one (H : r.Hyp ρ k) (hA : r.At k A Q g st) {j n : Nat} (hrs : A.rs = rsFS ++ [(j, n)]) (h2 : 2 ∈ A.ro) (hm : Has ρ st.data.dmem (g j) n) :
    A.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g := H.cut hA hrs h2 fun i q hq ↦ by
  match i with
  | 0 =>
    obtain rfl : (j, n) = q := by simpa using hq
    exact fun i hi ↦ (hm i hi).imp_right fun h _ ↦ h
  | i + 1 => simp at hq

/-- The page table's slot of an own cell. -/
theorem Hyp.slot_rd (H : r.Hyp ρ k) {t : SegMem GPow} {c u : Nat} {d : MachineData} (hP : r.QP t c u g d) (e : DataMem) : ∀ i < 8, ρ.Rd e (g 60 + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, hn, -, -, -, h60⟩ := hP
  intro i hi
  rw [h60, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact H.hin.pgt _ _ (inRange_at _ (by show _ < 8 * r.c.n; omega))

theorem Hyp.cut_slot (H : r.Hyp ρ k) (hA : r.At k A Q g st) (hrs : A.rs = rsFS ++ [(60, 8)]) {t : SegMem GPow} {c u : Nat} (hP : r.QP t c u g st.data)
    (h2 : 2 ∈ A.ro := by decide) (h3 : 3 ∈ A.ro := by decide) : A.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g := H.cut hA hrs h2 fun i q hq ↦ by
  match i with
  | 0 =>
    obtain rfl : (60, 8) = q := by simpa using hq
    exact fun i hi ↦ ⟨H.slot_rd hP _ i hi, fun h ↦ absurd h3 h⟩
  | i + 1 => simp at hq

/-- The slot and the own cell. -/
theorem Hyp.cut_own (H : r.Hyp ρ k) (hA : r.At k A Q g st) (hrs : A.rs = rsFS ++ [(60, 8), (63, 32)]) {t : SegMem GPow} {c u : Nat} (hP : r.QCo t c u g st.data)
    (h2 : 2 ∈ A.ro := by decide) (h3 : 3 ∈ A.ro := by decide) : A.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g := H.cut hA hrs h2 fun i q hq ↦ by
  match i with
  | 0 =>
    obtain rfl : (60, 8) = q := by simpa using hq
    exact fun i hi ↦ ⟨H.slot_rd hP.1 _ i hi, fun h ↦ absurd h3 h⟩
  | 1 =>
    obtain rfl : (63, 32) = q := by simpa using hq
    obtain ⟨⟨⟨hown, -⟩, ho, hn, -⟩, h63⟩ := hP
    have ho' : r.s.own c = true := by
      have e : t.seg.own = r.s.seg.own := hown
      unfold SegMem.own at ho ⊢
      rwa [← e]
    intro i hi
    have := H.hin.has_cell (by show c < pageCells * r.c.n; rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul (by decide)).1 hn) ho' st.data.dmem i hi
    dsimp only
    rw [h63]
    exact this.imp_right fun h _ ↦ h
  | i + 2 => simp at hq

/-- **A block of the tables at a cut is the run's.** -/
theorem Hyp.has_block (H : r.Hyp ρ k) {sc : SegMem GPow} {σc : RtState} {hc : SegHdrs} {tbc : Option GPowHdr} {d : MachineData}
    (hs : SegStep r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb r.W σc hc sc tbc r.m d) {b : Region} (hb : b ∈ hc.blocks) :
    Has ρ d.dmem b.1 b.2 := H.hin.has_block H.ok hs.frame.2.1 hs.frame.2.2.1 hs.held hs.g hb

/-- The overlay cell. -/
theorem Hyp.cut_over (H : r.Hyp ρ k) (hA : r.At k A Q g st) (hrs : A.rs = rsFS ++ [(63, 32)]) {sc : SegMem GPow} {X : SegHdrs → Prop} (hS : r.Seg sc X st.data) {c : Nat}
    (hO : ∀ h, X h → OverAt h c (g 63)) (h2 : 2 ∈ A.ro := by decide) : A.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g := by
  refine H.cut_one hA hrs h2 ?_
  obtain ⟨-, σc, hc, tbc, hs, hX⟩ := hS
  obtain ⟨i, hi, hf, -, hx⟩ := hO _ hX
  obtain ⟨ob, L, o, hqB, -, -, hoL, hoff⟩ := hs.held.overBucket hi hf
  rw [hx, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hoff]
  exact (H.has_block hs hqB).sub (by dsimp only; omega)

/-- The pending count's slot. -/
theorem Hyp.cut_push (H : r.Hyp ρ k) (hA : r.At k A Q g st) (hrs : A.rs = rsFS ++ [(61, 8)]) {t : SegMem GPow}
    (hS : r.Seg t (fun h ↦ PushF t false g h ∧ g 49 = h.x.pending.ptr ∧ g 61 = h.x.pending.ptr + BitVec.ofNat 64 (8 * t.seg.pending.size)) st.data)
    (h2 : 2 ∈ A.ro := by decide) : A.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g := by
  refine H.cut_one hA hrs h2 ?_
  obtain ⟨-, σc, hc, tbc, hs, ⟨hfull, -⟩, -, h61⟩ := hS
  have hle : t.seg.pending.size ≤ hc.x.pending.cap.toNat := hs.held.full.seg.pending.2.2.2
  have hlt : t.seg.pending.size < hc.x.pending.cap.toNat := Nat.lt_of_le_of_ne hle fun h ↦ by
    have := hfull.2 h
    cases this
  have hcap : hc.x.pending.cap ≠ 0 := fun e ↦ by rw [e] at hlt; simp at hlt
  have hb := SegVec.blocks_split .pending hc
  rw [show (SegVec.pending.hdr hc.x).block SegVec.pending.size = [(hc.x.pending.ptr, 8 * hc.x.pending.cap.toNat)] by
    simp only [SegVec.hdr, SegVec.size, VecHdr.block, hcap, ↓reduceIte]] at hb
  rw [h61]
  exact (H.has_block hs (b := (hc.x.pending.ptr, 8 * hc.x.pending.cap.toNat)) (by rw [hb]; simp)).sub (by dsimp only; omega)

end

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads
