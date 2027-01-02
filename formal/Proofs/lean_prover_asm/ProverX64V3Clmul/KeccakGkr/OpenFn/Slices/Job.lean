module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Slices.Env
import ProverAsm.Heavy

/-!
# `open`'s dispatch of the slices as a job (x86-64)

- `SliceSees.jobIn`, `SliceSees.envOk`: the memory's conditions that `slices_claims` takes, from the head;
- `slice_job`: the dispatch is a site's job (`SiteJob`).
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.KeccakGkr.Stage (StepState)
open ProverX64V3Clmul.Mle.MleEval (bytesVal)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.RowsSums (workerId)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (TaskEnv JobIn slotOf lits rodMasks)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open ProverX64V3Clmul.KeccakGkr.SlotSlices (sliceCalls slotK slotW slices_claims slices_use)

set_option Elab.async false

@[expose] public section

/-- The dispatch's slots, and their claims' values. -/
abbrev sliceSl (c : OCall) (Q : TabPtrs) (sl : BitVec 64) (rs : List E) : Slots := slotK sl 64 (sliceEnv c Q rs).delta

/-- The slots' block. -/
abbrev sliceBf (c : OCall) (sl : BitVec 64) (q : BitVec 64) : Prop := InRange sl (128 * c.X.T) q

/-- The number of tasks. -/
abbrev sliceN (c : OCall) : Nat := (c.n >>> 8) * 64

end

public section

section
variable [Host] {k1 S : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {m : MachineData} {inP ptP sl : BitVec 64} {Q : TabPtrs} {x : StepState} {e : DataMem}

omit [Host] in
theorem slotOf_in {T w : Nat} (hw : w < T) {q : BitVec 64} (hq : InRange (slotOf sl w) 24 q) : InRange sl (128 * T) q := inRange_sub (o := 128 * w) hq (by omega)

/-- The tables are blocks of the run, and the slots are none of them. -/
theorem SliceHead.mem (he : OEntry c) (H : SliceHead c lines inP ptP Q x sp pf pv σ sl m) : (∀ b ∈ Q.blocks c, b ∈ (sl, 128 * c.X.T) :: tabsBl c inP ptP Q) ∧ (sl, 128 * c.X.T) ∉ Q.blocks c := by
  have R := H.body.run
  refine ⟨fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hb), fun hb ↦ ?_⟩
  exact apart_ne ((List.pairwise_cons.mp R.blApart).1 _ (List.mem_append_left _ hb)) (R.block_reg he (List.mem_cons_self ..)).1 rfl

namespace SliceSees

variable (he : OEntry c) (F : SliceFile c) (Z : SliceSees c lines inP ptP Q x sp pf pv σ sl m e)
include he Z

theorem rd {q : BitVec 64} (h : sliceRd c Q q) : e.get? q = m.dmem.get? q := Z.same q (h.site (Z.head.mem he).1)

omit he Z in
theorem siteIn {o n : Nat} (ho : okSite sliceK o n = true) {i : Nat} (hi : i < n) : sliceRd c Q (c.of o + BitVec.ofNat 64 i) := .inl ⟨o, n, ho, inRange_of_lt _ hi⟩

theorem word {o i v : Nat} (ho : okSite sliceK (o + i) 8 = true) (hw : FW c m (o + i) v) : WordAt e (c.of o + BitVec.ofNat 64 i) 8 v := by
  rw [of_add]
  exact WordAt.of_agree hw fun j hj ↦ Z.rd he (siteIn ho hj)

include F in
omit Z in
theorem imgIn {l : Label} {n : Nat} (h : (addrOf l, n) ∈ proveImageAll.fixed) {i : Nat} (hi : i < n) : sliceRd c Q (addrOf l + BitVec.ofNat 64 i) := .inr (.inr (.of_img he F.free ⟨_, h, inRange_of_lt _ hi⟩))

include F in
/-- **Words of a table of the linked file.** -/
theorem table {l : Label × List Nat} (h : proveImageAll.tables.any (tabHas l) = true) :
    (addrOf l.1, 8 * l.2.length) ∈ proveImageAll.fixed ∧ ∀ j < l.2.length, WordAt e (addrOf l.1 + BitVec.ofNat 64 (8 * j)) 8 (l.2.getD j 0) := by
  obtain ⟨t, ht, h⟩ := List.any_eq_true.mp h
  simp only [tabHas, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hf : (addrOf l.1, 8 * l.2.length) ∈ proveImageAll.fixed := by rw [← h1, ← h2]; exact table_fixed ht
  refine ⟨hf, fun j hj ↦ ?_⟩
  have hb := (Z.head.body.run.table he ht).1
  rw [h1] at hb
  have hl : ((t.2.drop (8 * j)).take 8).length = 8 := by rw [List.length_take, List.length_drop]; omega
  have : BytesAt e (addrOf l.1 + BitVec.ofNat 64 (8 * j)) ((t.2.drop (8 * j)).take 8) := fun i hi ↦ by
    have hi : i < 8 := hl ▸ hi
    rw [Prove.add_add_ofNat, Z.rd he (imgIn he F hf (show 8 * j + i < _ by omega)), hb (8 * j + i) (by omega)]
    simp
  have hw := word_of_bytes this
  rwa [hl, h3 j hj] at hw

include F in
/-- **The job's memory.** -/
theorem jobIn (hp : Placed ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1.code k1) (hS : 5376 + 8 + c.rt.budget ≤ S) :
    JobIn k1 (sliceCtx c Q sl S k1) c.X.tbs True (sliceK.job c.dc (sliceN c)) (fun q ↦ sliceRd c Q q ∨ sliceBf c sl q) e := by
  have H := Z.head
  have R := H.body.run
  have mm := H.mem he
  obtain ⟨-, -, nsl, -⟩ := R.block_reg he (List.mem_cons_self ..)
  have nsl : sl.toNat + 128 * c.X.T ≤ 2 ^ 64 := nsl
  have hlab : Kraken.label! sliceK.tramp = Host.addrOf (k1 + 0) := hp.label (j := 0) (by decide +kernel)
  have hn58 := point_lt he
  have hnk : c.n >>> 8 < 2 ^ 51 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_add]
    exact Nat.pow_lt_pow_right (by decide) hn58
  exact
    { data := by show c.l + BitVec.ofNat 64 640 = c.of 624; rw [of_eq]
      entry := hlab
      tasks := by show (c.n >>> 8) * 64 < 2 ^ 64; omega
      ids := trivial
      room := hS
      budget := Nat.le_refl _
      words := by
        intro p hp
        simp only [SlotSlices.Ctx.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Z.word he (o := 624) (i := 0) (by decide) H.env.1
        · exact Z.word he (o := 624) (i := 8) (by decide) H.env.2
        · exact Z.word he (o := 88) (i := 0) (by decide) H.view.1
        · exact Z.word he (o := 88) (i := 8) (by decide) H.view.2.1
        · exact Z.word he (o := 88) (i := 16) (by decide) H.view.2.2
        · exact Z.word he (o := 328) (i := 8) (by decide) H.clo.1
        · exact Z.word he (o := 328) (i := 16) (by decide) H.clo.2
        · exact Z.word he (o := 704) (i := 0) (by decide) H.caps.1
        · exact Z.word he (o := 816) (i := 0) (by decide) H.caps.2.1
        · exact Z.word he (o := 808) (i := 0) (by decide) H.tabs.slots
        · exact Z.word he (o := 616) (i := 0) (by decide) H.caps.2.2
      obj := by
        intro r hr
        have key : ∀ {o n : Nat}, okSite sliceK o n = true → 0 < n → NoWrap (c.of o) n ∧ ∀ i < n, sliceRd c Q (c.of o + BitVec.ofNat 64 i) := fun h h0 ↦
          ⟨of_noWrap he (by simp only [okSite, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1) h0, fun i hi ↦ siteIn h hi⟩
        simp only [SlotSlices.Ctx.objs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact key (o := 624) (n := 16) (by decide) (by decide)
        · exact key (o := 88) (n := 24) (by decide) (by decide)
        · exact key (o := 328) (n := 24) (by decide) (by decide)
        · exact key (o := 704) (n := 8) (by decide) (by decide)
        · exact key (o := 816) (n := 8) (by decide) (by decide)
        · exact key (o := 808) (n := 8) (by decide) (by decide)
        · exact key (o := 616) (n := 8) (by decide) (by decide)
      idx := by
        have hf : (addrOf workerIdTlsIndexLabel, 16) ∈ proveImageAll.fixed := idx_fixed
        refine ⟨he.link.noWrap _ (List.mem_append_left _ hf), fun q hq ↦ ?_, F.idx.of_agree fun i hi ↦ ?_⟩
        · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
          exact imgIn he F hf hi
        · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Prove.add_add_ofNat, Z.rd he (imgIn he F hf (show 8 + i < 16 by omega))]
          exact (R.ro_get he (.of_img he F.free ⟨_, hf, inRange_of_lt _ (show 8 + i < 16 by omega)⟩)).1
      lit := by
        intro l hl
        obtain ⟨h1, h2⟩ := Z.table he F (List.all_eq_true.mp lits_in l hl)
        have h2 := h2 0 (by simp)
        rw [show addrOf (l.1, [l.2.toNat]).1 + BitVec.ofNat 64 (8 * 0) = addrOf l.1 from BitVec.add_zero _] at h2
        exact ⟨h2, he.link.noWrap _ (List.mem_append_left _ h1), fun i hi ↦ imgIn he F h1 hi⟩
      read := fun q hq ↦ ⟨.inl hq, fun w hw h ↦ RdAt.off he R mm.1 (List.mem_cons_self ..) mm.2 (slotOf_in hw h) hq⟩
      slot := fun w hw q hq ↦ ⟨.inr (slotOf_in hw hq), fun ⟨l, hl, _, h⟩ ↦ by
        obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h
        exact (site_ours (sliceFit F) he R (.inr ⟨_, List.mem_cons_self .., slotOf_in hw hq⟩)).got l hl i hi (ProverX64V3Clmul.Mle.FillTab.inRange_self _)⟩
      arr := nsl
      init := fun w hw ↦ by
        rw [show slotOf (sliceCtx c Q sl S k1).arr w + BitVec.ofNat 64 0 = sl + BitVec.ofNat 64 (128 * w) from BitVec.add_zero _]
        refine (H.none w hw).of_agree fun i hi ↦ Z.same _ (.inr (.inl (.inr ⟨_, List.mem_cons_self .., ?_⟩)))
        rw [Prove.add_add_ofNat]
        exact inRange_of_lt _ (show _ < 128 * c.X.T by have : w < c.X.T := hw; omega)
      pos := show 0 < 64 by decide
      small := show 64 < 3002399751580331 by decide }

include F in
/-- **The tasks' environment.** -/
theorem envOk (hrl : x.rs.length = c.nv) : (sliceEnv c Q x.rs).Ok (c.of 256) (sliceRd c Q) e := by
  have H := Z.head
  have R := H.body.run
  have mm := H.mem he
  have hP := he.facts.steps
  have hn58 := point_lt he
  have bk : ∀ {b : Region}, b ∈ Q.blocks c → ∀ {i : Nat}, i < b.2 → sliceRd c Q (b.1 + BitVec.ofNat 64 i) := fun hb _ hi ↦ .inr (.inl ⟨_, hb, inRange_of_lt _ hi⟩)
  have mh : (Q.hiP, 24 * 2 ^ (c.nv - 8)) ∈ Q.blocks c := by simp [TabPtrs.blocks]
  have mn : (Q.nbP, 49152) ∈ Q.blocks c := by simp [TabPtrs.blocks]
  have hh : ∀ i < 24 * 2 ^ (c.nv - 8), e.get? (Q.hiP + BitVec.ofNat 64 i) = some ((sliceEnv c Q x.rs).hb i) := fun i hi ↦ by
    rw [Z.rd he (bk mh hi)]
    have := eAt_byte (H.tabs.highAt (i / 24) (by omega)) (Nat.mod_lt i (by decide))
    rwa [Prove.add_add_ofNat, Nat.div_add_mod] at this
  have hc : ∀ i < 8 * c.col.size, sliceRd c Q (c.colP + BitVec.ofNat 64 i) ∧ e.get? (c.colP + BitVec.ofNat 64 i) = some ((sliceEnv c Q x.rs).cb i) := fun i hi ↦ by
    obtain ⟨h1, h2⟩ := col_img (Q := Q) (x := x) he hi
    exact ⟨.inr (.inr h1), by rw [Z.rd he (.inr (.inr h1)), (R.ro_get he h1).1]; exact h2⟩
  have hnb : ∀ a < 768, ∀ h < 2, ∀ i < 32, e.get? (Q.nbP + BitVec.ofNat 64 (64 * a + 32 * h + i)) = some ((sliceEnv c Q x.rs).nibs a h i) := fun a ha h hh i hi ↦ by
    rw [Z.rd he (bk mn (show 64 * a + 32 * h + i < 49152 by omega))]; exact H.tabs.nibs a ha h hh i hi
  have hcs : c.colP.toNat + 8 * c.col.size ≤ 2 ^ 64 := by have := he.colAt.2.2.1; rwa [Array.length_toList] at this
  have hcs0 : c.colP.toNat < 2 ^ 64 := c.colP.isLt
  have hh64 : 2 ^ (c.nv - 8) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hn64 : c.n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have mask : ∀ l ∈ rodMasks, proveImageAll.tables.any (tabHas l) = true ∧ ProverAsm.Statement.tableAlign l.1 = 32 ∧ l.2.length = 4 := fun l hl ↦ by
    have := List.all_eq_true.mp masks_in l hl
    simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using this
  refine ⟨fun p hp ↦ ?_, fun r hr ↦ ?_, fun i hi ↦ (hc i hi).2, hh, hnb, fun l hl ↦ ?_, ?_⟩
  · simp only [TaskEnv.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Z.word he (o := 256) (i := 0) (by decide) H.task.1, BitVec.isLt _⟩
    · exact ⟨Z.word he (o := 256) (i := 8) (by decide) H.task.2.1, BitVec.isLt _⟩
    · exact ⟨Z.word he (o := 256) (i := 16) (by decide) H.task.2.2.1, by show c.col.size < 2 ^ 64; have : 0 < c.col.size := by { rw [he.facts.column]; exact Nat.mul_pos (by decide) (Nat.two_pow_pos _) }; omega⟩
    · exact ⟨Z.word he (o := 256) (i := 24) (by decide) H.task.2.2.2.1, BitVec.isLt _⟩
    · exact ⟨Z.word he (o := 256) (i := 32) (by decide) H.task.2.2.2.2.1, BitVec.isLt _⟩
    · exact ⟨Z.word he (o := 256) (i := 40) (by decide) H.task.2.2.2.2.2, BitVec.isLt _⟩
    · exact ⟨Z.word he (o := 808) (i := 0) (by decide) H.tabs.slots, Nat.lt_of_le_of_lt (m := 1000) (Nat.le_of_ble_eq_true rfl) (by decide)⟩
    · exact ⟨Z.word he (o := 800) (i := 0) (by decide) H.tabs.n, hn64⟩
    · exact ⟨Z.word he (o := 176) (i := 32) (by decide) H.tabs.fold.2.2.2.2.1, BitVec.isLt _⟩
    · exact ⟨Z.word he (o := 176) (i := 40) (by decide) H.tabs.fold.2.2.2.2.2.1, Nat.lt_of_le_of_lt (m := 1000) (Nat.le_of_ble_eq_true rfl) (by decide)⟩
    · exact ⟨Z.word he (o := 176) (i := 48) (by decide) H.tabs.fold.2.2.2.2.2.2, Nat.lt_of_le_of_lt (m := 1000) (Nat.le_of_ble_eq_true rfl) (by decide)⟩
    · exact ⟨Z.word he (o := 400) (i := 8) (by decide) H.tabs.high.2.1, BitVec.isLt _⟩
    · exact ⟨Z.word he (o := 400) (i := 16) (by decide) H.tabs.high.2.2, hh64⟩
  · have key : ∀ {o n : Nat}, okSite sliceK o n = true → 0 < n → Mapped e (c.of o) n ∧ NoWrap (c.of o) n ∧ ∀ i < n, sliceRd c Q (c.of o + BitVec.ofNat 64 i) := fun h h0 ↦
      ⟨fun i hi ↦ by
        rw [Z.rd he (siteIn h hi), of_eq, Prove.add_add_ofNat]
        exact ((R.lst he (r := 16) (H.body.rsp.trans (of_eq c 0)) H.body.df).frameAt (by simp only [okSite, Bool.and_eq_true, decide_eq_true_eq] at h; omega)).1,
        of_noWrap he (by simp only [okSite, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1) h0, fun i hi ↦ siteIn h hi⟩
    simp only [TaskEnv.objs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact key (o := 256) (n := 48) (by decide) (by decide)
    · exact key (o := 808) (n := 8) (by decide) (by decide)
    · exact key (o := 800) (n := 8) (by decide) (by decide)
    · exact key (o := 176) (n := 56) (by decide) (by decide)
    · exact key (o := 400) (n := 24) (by decide) (by decide)
    · exact ⟨fun i hi ↦ Option.isSome_iff_exists.mpr ⟨_, (hc i hi).2⟩, hcs, fun i hi ↦ (hc i hi).1⟩
    · refine ⟨fun i hi ↦ ?_, (R.block_reg he (mm.1 _ mn)).2.2.1, fun i hi ↦ bk mn hi⟩
      show (e.get? (Q.nbP + BitVec.ofNat 64 i)).isSome
      rw [Z.rd he (bk mn hi)]; exact (R.block_reg he (mm.1 _ mn)).2.1 i hi
    · exact ⟨fun i hi ↦ Option.isSome_iff_exists.mpr ⟨_, hh i hi⟩, (R.block_reg he (mm.1 _ mh)).2.2.1, fun i hi ↦ bk mh hi⟩
  · obtain ⟨h1, h2, h3⟩ := mask l hl
    obtain ⟨g1, g2⟩ := Z.table he F h1
    rw [h3] at g1 g2
    refine ⟨g2, he.link.noWrap _ (List.mem_append_left _ g1), fun i hi ↦ imgIn he F g1 hi, ?_⟩
    obtain ⟨t, ht, h⟩ := List.any_eq_true.mp h1
    simp only [tabHas, Bool.and_eq_true, decide_eq_true_eq] at h
    have := (R.table_word he ht).2
    rwa [h.1.1, h2] at this
  · have hf := table_fixed low4_in
    have hr := imgIn (Q := Q) he F (i := 0) hf (by decide)
    rw [show addrOf ".LCPI256_12" + BitVec.ofNat 64 0 = addrOf ".LCPI256_12" from BitVec.add_zero _] at hr
    have hb := (R.table he low4_in).1 0 (by decide)
    rw [show addrOf ".LCPI256_12" + BitVec.ofNat 64 0 = addrOf ".LCPI256_12" from BitVec.add_zero _] at hb
    exact ⟨by rw [Z.rd he hr]; exact hb, hr⟩

end SliceSees

/-- **The dispatch of the slices as a job.** -/
theorem slice_job (he : OEntry c) (F : SliceFile c) (hp : Placed ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1.code k1) (hS : 5376 + 8 + c.rt.budget ≤ S) (hrl : x.rs.length = c.nv) (H : SliceHead c lines inP ptP Q x sp pf pv σ sl m) :
    SiteJob sliceK c ((sl, 128 * c.X.T) :: tabsBl c inP ptP Q) m (sliceN c) S (sliceSl c Q sl x.rs) (fun q ↦ sliceRd c Q q ∨ sliceBf c sl q) (sliceRd c Q) (sliceBf c sl) (slotW (sliceCtx c Q sl S k1)) (fun _ _ ↦ True) (sliceCalls k1) := by
  have see : ∀ {e : DataMem}, (∀ q, SiteG sliceK c ((sl, 128 * c.X.T) :: tabsBl c inP ptP Q) q → e.get? q = m.dmem.get? q) → SliceSees c lines inP ptP Q x sp pf pv σ sl m e := fun h ↦ ⟨H, h⟩
  have hP := he.facts.steps
  have hn58 := point_lt he
  have hnk : c.n >>> 8 < 2 ^ 51 ∧ 0 < c.n >>> 8 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_add]
    exact ⟨Nat.pow_lt_pow_right (by decide) hn58, Nat.div_pos (Nat.pow_le_pow_right (by decide) (show 8 ≤ c.P + 4 by omega)) (by decide)⟩
  have hM := (slice_model (Q := Q) he x.rs).fits
  rw [shape_slotLog, shape_n] at hM
  have hown : ∀ {q : BitVec 64}, sliceBf c sl q → Ours c ((sl, 128 * c.X.T) :: tabsBl c inP ptP Q) q := fun h ↦ .inr ⟨_, List.mem_cons_self .., h⟩
  exact
    { lt := by show (c.n >>> 8) * 64 < 2 ^ 58; omega
      pos := by show 0 < (c.n >>> 8) * 64; omega
      use := fun e h ↦ slices_use ((see h).jobIn he F hp hS)
      post := fun _ _ _ _ _ _ ↦ trivial
      run := ⟨fun _ ↦ 2, fun e h ↦ slices_claims hp (fun _ h ↦ h) ((see h).jobIn he F hp hS) ((see h).envOk he F hrl) hM⟩
      reads := fun _ h ↦ .inl h
      src := fun _ h ↦ h.elim (fun h ↦ h.site (H.mem he).1) fun h ↦ .inr (.inl (hown h))
      line := fun _ hw _ h ↦ slotOf_in hw h
      wr := fun _ _ hc h ↦ slotOf_in hc.2.2 h
      out := fun _ h ↦ ⟨.inr h, hown h⟩
      calls := fun s hs st h ↦ by
        rw [List.mem_singleton.mp hs] at h
        exact FailStop.alloc h }

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.slice_job
