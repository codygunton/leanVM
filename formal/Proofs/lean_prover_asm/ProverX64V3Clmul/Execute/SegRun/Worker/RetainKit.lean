module

public import ProverX64V3Clmul.Execute.SegRun.Worker.PostArgs
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainIter
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainBits

/-!
# The segment worker (x86-64): the `retain` loops' kit

What the loops' steps (nodes 10 to 24) share:

- `gOf_sig`, `gOf_id`: an edge's ghosts from its changes (`SigIs`, `ok_retainσ`);
- `rcut_*`, `rt_clean`: a loop cut's regions, the first sixteen clean;
- `fresh_blk`: windows into the seeds' table's block are fresh at an edge;
- `lim_blk`, `cov_blk`: a loop leaf writes only the frame and the block;
- `Mid.leaf_inBlk`, `same_blk`, `BodyAt.congr`, `BodyAt.write1`: `Mid` and the table's body after such
  a leaf.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr VecHdrAt Region)
open ProverAsm.Model.Execute (GPowTable Cell)
open ProverAsm.Model.Segments (SharedGPowTable foldHash)
open ProverAsm.Runtime.HashTable (RawTable ctrlLen bucketAt)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (cellTableBlock Within)

public section

/-! ## An edge's ghosts -/

theorem lookup_mem {σ : List (Nat × Sym)} {j : Nat} {e : Sym} (h : σ.lookup j = some e) :
    (j, e) ∈ σ := by
  induction σ with
  | nil => cases h
  | cons p σ ih =>
    obtain ⟨i, x⟩ := p
    by_cases hij : j = i
    · subst hij
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self ..
    · have hb : (j == i) = false := beq_false_of_ne hij
      simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem lookup_isSome {σ : List (Nat × Sym)} {j : Nat} {e : Sym} (h : (j, e) ∈ σ) :
    (σ.lookup j).isSome := by
  induction σ with
  | nil => cases h
  | cons p σ ih =>
    obtain ⟨i, x⟩ := p
    by_cases hij : j = i
    · subst hij; simp [List.lookup]
    · have hb : (j == i) = false := beq_false_of_ne hij
      simp only [List.lookup, hb]
      rcases List.mem_cons.mp h with h | h
      · cases h; exact absurd rfl hij
      · exact ih h

/-- **An edge's ghost**: the value `ch` gives it, else itself. -/
theorem sv_sig {σ ch : List (Nat × Sym)} (h : SigIs σ ch = true) (j : Nat) :
    sv σ j = (ch.lookup j).getD (.var j) := by
  simp only [SigIs, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  rcases hl : ch.lookup j with _ | e
  · rw [Option.getD_none]
    refine sv_var fun p hp hpj ↦ ?_
    rcases Bool.or_eq_true _ _ ▸ h1 p hp with h | h
    · rw [beq_iff_eq] at h; rw [h, hpj]
    · have hm : (j, p.2) ∈ ch := by rw [← hpj]; exact List.elem_iff.mp h
      have := lookup_isSome hm
      rw [hl] at this
      cases this
  · rw [Option.getD_some]
    have := h2 _ (lookup_mem hl)
    rw [beq_iff_eq] at this
    simp only [sv, this, Option.getD_some]

section
variable [Kraken.Labels] {σ ch : List (Nat × Sym)} {E : Env}

theorem gOf_sig (h : SigIs σ ch = true) (j : Nat) :
    gOf σ E j = ((ch.lookup j).getD (.var j)).eval E := by
  unfold gOf; rw [sv_sig h]

/-- A ghost the edge does not change. -/
theorem gOf_id (h : SigIs σ ch = true) {j : Nat} (hj : ch.lookup j = none) :
    gOf σ E j = E.vars j := by
  rw [gOf_sig h, hj]; rfl

/-- A ghost the edge changes to `e`. -/
theorem gOf_ch (h : SigIs σ ch = true) {j : Nat} {e : Sym} (hj : ch.lookup j = some e) :
    gOf σ E j = e.eval E := by
  rw [gOf_sig h, hj]; rfl

/-- The ghosts `keepIdx` an edge that changes none of them keeps. -/
theorem keep_sig (h : SigIs σ ch = true)
    (hk : keepIdx.all (fun j ↦ (ch.lookup j).isNone) = true) :
    ∀ j ∈ keepIdx, gOf σ E j = E.vars j := fun j hj ↦
  gOf_id h (Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hk j hj))

end

/-! ## A loop cut's regions -/

theorem rcut_rs (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (win : List (Nat × Nat))
    (al : List (Sym × Nat × Int)) (ro born : List Nat) (bounds : List (Sym × Nat)) :
    (rcut i regs words win al ro born bounds).rs = entryRs ++ envRs ++ [(32, 24)] ++ win := rfl

section
variable {B : Cut2} {win : List (Nat × Nat)}

theorem rs_take15 (hrs : B.rs = entryRs ++ envRs ++ [(32, 24)] ++ win) :
    B.rs.take 15 = entryRs ++ envRs := by rw [hrs]; rfl

theorem rs_take7 (hrs : B.rs = entryRs ++ envRs ++ [(32, 24)] ++ win) :
    B.rs.take 7 = entryRs := by rw [hrs]; rfl

theorem rs_take1 (hrs : B.rs = entryRs ++ envRs ++ [(32, 24)] ++ win) :
    B.rs.take 1 = [(17, frameSize + 8)] := by rw [hrs]; rfl

theorem rs_take16 (hrs : B.rs = entryRs ++ envRs ++ [(32, 24)] ++ win) :
    B.rs.take 16 = entryRs ++ envRs ++ [(32, 24)] := by rw [hrs]; rfl

theorem regions15 (hrs : B.rs = entryRs ++ envRs ++ [(32, 24)] ++ win) (g : Nat → BitVec 64) :
    (B.regions g)[15]? = some (g 32, 24) := by
  rw [Cut.regions_get, hrs]; rfl

theorem regionsWin (hrs : B.rs = entryRs ++ envRs ++ [(32, 24)] ++ win) (g : Nat → BitVec 64)
    (t : Nat) : (B.regions g)[16 + t]? = (win[t]?).map fun p ↦ (g p.1, p.2) := by
  have hl : (entryRs ++ envRs ++ [(32, 24)]).length = 16 := rfl
  rw [Cut.regions_get, hrs, List.getElem?_append_right (by rw [hl]; omega), hl,
    Nat.add_sub_cancel_left]

theorem regions_lt16 (hrs : B.rs = entryRs ++ envRs ++ [(32, 24)] ++ win) {g : Nat → BitVec 64}
    {r : Nat} {x : BitVec 64 × Nat} (h : (B.regions g)[r]? = some x) : r < 16 + win.length := by
  have := regions_lt (B := B.toCut) h
  rw [hrs] at this
  simp [entryRs, envRs] at this
  omega

/-- A window: region `16 + t`, the window `win[t]`. -/
theorem win_of (hrs : B.rs = entryRs ++ envRs ++ [(32, 24)] ++ win) {g : Nat → BitVec 64}
    {r : Nat} {b : BitVec 64} {n : Nat} (hr : 16 ≤ r) (h : (B.regions g)[r]? = some (b, n)) :
    ∃ p ∈ win, b = g p.1 ∧ n = p.2 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [regionsWin hrs] at h
  rcases hw : win[t]? with _ | p
  · rw [hw] at h; cases h
  · rw [hw] at h
    cases h
    exact ⟨p, List.mem_of_getElem? hw, rfl, rfl⟩

end

section
variable {T : Type} [Kraken.Labels] {c : Call T}

/-- **A loop cut's first sixteen regions are clean**, of positive size, none of their bytes outer
memory: the head's and the page pointers' `Vec`. -/
theorem rt_clean (he : c.Entry) {B : Cut2} {win : List (Nat × Nat)}
    (hrs : B.rs = entryRs ++ envRs ++ [(32, 24)] ++ win) {g : Nat → BitVec 64} (hb : BaseG c g)
    {cc : Nat} (hg : Ghosts c g cc) (hcc : cc < c.hi) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : r < 16) (hbn : (B.regions g)[r]? = some (b, n)) :
    c.fr.Clean b n ∧ 0 < n ∧ ∀ i < n, ¬c.Out (b + BitVec.ofNat 64 i) := by
  by_cases h15 : r < 15
  · rw [seg_regions (rs_take15 hrs) g h15] at hbn
    exact ⟨(seg_clean he hb hg hcc hbn).1, head0_pos hbn, (seg_clean he hb hg hcc hbn).2⟩
  · have : r = 15 := by omega
    subst this
    rw [regions15 hrs] at hbn
    cases hbn
    rw [hg.pv]
    exact ⟨he.read_clean Call.pv_mem, by decide, fun i hi ↦ he.read_out Call.pv_mem hi⟩

omit [Kraken.Labels] in
/-- A range of bytes within a block. -/
theorem within_noWrap {b : BitVec 64} {n : Nat} {q : Region} (hnw : NoWrap q.1 q.2)
    (hw : Within b n q) : NoWrap b n := by
  obtain ⟨h1, h2⟩ := hw
  unfold NoWrap at *
  omega

omit [Kraken.Labels] in
/-- Two ranges, one of whose bytes all satisfy `P`, the other's none, are apart. -/
theorem apart_of_pred {P : BitVec 64 → Prop} {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n)
    (hn2 : 0 < n2) (h : ∀ i < n, P (b + BitVec.ofNat 64 i))
    (h2 : ∀ i < n2, ¬P (b2 + BitVec.ofNat 64 i)) : Apart b n b2 n2 := by
  refine Classical.byContradiction fun hap ↦ ?_
  obtain ⟨a, ⟨h1, h1'⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h1'
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  exact h2 j hj (hj' ▸ h i hi)

/-- **Windows into a block of the segment are fresh** at an edge into a loop cut `B`: each window
(region `16 + t`) within the block `q`, born; a window that is not read-only the only one. -/
theorem fresh_blk (he : c.Entry) {B : Cut2} {win : List (Nat × Nat)}
    (hrs : B.rs = entryRs ++ envRs ++ [(32, 24)] ++ win) {g : Nat → BitVec 64} (hb : BaseG c g)
    {cc : Nat} (hg : Ghosts c g cc) (hcc : cc < c.hi) {σ' : RtState} {bl : Nat → List Region}
    {xb : List Region} {d : MachineData} (hrt : c.fr.RtNow σ' (xb ++ doneBlocks bl c.lo cc) d)
    {q : Region} (hq : q ∈ xb)
    (hin : ∀ p ∈ win, 0 < p.2 ∧ Within (g p.1) p.2 q)
    (hborn : ∀ t < win.length, 16 + t ∈ B.born)
    (hsolo : ∀ t < win.length, 16 + t ∉ B.ro → win.length = 1) :
    Fresh2 c.m0 d c.Out B g 16 := by
  have hq' : q ∈ xb ++ doneBlocks bl c.lo cc := List.mem_append_left _ hq
  obtain ⟨hmap, hnw, -⟩ := hrt.handed _ hq'
  have heap : ∀ p ∈ win, ∀ i < p.2, c.fr.Heapish (g p.1 + BitVec.ofNat 64 i) := fun p hp i hi ↦ by
    obtain ⟨j, hj, hje⟩ := inRange_addr (Args.within_inRange hnw (hin p hp).2 hi)
    rw [hje]; exact hrt.heapish hq' j hj
  intro r hr b n hbn
  obtain ⟨p, hp, rfl, rfl⟩ := win_of hrs hr hbn
  obtain ⟨hpos, hw⟩ := hin p hp
  have hlt := regions_lt16 hrs hbn
  refine ⟨fun i hi ↦ ?_, within_noWrap hnw hw, fun r2 b2 n2 hne hb2 hro ↦ ?_, fun h ↦ ?_,
    fun _ i hi ↦ ?_⟩
  · obtain ⟨j, hj, hje⟩ := inRange_addr (Args.within_inRange hnw hw hi)
    rw [hje]; exact hmap j hj
  · by_cases hr2 : r2 < 16
    · obtain ⟨hc2, hn2, -⟩ := rt_clean he hrs hb hg hcc hr2 hb2
      exact Fr.apart_of_heapish hpos hn2 (heap p hp) hc2
    · have hlt2 := regions_lt16 hrs hb2
      rcases hro with hro | hro
      · have := hsolo (r - 16) (by omega) (by rw [show 16 + (r - 16) = r by omega]; exact hro)
        omega
      · have := hsolo (r2 - 16) (by omega) (by rw [show 16 + (r2 - 16) = r2 by omega]; exact hro)
        omega
  · exact absurd (by rw [show r = 16 + (r - 16) by omega]; exact hborn _ (by omega)) h
  · rcases heap p hp i hi with h | h
    · exact .inl (.inl (.inl h))
    · exact .inr (Option.isNone_iff_eq_none.mp h)

omit [Kraken.Labels] in
/-- **A loop leaf's writes**: the frame's, or bytes of the windows (regions from 16), all within
the block `q`. -/
theorem lim_blk [Host] {A : Cut2} (hdir : A.dirty = lim0) {k : Nat} {g : Nat → BitVec 64}
    {d : MachineData} {q : Region} (hnw : NoWrap q.1 q.2)
    (hwin : ∀ r, 16 ≤ r → ∀ b n, (A.regions g)[r]? = some (b, n) → Within b n q) {a : BitVec 64}
    (h : InLim (A.envAt k g d) (limOf A) a) : InLim (A.envAt k g d) lim0 a ∨ InRange q.1 q.2 a := by
  unfold limOf at h
  rw [hdir, inLim_append] at h
  rcases h with h | ⟨x, hx, b, n, hb, h1, h2⟩
  · exact .inl h
  · right
    obtain ⟨⟨p, t⟩, hpt, rfl⟩ := List.mem_map.mp hx
    simp only at hb h1 h2
    obtain ⟨h16, -, hp⟩ := List.mem_zipIdx hpt
    have hb' : (A.regions g)[t]? = some (b, n) := hb
    have hrs : A.rs[t]? = some p := by
      have h1 : (A.rs.drop 16)[t - 16]? = some p := by rw [hp]; exact List.getElem?_eq_getElem _
      rwa [List.getElem?_drop, show 16 + (t - 16) = t by omega] at h1
    rw [Cut.regions_get, hrs] at hb'
    cases hb'
    obtain ⟨w1, w2⟩ := hwin t h16 _ _ (by rw [Cut.regions_get, hrs]; rfl)
    unfold NoWrap at hnw
    rw [inRange_iff hnw]
    omega

omit [Kraken.Labels] in
/-- **A loop leaf's writes are covered** at the next loop cut: the frame's by its dirty range, the
block's by the heap. -/
theorem cov_blk [Host] {A B : Cut2} (hAd : A.dirty = lim0) (hBd : B.dirty = lim0) {k : Nat}
    {g g' : Nat → BitVec 64} {d d' : MachineData} {q : Region} (hnw : NoWrap q.1 q.2)
    (hwin : ∀ r, 16 ≤ r → ∀ b n, (A.regions g)[r]? = some (b, n) → Within b n q)
    (hheap : ∀ a, InRange q.1 q.2 a → c.fr.Heapish a)
    (hfr : ∀ a, InLim (A.envAt k g d) lim0 a → InLim (B.envAt k g' d') lim0 a) {j j' : Nat} :
    ∀ a, InLim (A.envAt k g d) (A.dirty ++ limOf A) a ∨ heap c j g a →
      InLim (B.envAt k g' d') B.dirty a ∨ heap c j' g' a := by
  intro a h
  rcases h with h | h
  · rw [inLim_append] at h
    rcases h with h | h
    · rw [hAd] at h; exact .inl (hBd ▸ hfr a h)
    · rcases lim_blk hAd hnw hwin h with h | h
      · exact .inl (hBd ▸ hfr a h)
      · exact .inr (.inl (hheap a h))
  · exact .inr h

variable [GPowTable T] [SharedGPowTable T]

/-- **`Mid` after a loop leaf** that writes the frame and bytes of one of the segment's blocks. -/
theorem Mid.leaf_inBlk (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region}
    {xb : List Region} {F : Nat → Cell} {d d' : MachineData} (h : Mid c cc σ' bl xb F d)
    (h1 : c.lo ≤ cc) (h2 : cc < c.hi) (hk : Kept d.dmem d'.dmem) {env : Env}
    (h0 : env.regions[0]? = some (c.fr.base, frameSize + 8)) {q : Region} (hq : q ∈ xb)
    (hs : SameOutside d.dmem d'.dmem fun a ↦ InLim env lim0 a ∨ InRange q.1 q.2 a) :
    Mid c cc σ' bl xb F d' := by
  have hq' : q ∈ xb ++ doneBlocks bl c.lo cc := List.mem_append_left _ hq
  refine h.keep he h1 h2 hk hs (fun a ha ↦ ?_) (fun a ha hf ↦ ?_)
    (h.rt.keep hs hk (fun a ha ↦ ?_) fun a ha ↦ ha.elim
      (fun ha ↦ he.ok.mapped_scratchRet h.kept (scratch_ret (frame_write he h0 ha).1))
      fun ha ↦ h.rt.mapped hq' ha)
    h.xbFoot h.xbDisj
  · rcases ha with ha | ha
    · exact .inr (frame_write he h0 ha).1
    · obtain ⟨j, hj, rfl⟩ := inRange_addr ha
      exact .inl (h.rt.heapish hq' j hj)
  · rcases ha with ha | ha
    · exact (foot_facts he h2.le h.rt h.kept hf).2.2 (scratch_ret (frame_write he h0 ha).1)
    · obtain ⟨j, hj, rfl⟩ := inRange_addr ha
      exact h.xbFoot _ hq j hj hf
  · rcases ha with ha | ha
    · obtain ⟨i, hi, rfl⟩ := inRange_addr (frame_write he h0 ha).2
      exact he.ok.safe_frame h.rt.own hi
    · obtain ⟨j, hj, rfl⟩ := inRange_addr ha
      exact h.rt.safe hq' hj

/-- **A block of the segment's is unchanged** by a leaf that writes only the frame. -/
theorem same_blk (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region}
    {xb : List Region} {F : Nat → Cell} {d d' : MachineData} (h : Mid c cc σ' bl xb F d) {env : Env}
    (h0 : env.regions[0]? = some (c.fr.base, frameSize + 8)) {q : Region} (hq : q ∈ xb)
    (hs : SameOutside d.dmem d'.dmem (InLim env lim0)) :
    ∀ i < q.2, d'.dmem.get? (q.1 + BitVec.ofNat 64 i) = d.dmem.get? (q.1 + BitVec.ofNat 64 i) :=
  fun i hi ↦ hs _ fun hin ↦ by
    obtain ⟨-, hr⟩ := frame_write he h0 hin
    obtain ⟨t, ht, hte⟩ := inRange_addr hr
    exact Fr.heapish_not_clean (h.rt.heapish (List.mem_append_left _ hq) i hi)
      he.ok.frame_clean ht hte

end

/-! ## The table's body -/

section
variable {d d' : DataMem} {ctrl : BitVec 64} {t t' : RawTable Nat Cell} {cf cf' : Nat → UInt8}

/-- The body with control bytes that agree on the table's. -/
theorem BodyAt.congr (h : BodyAt d ctrl t cf) (he : ∀ j < ctrlLen t.mask, cf j = cf' j) :
    BodyAt d ctrl t cf' :=
  ⟨h.align, fun j hj ↦ (he j hj) ▸ h.ctrlBytes j hj, h.elems⟩

/-- The body of a table with fewer full buckets, the same mask, keys and values. -/
theorem BodyAt.sub (h : BodyAt d ctrl t cf) (hm : t'.mask = t.mask)
    (hf : ∀ i ≤ t.mask, t'.Full i → t.Full i) (hk : t'.key = t.key) (hv : t'.val = t.val) :
    BodyAt d ctrl t' cf :=
  ⟨h.align, fun j hj ↦ h.ctrlBytes j (hm ▸ hj), fun i hi hfi ↦ by
    rw [hk, hv]; exact h.elems i (hm ▸ hi) (hf i (hm ▸ hi) hfi)⟩

/-- **One control byte written**: byte `p` (at most `mask + 16`) of the control bytes now `v`, the
rest of the block unchanged. -/
theorem BodyAt.write1 (h : BodyAt d ctrl t cf)
    (hnw : NoWrap (cellTableBlock ctrl t.mask).1 (cellTableBlock ctrl t.mask).2) {p : Nat}
    (hp : p ≤ t.mask + 16) {v : UInt8} (hv : d'.get? (ctrl + BitVec.ofNat 64 p) = some v)
    (hd : ∀ a, InRange (cellTableBlock ctrl t.mask).1 (cellTableBlock ctrl t.mask).2 a →
      a ≠ ctrl + BitVec.ofNat 64 p → d'.get? a = d.get? a) :
    BodyAt d' ctrl t (Function.update cf p v) := by
  obtain ⟨b1, b2, b3⟩ := Args.blk_bounds hnw
  have hc : ∀ j, j ≤ t.mask + 16 → (ctrl + BitVec.ofNat 64 j).toNat = ctrl.toNat + j :=
    fun j hj ↦ toNat_add_ofNat _ _ (by omega)
  refine ⟨h.align, fun j hj ↦ ?_, fun i hi hf ↦ ?_⟩
  · by_cases hjp : j = p
    · subst hjp; rw [Function.update_self]; exact hv
    · rw [Function.update_of_ne hjp, ← h.ctrlBytes j hj]
      have hw := Args.blk_ctrl hnw (j := j) (n := 1)
        (by simp only [ctrlLen] at hj; omega) (by decide)
      refine hd _ ?_ fun he ↦ hjp ?_
      · have := Args.within_inRange hnw hw (i := 0) (by decide)
        rwa [BitVec.add_zero] at this
      · have := congrArg BitVec.toNat he
        simp only [ctrlLen] at hj
        rw [hc j (by omega), hc p hp] at this
        omega
  · obtain ⟨hw, hb⟩ := Args.blk_bucket hnw hi
    refine Args.seedEntryAt.of_agree (h.elems i hi hf) fun o ho ↦ hd _
      (Args.within_inRange hnw hw ho) fun he ↦ ?_
    have := congrArg BitVec.toNat he
    rw [toNat_add_ofNat _ _ (by omega), hb, hc p hp] at this
    omega

end

/-! ## The loops' conditions -/

section
variable [Kraken.Labels] {E : Env}

omit [Kraken.Labels] in
/-- The low 16 bits of a word, `low .W16`, as a number. -/
theorem low16_toNat (x : BitVec 64) : (low .W16 x).toNat = x.toNat % 2 ^ 16 :=
  BitVec.toNat_setWidth _ _

omit [Kraken.Labels] in
theorem low_ext16 (z : BitVec 16) : low .W16 (ext .W16 z) = z := by
  apply BitVec.eq_of_toNat_eq
  show ((z.setWidth 64).setWidth 16).toNat = z.toNat
  have := z.isLt
  simp only [BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (show z.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt this]

omit [Kraken.Labels] in
theorem low16_zero (x : BitVec 64) :
    low .W16 x = low .W16 (BitVec.ofNat 64 0) ↔ x.toNat % 2 ^ 16 = 0 := by
  rw [← BitVec.toNat_inj, low16_toNat, low16_toNat]
  simp

/-- **`test r16, r16`; `jne`**: the low 16 bits of `x` are not zero. -/
theorem cond_ne16 {x : Sym} {bb : Bool}
    (h : (SBool.not (.cmp .eq .W16 (.bin .and .W16 x x) (.lit 0))).eval E = bb) :
    (x.eval E).toNat % 2 ^ 16 ≠ 0 ↔ bb = true := by
  subst h
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, BitVec.and_self, low_ext16]
  rw [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ne_eq, ← BitVec.toNat_inj, low16_toNat,
    low16_toNat]
  simp

/-- **`test r16, r16`; `je`**: the low 16 bits of `x` are zero. -/
theorem cond_eq16 {x : Sym} {bb : Bool}
    (h : (SBool.cmp .eq .W16 (.bin .and .W16 x x) (.lit 0)).eval E = bb) :
    (x.eval E).toNat % 2 ^ 16 = 0 ↔ bb = true := by
  subst h
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, BitVec.and_self, low_ext16]
  rw [beq_iff_eq, ← BitVec.toNat_inj, low16_toNat, low16_toNat]
  simp

/-- **`xor r16, -1`; `je`**: the merged mask's low 16 bits are zero. -/
theorem cond_merge16 {X : Sym} {bb : Bool}
    (h : (SBool.cmp .eq .W16 (.bin .xor .W16 X (.lit 18446744073709551615)) (.lit 0)).eval E = bb) :
    ((Sym.bin .merge .W16 X (.bin .xor .W16 X (.lit 18446744073709551615))).eval E).toNat %
      2 ^ 16 = 0 ↔ bb = true := by
  have hlow : ∀ (x : BitVec 64) (y : BitVec 16), (x.replaceLow y).toNat % 2 ^ 16 = y.toNat :=
    fun x y ↦ by
      have : (x.replaceLow y).setWidth 16 = y := BitVec.eq_of_getLsbD_eq fun i hi ↦ by
        rw [BitVec.getLsbD_setWidth, getLsbD_replaceLow (by decide) _ _ (by omega)]
        simp [hi]
      rw [← BitVec.toNat_setWidth, this]
  subst h
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply]
  rw [hlow, low16_toNat, beq_iff_eq, ← BitVec.toNat_inj, low16_toNat, low16_toNat]
  simp

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
