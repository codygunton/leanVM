module

public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainOwn
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainStep
public import ProverX64V3Clmul.Execute.SegRun.WordMove

/-!
# The segment worker (x86-64): loop A's copy and erase (nodes 15 to 18)

A seed at or above `LOW` (bucket `i`, the `v`-th full one) is copied to its cell, then erased:

- `copyA_step` (node 15): the seed's 32 bytes to its own cell (`retCells_copy`), to `eraseA`
  with the bucket's index and the group before it;
- `eraseA_step` (node 16): `erase`'s two group loads give the byte it writes and the new
  `growth_left` (`ctrl_eval`, `grow_eval`: `RtDel`), to `delA`;
- `delA_step` (node 17): the bucket's control byte written, to `mirA`;
- `mirA_step` (node 18): its mirror written, the bucket visited (`retainTo t0 (v + 1)`, the
  iterator past it): to `headA`, or after the last full bucket to `Prediction::own` (`rt_own`).

The shared lemmas, cut-independent (loop B's erase has the same code):

- `cellAt_move`, `byteOf_trunc8`, `apart_bytes`, `cell_noWrap`, `seed_own`, `lim_win`;
- `Mid.copy`: `Mid` after writing one own cell;
- `Rt.keepW`: `Rt` across a leaf, given `Mid`, the cursors' bytes and the body after it;
- `Rt.write1`: `Rt` after a leaf that writes one control byte;
- `rtDel_of`: `RtDel` from `erase`'s group windows;
- `body_erase`: the body after both bytes, `retainTo t0 (v + 1)`'s;
- `Rt.reiter`: `Rt` with a new iterator and body, the other ghosts kept.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdrAt Region)
open ProverAsm.Model.Execute (GPowTable Cell)
open ProverAsm.Model.Segments (SharedGPowTable foldHash predArgs)
open ProverAsm.Runtime.HashTable (RawTable ctrlLen bucketAt ctrlEmpty ctrlDeleted)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (cellTableBlock Within seedEntryAt)
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

/-! ## Bytes -/

/-- **A cell copied**: the 32 bytes at `a` those of a cell at `b`. -/
theorem cellAt_move {d d' : DataMem} {a b : BitVec 64} {x : Cell} (h : CellAt d b x)
    (he : ∀ i < cellBytes, d'.get? (a + BitVec.ofNat 64 i) = d.get? (b + BitVec.ofNat 64 i)) :
    CellAt d' a x := by
  have w : ∀ (o n v : Nat), o + n ≤ cellBytes → WordAt d (b + BitVec.ofNat 64 o) n v →
      WordAt d' (a + BitVec.ofNat 64 o) n v := fun o n v ho hw ↦
    hw.move fun i hi ↦ by rw [addr_add, addr_add]; exact he _ (by omega)
  have z : ∀ (y : BitVec 64), y = y + BitVec.ofNat 64 0 := fun y ↦ (BitVec.add_zero y).symm
  exact ⟨by rw [z a]; exact w 0 8 _ (by decide) (by rw [← z]; exact h.c0),
    w 8 8 _ (by decide) h.c1, w 16 8 _ (by decide) h.c2, w 24 4 _ (by decide) h.count,
    w 28 1 _ (by decide) h.state⟩

/-- A truncation's byte: the stores' `trunc .W8`. -/
theorem byteOf_trunc8 {x : BitVec 64} {u : UInt8} (h : x.setWidth 8 = u.toBitVec) :
    Sym.byteOf (UnOp.apply .trunc .W8 x) 0 = u := by
  apply UInt8.eq_of_toBitVec_eq
  rw [← h]
  apply BitVec.eq_of_toNat_eq
  show (UnOp.apply .trunc .W8 x).toNat / 2 ^ (8 * 0) % 2 ^ 8 = _
  rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  show ((x.setWidth 8).setWidth 64).toNat % 2 ^ 8 = (x.setWidth 8).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

/-- The bytes of a range apart from another, neither wrapping, are not in it. -/
theorem apart_bytes {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) {i : Nat} (hi : i < n) : ¬InRange b m (a + BitVec.ofNat 64 i) := by
  unfold NoWrap at ha hb
  rw [inRange_iff hb, toNat_add_ofNat a i (by omega)]
  unfold Apart at h
  omega

section
variable {T : Type} [Kraken.Labels] {c : Call T}

/-- **A cell does not wrap**: its page does not. -/
theorem cell_noWrap (he : c.Entry) {k : Nat} (hk : k < pageCells * c.n) :
    NoWrap (cellAddr c.pg k) cellBytes := by
  have hj : k / pageCells < c.n := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hk
  have h1 := he.pageNoWrap _ hj
  unfold NoWrap at h1 ⊢
  have hm := Nat.mod_lt k (show 0 < pageCells by decide)
  have : cellBytes * (k % pageCells) + cellBytes ≤ cellBytes * pageCells := by
    unfold cellBytes; omega
  have : 0 < cellBytes := by decide
  unfold cellAddr
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show cellBytes * (k % pageCells) < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- **A seed at or above `LOW` is an own cell** of its segment: its key `fp(a) + off`, `off` below
the stride, is in the frames `[fp(a), fp(b))`. -/
theorem seed_own (he : c.Entry) {cc : Nat} (hcc : cc < c.hi) {t0 : RawTable Nat Cell}
    (hr : t0.Rep foldHash (c.args0 cc)) {i : Nat} (hi : i ≤ t0.mask) (hf : t0.Full i)
    (hk : ProverAsm.Model.Segments.low ≤ t0.key i) :
    segOwn (seg0 c.s c.p c.bs cc) (t0.key i) = true := by
  have hm := hr.full i hi hf
  have hfind : ((predArgs c.p (c.ka cc)).find? (·.1 == t0.key i)).isSome := by
    have : c.args0 cc (t0.key i) = ((predArgs c.p (c.ka cc)).find? (·.1 == t0.key i)).map (·.2) :=
      rfl
    rw [this] at hm
    rcases h : (predArgs c.p (c.ka cc)).find? (·.1 == t0.key i) with _ | x
    · rw [h] at hm; cases hm
    · rw [h]; rfl
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hfind
  have hkx : x.1 = t0.key i := by simpa using List.find?_some hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hx)
  have hoff := he.offs a ha
  have hcc1 : cc + 1 < c.bs.length := Nat.lt_of_le_of_lt hcc he.hi
  have hab := he.incr cc (cc + 1) (by omega) hcc1
  have h2 := he.two cc (by omega)
  simp only at hkx
  simp only [segOwn, seg0, ProverAsm.Model.Segments.segInit,
    ProverAsm.Model.Segments.inRange, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
  left
  simp only [Call.ka, ProverAsm.Model.Segments.Prediction.start] at hkx ⊢
  rw [← hkx]
  have : c.p.at2.fp + (c.bs.getD cc 0 - 2) * c.p.stride + c.p.stride ≤
      c.p.at2.fp + (c.bs.getD (cc + 1) 0 - 2) * c.p.stride := by
    have : (c.bs.getD cc 0 - 2) * c.p.stride + c.p.stride ≤ (c.bs.getD (cc + 1) 0 - 2) * c.p.stride := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨Nat.max_le.mpr ⟨by omega, by rw [hkx]; exact hk⟩, ?_⟩
  exact Nat.lt_of_lt_of_le (by omega) (Nat.le_max_left _ _)

end

/-! ## A leaf's writes -/

/-- **A loop leaf's window writes**: the frame's, or bytes of a window (regions from 16), each
satisfying `R`. -/
theorem lim_win [Kraken.Labels] [Host] {A : Cut2} (hdir : A.dirty = lim0) {k : Nat}
    {g : Nat → BitVec 64} {d : MachineData} {R : BitVec 64 → Prop}
    (hR : ∀ r, 16 ≤ r → ∀ b n, (A.regions g)[r]? = some (b, n) → ∀ i < n, R (b + BitVec.ofNat 64 i))
    {a : BitVec 64} (h : InLim (A.envAt k g d) (limOf A) a) : InLim (A.envAt k g d) lim0 a ∨ R a := by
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
    obtain ⟨j, hj, rfl⟩ := addr_of_range (by omega) h2
    exact hR t h16 _ _ (by rw [Cut.regions_get, hrs]; rfl) j hj

section
variable {T : Type} [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T}

/-- **`Mid` after writing own cell `k`** (and the frame): the own cells `F` with `x` at `k`. -/
theorem Mid.copy (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region}
    {xb : List Region} {F : Nat → Cell} {d d' : MachineData} (h : Mid c cc σ' bl xb F d)
    (h1 : c.lo ≤ cc) (h2 : cc < c.hi) (hk : Kept d.dmem d'.dmem) {env : Env}
    (h0 : env.regions[0]? = some (c.fr.base, frameSize + 8)) {k : Nat} (hkn : k < pageCells * c.n)
    (ho : segOwn (seg0 c.s c.p c.bs cc) k = true)
    (hs : SameOutside d.dmem d'.dmem fun a ↦ InLim env lim0 a ∨ InRange (cellAddr c.pg k) cellBytes a)
    {x : Cell} (hx : CellAt d'.dmem (cellAddr c.pg k) x) :
    Mid c cc σ' bl xb (Function.update F k x) d' := by
  -- the cell's bytes: written by segment `cc`, off the done segments' footprint
  have hW : ∀ i < cellBytes, c.W (cellAddr c.pg k + BitVec.ofNat 64 i) := fun i hi ↦
    .inr ⟨cc, h1, h2, k, hkn, ho, inRange_of_lt _ hi⟩
  have hfoot : ∀ i < cellBytes, ¬DoneFoot c cc bl (cellAddr c.pg k + BitVec.ofNat 64 i) := by
    intro i hi
    obtain ⟨hsl, hoc⟩ := he.ownApart cc h1 h2 k hkn ho _ (inRange_of_lt _ hi)
    rintro (⟨c', h1', h2', hs' | ho'⟩ | ⟨b, hbm, hin⟩ | hK | hT | hR)
    · exact hsl ⟨c', h1', Nat.lt_trans h2' h2, hs'⟩
    · exact hoc c' h1' (Nat.lt_trans h2' h2) (Nat.ne_of_lt h2')
        (owned_own he h1' (Nat.lt_trans h2' h2) ho')
    · obtain ⟨j, hj, hje⟩ := inRange_addr hin
      refine (own_facts he h1 h2 hkn ho hi).2.1 ?_
      rw [hje]
      exact h.rt.heapish (List.mem_append_right _ hbm) j hj
    · exact (he.wOk _ (hW i hi)).1 (.inr (.inl hK))
    · exact (he.tabW hT).2.2.2 (hW i hi)
    · exact (kitRo_safe he hR).2.2.2.1 (hW i hi)
  have hsafe : ∀ a, (InLim env lim0 a ∨ InRange (cellAddr c.pg k) cellBytes a) → ByteSafe σ' a := by
    intro a ha
    rcases ha with ha | ha
    · obtain ⟨i, hi, rfl⟩ := inRange_addr (frame_write he h0 ha).2
      exact he.ok.safe_frame h.rt.own hi
    · obtain ⟨i, hi, rfl⟩ := inRange_addr ha
      refine ⟨fun hown ↦ (own_facts he h1 h2 hkn ho hi).2.1 (h.rt.own _ hown), ?_⟩
      rintro ⟨l, hl, j, hj, hje⟩
      exact he.wGot l hl j hj (hje ▸ hW i hi)
  have hfoot' : ∀ a, (InLim env lim0 a ∨ InRange (cellAddr c.pg k) cellBytes a) →
      ¬DoneFoot c cc bl a := by
    intro a ha
    rcases ha with ha | ha
    · exact fun hf ↦ (foot_facts he h2.le h.rt h.kept hf).2.2 (scratch_ret (frame_write he h0 ha).1)
    · obtain ⟨i, hi, rfl⟩ := inRange_addr ha
      exact hfoot i hi
  have hrt := h.rt.keep hs hk hsafe fun a ha ↦ by
    rcases ha with ha | ha
    · exact he.ok.mapped_scratchRet h.kept.toRel (scratch_ret (frame_write he h0 ha).1)
    · obtain ⟨i, hi, rfl⟩ := inRange_addr ha
      exact h.kept _ (own_facts he h1 h2 hkn ho hi).1
  refine ⟨hrt, h.kept.trans hk, (h.frame.trans hs).mono fun a ha ↦ ?_,
    done_keep h.done hs hfoot', h.table.keep hrt hs hfoot', h.tabApart, h.segDisj,
    fun F' hF k' hk' ho' ↦ ?_, h.xbFoot, h.xbDisj⟩
  · rcases ha with ha | ha
    · exact ha
    · rcases ha with ha | ha
      · exact .inr (.inl (frame_write he h0 ha).1)
      · exact .inr (.inr (.inl ⟨cc, h1, le_refl _, .inr ⟨k, hkn, ho, ha⟩⟩))
  · cases hF
    by_cases hkk : k' = k
    · subst hkk
      rw [Function.update_self]
      exact hx
    · rw [Function.update_of_ne hkk]
      have hap := cellsApart_of_pages he.pageNoWrap he.pagesApart hk' hkn hkk
      refine cellAt_of_same (h.cells F rfl k' hk' ho') fun i hi ↦ hs _ fun hr ↦ ?_
      rcases hr with hr | hr
      · exact (own_facts he h1 h2 hk' ho' hi).2.2 (scratch_ret (frame_write he h0 hr).1)
      · exact apart_bytes hap (cell_noWrap he hk') (cell_noWrap he hkn) hi hr

/-- **`Rt` across a leaf**: `Mid` after it, the cursors' bytes kept, the body after it given. -/
theorem Rt.keepW {g g' : Nat → BitVec 64} {cc : Nat} {cb sb : List Region}
    {t0 : RawTable Nat Cell} {G j0 v : Nat} {cf cf' : Nat → UInt8} {F F' : Nat → Cell}
    {d d' : MachineData} (h : Rt c g cc cb sb t0 G j0 v cf F d) (hid : ∀ j ∈ rtIdx, g' j = g j)
    (hmid : ∀ σ' bl, Mid c cc σ' bl (sb ++ cb) F d → Mid c cc σ' bl (sb ++ cb) F' d')
    (hcb : ∀ q ∈ cb, ∀ i < q.2,
      d'.dmem.get? (q.1 + BitVec.ofNat 64 i) = d.dmem.get? (q.1 + BitVec.ofNat 64 i))
    (hbody : BodyAt d.dmem (g 61) (retainTo t0 v) cf → BodyAt d'.dmem (g 61) (retainTo t0 v) cf')
    (hdf : d'.df = d.df) : Rt c g' cc cb sb t0 G j0 v cf' F' d' := by
  obtain ⟨⟨hlo, hhi, hg, hdf0, σ', bl, hm⟩, hpg, hsp, hcurs, hseeds, hrep, hI, hb, hpages⟩ := h
  have hkeep : ∀ j ∈ keepIdx, g' j = g j := fun j hj ↦ hid j (List.mem_append_left _ hj)
  have hi : ∀ j ∈ [39, 41, 42, 61, 62, 63, 64, 106, 107, 108, 109, 110, 111, 70, 71, 72, 73, 74,
      75, 76, 77], g' j = g j := fun j hj ↦ hid j (List.mem_append_right _ hj)
  have hsub : ∀ j ∈ [70, 71, 72, 75, 76, 77], j ∈ [39, 41, 42, 61, 62, 63, 64, 106, 107, 108, 109,
      110, 111, 70, 71, 72, 73, 74, 75, 76, 77] := by decide
  refine ⟨⟨hlo, hhi, hg.keep hkeep, hdf.trans hdf0, σ', bl, hmid σ' bl hm⟩,
    ⟨(hi 39 (by decide)).trans hpg.n, hpg.nlt, (hi 108 (by decide)).trans hpg.nf,
      (hi 109 (by decide)).trans hpg.dnf, (hi 110 (by decide)).trans hpg.fp,
      (hi 111 (by decide)).trans hpg.stride⟩,
    ⟨(hi 106 (by decide)).trans hsp.fp, (hi 107 (by decide)).trans hsp.stride⟩, ?_,
    ⟨(hi 62 (by decide)).trans hseeds.mask, (hi 63 (by decide)).trans hseeds.growth,
      (hi 64 (by decide)).trans hseeds.items, by rw [hi 61 (by decide)]; exact hseeds.blk⟩,
    hrep, by rw [hi 61 (by decide)]; exact hI.congr fun j hj ↦ hi j (hsub j hj),
    by rw [hi 61 (by decide)]; exact hbody hb,
    fun h ↦ ⟨(hi 73 (by decide)).trans (hpages h).1, (hi 74 (by decide)).trans (hpages h).2⟩⟩
  rcases hcurs with ⟨hn0, h41, h42, rfl⟩ | ⟨hpos, h41, h42, rfl, hfil⟩
  · exact .inl ⟨hn0, (hi 41 (by decide)).trans h41, (hi 42 (by decide)).trans h42, rfl⟩
  · refine .inr ⟨hpos, by rw [hi 41 (by decide)]; exact h41,
      by rw [hi 42 (by decide)]; exact h42, by rw [hi 41 (by decide), hi 42 (by decide)], ?_⟩
    rw [hi 41 (by decide)]
    exact hfil.keep fun i hi' ↦ hcb (g 41, c.blk) (by simp) i (by show i < 8 * c.nn; omega)

/-- The seeds' table's block, the table not empty, is apart from the cursors' blocks. -/
theorem blk_apart_cb {cc : Nat} {σ' : RtState} {bl : Nat → List Region} {cb : List Region}
    {F : Nat → Cell} {d : MachineData} {B : Region} (h : Mid c cc σ' bl ([B] ++ cb) F d)
    {q : Region} (hq : q ∈ cb) : Apart B.1 B.2 q.1 q.2 ∧ NoWrap B.1 B.2 ∧ NoWrap q.1 q.2 := by
  have hp := h.xbDisj.1.2
  rw [List.pairwise_append] at hp
  exact ⟨hp.2.2 B (by simp) q hq, h.xbDisj.1.1 B (by simp), h.xbDisj.1.1 q (by simp [hq])⟩

/-- **`Rt` after a leaf that writes one control byte** (and the frame): byte `p` of the control
bytes now `u`. -/
theorem Rt.write1 (he : c.Entry) {g g' : Nat → BitVec 64} {cc : Nat} {cb sb : List Region}
    {t0 : RawTable Nat Cell} {G j0 v : Nat} {cf : Nat → UInt8} {F : Nat → Cell}
    {d d' : MachineData} (h : Rt c g cc cb sb t0 G j0 v cf F d) (hid : ∀ j ∈ rtIdx, g' j = g j)
    (hk : Kept d.dmem d'.dmem) {env : Env}
    (h0 : env.regions[0]? = some (c.fr.base, frameSize + 8)) {p : Nat} (hp : p ≤ t0.mask + 16)
    (hs : SameOutside d.dmem d'.dmem fun a ↦ InLim env lim0 a ∨ a = g 61 + BitVec.ofNat 64 p)
    {u : UInt8} (hu : d'.dmem.get? (g 61 + BitVec.ofNat 64 p) = some u) (hdf : d'.df = d.df) :
    Rt c g' cc cb sb t0 G j0 v (Function.update cf p u) F d' := by
  obtain ⟨hlo, hhi, -, -, σ'0, bl0, hm0⟩ := h.seg
  obtain ⟨hsb, hbm, hnw, -⟩ := blk_live hm0 h.seeds.blk (h.iter.items_ne h.rep)
  have hmv : (retainTo t0 v).mask = t0.mask := (retainTo_rep h.rep v).2.2.2
  obtain ⟨b1, b2, b3⟩ := Args.blk_bounds hnw
  have hin : InRange (cellTableBlock (g 61) t0.mask).1 (cellTableBlock (g 61) t0.mask).2
      (g 61 + BitVec.ofNat 64 p) := by
    have := Args.within_inRange hnw (Args.blk_ctrl hnw (j := p) (n := 1) (by omega) (by decide))
      (i := 0) (by decide)
    rwa [BitVec.add_zero] at this
  -- the frame's bytes are not the block's
  have hfr : ∀ {σ' bl F} {dd : MachineData}, Mid c cc σ' bl (sb ++ cb) F dd → ∀ q ∈ sb ++ cb,
      ∀ i < q.2, ¬InLim env lim0 (q.1 + BitVec.ofNat 64 i) := fun hm q hq i hi hin' ↦ by
    obtain ⟨-, hr⟩ := frame_write he h0 hin'
    obtain ⟨t, ht, hte⟩ := inRange_addr hr
    exact Fr.heapish_not_clean (hm.rt.heapish (List.mem_append_left _ hq) i hi)
      he.ok.frame_clean ht hte
  refine h.keepW hid (fun σ' bl hm ↦ hm.leaf_inBlk he hlo hhi hk h0 hbm (hs.mono fun a ha ↦ by
      rcases ha with ha | ha
      · exact .inl ha
      · exact .inr (by rw [ha]; exact hin))) (fun q hq i hi ↦ hs _ fun ha ↦ ?_) (fun hb ↦ ?_) hdf
  · rcases ha with ha | ha
    · exact hfr hm0 q (List.mem_append_right _ hq) i hi ha
    · rw [hsb] at hm0
      obtain ⟨hap, hnwB, hnwq⟩ := blk_apart_cb hm0 hq
      exact apart_bytes (Apart.symm' hap) hnwq hnwB hi (by rw [ha]; exact hin)
  · refine hb.write1 (by rw [hmv]; exact hnw) (by rw [hmv]; exact hp) hu fun a ha hne ↦ hs _ ?_
    rintro (ha' | ha')
    · rw [hmv] at ha
      obtain ⟨i, hi, rfl⟩ := inRange_addr ha
      exact hfr hm0 _ hbm i hi ha'
    · exact hne ha'

/-- **`Rt` with a new iterator and body**, the other ghosts kept. -/
theorem Rt.reiter {g g' : Nat → BitVec 64} {cc : Nat} {cb sb : List Region}
    {t0 : RawTable Nat Cell} {G j0 v G' j1 v' : Nat} {cf cf' : Nat → UInt8} {F : Nat → Cell}
    {d : MachineData} (h : Rt c g cc cb sb t0 G j0 v cf F d)
    (hid : ∀ j ∈ keepIdx ++ [39, 41, 42, 61, 62, 63, 64, 106, 107, 108, 109, 110, 111, 73, 74],
      g' j = g j)
    (hI : Iter t0 (g 61) g' G' j1 v') (hb : BodyAt d.dmem (g 61) (retainTo t0 v') cf') :
    Rt c g' cc cb sb t0 G' j1 v' cf' F d := by
  obtain ⟨⟨hlo, hhi, hg, hdf0, σ', bl, hm⟩, hpg, hsp, hcurs, hseeds, hrep, -, -, hpages⟩ := h
  have hkeep : ∀ j ∈ keepIdx, g' j = g j := fun j hj ↦ hid j (List.mem_append_left _ hj)
  have hi : ∀ j ∈ [39, 41, 42, 61, 62, 63, 64, 106, 107, 108, 109, 110, 111, 73, 74],
      g' j = g j := fun j hj ↦ hid j (List.mem_append_right _ hj)
  refine ⟨⟨hlo, hhi, hg.keep hkeep, hdf0, σ', bl, hm⟩,
    ⟨(hi 39 (by decide)).trans hpg.n, hpg.nlt, (hi 108 (by decide)).trans hpg.nf,
      (hi 109 (by decide)).trans hpg.dnf, (hi 110 (by decide)).trans hpg.fp,
      (hi 111 (by decide)).trans hpg.stride⟩,
    ⟨(hi 106 (by decide)).trans hsp.fp, (hi 107 (by decide)).trans hsp.stride⟩, ?_,
    ⟨(hi 62 (by decide)).trans hseeds.mask, (hi 63 (by decide)).trans hseeds.growth,
      (hi 64 (by decide)).trans hseeds.items, by rw [hi 61 (by decide)]; exact hseeds.blk⟩,
    hrep, by rw [hi 61 (by decide)]; exact hI, by rw [hi 61 (by decide)]; exact hb,
    fun h ↦ ⟨(hi 73 (by decide)).trans (hpages h).1, (hi 74 (by decide)).trans (hpages h).2⟩⟩
  rcases hcurs with ⟨hn0, h41, h42, rfl⟩ | ⟨hpos, h41, h42, rfl, hfil⟩
  · exact .inl ⟨hn0, (hi 41 (by decide)).trans h41, (hi 42 (by decide)).trans h42, rfl⟩
  · exact .inr ⟨hpos, by rw [hi 41 (by decide)]; exact h41,
      by rw [hi 42 (by decide)]; exact h42, by rw [hi 41 (by decide), hi 42 (by decide)],
      by rw [hi 41 (by decide)]; exact hfil⟩

end

/-! ## `erase` -/

section
variable [Kraken.Labels] {E : Env} {t : RawTable Nat Cell} {i : Nat}

/-- **`erase`'s values** from its two group windows (the group before bucket `i` at region 16,
the group at it at region 17): the byte (ghost 92's low byte) and `growth_left` (93), `g71` the
old `growth_left`. -/
theorem rtDel_of (hb : CtrlAt E 16 t (RawTable.beforeOf t.mask i)) (ha : CtrlAt E 17 t i)
    {g71 : BitVec 64} (h71 : (Sym.var 71).eval E = g71) (hg : g71.toNat = t.growth)
    (hlt : t.growth + 1 < 2 ^ 64) :
    ((ctrlS 16 17).eval E).setWidth 8 = (t.eraseCtrl i).toBitVec ∧
      ((growS 16 17 (.var 71)).eval E).toNat = (t.erase i).growth := by
  refine ⟨ctrl_eval hb ha, ?_⟩
  rw [grow_eval _ hb ha, h71]
  simp only [RawTable.erase]
  cases t.eraseDel i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.toNat_add, hg, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt hlt]
  · simp only [↓reduceIte, hg]

end

/-- `erase`'s byte is not a full one. -/
theorem eraseCtrl_not_full (t : RawTable Nat Cell) (i : Nat) : ¬(t.eraseCtrl i).toNat < 0x80 := by
  unfold RawTable.eraseCtrl
  split <;> decide

/-- **The body after both of `erase`'s bytes** (bucket `i`'s, at `i`, and its mirror's) is that of
the table after `erase i`. -/
theorem body_erase {d : DataMem} {ctrl : BitVec 64} {t : RawTable Nat Cell} {i : Nat}
    (h : BodyAt d ctrl t (Function.update (Function.update t.ctrl i (t.eraseCtrl i))
      (RawTable.beforeOf t.mask i + 16) (t.eraseCtrl i))) :
    BodyAt d ctrl (t.erase i) (t.erase i).ctrl := by
  have hc : ∀ x, Function.update (Function.update t.ctrl i (t.eraseCtrl i))
      (RawTable.beforeOf t.mask i + 16) (t.eraseCtrl i) x = (t.erase i).ctrl x := fun x ↦ by
    rw [RawTable.erase_ctrl]
    show _ = if x = i ∨ x = RawTable.beforeOf t.mask i + 16 then _ else _
    simp only [Function.update_apply]
    by_cases h1 : x = RawTable.beforeOf t.mask i + 16 <;> by_cases h2 : x = i <;> simp [h1, h2]
  refine (h.sub (t' := t.erase i) rfl (fun x _ hf ↦ ?_) rfl rfl).congr fun x _ ↦ hc x
  show (t.ctrl x).toNat < 0x80
  have hf' : ((t.erase i).ctrl x).toNat < 0x80 := hf
  rw [← hc x] at hf'
  simp only [Function.update_apply] at hf'
  split at hf'
  · exact absurd hf' (eraseCtrl_not_full t i)
  · split at hf'
    · exact absurd hf' (eraseCtrl_not_full t i)
    · exact hf'

/-! ## The steps -/

section
variable {T : Type} [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

omit [GPowTable T] [SharedGPowTable T] [Host] in
/-- One byte of a window: an `InLim` of `[(r, 0, 1)]` is the window's base. -/
theorem inLim_one {env : Env} {r : Nat} {b : BitVec 64} (hr : env.regions[r]? = some (b, 1))
    {a : BitVec 64} (h : InLim env [(r, 0, 1)] a) : a = b := by
  obtain ⟨q, hq, b', sz, hb, h1, h2⟩ := h
  simp only [List.mem_singleton] at hq
  subst hq
  rw [hr, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  apply BitVec.eq_of_toNat_eq
  simp only at h1 h2
  omega

/-- **The seed copied** (node 15): the seed's 32 bytes to its own cell, to `eraseA` with the
bucket's index (ghost 88) and the group before it (89). -/
theorem copyA_step (hp : Placed code k) (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 15) copyA (LoopA (PrC c)) g st) :
    Goal k ρ c 15 g st := by
  obtain ⟨⟨cc, cb, sb, t0, G, j0, v, j, hrt, hcur, hkey, hcp⟩, h26⟩ := hA.p
  have hrt0 := hrt
  obtain ⟨⟨hlo, hhi, hg, hdf, σ', bl, hmid⟩, -, -, -, hseeds, hrep, hI, hbody, -⟩ := hrt0
  set E := copyA.envAt k g st.data with hE
  set i := 16 * G + j with hi
  have h0 := region0 (B := copyA) rfl hA
  have hcc : cc ≠ 0 := fun h ↦ h26 (by rw [hg.c26, h])
  obtain ⟨hsb, hbm, hnw, hlt63⟩ := blk_live hmid hseeds.blk (hI.items_ne hrep)
  obtain ⟨b1, b2, b3⟩ := Args.blk_bounds hnw
  have hmask63 : t0.mask < 2 ^ 63 := by simp only [cellTableBlock] at hlt63; omega
  obtain ⟨hil, -⟩ := retainTo_fullAt hrep hcur.nth
  have h40i : 40 * i < 2 ^ 63 := by simp only [cellTableBlock] at hlt63; omega
  have hf0 : t0.Full i := (of_mem_fullList (List.mem_of_getElem? hcur.nth)).2
  obtain ⟨-, hkey', hval', hmv⟩ := retainTo_rep hrep v
  -- the seed's entry and its cell's address
  have hent : seedEntryAt st.data.dmem (bucketAt (g 61) 40 i) (t0.key i) (t0.val i) := by
    have := hbody.elems i (by rw [hmv]; exact hil) (retainTo_fullAt hrep hcur.nth).2
    rwa [hkey', hval'] at this
  have hkn : t0.key i < pageCells * c.n := by
    have := hkey.pageLt
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm] at this
    exact this
  have hown := seed_own he hhi hrep hil hf0 hkey.ge
  -- the windows: the seed's cell (region 16) and the own cell (region 17)
  have h16 : E.regions[16]? = some (g 87, 32) := by
    show (copyA.regions g)[16]? = _
    rw [Cut.regions_get]; rfl
  have h17 : E.regions[17]? = some (g 90, 32) := by
    show (copyA.regions g)[17]? = _
    rw [Cut.regions_get]; rfl
  have hB := (Args.blk_bucket hnw hil).2
  have h40 : (40 * i) < 2 ^ 64 := by omega
  have hb16 : E.base 16 = bucketAt (g 61) 40 i + 8#64 := by
    have ha := hA.m.aliases (.var 84) 16 32 rfl
    have e : bucketAt (g 61) 40 i + 8#64 + BitVec.ofInt 64 32 = g 84 := by
      rw [hcp.bend, BitVec.add_assoc, show (8#64 + BitVec.ofInt 64 32) = BitVec.ofNat 64 40 from rfl]
      apply BitVec.eq_of_toNat_eq
      have hBt : (bucketAt (g 61) 40 i).toNat + 40 < 2 ^ 64 := by rw [hB]; omega
      rw [toNat_add_ofNat (bucketAt (g 61) 40 i) 40 hBt, hB, BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h40]; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt h40]
      omega
    have := congrArg (· - BitVec.ofInt 64 32) (ha.symm.trans (e.symm.trans rfl))
    simpa only [BitVec.add_sub_cancel] using this
  have hb17 : E.base 17 = cellAddr c.pg (t0.key i) := by
    have ha := hA.m.aliases (.bin .add .W64 (.var 85) (.var 86)) 17 0 rfl
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at ha
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at ha
    rw [← ha]
    show g 85 + g 86 = _
    rw [hcp.page, hcp.off]
    rfl
  have h87 : g 87 = E.base 16 := (Env.base_eq h16).symm
  have h90 : g 90 = E.base 17 := (Env.base_eq h17).symm
  have hk : ∀ {d : MachineData} {S : SState}, Match E S d → Kept st.data.dmem d.dmem :=
    fun hm ↦ hm.kept_ro hA.wf
  refine At2.walkE hρ.ok hp hA (hρ.cutM he hA rfl rfl (by decide) hg hhi fun r hr b n hbn t ht ↦ by
    have hr18 : r < 18 := by
      have := regions_lt (B := copyA.toCut) hbn
      simpa [copyA, rcut, entryRs, envRs] using this
    rcases (show r = 16 ∨ r = 17 by omega) with rfl | rfl
    · rw [show (copyA.regions g)[16]? = _ from h16] at hbn
      cases hbn
      refine (hρ.block he hhi.le hmid hbm ?_).imp_right fun h _ ↦ h
      rw [h87, hb16, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
      exact Args.within_inRange (q := cellTableBlock (g 61) t0.mask) hnw ((show ∀ (b : BitVec 64) (Q : BitVec 64 × Nat), NoWrap Q.1 Q.2 → Args.Within b 40 Q → Args.Within (b + BitVec.ofNat 64 8) 32 Q from
        fun b Q hq hw ↦ by
          unfold Args.Within at hw ⊢
          unfold NoWrap at hq
          rw [toNat_add_ofNat b 8 (by omega)]
          omega) _ _ hnw (Args.blk_bucket hnw hil).1) ht
    · rw [show (copyA.regions g)[17]? = _ from h17] at hbn
      cases hbn
      rw [h90, hb17]
      exact (hρ.own _ _ (.inr ⟨cc, hlo, hhi, _, hkn, hown, inRange_of_lt _ ht⟩)).imp_right fun h _ ↦ h) wCopyA ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _hc, hpc⟩ ↦ ?_, trivial⟩
  have hm : Match E wCopyA.S0 st1.data := hm
  have hpc : st1.pc = Host.addrOf (k + eraseA.i) := hpc
  -- the leaf writes the own cell only
  have hs : SameOutside st.data.dmem st1.data.dmem fun a ↦
      InLim E lim0 a ∨ InRange (cellAddr c.pg (t0.key i)) cellBytes a :=
    (hm.sameOutside_within hA.wf wr_cAS0).mono fun a ha ↦ .inr (by
      obtain ⟨q, hq, b, sz, hb, ha1, ha2⟩ := ha
      simp only [List.mem_singleton] at hq
      subst hq
      rw [h17, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨o, ho, rfl⟩ := addr_of_range (by simpa using ha1) ha2
      rw [h90, hb17]
      exact inRange_of_lt _ ho)
  -- the cell's bytes are the seed's
  have hcell : CellAt st1.data.dmem (cellAddr c.pg (t0.key i)) (t0.val i) := by
    refine cellAt_move hent.2 fun o ho ↦ ?_
    have hfw : findWrite 17 o wCopyA.S0.mem = some (.load 16 (8 * (o / 8)) 8, o % 8) := by
      rw [ok_retainLeaves.2.1]
      unfold cellBytes at ho
      interval_cases o <;> rfl
    have hmem := hm.mem 17 (g 90) 32 h17 o ho
    unfold memByte at hmem
    rw [hfw] at hmem
    rw [← hb17, ← h90, hmem]
    show some (Sym.byteOf (E.load 16 (8 * (o / 8)) 8) (o % 8)) = _
    rw [byteOf_load (Nat.mod_lt _ (by decide)) (le_refl _), Nat.div_add_mod, ← hb16]
    have hmap := hA.wf.mapped 16 (g 87) 32 h16 o ho
    rw [h87] at hmap
    show some ((E.mem0.get? _).getD 0) = E.mem0.get? _
    rcases hx : E.mem0.get? (E.base 16 + BitVec.ofNat 64 o) with _ | x
    · rw [hx] at hmap; cases hmap
    · rfl
  -- the ghosts
  set g' := gOf (σOf copyA eraseA wCopyA.S0) E with hg'
  have cid : ∀ j ∈ rtIdx ++ [79], (σE (.var 84)).lookup j = none := by decide
  have hid : ∀ j ∈ rtIdx ++ [79], g' j = g j := fun j hj ↦ gOf_id sig_cAeA (cid j hj)
  have hidR : ∀ j ∈ rtIdx, g' j = g j := fun j hj ↦ hid j (List.mem_append_left _ hj)
  have hsameB : ∀ q ∈ sb ++ cb, ∀ i < q.2,
      st1.data.dmem.get? (q.1 + BitVec.ofNat 64 i) = st.data.dmem.get? (q.1 + BitVec.ofNat 64 i) :=
    fun q hq o ho ↦ hs _ fun ha ↦ by
      rcases ha with ha | ha
      · obtain ⟨-, hr⟩ := frame_write he h0 ha
        obtain ⟨t, ht, hte⟩ := inRange_addr hr
        exact Fr.heapish_not_clean (hmid.rt.heapish (List.mem_append_left _ hq) o ho)
          he.ok.frame_clean ht hte
      · obtain ⟨t, ht, hte⟩ := inRange_addr ha
        refine (own_facts he hlo hhi hkn hown ht).2.1 ?_
        rw [← hte]
        exact hmid.rt.heapish (List.mem_append_left _ hq) o ho
  have hrt1 : Rt c g' cc cb sb t0 G j0 v (retainTo t0 v).ctrl (retCells c cc t0 (v + 1)) st1.data := by
    rw [retCells_copy hrep hcur.nth hcc hkey.ge]
    refine hrt.keepW hidR (fun σ' bl hm' ↦ hm'.copy he hlo hhi (hk hm) h0 hkn hown hs hcell)
      (fun q hq ↦ hsameB q (List.mem_append_right _ hq)) (fun hb ↦ hb.keep (by rw [hmv]; exact hnw)
        (by rw [hmv]; exact hsameB _ hbm)) hm.df
  obtain ⟨-, -, hg1, -, σ1, bl1, hmid1⟩ := hrt1.seg
  -- the next cut's windows: the group before the bucket and the group at it
  have hidx : (idxS (.var 84)).eval E = BitVec.ofNat 64 i :=
    idx_eval h40i (by rw [show (Sym.var 84).eval E = g 84 from rfl, hcp.bend]; rfl)
  obtain ⟨n, hn⟩ := hrep.shape.pow2
  have hn64 : n ≤ 64 := by
    by_contra hlt
    have : 2 ^ 65 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hbef : (beforeS (.var 84)).eval E = BitVec.ofNat 64 (RawTable.beforeOf t0.mask i) :=
    before_eval h40i (by rw [show (Sym.var 84).eval E = g 84 from rfl, hcp.bend]; rfl) hn hn64
      hseeds.mask
  have hbl : RawTable.beforeOf t0.mask i ≤ t0.mask :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  have g88 : g' 88 = BitVec.ofNat 64 i := by rw [hg', gOf_ch sig_cAeA rfl]; exact hidx
  have g89 : g' 89 = BitVec.ofNat 64 (RawTable.beforeOf t0.mask i) := by
    rw [hg', gOf_ch sig_cAeA rfl]; exact hbef
  have g94 : g' 94 = g 61 + BitVec.ofNat 64 (RawTable.beforeOf t0.mask i) := by
    rw [hg', gOf_ch sig_cAeA rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [← hbef]; rfl
  have g95 : g' 95 = g 61 + BitVec.ofNat 64 i := by
    rw [hg', gOf_ch sig_cAeA rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [← hidx]; rfl
  have hwin' : ∀ p ∈ [(94, 16), (95, 16)], 0 < p.2 ∧ Within (g' p.1) p.2
      (cellTableBlock (g 61) t0.mask) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl)
    · exact ⟨by decide, by rw [g94]; exact Args.blk_ctrl hnw (by omega) (by decide)⟩
    · exact ⟨by decide, by rw [g95]; exact Args.blk_ctrl hnw (by omega) (by decide)⟩
  have hbg : BaseG c g' := (base_of rfl rfl he hA).keep fun j hj ↦
    hidR j (List.mem_append_left _ hj)
  have hfr : Fresh2 c.m0 st1.data c.Out eraseA g' 16 :=
    fresh_blk he rfl hbg hg1 hhi hmid1.rt hbm hwin' (by decide) (by decide)
  -- the leaf's writes: the frame, the seed's window (the block), the own cell (outer memory)
  have hwinR : ∀ a, InLim E (limOf copyA) a →
      InLim E lim0 a ∨ c.fr.Heapish a ∨ c.Out a := fun a ha ↦ by
    refine (lim_win rfl (R := fun a ↦ c.fr.Heapish a ∨ c.Out a) (fun r hr b n hb o ho ↦ ?_) ha)
    obtain ⟨p, hp, rfl, rfl⟩ := win_of (B := copyA) rfl hr hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · left
      have hw : Within (g 87) 32 (cellTableBlock (g 61) t0.mask) := by
        rw [h87, hb16]
        obtain ⟨⟨w1, w2⟩, -⟩ := Args.blk_bucket hnw hil
        have e8 : (bucketAt (g 61) 40 i + 8#64).toNat = (bucketAt (g 61) 40 i).toNat + 8 :=
          toNat_add_ofNat (bucketAt (g 61) 40 i) 8 (by rw [hB]; have := (g 61).isLt; omega)
        exact ⟨by rw [e8, b3, hB]; omega, by rw [e8]; omega⟩
      obtain ⟨t, ht, hte⟩ := inRange_addr (Args.within_inRange hnw hw ho)
      rw [hte]
      exact hmid.rt.heapish (List.mem_append_left _ hbm) t ht
    · right
      exact .inr (.inl ⟨cc, hlo, hhi, t0.key i, hkn, hown, by rw [h90, hb17]; exact inRange_of_lt _ ho⟩)
  have hBn : At2 k c.m0 frameSize c.Out (heap c 16) eraseA (LoopA (PrE c)) g' st1 := by
    have hok := edge_cAeA
    unfold loopEdge at hok
    rw [Bool.and_eq_true] at hok
    obtain ⟨hok, hcv⟩ := hok
    have hB' : At2 k c.m0 frameSize c.Out (fun g a ↦ heap c 16 g a ∨ c.Out a) eraseA
        (LoopA (PrE c)) g' st1 := by
      refine hA.next hm hpc hok hfr (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun a ha ↦ ?_) ?_
      · simp only [eraseA, rcut, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hx | rfl | rfl
        · exact aliases_preArgs hg1 rfl (regions15 rfl _) (fun _ ↦ rfl) x
            (by simpa [preArgs] using hx)
        · show g' 61 + g' 89 = _
          rw [Env.base_eq (show (eraseA.regions g')[16]? = some (g' 94, 16) by
            rw [Cut.regions_get]; rfl), hid 61 (by decide), g89, g94,
            show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        · show g' 61 + g' 88 = _
          rw [Env.base_eq (show (eraseA.regions g')[17]? = some (g' 95, 16) by
            rw [Cut.regions_get]; rfl), hid 61 (by decide), g88, g95,
            show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      · simp only [eraseA, rcut, List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        show (g' 39).toNat < _
        rw [hid 39 (by decide), hrt.pred.n, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := hrt.pred.nlt; omega)]
        exact hrt.pred.nlt
      · rcases ha with ha | ha
        · rw [inLim_append] at ha
          rcases ha with ha | ha
          · exact .inl (covered_all (fun _ _ ↦ rfl) hcv ha)
          · rcases hwinR a ha with ha | ha | ha
            · exact .inl (covered_all (fun _ _ ↦ rfl) hcv ha)
            · exact .inr (.inl (.inl ha))
            · exact .inr (.inr ha)
        · exact .inr (.inl ha)
      · refine ⟨⟨cc, cb, sb, t0, G, j0, v, j, hrt1,
          ⟨hcur.ge, hcur.lt, hcur.bit, hcur.first, hcur.nth, (hid 79 (by decide)).trans hcur.g79⟩,
          ⟨g88, g89, by simp only [keepSeed, decide_eq_false_iff_not, Nat.not_lt]; exact hkey.ge⟩⟩,
          fun h ↦ h26 ((hid 26 (by decide)).symm.trans h)⟩
    exact ⟨hB'.pc, hB'.fixed, hB'.wf, hB'.m, hB'.kept, hB'.frame.mono fun a ha ↦ by
      rcases ha with ha | (ha | ha) | ha | ha
      · exact .inl ha
      · exact .inr (.inl ha)
      · exact .inr (.inr (.inl ha))
      · exact .inr (.inr (.inl ha))
      · exact .inr (.inr (.inr ha)), hB'.outer, hB'.born, hB'.p⟩
  have hB2 : (2 : Nat) ^ 68 > 0 := Nat.two_pow_pos _
  exact .done _ (.inr ⟨16, g', hBn, μ_inner (j := 15) (j' := 16) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hid 26 (by decide)) (by
      rw [(inner_A g').2.2.2.2.1, (inner_A g).2.2.2.1, hid 72 (by decide)]
      generalize (2 : Nat) ^ 68 = B at *
      omega)⟩)

/-- **`erase`'s group loads** (node 16): the byte it writes and the new `growth_left`
(`RtDel`), to `delA`. -/
theorem eraseA_step (hp : Placed code k) (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 16) eraseA (LoopA (PrE c)) g st) :
    Goal k ρ c 16 g st := by
  obtain ⟨⟨cc, cb, sb, t0, G, j0, v, j, hrt, hcur, her⟩, h26⟩ := hA.p
  have hrt0 := hrt
  obtain ⟨⟨hlo, hhi, hg, hdf, σ', bl, hmid⟩, -, -, -, hseeds, hrep, hI, hbody, -⟩ := hrt0
  set E := eraseA.envAt k g st.data with hE
  set i := 16 * G + j with hi
  have h0 := region0 (B := eraseA) rfl hA
  obtain ⟨hsb, hbm, hnw, hlt63⟩ := blk_live hmid hseeds.blk (hI.items_ne hrep)
  obtain ⟨b1, b2, b3⟩ := Args.blk_bounds hnw
  have hmask63 : t0.mask < 2 ^ 63 := by simp only [cellTableBlock] at hlt63; omega
  obtain ⟨hil, -⟩ := retainTo_fullAt hrep hcur.nth
  obtain ⟨⟨m', hrep'⟩, -, -, hmv⟩ := retainTo_rep hrep v
  have hbl : RawTable.beforeOf t0.mask i ≤ t0.mask :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  -- the windows: the group before the bucket (16) and the group at it (17)
  have h16 : E.regions[16]? = some (g 94, 16) := by
    show (eraseA.regions g)[16]? = _
    rw [Cut.regions_get]; rfl
  have h17 : E.regions[17]? = some (g 95, 16) := by
    show (eraseA.regions g)[17]? = _
    rw [Cut.regions_get]; rfl
  have hb16 : E.base 16 = g 61 + BitVec.ofNat 64 (RawTable.beforeOf t0.mask i) := by
    have ha := hA.m.aliases (.bin .add .W64 (.var 61) (.var 89)) 16 0 rfl
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at ha
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at ha
    rw [← ha]
    show g 61 + g 89 = _
    rw [her.before]
  have hb17 : E.base 17 = g 61 + BitVec.ofNat 64 i := by
    have ha := hA.m.aliases (.bin .add .W64 (.var 61) (.var 88)) 17 0 rfl
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at ha
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at ha
    rw [← ha]
    show g 61 + g 88 = _
    rw [her.idx]
  have hcB : CtrlAt E 16 (retainTo t0 v) (RawTable.beforeOf (retainTo t0 v).mask i) :=
    ctrlAt_of (by rw [hmv]; exact hb16) hbody (by rw [hmv]; simp only [ctrlLen]; omega)
      fun _ _ ↦ rfl
  have hcA : CtrlAt E 17 (retainTo t0 v) i :=
    ctrlAt_of hb17 hbody (by rw [hmv]; simp only [ctrlLen]; omega) fun _ _ ↦ rfl
  have hgr := (growth_items_le hrep').1
  have hdel := rtDel_of hcB hcA rfl hI.growth (by rw [hmv] at hgr; omega)
  have hwin : ∀ r, 16 ≤ r → ∀ b n, (eraseA.regions g)[r]? = some (b, n) →
      Within b n (cellTableBlock (g 61) t0.mask) := fun r hr b n hb ↦ by
    obtain ⟨p, hp, rfl, rfl⟩ := win_of (B := eraseA) rfl hr hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [← Env.base_eq h16, hb16]; exact Args.blk_ctrl hnw (by omega) (by decide)
    · rw [← Env.base_eq h17, hb17]; exact Args.blk_ctrl hnw (by omega) (by decide)
  have hheap : ∀ a, InRange (cellTableBlock (g 61) t0.mask).1 (cellTableBlock (g 61) t0.mask).2 a →
      c.fr.Heapish a := fun a ha ↦ by
    obtain ⟨t, ht, rfl⟩ := inRange_addr ha
    exact hmid.rt.heapish (List.mem_append_left _ hbm) t ht
  refine At2.walkE hρ.ok hp hA (hρ.cutB he hA rfl rfl (by decide) hg hhi hmid fun r hr b n hb ↦ ⟨_, hbm, fun i hi ↦ Args.within_inRange hnw (hwin r hr b n hb) hi⟩) wEraseA ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _hc, hpc⟩ ↦ ?_, trivial⟩
  have hm : Match E wEraseA.S0 st1.data := hm
  have hpc : st1.pc = Host.addrOf (k + delA.i) := hpc
  have hs := hm.sameOutside_within hA.wf wr_eAS0
  set g' := gOf (σOf eraseA delA wEraseA.S0) E with hg'
  have cid : ∀ j ∈ rtIdx ++ [79, 88, 89], σED.lookup j = none := by decide
  have hid : ∀ j ∈ rtIdx ++ [79, 88, 89], g' j = g j := fun j hj ↦ gOf_id sig_eAdA (cid j hj)
  have hidR : ∀ j ∈ rtIdx, g' j = g j := fun j hj ↦ hid j (List.mem_append_left _ hj)
  have hrt1 := Rt.leaf he hrt hidR (hm.kept_ro hA.wf) h0 hs hm.df
  obtain ⟨-, -, hg1, -, σ1, bl1, hmid1⟩ := hrt1.seg
  have g96 : g' 96 = g 61 + BitVec.ofNat 64 i := by
    rw [hg', gOf_ch sig_eAdA rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show g 61 + g 88 = _
    rw [her.idx]
  have hbg : BaseG c g' := (base_of rfl rfl he hA).keep fun j hj ↦
    hidR j (List.mem_append_left _ hj)
  have hfr : Fresh2 c.m0 st1.data c.Out delA g' 16 :=
    fresh_blk he rfl hbg hg1 hhi hmid1.rt hbm (by
      simp only [List.mem_singleton]
      rintro p rfl
      exact ⟨by decide, by rw [g96]; exact Args.blk_ctrl hnw (by omega) (by decide)⟩)
      (by decide) (fun _ _ _ ↦ rfl)
  have hB := rt_next (A := eraseA) (B := delA) (winB := [(96, 1)])
    (al := [(.bin .add .W64 (.var 61) (.var 88), 16, 0)]) (bd := []) (j' := 17)
    (P' := LoopA (PrD c)) rfl rfl rfl rfl rfl hA hm hpc edge_eAdA hg1 hrt1.pred hfr
    (fun x hx ↦ by
      simp only [List.mem_singleton] at hx
      subst hx
      show g' 61 + g' 88 = _
      rw [Env.base_eq (show (delA.regions g')[16]? = some (g' 96, 1) by
        rw [Cut.regions_get]; rfl), hid 61 (by decide), hid 88 (by decide), g96, her.idx,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
    (fun _ h ↦ nomatch h) hnw hwin hheap
    ⟨⟨cc, cb, sb, t0, G, j0, v, j, hrt1,
      ⟨hcur.ge, hcur.lt, hcur.bit, hcur.first, hcur.nth, (hid 79 (by decide)).trans hcur.g79⟩,
      ⟨(hid 88 (by decide)).trans her.idx, (hid 89 (by decide)).trans her.before,
        her.drop⟩,
      ⟨by rw [gOf_ch sig_eAdA rfl]; exact hdel.1, by rw [gOf_ch sig_eAdA rfl]; exact hdel.2⟩⟩,
      fun h ↦ h26 ((hid 26 (by decide)).symm.trans h)⟩
  exact .done _ (.inr ⟨17, g', hB, μ_inner (j := 16) (j' := 17) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hid 26 (by decide)) (by
      rw [(inner_A g').2.2.2.2.2.1, (inner_A g).2.2.2.2.1, hid 72 (by decide)]
      have : (2 : Nat) ^ 68 > 0 := Nat.two_pow_pos _
      generalize (2 : Nat) ^ 68 = B at *
      omega)⟩)

/-- **The bucket's control byte** (node 17): written, to its mirror (`mirA`). -/
theorem delA_step (hp : Placed code k) (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 17) delA (LoopA (PrD c)) g st) :
    Goal k ρ c 17 g st := by
  obtain ⟨⟨cc, cb, sb, t0, G, j0, v, j, hrt, hcur, her, hdel⟩, h26⟩ := hA.p
  have hrt0 := hrt
  obtain ⟨⟨hlo, hhi, hg, hdf, σ', bl, hmid⟩, -, -, -, hseeds, hrep, hI, hbody, -⟩ := hrt0
  set E := delA.envAt k g st.data with hE
  set i := 16 * G + j with hi
  have h0 := region0 (B := delA) rfl hA
  obtain ⟨hsb, hbm, hnw, hlt63⟩ := blk_live hmid hseeds.blk (hI.items_ne hrep)
  obtain ⟨b1, b2, b3⟩ := Args.blk_bounds hnw
  obtain ⟨hil, -⟩ := retainTo_fullAt hrep hcur.nth
  have hbl : RawTable.beforeOf t0.mask i ≤ t0.mask :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  have h16 : E.regions[16]? = some (g 96, 1) := by
    show (delA.regions g)[16]? = _
    rw [Cut.regions_get]; rfl
  have hb16 : g 96 = g 61 + BitVec.ofNat 64 i := by
    have ha := hA.m.aliases (.bin .add .W64 (.var 61) (.var 88)) 16 0 rfl
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at ha
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, Env.base_eq h16] at ha
    rw [← ha]
    show g 61 + g 88 = _
    rw [her.idx]
  have hwin : ∀ r, 16 ≤ r → ∀ b n, (delA.regions g)[r]? = some (b, n) →
      Within b n (cellTableBlock (g 61) t0.mask) := fun r hr b n hb ↦ by
    obtain ⟨p, hp, rfl, rfl⟩ := win_of (B := delA) rfl hr hb
    simp only [List.mem_singleton] at hp
    subst hp
    rw [hb16]; exact Args.blk_ctrl hnw (by omega) (by decide)
  have hheap : ∀ a, InRange (cellTableBlock (g 61) t0.mask).1 (cellTableBlock (g 61) t0.mask).2 a →
      c.fr.Heapish a := fun a ha ↦ by
    obtain ⟨t, ht, rfl⟩ := inRange_addr ha
    exact hmid.rt.heapish (List.mem_append_left _ hbm) t ht
  refine At2.walkE hρ.ok hp hA (hρ.cutB he hA rfl rfl (by decide) hg hhi hmid fun r hr b n hb ↦ ⟨_, hbm, fun i hi ↦ Args.within_inRange hnw (hwin r hr b n hb) hi⟩) wDelA ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _hc, hpc⟩ ↦ ?_, trivial⟩
  have hm : Match E wDelA.S0 st1.data := hm
  have hpc : st1.pc = Host.addrOf (k + mirA.i) := hpc
  have hs : SameOutside st.data.dmem st1.data.dmem fun a ↦
      InLim E lim0 a ∨ a = g 61 + BitVec.ofNat 64 i :=
    (hm.sameOutside_within hA.wf wr_dAS0).mono fun a ha ↦ .inr (by rw [← hb16]; exact inLim_one h16 ha)
  have hu : st1.data.dmem.get? (g 61 + BitVec.ofNat 64 i) = some ((retainTo t0 v).eraseCtrl i) := by
    have := hm.mem 16 (g 96) 1 h16 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [← hb16, this, ok_retainLeaves.2.2.1]
    show some (Sym.byteOf (UnOp.apply .trunc .W8 (g 92)) 0) = _
    rw [byteOf_trunc8 hdel.byte]
  set g' := gOf (σOf delA mirA wDelA.S0) E with hg'
  have cid : ∀ j ∈ rtIdx ++ [79, 88, 89, 92, 93], σDM.lookup j = none := by decide
  have hid : ∀ j ∈ rtIdx ++ [79, 88, 89, 92, 93], g' j = g j := fun j hj ↦
    gOf_id sig_dAmA (cid j hj)
  have hidR : ∀ j ∈ rtIdx, g' j = g j := fun j hj ↦ hid j (List.mem_append_left _ hj)
  have hrt1 := Rt.write1 he hrt hidR (hm.kept_ro hA.wf) h0 (p := i) (by omega) hs hu hm.df
  obtain ⟨-, -, hg1, -, σ1, bl1, hmid1⟩ := hrt1.seg
  have g97 : g' 97 = g 61 + BitVec.ofNat 64 (RawTable.beforeOf t0.mask i + 16) := by
    rw [hg', gOf_ch sig_dAmA rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show g 61 + g 89 + BitVec.ofNat 64 16 = _
    rw [her.before, addr_add]
  have hbg : BaseG c g' := (base_of rfl rfl he hA).keep fun j hj ↦
    hidR j (List.mem_append_left _ hj)
  have hfr : Fresh2 c.m0 st1.data c.Out mirA g' 16 :=
    fresh_blk he rfl hbg hg1 hhi hmid1.rt hbm (by
      simp only [List.mem_singleton]
      rintro p rfl
      exact ⟨by decide, by rw [g97]; exact Args.blk_ctrl hnw (by omega) (by decide)⟩)
      (by decide) (fun _ _ _ ↦ rfl)
  have hB := rt_next (A := delA) (B := mirA) (winB := [(97, 1)])
    (al := [(.bin .add .W64 (.var 61) (.var 89), 16, -16)]) (bd := []) (j' := 18)
    (P' := LoopA (PrM c)) rfl rfl rfl rfl rfl hA hm hpc edge_dAmA hg1 hrt1.pred hfr
    (fun x hx ↦ by
      simp only [List.mem_singleton] at hx
      subst hx
      show g' 61 + g' 89 = _
      rw [Env.base_eq (show (mirA.regions g')[16]? = some (g' 97, 1) by
        rw [Cut.regions_get]; rfl), hid 61 (by decide), hid 89 (by decide), g97, her.before,
        ← addr_add, BitVec.add_assoc,
        show BitVec.ofNat 64 16 + BitVec.ofInt 64 (-16) = 0#64 from rfl, BitVec.add_zero])
    (fun _ h ↦ nomatch h) hnw hwin hheap
    ⟨⟨cc, cb, sb, t0, G, j0, v, j, hrt1,
      ⟨hcur.ge, hcur.lt, hcur.bit, hcur.first, hcur.nth, (hid 79 (by decide)).trans hcur.g79⟩,
      ⟨(hid 88 (by decide)).trans her.idx, (hid 89 (by decide)).trans her.before,
        her.drop⟩,
      ⟨(congrArg (BitVec.setWidth 8) (hid 92 (by decide))).trans hdel.byte,
        (congrArg BitVec.toNat (hid 93 (by decide))).trans hdel.growth⟩⟩,
      fun h ↦ h26 ((hid 26 (by decide)).symm.trans h)⟩
  exact .done _ (.inr ⟨18, g', hB, μ_inner (j := 17) (j' := 18) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hid 26 (by decide)) (by
      rw [(inner_A g').2.2.2.2.2.2.1, (inner_A g).2.2.2.2.2.1, hid 72 (by decide)]
      have : (2 : Nat) ^ 68 > 0 := Nat.two_pow_pos _
      generalize (2 : Nat) ^ 68 = B at *
      omega)⟩)

/-- **The mirror's byte** (node 18): written, bucket `i` erased (`retainTo t0 (v + 1)`); to the
head with the iterator past it, or after the last full bucket to `Prediction::own`. -/
theorem mirA_step (hp : Placed code k) (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hS : ownFrame ≤ c.S)
    (hown : OwnE (A := ProverAsm.Model.Segments.Arg) ρ c.rt (c.S - ownFrame))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 18) mirA (LoopA (PrM c)) g st) :
    Goal k ρ c 18 g st := by
  obtain ⟨⟨cc, cb, sb, t0, G, j0, v, j, hrt, hcur, her, hdel⟩, h26⟩ := hA.p
  have hrt0 := hrt
  obtain ⟨⟨hlo, hhi, hg, hdf, σ', bl, hmid⟩, hpg, hsp, hcurs, hseeds, hrep, hI, hbody, -⟩ := hrt0
  set E := mirA.envAt k g st.data with hE
  set i := 16 * G + j with hi
  have h0 := region0 (B := mirA) rfl hA
  obtain ⟨hsb, hbm, hnw, hlt63⟩ := blk_live hmid hseeds.blk (hI.items_ne hrep)
  obtain ⟨b1, b2, b3⟩ := Args.blk_bounds hnw
  have hmask63 : t0.mask < 2 ^ 63 := by simp only [cellTableBlock] at hlt63; omega
  obtain ⟨hil, -⟩ := retainTo_fullAt hrep hcur.nth
  obtain ⟨⟨m', hrep'⟩, hkey', hval', hmv⟩ := retainTo_rep hrep v
  have hbl : RawTable.beforeOf t0.mask i ≤ t0.mask :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  set p := RawTable.beforeOf t0.mask i + 16 with hpdef
  have h16 : E.regions[16]? = some (g 97, 1) := by
    show (mirA.regions g)[16]? = _
    rw [Cut.regions_get]; rfl
  have hb16 : g 97 = g 61 + BitVec.ofNat 64 p := by
    have ha := hA.m.aliases (.bin .add .W64 (.var 61) (.var 89)) 16 (-16) rfl
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at ha
    rw [Env.base_eq h16] at ha
    have e : g 97 = (g 97 + BitVec.ofInt 64 (-16)) + BitVec.ofNat 64 16 := by
      rw [BitVec.add_assoc, show BitVec.ofInt 64 (-16) + BitVec.ofNat 64 16 = 0#64 from rfl,
        BitVec.add_zero]
    rw [e, ← ha]
    show g 61 + g 89 + _ = _
    rw [her.before, addr_add]
  have hwinW : ∀ r, 16 ≤ r → ∀ b n, (mirA.regions g)[r]? = some (b, n) →
      Within b n (cellTableBlock (g 61) t0.mask) := fun r hr b n hb ↦ by
    obtain ⟨q, hq, rfl, rfl⟩ := win_of (B := mirA) rfl hr hb
    simp only [List.mem_singleton] at hq
    subst hq
    rw [hb16]; exact Args.blk_ctrl hnw (by omega) (by decide)
  have hheap : ∀ a, InRange (cellTableBlock (g 61) t0.mask).1 (cellTableBlock (g 61) t0.mask).2 a →
      c.fr.Heapish a := fun a ha ↦ by
    obtain ⟨t, ht, rfl⟩ := inRange_addr ha
    exact hmid.rt.heapish (List.mem_append_left _ hbm) t ht
  -- the table after the bucket: `retainTo t0 (v + 1)`, `erase i`
  have hstep : retainTo t0 (v + 1) = (retainTo t0 v).erase i := by
    rw [retainTo_succ hcur.nth]
    unfold retainStep
    rw [hkey', hval', her.drop]
    rfl
  have hmp : RawTable.beforeOf (retainTo t0 v).mask i + 16 = p := by rw [hmv]
  -- after either leaf: the mirror's byte written, the body `retainTo t0 (v + 1)`'s
  have after : ∀ {st1 : MachineState}, Kept st.data.dmem st1.data.dmem →
      st1.data.df = st.data.df →
      SameOutside st.data.dmem st1.data.dmem
        (fun a ↦ InLim E lim0 a ∨ a = g 61 + BitVec.ofNat 64 p) →
      st1.data.dmem.get? (g 61 + BitVec.ofNat 64 p) = some ((retainTo t0 v).eraseCtrl i) →
      Rt c g cc cb sb t0 G j0 v (Function.update (Function.update (retainTo t0 v).ctrl i
          ((retainTo t0 v).eraseCtrl i)) p ((retainTo t0 v).eraseCtrl i))
        (retCells c cc t0 (v + 1)) st1.data ∧
      BodyAt st1.data.dmem (g 61) (retainTo t0 (v + 1)) (retainTo t0 (v + 1)).ctrl := by
    intro st1 hk hdf1 hs hu
    have h1 := Rt.write1 he hrt (fun _ _ ↦ rfl) hk h0 (p := p) (by omega) hs hu hdf1
    refine ⟨h1, ?_⟩
    have hb := h1.body
    rw [← hmp] at hb
    rw [hstep]
    exact body_erase hb
  have hbyte : ∀ {S : SState} {st1 : MachineState}, Match E S st1.data →
      findWrite 16 0 S.mem = some (.un .trunc .W8 (.var 92), 0) →
      st1.data.dmem.get? (g 61 + BitVec.ofNat 64 p) = some ((retainTo t0 v).eraseCtrl i) := by
    intro S st1 hm hf
    have := hm.mem 16 (g 97) 1 h16 0 (by decide)
    rw [BitVec.add_zero, hb16] at this
    rw [this]
    unfold memByte
    rw [hf]
    show some (Sym.byteOf (UnOp.apply .trunc .W8 (g 92)) 0) = _
    rw [byteOf_trunc8 hdel.byte]
  -- the buckets left: ghost 72, `items - v`
  have hL := items_eq hrep
  have hleft := hI.left
  have hmore := hI.more
  have h72pos : 1 ≤ (g 72).toNat := by omega
  have hsub72 : (Sym.bin .sub .W64 (.var 72) (.lit 1)).eval E = g 72 - 1#64 := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]; rfl
  have h72sub : (g 72 - 1#64).toNat = (g 72).toNat - 1 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h72pos)
  have hcond : ∀ {bb : Bool},
      (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 72) (.lit 1)) (.lit 0)).eval E = bb →
      (v + 1 = t0.fullList.length ↔ bb = true) := fun h ↦ by
    rw [← cond_eqf h, hsub72]
    show _ ↔ g 72 - 1#64 = BitVec.ofNat 64 0
    rw [← BitVec.toNat_inj, h72sub, BitVec.toNat_ofNat]
    omega
  have hgr' := (growth_items_le (retainTo_rep hrep (v + 1)).1.choose_spec).1
  have hmv1 : (retainTo t0 (v + 1)).mask = t0.mask := (retainTo_rep hrep (v + 1)).2.2.2
  have hipos := retainTo_items_pos hrep hcur.nth
  have h70 := hI.items
  have hsub70 : (Sym.bin .sub .W64 (.var 70) (.lit 1)).eval E = g 70 - 1#64 := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]; rfl
  have h70sub : (g 70 - 1#64).toNat = (retainTo t0 (v + 1)).items := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; show 1 ≤ _; omega), h70, hstep,
      RawTable.erase_items]
    rfl
  have h93 : (g 93).toNat = (retainTo t0 (v + 1)).growth := by rw [hstep]; exact hdel.growth
  refine At2.walkE hρ.ok hp hA (hρ.cutB he hA rfl rfl (by decide) hg hhi hmid fun r hr b n hb ↦ ⟨_, hbm, fun i hi ↦ Args.within_inRange hnw (hwinW r hr b n hb) hi⟩) wMirA ⟨rfl, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the last full bucket: `Prediction::own`
    have hm : Match E wMirA.S0 st1.data := hm
    have hlen : v + 1 = t0.fullList.length := (hcond hc.1).mpr rfl
    have hs : SameOutside st.data.dmem st1.data.dmem
        (fun a ↦ InLim E lim0 a ∨ a = g 61 + BitVec.ofNat 64 p) :=
      (hm.sameOutside_within hA.wf wr_mAS0).mono fun a ha ↦ by
        change InLim E (lim0 ++ [(16, 0, 1)]) a at ha
        rw [inLim_append] at ha
        rcases ha with ha | ha
        · exact .inl ha
        · exact .inr (by rw [← hb16]; exact inLim_one h16 ha)
    have hf : findWrite 16 0 wMirA.S0.mem = some (.un .trunc .W8 (.var 92), 0) := by
      rw [← findWrite_filter (fun w ↦ w.r == 16) _ fun w _ hw h ↦ by
        rw [h.1] at hw; exact absurd hw (by decide), mem_mAS0]
      rfl
    obtain ⟨hrtA, hbodyA⟩ := after (hm.kept_ro hA.wf) hm.df hs (hbyte hm hf)
    have hok : callEdge mirA postOwn wMirA.S0 [] ownRes ownLim = true := by
      have := ok_own; simp only [Bool.and_eq_true] at this; exact this.1.1.2
    have hargs : ownArgs wMirA.S0 = true := by
      have := ok_own2.2.2.2.2.2.1; simp only [Bool.and_eq_true] at this; exact this.1.1.2
    have hseg : InSeg c g cc (sb ++ cb) (c.F1 cc t0) st1.data := by
      show InSeg c g cc (sb ++ cb) (retCells c cc t0 t0.fullList.length) st1.data
      rw [← hlen]; exact hrtA.seg
    rw [hlen] at hbodyA hgr' h93 h70sub hmv1
    exact rt_own he hρ hS hown (j := 18) ⟨by decide, by decide⟩ hA rfl rfl rfl hm hpc hok
      ok_own2.2.2.1 hargs hseg hrtA.pred hrtA.spill hrtA.curs hrtA.seeds hrep hbodyA
      (fun _ _ ↦ rfl)
      (by
        apply BitVec.eq_of_toNat_eq
        show (g 93).toNat = _
        rw [h93, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hmv1] at hgr'; omega)])
      (by
        apply BitVec.eq_of_toNat_eq
        rw [hsub70, h70sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
          have := (growth_items_le (retainTo_rep hrep t0.fullList.length).1.choose_spec).2
          rw [(retainTo_rep hrep t0.fullList.length).2.2.2] at this; omega)])
      (hmid.vecHdr he hhi Call.pv_mem (o := 0) (BitVec.add_zero _).symm (by simp) he.pages)
      (fun r b n hr hb ↦ ⟨_, hbm, fun o ho ↦ Args.within_inRange hnw (hwinW r hr b n hb) ho⟩)
      (fun a ha ↦ lim_win rfl (R := c.fr.Heapish) (fun r hr b n hb o ho ↦
        hheap _ (Args.within_inRange hnw (hwinW r hr b n hb) ho)) ha)
  · -- a full bucket left: the head
    have hm : Match E wMirA.S1 st1.data := hm
    have hpc : st1.pc = Host.addrOf (k + headA.i) := hpc
    have hmore1 : v + 1 < t0.fullList.length := by
      have := (hcond hc.1).not.mpr (by decide)
      omega
    have hs : SameOutside st.data.dmem st1.data.dmem
        (fun a ↦ InLim E lim0 a ∨ a = g 61 + BitVec.ofNat 64 p) :=
      (hm.sameOutside_within hA.wf wr_mAS1).mono fun a ha ↦
        .inr (by rw [← hb16]; exact inLim_one h16 ha)
    have hf : findWrite 16 0 wMirA.S1.mem = some (.un .trunc .W8 (.var 92), 0) := by
      rw [ok_retainLeaves.2.2.2.1]; rfl
    obtain ⟨hrtA, hbodyA⟩ := after (hm.kept_ro hA.wf) hm.df hs (hbyte hm hf)
    set g' := gOf (σOf mirA headA wMirA.S1) E with hg'
    have cid : ∀ j ∈ keepIdx ++ [39, 41, 42, 61, 62, 63, 64, 106, 107, 108, 109, 110, 111, 73, 74,
        75, 76], σMH.lookup j = none := by decide
    have hid : ∀ j ∈ keepIdx ++ [39, 41, 42, 61, 62, 63, 64, 106, 107, 108, 109, 110, 111, 73, 74,
        75, 76], g' j = g j := fun j hj ↦ gOf_id sig_mAhA (cid j hj)
    -- the iterator past the bucket
    have h0b : (g 77).toNat % 2 ^ 16 ≠ 0 := by
      rw [hI.bits]
      intro h
      have := testBit_shr_shl (fullBits t0 G) j0 j
      rw [h, Nat.zero_testBit, hcur.bit] at this
      simp [hcur.ge] at this
    obtain ⟨b, hb0, hb16', hbit, hfirst, -, -, hblsr⟩ :=
      iter_eval (env := E) (x := .var 77) hI.bits h0b
    have hbj : b = j := by
      rcases Nat.lt_trichotomy b j with h | h | h
      · have := hcur.first b hb0 h; rw [hbit] at this; cases this
      · exact h
      · have := hfirst j hcur.ge h; rw [hcur.bit] at this; cases this
    subst hbj
    have hI1 : Iter t0 (g 61) g' G (b + 1) (v + 1) :=
      iter_after hI hrep hcur hmore1 (by rw [hg', gOf_ch sig_mAhA rfl]; exact hblsr)
        (by rw [hg', gOf_ch sig_mAhA rfl]; exact hsub72) (hid 75 (by decide)) (hid 76 (by decide))
        (by rw [hg', gOf_ch sig_mAhA rfl, hsub70]; exact h70sub)
        (by rw [hg', gOf_ch sig_mAhA rfl]; exact h93)
    have hsub : ∀ j ∈ keepIdx ++ [39, 41, 42, 61, 62, 63, 64, 106, 107, 108, 109, 110, 111, 73, 74],
        j ∈ keepIdx ++ [39, 41, 42, 61, 62, 63, 64, 106, 107, 108, 109, 110, 111, 73, 74, 75, 76] := by
      intro j hj
      simp only [List.mem_append] at hj ⊢
      rcases hj with hj | hj
      · exact .inl hj
      · right
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
        omega
    have hrtN := hrtA.reiter (fun j hj ↦ hid j (hsub j hj)) hI1 hbodyA
    have h26' : g' 26 = g 26 := hid 26 (by decide)
    have hB := rt_next (A := mirA) (B := headA) (winB := []) (al := []) (bd := []) (j' := 11)
      (P' := LoopA (Prt c)) rfl rfl rfl rfl rfl hA hm hpc edge_mAhA hrtN.seg.gh hrtN.pred
      (fresh2_none (by decide)) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) hnw hwinW hheap
      ⟨⟨cc, cb, sb, t0, G, b + 1, v + 1, hrtN⟩, fun h ↦ h26 (h26'.symm.trans h)⟩
    have e72 : (g' 72).toNat + 1 = (g 72).toNat := by
      rw [hg', gOf_ch sig_mAhA rfl, hsub72, h72sub]; omega
    exact .done _ (.inr ⟨11, g', hB, μ_inner (j := 18) (j' := 11) (by decide) (by decide) (by decide) (by decide) (by decide)
      h26' (by
        rw [(inner_A g').1, (inner_A g).2.2.2.2.2.2.1, ← e72, Nat.add_mul]
        have : 7 * 2 ^ 68 < 2 ^ 80 := by norm_num
        generalize (2 : Nat) ^ 68 = B at *
        generalize (2 : Nat) ^ 80 = A at *
        omega)⟩)
end

end

#guard_axioms copyA_step
#guard_axioms eraseA_step
#guard_axioms delA_step
#guard_axioms mirA_step

end ProverX64V3Clmul.Execute.SegRun.Worker
