module

public import ProverX64V3Clmul.Execute.SegRun.Worker.HeadStep

/-!
# The segment worker (x86-64): the cursors' loops' windows

The four cursor loops (`vec1`, `one1`, `vec2`, `one2`) carry three window regions past the
closures' (`winRs w sz`, regions 15 to 17): `sz` bytes at offset `o` of the steps (read-only), of
the cursors (read-only) and of the block being filled (born). `WinG c g w b o` says the ghosts
`w`, `w + 1`, `w + 2` are those windows.

- `win_get`, `win_take`, `head0_pos`: a loop cut's regions;
- `arr_win`: a window of an array the worker reads is clean, not outer memory, apart from the frame;
- `fresh_win`: the windows are fresh at an edge into a loop cut (`Fresh2` from region 15);
- `regs_win`: a loop cut's regions are clean or in the block (for `callEff_seg`);
- `Mid.leaf_win`: `Mid` after a loop's leaf, which writes the frame and the block's window;
- `Filled.keep`, `filled_word`: the block's entries before the window stay, the window's are new;
- `lane_mul`, `sub2_eval`, `cur_val`: the values the loops compute are `start(k).cursors`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun

public section

variable {T : Type}

/-! ## Values -/

/-- **A 64-bit product from its 32-bit halves**, as the vector loops compute it
(`vpmuludq` of the low halves, the cross products shifted by 32). -/
theorem lane_mul (x y : BitVec 64) :
    (x &&& 4294967295#64) * (y &&& 4294967295#64) +
      (((x &&& 4294967295#64) * (y >>> 32 &&& 4294967295#64) +
        (x >>> 32 &&& 4294967295#64) * (y &&& 4294967295#64)) <<< 32) = x * y := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hy := y.isLt
  have m : (4294967295#64).toNat = 2 ^ 32 - 1 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    BitVec.toNat_shiftLeft, m, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  have hxh : x.toNat / 2 ^ 32 % 2 ^ 32 = x.toNat / 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
  have hyh : y.toNat / 2 ^ 32 % 2 ^ 32 = y.toNat / 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
  rw [hxh, hyh]
  have ex : x.toNat = x.toNat / 2 ^ 32 * 2 ^ 32 + x.toNat % 2 ^ 32 := (Nat.div_add_mod' _ _).symm
  have ey : y.toNat = y.toNat / 2 ^ 32 * 2 ^ 32 + y.toNat % 2 ^ 32 := (Nat.div_add_mod' _ _).symm
  generalize x.toNat / 2 ^ 32 = xh at *
  generalize x.toNat % 2 ^ 32 = xl at *
  generalize y.toNat / 2 ^ 32 = yh at *
  generalize y.toNat % 2 ^ 32 = yl at *
  rw [ex, ey]
  have e : (xh * 2 ^ 32 + xl) * (yh * 2 ^ 32 + yl) =
      (xl * yl + (xl * yh + xh * yl) * 2 ^ 32) + (xh * yh) * 2 ^ 64 := by grind
  rw [e, Nat.add_mul_mod_self_right]
  simp only [Nat.add_mod_mod, Nat.mod_add_mod]
  generalize xl * yh + xh * yl = B
  have h : B * 2 ^ 32 = B % 2 ^ 64 * 2 ^ 32 + B / 2 ^ 64 * 2 ^ 32 * 2 ^ 64 := by
    have := Nat.mod_add_div B (2 ^ 64)
    grind
  rw [h, ← Nat.add_assoc, Nat.add_mul_mod_self_right]

/-- `k - 2` as `leaq -2(%k)` computes it, for `2 ≤ k`. -/
theorem sub2_val {a : Nat} (h2 : 2 ≤ a) :
    BitVec.ofNat 64 a + 18446744073709551614#64 = BitVec.ofNat 64 (a - 2) := by
  have e : a + 18446744073709551614 = (a - 2) + 2 ^ 64 := by omega
  rw [show (18446744073709551614#64) = BitVec.ofNat 64 18446744073709551614 from rfl,
    ← BitVec.ofNat_add, e]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.add_mod_right]

/-- **Iteration `k`'s cursor**: `cursors[i] + steps[i] * (k - 2)` is `curAt`'s. -/
theorem cur_val (cur step a : Nat) :
    BitVec.ofNat 64 cur + BitVec.ofNat 64 step * BitVec.ofNat 64 (a - 2) =
      BitVec.ofNat 64 (cur + (a - 2) * step) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_add_mod,
    Nat.add_mod_mod, ← Nat.mul_mod, Nat.mul_comm step]

/-! ## A loop cut's regions -/

theorem win_get {B : Cut2} {w sz : Nat} (hrs : B.rs = entryRs ++ envRs ++ winRs w sz)
    (g : Nat → BitVec 64) {i : Nat} (hi : i < 3) :
    (B.regions g)[15 + i]? = some (g (w + i), sz) := by
  rw [Cut.regions_get, hrs]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> rfl

theorem win_take {B : Cut2} {w sz : Nat} (hrs : B.rs = entryRs ++ envRs ++ winRs w sz) :
    B.rs.take 15 = entryRs ++ envRs := by rw [hrs]; rfl

theorem win_lt {B : Cut2} {w sz : Nat} (hrs : B.rs = entryRs ++ envRs ++ winRs w sz)
    {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (B.regions g)[r]? = some (b, n)) : r < 18 := by
  have := regions_lt (B := B.toCut) h
  rw [hrs] at this
  simpa [entryRs, envRs, winRs] using this

/-- The head's regions have positive sizes. -/
theorem head0_pos {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (head0.regions g)[r]? = some (b, n)) : 0 < n := by
  rw [Cut.regions_get] at h
  cases hr : head0.rs[r]? with
  | none => rw [hr] at h; cases h
  | some p =>
    rw [hr] at h
    cases h
    have hp : p ∈ head0.rs := List.mem_of_getElem? hr
    have hall : ∀ p ∈ head0.rs, 0 < p.2 := by decide
    exact hall p hp

section
variable [Kraken.Labels] {c : Call T}

theorem Call.hc_mem : (c.hc.ptr, 8 * c.p.at2.cursors.length) ∈ c.reads := by
  simp [Call.reads, workerReads]
theorem Call.hd_mem : (c.hd.ptr, 8 * c.p.dcur.length) ∈ c.reads := by
  simp [Call.reads, workerReads]

omit [Kraken.Labels] in
theorem blk_le_curs (c : Call T) : c.blk ≤ 8 * c.p.at2.cursors.length := by
  simp only [Call.blk, Call.nn]; have := Nat.min_le_left c.p.at2.cursors.length c.p.dcur.length
  omega

omit [Kraken.Labels] in
theorem blk_le_dcur (c : Call T) : c.blk ≤ 8 * c.p.dcur.length := by
  simp only [Call.blk, Call.nn]; have := Nat.min_le_right c.p.at2.cursors.length c.p.dcur.length
  omega

/-- **A window of an array the worker reads**: clean, none of it outer memory, apart from the
frame. -/
theorem arr_win (he : c.Entry) {R : Region} (hR : R ∈ c.reads) {o sz : Nat} (hle : o + sz ≤ R.2)
    (hpos : 0 < sz) :
    c.fr.Clean (R.1 + BitVec.ofNat 64 o) sz ∧
      (∀ i < sz, ¬c.Out (R.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) ∧
      Apart (R.1 + BitVec.ofNat 64 o) sz c.fr.base (frameSize + 8) := by
  have hcl := he.read_clean hR
  refine ⟨hcl.sub hle hpos, fun i hi ↦ by rw [addr_add]; exact he.read_out hR (by omega), ?_⟩
  have hf := he.read_frame hR (by omega)
  have hnw := hcl.1
  unfold NoWrap at hnw
  have e1 : frameSize = 2096 := rfl
  have e2 : workerFrame = 2096 := rfl
  unfold Apart at hf ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- The steps' and the cursors' windows of a loop cut. -/
theorem steps_win (he : c.Entry) {o sz : Nat} (hle : o + sz ≤ c.blk) (hpos : 0 < sz) :
    c.fr.Clean (c.hd.ptr + BitVec.ofNat 64 o) sz ∧
      (∀ i < sz, ¬c.Out (c.hd.ptr + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) ∧
      Apart (c.hd.ptr + BitVec.ofNat 64 o) sz c.fr.base (frameSize + 8) :=
  arr_win he Call.hd_mem (Nat.le_trans hle (blk_le_dcur c)) hpos

theorem curs_win (he : c.Entry) {o sz : Nat} (hle : o + sz ≤ c.blk) (hpos : 0 < sz) :
    c.fr.Clean (c.hc.ptr + BitVec.ofNat 64 o) sz ∧
      (∀ i < sz, ¬c.Out (c.hc.ptr + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) ∧
      Apart (c.hc.ptr + BitVec.ofNat 64 o) sz c.fr.base (frameSize + 8) :=
  arr_win he Call.hc_mem (Nat.le_trans hle (blk_le_curs c)) hpos

end

/-! ## Freshness and the regions' cleanliness -/

section
variable [Kraken.Labels] {c : Call T}

/-- The facts of a loop cut's windows: the block's window bytes heapish, in the block. -/
structure WinOk (c : Call T) (g : Nat → BitVec 64) (w sz : Nat) (blk : BitVec 64) (o : Nat) :
    Prop where
  win : WinG c g w blk o
  le : o + sz ≤ c.blk
  pos : 0 < sz

/-- **Every region of a loop cut but the block's window is clean**, of positive size, none of its
bytes outer memory. -/
theorem win_clean (he : c.Entry) {B : Cut2} {w sz : Nat}
    (hrs : B.rs = entryRs ++ envRs ++ winRs w sz) {g : Nat → BitVec 64} (hb : BaseG c g)
    {cc : Nat} (hg : Ghosts c g cc) (hcc : cc < c.hi) {blk : BitVec 64} {o : Nat}
    (hw : WinOk c g w sz blk o) {r : Nat} {b : BitVec 64} {n : Nat}
    (hbn : (B.regions g)[r]? = some (b, n)) (h17 : r ≠ 17) :
    c.fr.Clean b n ∧ 0 < n ∧ ∀ i < n, ¬c.Out (b + BitVec.ofNat 64 i) := by
  have hr18 := win_lt hrs hbn
  by_cases hr : r < 15
  · rw [seg_regions (win_take hrs) g hr] at hbn
    exact ⟨(seg_clean he hb hg hcc hbn).1, head0_pos hbn, (seg_clean he hb hg hcc hbn).2⟩
  · rcases (show r = 15 ∨ r = 16 by omega) with rfl | rfl
    · rw [win_get hrs g (i := 0) (by decide)] at hbn
      cases hbn
      rw [Nat.add_zero, hw.win.steps]
      obtain ⟨h1, h2, -⟩ := steps_win he hw.le hw.pos
      exact ⟨h1, hw.pos, h2⟩
    · rw [win_get hrs g (i := 1) (by decide)] at hbn
      cases hbn
      rw [hw.win.curs]
      obtain ⟨h1, h2, -⟩ := curs_win he hw.le hw.pos
      exact ⟨h1, hw.pos, h2⟩

/-- **The block's window** of a loop cut: data memory, not wrapping, heapish, in the block. -/
theorem blk_win {cc : Nat} {σ' : RtState} {bl : Nat → List Region} {xb : List Region}
    {d : MachineData} (hrt : c.fr.RtNow σ' (xb ++ doneBlocks bl c.lo cc) d) {blk : BitVec 64}
    (hq : (blk, c.blk) ∈ xb) {o sz : Nat} (hle : o + sz ≤ c.blk) (hpos : 0 < sz) :
    Mapped d.dmem (blk + BitVec.ofNat 64 o) sz ∧ NoWrap (blk + BitVec.ofNat 64 o) sz ∧
      ∀ i < sz, c.fr.Heapish (blk + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
        InRange blk c.blk (blk + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have hq' : (blk, c.blk) ∈ xb ++ doneBlocks bl c.lo cc := List.mem_append_left _ hq
  obtain ⟨hmap, hnw, -⟩ := hrt.handed _ hq'
  have hnw' := hnw
  unfold NoWrap at hnw'
  refine ⟨fun i hi ↦ by rw [addr_add]; exact hmap _ (by omega), by
    unfold NoWrap; simp only at hnw'; rw [toNat_add_ofNat _ _ (by omega)]; omega,
    fun i hi ↦ ⟨by rw [addr_add]; exact hrt.heapish hq' _ (by simp only; omega), by
      rw [addr_add]; exact inRange_of_lt _ (by omega)⟩⟩

/-- **The windows are fresh** at an edge into a loop cut: the steps' and the cursors' clean and
read-only, the block's in the block, heapish, born. -/
theorem fresh_win (he : c.Entry) {B : Cut2} {w sz : Nat}
    (hrs : B.rs = entryRs ++ envRs ++ winRs w sz) (hro : B.ro = roRs ++ [15, 16])
    (hborn : B.born = [17]) {g : Nat → BitVec 64} (hb : BaseG c g) {cc : Nat}
    (hg : Ghosts c g cc) (hcc : cc < c.hi) {blk : BitVec 64} {o : Nat} (hw : WinOk c g w sz blk o)
    {σ' : RtState} {bl : Nat → List Region} {xb : List Region} {d : MachineData}
    (hrt : c.fr.RtNow σ' (xb ++ doneBlocks bl c.lo cc) d) (hq : (blk, c.blk) ∈ xb)
    (hk : Kept c.m0.dmem d.dmem) : Fresh2 c.m0 d c.Out B g 15 := by
  obtain ⟨bmap, bnw, bin⟩ := blk_win hrt hq hw.le hw.pos
  have h17 : (B.regions g)[17]? = some (blk + BitVec.ofNat 64 o, sz) := by
    rw [show 17 = 15 + 2 from rfl, win_get hrs g (by decide), hw.win.blk]
  have hro' : ∀ r, r < 18 → r ∉ B.ro → r = 0 ∨ r = 17 := fun r hr hn ↦ by
    rw [hro] at hn
    simp only [roRs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hn
    omega
  -- the block's window is apart from every other region
  have apB : ∀ r2 b2 n2, r2 ≠ 17 → (B.regions g)[r2]? = some (b2, n2) →
      Apart (blk + BitVec.ofNat 64 o) sz b2 n2 := fun r2 b2 n2 hne hb2 ↦ by
    obtain ⟨hc2, hn2, -⟩ := win_clean he hrs hb hg hcc hw hb2 hne
    exact Fr.apart_of_heapish hw.pos hn2 (fun i hi ↦ (bin i hi).1) hc2
  intro r hr b n hbn
  have hr18 := win_lt hrs hbn
  by_cases hr17 : r = 17
  · subst hr17
    rw [h17] at hbn
    cases hbn
    refine ⟨bmap, bnw, fun r2 b2 n2 hne hb2 _ ↦ apB r2 b2 n2 hne hb2,
      fun h ↦ absurd (by rw [hborn]; simp) h, fun _ i hi ↦ ?_⟩
    rcases (bin i hi).1 with h | h
    · exact .inl (.inl (.inl h))
    · exact .inr (Option.isNone_iff_eq_none.mp h)
  · obtain ⟨hcl, hpos, hout⟩ := win_clean he hrs hb hg hcc hw hbn hr17
    have hrro : r ∈ B.ro := by
      rw [hro]; simp only [roRs, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false]; omega
    have hap0 : Apart b n c.fr.base (frameSize + 8) := by
      rcases (show r = 15 ∨ r = 16 by omega) with rfl | rfl
      · rw [win_get hrs g (i := 0) (by decide)] at hbn
        cases hbn
        rw [Nat.add_zero, hw.win.steps]
        exact (steps_win he hw.le hw.pos).2.2
      · rw [win_get hrs g (i := 1) (by decide)] at hbn
        cases hbn
        rw [hw.win.curs]
        exact (curs_win he hw.le hw.pos).2.2
    refine ⟨fun i hi ↦ hk _ (hcl.2.1 i hi), hcl.1, fun r2 b2 n2 hne hb2 hro2 ↦ ?_,
      fun _ ↦ hout, fun h ↦ absurd h (by rw [hborn]; simp; omega)⟩
    have hro2 : r2 ∉ B.ro := hro2.resolve_left (not_not.mpr hrro)
    rcases hro' r2 (win_lt hrs hb2) hro2 with rfl | rfl
    · have e : (B.regions g)[0]? = some (c.fr.base, frameSize + 8) := by
        rw [seg_regions (win_take hrs) g (by decide), head0_regions, hb.g17]; rfl
      rw [e] at hb2
      cases hb2
      exact hap0
    · rw [h17] at hb2
      cases hb2
      exact Apart.symm' (apB r b n hr17 hbn)

/-- **A loop cut's regions are clean or in the block** (for `callEff_seg`). -/
theorem regs_win (he : c.Entry) {B : Cut2} {w sz : Nat}
    (hrs : B.rs = entryRs ++ envRs ++ winRs w sz) {g : Nat → BitVec 64} (hb : BaseG c g)
    {cc : Nat} (hg : Ghosts c g cc) (hcc : cc < c.hi) {blk : BitVec 64} {o : Nat}
    (hw : WinOk c g w sz blk o) {xb : List Region} (hq : (blk, c.blk) ∈ xb) {k : Nat}
    {d : MachineData} [Host] :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (B.envAt k g d).regions[r]? = some (b, n) →
      c.fr.Clean b n ∨ ∃ q ∈ xb, ∀ i < n, InRange q.1 q.2 (b + BitVec.ofNat 64 i) := by
  intro r b n hbn
  change (B.regions g)[r]? = some (b, n) at hbn
  by_cases hr17 : r = 17
  · subst hr17
    rw [show 17 = 15 + 2 from rfl, win_get hrs g (by decide), hw.win.blk] at hbn
    cases hbn
    exact .inr ⟨_, hq, fun i hi ↦ by
      rw [addr_add]; exact inRange_of_lt _ (by have := hw.le; omega)⟩
  · exact .inl (win_clean he hrs hb hg hcc hw hbn hr17).1

omit [Kraken.Labels] in
/-- A byte a loop leaf writes: the frame's, or the block window's at `i`. -/
theorem inLim_win {env : Env} {sz : Nat} {a : BitVec 64}
    (h : InLim env [(0, 0, frameSize), (17, 0, sz)] a) :
    InLim env lim0 a ∨ ∃ b n, env.regions[17]? = some (b, n) ∧ ∃ i < sz, a = b + BitVec.ofNat 64 i := by
  obtain ⟨q, hq, b, n, hb, h1, h2⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact .inl ⟨_, List.mem_singleton_self _, b, n, hb, h1, h2⟩
  · obtain ⟨i, hi, rfl⟩ := addr_of_range (n := sz) (by simpa using h1) (by simpa using h2)
    exact .inr ⟨b, n, hb, i, hi, rfl⟩

variable [GPowTable T] [SharedGPowTable T]

/-- **`Mid` after a loop's leaf**, which writes the frame and the block's window. -/
theorem Mid.leaf_win (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region}
    {xb : List Region} {F : Nat → Cell} {d d' : MachineData} (h : Mid c cc σ' bl xb F d)
    (h1 : c.lo ≤ cc) (h2 : cc < c.hi) (hk : Kept d.dmem d'.dmem) {env : Env}
    (h0 : env.regions[0]? = some (c.fr.base, frameSize + 8)) {blk bw : BitVec 64} {sz : Nat}
    (h17 : env.regions[17]? = some (bw, sz)) (hq : (blk, c.blk) ∈ xb)
    (hin : ∀ i < sz, ∃ j < c.blk, bw + BitVec.ofNat 64 i = blk + BitVec.ofNat 64 j)
    (hs : SameOutside d.dmem d'.dmem (InLim env [(0, 0, frameSize), (17, 0, sz)])) :
    Mid c cc σ' bl xb F d' := by
  have hq' : (blk, c.blk) ∈ xb ++ doneBlocks bl c.lo cc := List.mem_append_left _ hq
  -- a byte of the block's window is one of the block's
  have blkB : ∀ a, (∃ b n, env.regions[17]? = some (b, n) ∧ ∃ i < sz, a = b + BitVec.ofNat 64 i) →
      ∃ j < c.blk, a = blk + BitVec.ofNat 64 j := fun a ⟨b, n, hb, i, hi, ha⟩ ↦ by
    rw [h17] at hb
    cases hb
    obtain ⟨j, hj, hje⟩ := hin i hi
    exact ⟨j, hj, ha.trans hje⟩
  refine h.keep he h1 h2 hk hs (fun a ha ↦ ?_) (fun a ha hf ↦ ?_)
    (h.rt.keep hs hk (fun a ha ↦ ?_) fun a ha ↦ (inLim_win ha).elim
      (fun ha ↦ he.ok.mapped_scratchRet h.kept (scratch_ret (frame_write he h0 ha).1))
      fun ha ↦ by
        obtain ⟨j, hj, rfl⟩ := blkB a ha
        exact (h.rt.handed _ hq').1 j hj)
    h.xbFoot h.xbDisj
  · rcases inLim_win ha with ha | ha
    · exact .inr (frame_write he h0 ha).1
    · obtain ⟨j, hj, rfl⟩ := blkB a ha
      exact .inl (h.rt.heapish hq' j hj)
  · rcases inLim_win ha with ha | ha
    · exact (foot_facts he h2.le h.rt h.kept hf).2.2 (scratch_ret (frame_write he h0 ha).1)
    · obtain ⟨j, hj, rfl⟩ := blkB a ha
      exact h.xbFoot _ hq j hj hf
  · rcases inLim_win ha with ha | ha
    · obtain ⟨i, hi, rfl⟩ := inRange_addr (frame_write he h0 ha).2
      exact he.ok.safe_frame h.rt.own hi
    · obtain ⟨j, hj, rfl⟩ := blkB a ha
      exact h.rt.safe hq' hj

end

/-! ## The block's entries -/

section
variable {c : Call T}

theorem Filled.mono {d : DataMem} {b : BitVec 64} {k m m' : Nat} (h : Filled c d b k m)
    (hm : m' ≤ m) : Filled c d b k m' := fun i hi ↦ h i (by omega)

/-- **The entries keep** under writes off their bytes. -/
theorem Filled.keep {d d' : DataMem} {b : BitVec 64} {k m : Nat} (h : Filled c d b k m)
    (hs : ∀ i < 8 * m, d'.get? (b + BitVec.ofNat 64 i) = d.get? (b + BitVec.ofNat 64 i)) :
    Filled c d' b k m := fun i hi ↦
  wordAt_of_same (h i hi) fun t ht ↦ by
    rw [addr_add, hs _ (by omega), ← addr_add]

/-- **An entry from its word**: 8 bytes at entry `i` of the block holding iteration `k`'s cursor. -/
theorem Filled.push {d : DataMem} {b : BitVec 64} {k m : Nat} (h : Filled c d b k m)
    (hw : WordAt d (b + BitVec.ofNat 64 (8 * m)) 8 (curAt c k m).toNat) :
    Filled c d b k (m + 1) := fun i hi ↦ by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · exact h i hi
  · exact hw

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
