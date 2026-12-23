module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.DrainPlan
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.TblW
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Grow
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Evals

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the drain's start

- `held_frame`: a leaf's writes to the frame and to the segment: the machine held after them
  from a lemma about the segment's writes alone (memory with the frame's bytes restored, `patch`);
- `count_load`: the table's rows' count, the frame's word at `T.off + 32` of region 0;
- `fix_loads`: the fixups' header in the segment;
- `tag_seg`: the drain's start's writes, the pending counts' length `0`: the machine `D 0`, the
  pending counts' bytes kept;
- `tag_done`, `tag_loop`: the table's drain start (`tagCut`) to the drain's end (`qDrained`,
  nothing to drain) or its head (`qLoop`, pass `0`).

Every lemma takes the table `T` (`MUL`'s or `XOR`'s) with its walks `W : TblW T`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (SegLoads eq64 add1_64)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (inLim_range patch_in patch_out patch_kept mul8_ofNat
  pend_block)

public section

/-! ## The model -/

theorem setSlot_rows {T : Type} (s : SegMem T) (c : Nat) (x : ProverAsm.Model.Execute.Cell) :
    (s.setSlot c x).seg.rows = s.seg.rows := by
  unfold SegMem.setSlot; split <;> rfl

theorem over_rows {T : Type} (s : SegMem T) (c : Nat) : (s.over c).2.seg.rows = s.seg.rows := by
  unfold SegMem.over
  cases s.foreign c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> rfl

/-- **`bump` keeps the rows' counts.** -/
theorem bump_rows {T : Type} (s : SegMem T) (c : Nat) : (s.bump c).2.seg.rows = s.seg.rows := by
  cases h : s.own c
  · rw [SegMem.bump_other _ _ h]
    exact (setSlot_rows _ _ _).trans (over_rows _ _)
  · rw [SegMem.bump_own_eq _ _ h]

/-! ## The values -/

theorem add64 (a b : BitVec 64) : BinOp.apply .add .W64 a b = a + b := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem and64_self (a : BitVec 64) : BinOp.apply .and .W64 a a = a := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]

theorem addNat64 (a b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  rw [add64, BitVec.ofNat_add]

/-- `12 x + 9`, as `(x + 2 x) · 4 + 9`. -/
theorem n12_9 (x : Nat) :
    BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 x)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4))
      (BitVec.ofNat 64 9) = BitVec.ofNat 64 (12 * x + 9) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.ofNat_add, BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 x = y
  show (y + y * 2) * 4 + 9 = 12 * y + 9
  ring

/-- R13 past pending count `i`, `8` past its place. -/
theorem alias8 (p : BitVec 64) (i : Nat) :
    p + BitVec.ofNat 64 (8 * (i + 1)) = p + BitVec.ofNat 64 (8 * i) + BitVec.ofInt 64 8 := by
  rw [BitVec.add_assoc, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
    Nat.mul_succ]

/-- The fixup's slot: `p + (x + 9) - 9`. -/
theorem slot9 (p : BitVec 64) (x : Nat) :
    BinOp.apply .add .W64 (p + BitVec.ofNat 64 (x + 9)) (BitVec.ofNat 64 (2 ^ 64 - 9)) =
      p + BitVec.ofNat 64 x := by
  rw [add64, BitVec.ofNat_add, show BitVec.ofNat 64 (2 ^ 64 - 9) = -9 by decide]
  generalize BitVec.ofNat 64 x = y
  show p + (y + 9) + -9 = p + y
  ring

namespace RC

variable (r : RC)

/-- The op's table's frame offset is its `RowSet`'s. -/
theorem T_off : r.T.off = rowsOff r.t := by
  unfold RC.T tblOf RC.t tableOf; cases r.isXor <;> rfl

theorem T_cases : r.T = mulT ∨ r.T = xorT := by
  unfold RC.T tblOf; cases r.isXor <;> simp

theorem t_lt : r.t < 6 := by unfold RC.t tableOf; split <;> decide

theorem sB_rows : r.sB.seg.rows = r.s.seg.rows := bump_rows _ _

/-- The fixups' length after `i` passes. -/
theorem D_fixups (i : Nat) (hi : i ≤ r.P0.size) :
    (r.D i).seg.fixups.size = r.sB.seg.fixups.size + i := by
  have e : r.P0.size = r.sB.seg.pending.size := rfl
  simp only [RC.D, SegMem.drained, Array.size_append, Array.size_map, Array.size_extract]
  omega

end RC

end

public section

variable [Host] {k : Nat} {r : RC}

namespace RC

/-- The frame's 2808 bytes from `R - 8`. -/
abbrev Fr (r : RC) : BitVec 64 → Prop := InRange (r.c.R - 8#64) 2808

/-- **A leaf's writes to the frame and the segment's machine**: memory changed in `X` and the
frame; with the frame's bytes restored (`patch`), memory changed only in `X`; the machine held
there in tables of the old footprint is held after the leaf. -/
theorem held_frame (P : r.Pre) {σc : RtState} {hc : SegHdrs} {sc : SegMem GPow}
    {tbc : Option GPowHdr} {d : MachineData} (hS : r.Seg σc hc sc tbc d) {d' : DataMem}
    (hk : Kept d.dmem d') {X : BitVec 64 → Prop}
    (hw : SameOutside d.dmem d' fun a ↦ X a ∨ r.Fr a) :
    Kept d.dmem (SegWalk.patch d.dmem d' (r.c.R - 8#64) 2808) ∧
      SameOutside d.dmem (SegWalk.patch d.dmem d' (r.c.R - 8#64) 2808) X ∧
      (∀ a, ¬ r.Fr a → (SegWalk.patch d.dmem d' (r.c.R - 8#64) 2808).get? a = d'.get? a) ∧
      ∀ {sc' : SegMem GPow}, sc'.mem.g = sc.mem.g →
        SegHeld σc (SegWalk.patch d.dmem d' (r.c.R - 8#64) 2808) r.c.sa hc sc' r.c.pg r.c.pgt
          r.c.ga r.c.n r.c.gh tbc →
        SegHeld σc d' r.c.sa hc sc' r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc := by
  obtain ⟨hk1, hk2⟩ := patch_kept (a := r.c.R - 8#64) (n := 2808) hk
  have hF := (Seg.frameOk P hS).1
  refine ⟨hk1, fun a ha ↦ ?_, fun a ha ↦ patch_out ha, fun {sc'} hg H ↦ H.agree hk2 fun a hf ↦ ?_⟩
  · by_cases h : r.Fr a
    · exact patch_in h
    · rw [patch_out h]; exact hw a fun h' ↦ h'.elim ha h
  · by_cases h : r.Fr a
    · exfalso
      have hf' : Foot r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc a := by
        unfold Foot at hf ⊢; rw [← hg]; exact hf
      exact foot_not_frame hS.step.held hF hf' h
    · exact (patch_out h).symm

variable {σc : RtState} {hc : SegHdrs} {sc : SegMem GPow} {tbc : Option GPowHdr} {d : MachineData}

/-- A byte of the segment is no byte of the frame. -/
theorem seg_not_fr (P : r.Pre) (hS : r.Seg σc hc sc tbc d) {p : BitVec 64}
    (hp : InRange r.c.sa 272 p) : ¬ r.Fr p := fun hf ↦
  foot_not_frame hS.step.held (Seg.frameOk P hS).1 (.inl ⟨_, List.mem_cons_self, hp⟩) hf

/-- A byte of a block of the tables is no byte of the frame. -/
theorem blk_not_fr (P : r.Pre) (hS : r.Seg σc hc sc tbc d) {b : Region} (hb : b ∈ hc.blocks)
    {p : BitVec 64} (hp : InRange b.1 b.2 p) : ¬ r.Fr p := fun hf ↦
  foot_not_frame hS.step.held (Seg.frameOk P hS).1 (.inl ⟨_, mem_segRegions hb, hp⟩) hf

/-- A byte of a block of the tables is no byte of the segment. -/
theorem blk_not_seg (hS : r.Seg σc hc sc tbc d) {b : Region} (hb : b ∈ hc.blocks)
    {p : BitVec 64} (hp : InRange b.1 b.2 p) : ¬ InRange r.c.sa 272 p := fun hs ↦ by
  have H := hS.step.held
  have hmb := mem_segRegions (sa := r.c.sa) (ga := r.c.ga) (pgt := r.c.pgt) (n := r.c.n)
    (pg := r.c.pg) (gh := r.c.gh) (t := sc.mem.g) hb
  exact not_inRange_of_apart' (H.disj.1 _ List.mem_cons_self) (H.disj.1 _ hmb)
    ((List.pairwise_cons.1 H.disj.2).1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_append_right _ hb))))) hs hp

/-- **The table's rows' count** at a cut, the frame's word at region 0's `T.off + 32`. -/
theorem count_load (P : r.Pre) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rs0 ++ more)
    {g : Nat → BitVec 64} (hg : r.Gh g) (hS : r.Seg σc hc sc tbc d)
    (hrows : sc.seg.rows = r.s.seg.rows) :
    (Sym.load 0 (r.T.off + 32) 8).eval (B.envAt k g d) = BitVec.ofNat 64 (r.s.seg.rows r.t) := by
  obtain ⟨RA, -⟩ := Seg.rows P hS hrows
  have hw := (RA.tables r.t r.t_lt).count
  rw [RA.counts r.t r.t_lt, hrows] at hw
  obtain ⟨h0, -⟩ := env_gh (k := k) hrs hg (d := d)
  refine Reads.load_of (Env.base_eq h0) ?_
  have e : r.c.R - 8#64 + BitVec.ofNat 64 (r.T.off + 32) =
      r.c.R + BitVec.ofNat 64 (rowsOff r.t) + 24#64 := by
    rw [T_off, BitVec.ofNat_add]
    show r.c.R - (8 : BitVec 64) + (BitVec.ofNat 64 (rowsOff r.t) + (32 : BitVec 64)) =
      r.c.R + BitVec.ofNat 64 (rowsOff r.t) + (24 : BitVec 64)
    ring
  rw [e]
  exact hw

/-- **The fixups' header** at a cut: the length, the capacity, the pointer. -/
theorem fix_loads {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rs0 ++ more)
    {g : Nat → BitVec 64} (hg : r.Gh g)
    (H : SegHeld σc d.dmem r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc) :
    (Sym.load 1 40 8).eval (B.envAt k g d) = BitVec.ofNat 64 sc.seg.fixups.size ∧
      (Sym.load 1 24 8).eval (B.envAt k g d) = BitVec.ofNat 64 hc.x.fixups.cap.toNat ∧
      (Sym.load 1 32 8).eval (B.envAt k g d) = hc.x.fixups.ptr ∧
      sc.seg.fixups.size ≤ hc.x.fixups.cap.toNat := by
  have hb := (base_gh (k := k) (d := d) hrs hg).2.1
  obtain ⟨w0, w8, w16, hle⟩ := H.full.seg.fixups
  have e32 : r.c.sa + 24#64 + 8#64 = r.c.sa + BitVec.ofNat 64 32 := by
    rw [BitVec.add_assoc]; rfl
  have e40 : r.c.sa + 24#64 + 16#64 = r.c.sa + BitVec.ofNat 64 40 := by
    rw [BitVec.add_assoc]; rfl
  rw [e32] at w8
  rw [e40] at w16
  refine ⟨Reads.load_of hb w16, Reads.load_of hb w0, ?_, hle⟩
  rw [Reads.load_of hb w8, BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Host] in
/-- The pending counts' block, holding `n > 0` counts: a block of the tables. -/
theorem pend_blk {n : Nat} (hn : 0 < n) (hle : n ≤ hc.x.pending.cap.toNat) :
    (hc.x.pending.ptr, 8 * hc.x.pending.cap.toNat) ∈ hc.blocks :=
  pend_block (n := 0) (by omega)

omit [Host] in
/-- A byte of the first `n` pending counts is a byte of their block. -/
theorem pend_in {n : Nat} (hle : n ≤ hc.x.pending.cap.toNat) {p : BitVec 64}
    (hp : InRange hc.x.pending.ptr (8 * n) p) :
    InRange hc.x.pending.ptr (8 * hc.x.pending.cap.toNat) p := by
  unfold InRange at *; omega

/-! ## The drain's start -/

/-- **The drain's start's writes** (`tagMem`: frame words, the pending counts' length `0`): the
machine on its segment as `D 0`, in the same tables; the pending counts' bytes kept. -/
theorem tag_seg (P : r.Pre) {T : Tbl} (hT : T = mulT ∨ T = xorT) {g : Nat → BitVec 64}
    {st : MachineState} {Q : (Nat → BitVec 64) → MachineData → Prop}
    (hA : r.At k (tagCut T) Q g st) (hS : r.Seg σc hc r.sB tbc st.data) {S : SState}
    (hmem : S.mem = tagMem T) {d' : MachineData}
    (hm : Match ((tagCut T).envAt k g st.data) S d') {σ : List (Nat × Sym)} {B : Cut2}
    (hok : edgeOk2 σ (tagCut T) B 3 S limTag = true) :
    r.Seg σc hc (r.D 0) tbc d' ∧ PendingAt d'.dmem hc.x.pending.ptr r.P0 := by
  obtain ⟨hg, hdf, -⟩ := hA.p
  have hrs : (tagCut T).rs = rs0 ++ [] := rfl
  obtain ⟨h0, h1, -, -, -⟩ := env_gh (k := k) hrs hg (d := st.data)
  have H := hS.step.held
  have hnwS : NoWrap r.c.sa 272 := H.disj.1 _ List.mem_cons_self
  obtain ⟨hk, hso⟩ := leaf_same hA hm hok
  -- The writes: three frame ranges, the pending counts' length.
  have hcls : ∀ a, InLim ((tagCut T).envAt k g st.data) limTag a →
      InRange (r.c.sa + 64#64) 8 a ∨ r.Fr a := by
    intro a ha
    obtain ⟨q, hq, hin⟩ := inLim_range ha
    simp only [limTag, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> dsimp only at hin
    · rw [Env.base_eq h0] at hin; exact .inr (inRange_of_off P.fr.noWrap (by decide) hin)
    · rw [Env.base_eq h0] at hin; exact .inr (inRange_of_off P.fr.noWrap (by decide) hin)
    · rw [Env.base_eq h0] at hin; exact .inr (inRange_of_off P.fr.noWrap (by decide) hin)
    · rw [Env.base_eq h1] at hin; exact .inl hin
  obtain ⟨hk1, hso1, -, hheld⟩ := held_frame P hS hk (X := InRange (r.c.sa + 64#64) 8)
    (hso.mono hcls)
  have hw0 : ∀ i < 8, findWrite 1 (64 + i) (tagMem T) = some (.lit 0, i) := by
    rcases hT with rfl | rfl <;> decide
  have w0 : WordAt d'.dmem (r.c.sa + BitVec.ofNat 64 64) 8 0 :=
    Pool.Fixups.wordAt_of_write hm h1 (r := 1) (off := 64) (n := 8) (by decide) (v := .lit 0)
      (fun i hi ↦ by rw [hmem]; exact hw0 i hi) rfl (by decide) (by decide)
  have H1 := H.pendClear hk1 hso1 (w0.of_agree fun i hi ↦ patch_out (seg_not_fr P hS
    (inRange_of_off hnwS (o := 64) (k := 8) (by decide) (inRange_off0 hi))))
  have e0 : r.D 0 = { r.sB with seg.pending := #[] } := SegMem.drained_zero _ _
  have H2 : SegHeld σc d'.dmem r.c.sa hc (r.D 0) r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc :=
    hheld rfl (by rw [e0]; exact H1)
  refine ⟨leaf_seg (sc' := r.D 0) P hrs (rsp_cuts _ (by rcases hT with rfl | rfl <;> simp [cuts])) hA hS hm hok
    (by decide) (fun a ⟨q, hq, _⟩ ↦ by simp [limTag] at hq) rfl rfl H2, ?_⟩
  -- The pending counts' bytes: neither the frame's nor the segment's.
  have hle : r.P0.size ≤ hc.x.pending.cap.toNat := H.full.seg.pending.2.2.2
  refine PendingAt.agree H.full.pending (AgreeAt.of_inRange fun p hp ↦ hso p fun ha ↦ ?_)
  have hpos : 0 < r.P0.size := by unfold InRange at hp; omega
  have hblk := pend_blk hpos hle
  have hpb := pend_in hle hp
  rcases hcls p ha with h | h
  · exact blk_not_seg hS hblk hpb (inRange_of_off hnwS (o := 64) (k := 8) (by decide) h)
  · exact blk_not_fr P hS hblk hpb h

/-- The pending counts' length at the drain's start, `N`, as `lenZ` tests it. -/
theorem lenZ_eval {E : Env} (hl : (Sym.load 1 64 8).eval E = BitVec.ofNat 64 r.P0.size)
    (hlt : r.P0.size < 2 ^ 64) : lenZ.eval E = decide (r.P0.size = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 1 64 8).eval E)
    ((Sym.load 1 64 8).eval E)) (BitVec.ofNat 64 0) = _
  rw [hl, and64_self, eq64 hlt (by decide)]

/-- **The drain's start to its end**, nothing to drain. -/
theorem tag_done (P : r.Pre) {T : Tbl} (hT : T = mulT ∨ T = xorT) (hTr : r.T = T) (W : TblW T)
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : r.At k (tagCut T) r.qTag g st)
    (hm : Match ((tagCut T).envAt k g st.data) W.tag0 st'.data)
    (hc : CondsOk ((tagCut T).envAt k g st.data) [(lenZ, true)])
    (hpc : st'.pc = Host.addrOf (k + (drainedCut T).i)) :
    r.At k (drainedCut T) r.qDrained (gOf (σTagDone T) ((tagCut T).envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, σc, hc', tbc, hS, -⟩ := hA.p
  have hrs : (tagCut T).rs = rs0 ++ [] := rfl
  have hchk := W.ok
  simp only [drainOk, drainChecks, List.all_cons, List.all_nil, id_eq, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨hok, hcov⟩, -⟩ := hchk
  obtain ⟨hSeg, -⟩ := tag_seg P hT hA hS W.mTag.1 hm hok
  have L : SegLoads ((tagCut T).envAt k g st.data) hc' r.sB r.c.pgt r.c.n := loads hrs hg hS.step.held
  have hle : r.P0.size ≤ hc'.x.pending.cap.toNat := L.lt.2.2.2.2.2.2.2.2
  have hz : lenZ.eval ((tagCut T).envAt k g st.data) = true := hc.1
  rw [lenZ_eval L.plen (by have := hc'.x.pending.cap.isLt; omega)] at hz
  have hN : r.P0.size = 0 := of_decide_eq_true hz
  have h45 : gOf (σTagDone T) ((tagCut T).envAt k g st.data) 45 =
      BitVec.ofNat 64 (r.sB.seg.rows r.t) := by
    show (Sym.load 0 (T.off + 32) 8).eval _ = _
    have hcnt := count_load (k := k) P (B := tagCut T) hrs hg hS r.sB_rows (d := st.data)
    rw [hTr] at hcnt
    rw [hcnt, r.sB_rows]
  refine next hA hm hpc hok hcov (by rcases hT with rfl | rfl <;> decide)
    (by rcases hT with rfl | rfl <;> decide) (fresh2_none (by rcases hT with rfl | rfl <;> decide))
    (fun q hq ↦ by rcases hT with rfl | rfl <;> simp [drainedCut, mkCut] at hq) rfl
    ⟨⟨σc, hc', tbc, by rw [hN]; exact hSeg, trivial⟩, h45⟩

/-- **The drain's start to its head**, pass `0`. -/
theorem tag_loop (P : r.Pre) {T : Tbl} (hT : T = mulT ∨ T = xorT) (hTr : r.T = T) (W : TblW T)
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : r.At k (tagCut T) r.qTag g st)
    (hm : Match ((tagCut T).envAt k g st.data) W.tag1 st'.data)
    (hc : CondsOk ((tagCut T).envAt k g st.data) [(lenZ, false)])
    (hpc : st'.pc = Host.addrOf (k + (loopCut T).i)) :
    ∃ ph, r.At k (loopCut T) (r.qLoop ph 0) (gOf (σTagLoop T) ((tagCut T).envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, σc, hc', tbc, hS, -⟩ := hA.p
  have hrs : (tagCut T).rs = rs0 ++ [] := rfl
  set E := (tagCut T).envAt k g st.data with hE
  have hchk := W.ok
  simp only [drainOk, drainChecks, List.all_cons, List.all_nil, id_eq, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨-, ⟨hok, hcov⟩, -⟩ := hchk
  obtain ⟨hSeg, hpend⟩ := tag_seg P hT hA hS W.mTag.2 hm hok
  have H := hS.step.held
  have L : SegLoads E hc' r.sB r.c.pgt r.c.n := loads hrs hg H
  obtain ⟨f40, -, -, -⟩ := fix_loads (k := k) (d := st.data) hrs hg H
  have hle : r.P0.size ≤ hc'.x.pending.cap.toNat := L.lt.2.2.2.2.2.2.2.2
  have hz : lenZ.eval E = false := hc.1
  rw [lenZ_eval L.plen (by have := hc'.x.pending.cap.isLt; omega)] at hz
  have hN : 0 < r.P0.size := Nat.pos_of_ne_zero (of_decide_eq_false hz)
  have hptr : (Sym.load 1 56 8).eval E = hc'.x.pending.ptr := by
    rw [L.pptr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  set g' := gOf (σTagLoop T) E with hg'
  have hg2 : r.Gh g' := gh_of (k := k) (A := tagCut T) (d := st.data)
    (by rcases hT with rfl | rfl <;> decide) hg
  have h25 : g' 25 = hc'.x.pending.ptr + BitVec.ofNat 64 (8 * 0) := by
    show (Sym.load 1 56 8).eval E = _
    rw [hptr, Nat.mul_zero]; exact (BitVec.add_zero _).symm
  have h41 : g' 41 = hc'.x.pending.ptr + BitVec.ofNat 64 (8 * (0 + 1)) := by
    show (mkAdd64 (.load 1 56 8) (.lit 8)).eval E = _
    rw [eval_mkAdd64, hptr]; rfl
  have hfx0 : (r.D 0).seg.fixups.size = r.sB.seg.fixups.size := by
    rw [r.D_fixups 0 (Nat.zero_le _), Nat.add_zero]
  refine ⟨hc'.x.pending, next hA hm hpc hok hcov (by rcases hT with rfl | rfl <;> decide)
    (by rcases hT with rfl | rfl <;> decide)
    (fresh2_blockCell (more := []) P hSeg (by decide) rfl
      (by rcases hT with rfl | rfl <;> decide) (by rcases hT with rfl | rfl <;> decide) hg2
      (fun q hq ↦ by cases hq) (pend_blk hN hle) (o := 8 * 0) (by dsimp only; omega) h25) ?_ rfl
    ⟨hN, ⟨σc, hc', tbc, hSeg, rfl, ⟨hle, hpend⟩, trivial⟩, h41, ?_, ?_, ?_, ?_⟩⟩
  · -- the alias: R13 past pending count `0`
    intro q hq
    simp only [loopCut, mkCut, List.mem_singleton] at hq
    subst hq
    have hreg := regions_gh (k := k) (B := loopCut T) (more := [(25, 8)]) rfl hg2 (d := st'.data)
    show g' 41 = ((loopCut T).envAt k g' st'.data).base 3 + BitVec.ofInt 64 8
    rw [Env.base_eq (by rw [hreg]; rfl), h41, h25]
    exact alias8 _ _
  · show (Sym.load 1 40 8).eval E = _
    rw [f40, hfx0]
  · show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BinOp.apply .add .W64
      ((Sym.load 1 40 8).eval E) (BinOp.apply .mul .W64 ((Sym.load 1 40 8).eval E)
      (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 9) = _
    rw [f40, hfx0]
    exact n12_9 _
  · show BinOp.apply .add .W64 ((Sym.load 1 56 8).eval E)
      (BinOp.apply .mul .W64 ((Sym.load 1 64 8).eval E) (BitVec.ofNat 64 8)) = _
    rw [hptr, L.plen, mul8_ofNat, add64]
  · show (Sym.load 0 (T.off + 32) 8).eval E = _
    have hcnt := count_load (k := k) P (B := tagCut T) hrs hg hS r.sB_rows (d := st.data)
    rw [hTr] at hcnt
    rw [hcnt, r.sB_rows]

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
