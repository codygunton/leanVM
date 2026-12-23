module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.DrainPlan
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Held
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Grow

/-!
# An opcode handler's row (x86-64): the drain's start

- `held_frame`: a leaf's writes to the frame and to the segment: the machine held after them
  from a lemma about the segment's writes alone (memory with the frame's bytes restored, `patch`);
- `count_load`: the table's rows' count, the frame's word at `T.off + 32` of region 0;
- `fix_loads`: the fixups' header in the segment;
- `tag_seg`: the drain's start's writes, the pending counts' length `0`: the machine `D 0`, the
  pending counts' bytes kept;
- `tag_done`, `tag_loop`: the table's drain start (`tagCut`) to the drain's end (`qDrained`,
  nothing to drain) or its head (`qLoop`, pass `0`).

Every lemma takes the table `T` with its walks `W : DW T`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (SegLoads eq64 add1_64)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' toNat_add_of_lt)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-! ## The values -/

theorem add64 (a b : BitVec 64) : BinOp.apply .add .W64 a b = a + b := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem and64_self (a : BitVec 64) : BinOp.apply .and .W64 a a = a := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]

theorem addNat64 (a b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  rw [add64, BitVec.ofNat_add]

theorem mul8_ofNat (j : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, Sym.low, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul,
    BitVec.toNat_ofNat]
  omega

theorem trunc32 {a : Nat} (ha : a < 2 ^ 32) :
    UnOp.apply .trunc .W32 (BitVec.ofNat 64 a) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, Sym.low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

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

/-- The cursor past pending count `i`, `8` past its place. -/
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

/-- A byte of a leaf's write range, as an address range. -/
theorem inLim_range [Kraken.Labels] {env : Env} {l : List (Nat × Nat × Nat)} {a : BitVec 64}
    (ha : InLim env l a) :
    ∃ q ∈ l, InRange (env.base q.1 + BitVec.ofNat 64 q.2.1) (q.2.2 - q.2.1) a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  refine ⟨q, hq, ?_⟩
  rw [Env.base_eq hb]
  have e : (b + BitVec.ofNat 64 q.2.1).toNat = b.toNat + q.2.1 :=
    toNat_add_of_lt (by have := a.isLt; omega)
  unfold InRange
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e]; omega), e]
  omega

/-! ## Memory halfway through a leaf -/

theorem patch_in {d d' : DataMem} {a p : BitVec 64} {n : Nat} (hp : InRange a n p) :
    (SegWalk.patch d d' a n).get? p = d.get? p := by
  rw [SegWalk.patch_get]; simp [hp]

theorem patch_out {d d' : DataMem} {a p : BitVec 64} {n : Nat} (hp : ¬ InRange a n p) :
    (SegWalk.patch d d' a n).get? p = d'.get? p :=
  SegWalk.patch_off hp

theorem patch_kept {d d' : DataMem} {a : BitVec 64} {n : Nat} (hk : Kept d d') :
    Kept d (SegWalk.patch d d' a n) ∧ Kept (SegWalk.patch d d' a n) d' := by
  constructor
  · intro p hp
    by_cases h : InRange a n p
    · rw [patch_in h]; exact hp
    · rw [patch_out h]; exact hk p hp
  · intro p hp
    by_cases h : InRange a n p
    · rw [patch_in h] at hp; exact hk p hp
    · rw [patch_out h] at hp; exact hp

namespace DC

variable (r : DC)

/-- The fixups' length after `i` passes. -/
theorem D_fixups (i : Nat) (hi : i ≤ r.P0.size) :
    (r.D i).seg.fixups.size = r.sD.seg.fixups.size + i := by
  have e : r.P0.size = r.sD.seg.pending.size := rfl
  simp only [DC.D, SegMem.drained, Array.size_append, Array.size_map, Array.size_extract]
  omega

end DC

end


public section

variable [Host] {k : Nat} {r : DC}

namespace DC

/-- The frame's 2808 bytes from `R - 8`. -/
abbrev Fr (r : DC) : BitVec 64 → Prop := InRange (r.c.R - 8#64) 2808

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
  have hF := (RC.Seg.frameOk P hS).1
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
  foot_not_frame hS.step.held (RC.Seg.frameOk P hS).1 (.inl ⟨_, List.mem_cons_self, hp⟩) hf

/-- A byte of a block of the tables is no byte of the frame. -/
theorem blk_not_fr (P : r.Pre) (hS : r.Seg σc hc sc tbc d) {b : Region} (hb : b ∈ hc.blocks)
    {p : BitVec 64} (hp : InRange b.1 b.2 p) : ¬ r.Fr p := fun hf ↦
  foot_not_frame hS.step.held (RC.Seg.frameOk P hS).1 (.inl ⟨_, mem_segRegions hb, hp⟩) hf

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
  obtain ⟨RA, -⟩ := RC.Seg.rows P hS hrows
  have hw := (RA.tables r.t r.Tok.ht).count
  rw [RA.counts r.t r.Tok.ht, hrows] at hw
  obtain ⟨h0, -⟩ := RC.env_gh (k := k) hrs hg (d := d)
  refine Arith.Reads.load_of (Env.base_eq h0) ?_
  have e : r.c.R - 8#64 + BitVec.ofNat 64 (r.T.off + 32) =
      r.c.R + BitVec.ofNat 64 (rowsOff r.t) + 24#64 := by
    rw [r.Tok.hoff, BitVec.ofNat_add]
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
  have hb := (RC.base_gh (k := k) (d := d) hrs hg).2.1
  obtain ⟨w0, w8, w16, hle⟩ := H.full.seg.fixups
  have e32 : r.c.sa + 24#64 + 8#64 = r.c.sa + BitVec.ofNat 64 32 := by
    rw [BitVec.add_assoc]; rfl
  have e40 : r.c.sa + 24#64 + 16#64 = r.c.sa + BitVec.ofNat 64 40 := by
    rw [BitVec.add_assoc]; rfl
  rw [e32] at w8
  rw [e40] at w16
  refine ⟨Arith.Reads.load_of hb w16, Arith.Reads.load_of hb w0, ?_, hle⟩
  rw [Arith.Reads.load_of hb w8, BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Host] in
/-- The pending counts' block, with room for one more: a block of the tables. -/
theorem pend_block {n : Nat} (hlt : n < hc.x.pending.cap.toNat) :
    (hc.x.pending.ptr, 8 * hc.x.pending.cap.toNat) ∈ hc.blocks := by
  have hcap : hc.x.pending.cap ≠ 0#64 := fun e ↦ by rw [e] at hlt; simp at hlt
  rw [SegVec.blocks_split .pending hc]
  simp [SegVec.hdr, SegVec.size, VecHdr.block, hcap]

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

/-- **A new region inside a block of the tables**: `Fresh2` for a cut's new region at `j`, a born
range of `len > 0` bytes at `o` in a block of the machine's tables. -/
theorem fresh2_blockCell (P : r.Pre) (hS : r.Seg σc hc sc tbc d) {B : Cut2}
    {more : List (Nat × Nat)} {j len : Nat} (hlen : 0 < len)
    (hrs : B.rs = rs0 ++ more ++ [(j, len)]) (h2ro : 2 ∈ B.ro)
    (hborn : (3 + more.length) ∈ B.born) {g' : Nat → BitVec 64} (hg : r.Gh g')
    (hM : ∀ q ∈ more, Apart (g' j) len (g' q.1) q.2)
    {blk : Region} (hblk : blk ∈ hc.blocks) {o : Nat} (ho : o + len ≤ blk.2)
    (hj : g' j = blk.1 + BitVec.ofNat 64 o) :
    Fresh2 r.m d r.O B g' (3 + more.length) := by
  have H := hS.step.held
  have hF := (RC.Seg.frameOk P hS).1
  have hmb := mem_segRegions (sa := r.c.sa) (ga := r.c.ga) (pgt := r.c.pgt) (n := r.c.n)
    (pg := r.c.pg) (gh := r.c.gh) (t := sc.mem.g) hblk
  have hnwB : NoWrap blk.1 blk.2 := H.disj.1 _ hmb
  have hin : ∀ i < len, InRange blk.1 blk.2 (g' j + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hj, BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_off0 (by omega)
  refine RC.fresh2_at hrs h2ro hg (fun i hi ↦ mapped_byte (H.live blk hblk).2.1 (hin i hi))
    (by rw [hj]; exact (nw_sub hnwB ho hlen).1)
    (by rw [hj]; exact apart_sub hnwB ho hlen (Hints.apart_symm (hF.seg blk hmb)))
    (by rw [hj]; exact apart_sub hnwB ho hlen (Hints.apart_symm
      ((List.pairwise_cons.1 H.disj.2).1 blk (by simp [hblk]))))
    (fun _ ↦ by rw [hj]; exact apart_sub hnwB ho hlen (apart_got hnwB (by
      have := H.pos blk hblk; omega) (H.got _ hmb) (RC.got_facts P).2.1))
    hM (fun h ↦ absurd hborn h) fun _ i hi ↦ ?_
  rcases RC.Seg.blocks_out hS ⟨blk, hblk, hin i hi⟩ with h | h
  · exact .inl h
  · exact .inr (Option.isNone_iff_eq_none.1 h)

/-! ## The drain's start -/

/-- **The drain's start's writes** (`tagMem`: frame words, the pending counts' length `0`): the
machine on its segment as `D 0`, in the same tables; the pending counts' bytes kept. -/
theorem tag_seg (P : r.Pre) {T : DT} {g : Nat → BitVec 64}
    {st : MachineState} {Q : (Nat → BitVec 64) → MachineData → Prop}
    (hA : r.At k (tagCut T) Q g st) (hS : r.Seg σc hc r.sD tbc st.data) {S : SState}
    (hmem : S.mem = tagMem T) {d' : MachineData}
    (hm : Match ((tagCut T).envAt k g st.data) S d') {σ : List (Nat × Sym)} {B : Cut2}
    (hok : edgeOk2 σ (tagCut T) B 3 S limTag = true) :
    r.Seg σc hc (r.D 0) tbc d' ∧ PendingAt d'.dmem hc.x.pending.ptr r.P0 := by
  obtain ⟨hg, hdf, -⟩ := hA.p
  have hrs : (tagCut T).rs = rs0 ++ [] := rfl
  obtain ⟨h0, h1, -, -, -⟩ := RC.env_gh (k := k) hrs hg (d := st.data)
  have H := hS.step.held
  have hnwS : NoWrap r.c.sa 272 := H.disj.1 _ List.mem_cons_self
  obtain ⟨hk, hso⟩ := RC.leaf_same hA hm hok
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
    intro i hi; interval_cases i <;> rfl
  have w0 : WordAt d'.dmem (r.c.sa + BitVec.ofNat 64 64) 8 0 :=
    Pool.Fixups.wordAt_of_write hm h1 (r := 1) (off := 64) (n := 8) (by decide) (v := .lit 0)
      (fun i hi ↦ by rw [hmem]; exact hw0 i hi) rfl (by decide) (by decide)
  have H1 := H.pendClear hk1 hso1 (w0.of_agree fun i hi ↦ patch_out (seg_not_fr P hS
    (inRange_of_off hnwS (o := 64) (k := 8) (by decide) (inRange_off0 hi))))
  have e0 : r.D 0 = { r.sD with seg.pending := #[] } := SegMem.drained_zero _ _
  have H2 : SegHeld σc d'.dmem r.c.sa hc (r.D 0) r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc :=
    hheld rfl (by rw [e0]; exact H1)
  refine ⟨RC.leaf_seg (sc' := r.D 0) P hrs rsp_mkCut hA hS hm hok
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
theorem lenZ_eval {T : DT} {E : Env} (hl : T.lenS.eval E = BitVec.ofNat 64 r.P0.size)
    (hlt : r.P0.size < 2 ^ 64) : (lenZ T).eval E = decide (r.P0.size = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (T.lenS.eval E) (T.lenS.eval E))
    (BitVec.ofNat 64 0) = _
  rw [hl, and64_self, eq64 hlt (by decide)]

/-- The pending counts at the drain's start fit their block. -/
theorem P0_le {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rs0 ++ more) {g : Nat → BitVec 64}
    (hg : r.Gh g) (hS : r.Seg σc hc r.sD tbc d) :
    r.P0.size ≤ hc.x.pending.cap.toNat ∧
      (Sym.load 1 56 8).eval (B.envAt k g d) = hc.x.pending.ptr := by
  have L : SegLoads (B.envAt k g d) hc r.sD r.c.pgt r.c.n := RC.loads hrs hg hS.step.held
  exact ⟨L.lt.2.2.2.2.2.2.2.2, by rw [L.pptr, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩

/-- **The drain's start to its end**, nothing to drain. -/
theorem tag_done (P : r.Pre) {T : DT} (hTr : r.T = T) (W : DW T)
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : r.At k (tagCut T) (r.qTag k) g st)
    (hm : Match ((tagCut T).envAt k g st.data) W.tag0 st'.data)
    (hc : CondsOk ((tagCut T).envAt k g st.data) [(lenZ T, true)])
    (hpc : st'.pc = Host.addrOf (k + (drainedCut T).i)) :
    r.At k (drainedCut T) r.qDrained (gOf (σTagDone T) ((tagCut T).envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, ⟨σc, hc', tbc, hS, -⟩, hlen⟩ := hA.p
  have hrs : (tagCut T).rs = rs0 ++ [] := rfl
  have hchk := W.ok
  simp only [drainOk, drainChecks, List.all_cons, List.all_nil, id_eq, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨hok, hcov⟩, -⟩ := hchk
  obtain ⟨hSeg, -⟩ := tag_seg P hA hS W.mTag.1 hm hok
  have hle := (P0_le (k := k) hrs hg hS (d := st.data)).1
  have hz : (lenZ T).eval ((tagCut T).envAt k g st.data) = true := hc.1
  rw [lenZ_eval (hTr ▸ hlen) (by have := hc'.x.pending.cap.isLt; omega)] at hz
  have hN : r.P0.size = 0 := of_decide_eq_true hz
  have h45 : gOf (σTagDone T) ((tagCut T).envAt k g st.data) 45 =
      BitVec.ofNat 64 (r.sD.seg.rows r.t) := by
    show (Sym.load 0 (T.off + 32) 8).eval _ = _
    have hcnt := count_load (k := k) P (B := tagCut T) hrs hg hS r.rowsD (d := st.data)
    rw [hTr] at hcnt
    rw [hcnt, r.rowsD]
  refine RC.next hA hm hpc hok hcov W.hb_tag (by rfl) (fresh2_none (by simp [drainedCut, mkCut, rs0]))
    (fun q hq ↦ by simp [drainedCut, mkCut] at hq) rfl
    ⟨⟨σc, hc', tbc, by rw [hN]; exact hSeg, trivial⟩, h45⟩

/-- **The drain's start to its head**, pass `0`. -/
theorem tag_loop (P : r.Pre) {T : DT} (hTr : r.T = T) (W : DW T)
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : r.At k (tagCut T) (r.qTag k) g st)
    (hm : Match ((tagCut T).envAt k g st.data) W.tag1 st'.data)
    (hc : CondsOk ((tagCut T).envAt k g st.data) [(lenZ T, false)])
    (hpc : st'.pc = Host.addrOf (k + (loopCut T).i)) :
    ∃ ph, r.At k (loopCut T) (r.qLoop ph 0) (gOf (σTagLoop T) ((tagCut T).envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, ⟨σc, hc', tbc, hS, -⟩, hlen⟩ := hA.p
  have hrs : (tagCut T).rs = rs0 ++ [] := rfl
  set E := (tagCut T).envAt k g st.data with hE
  have hchk := W.ok
  simp only [drainOk, drainChecks, List.all_cons, List.all_nil, id_eq, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨-, ⟨hok, hcov⟩, -⟩ := hchk
  obtain ⟨hSeg, hpend⟩ := tag_seg P hA hS W.mTag.2 hm hok
  have H := hS.step.held
  obtain ⟨f40, -, -, -⟩ := fix_loads (k := k) (d := st.data) hrs hg H
  obtain ⟨hle, hptr⟩ := P0_le (k := k) hrs hg hS (d := st.data)
  have hlen' : T.lenS.eval E = BitVec.ofNat 64 r.P0.size := hTr ▸ hlen
  have hz : (lenZ T).eval E = false := hc.1
  rw [lenZ_eval hlen' (by have := hc'.x.pending.cap.isLt; omega)] at hz
  have hN : 0 < r.P0.size := Nat.pos_of_ne_zero (of_decide_eq_false hz)
  set g' := gOf (σTagLoop T) E with hg'
  have hg2 : r.Gh g' := RC.gh_of (k := k) (A := tagCut T) (d := st.data) (by rfl) hg
  have h25 : g' 25 = hc'.x.pending.ptr + BitVec.ofNat 64 (8 * 0) := by
    show (Sym.load 1 56 8).eval E = _
    rw [hptr, Nat.mul_zero]; exact (BitVec.add_zero _).symm
  have h41 : g' 41 = hc'.x.pending.ptr + BitVec.ofNat 64 (8 * (0 + 1)) := by
    show (mkAdd64 (.load 1 56 8) (.lit 8)).eval E = _
    rw [eval_mkAdd64, hptr]; rfl
  have hfx0 : (r.D 0).seg.fixups.size = r.sD.seg.fixups.size := by
    rw [r.D_fixups 0 (Nat.zero_le _), Nat.add_zero]
  refine ⟨hc'.x.pending, RC.next hA hm hpc hok hcov W.hb_tag (by rfl)
    (fresh2_blockCell (more := []) P hSeg (by decide) rfl ro2_mkCut (mem_born (by decide)) hg2
      (fun q hq ↦ by cases hq) (pend_blk hN hle) (o := 8 * 0) (by dsimp only; omega) h25) ?_ rfl
    ⟨hN, ⟨σc, hc', tbc, hSeg, rfl, ⟨hle, hpend⟩, trivial⟩, h41, ?_, ?_, ?_, ?_⟩⟩
  · -- the alias: the cursor past pending count `0`
    intro q hq
    simp only [loopCut, mkCut, List.mem_singleton] at hq
    subst hq
    have hreg := RC.regions_gh (k := k) (B := loopCut T) (more := [(25, 8)]) rfl hg2 (d := st'.data)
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
      (BinOp.apply .mul .W64 (T.lenS.eval E) (BitVec.ofNat 64 8)) = _
    rw [hptr, hlen', mul8_ofNat, add64]
  · show (Sym.load 0 (T.off + 32) 8).eval E = _
    have hcnt := count_load (k := k) P (B := tagCut T) hrs hg hS r.rowsD (d := st.data)
    rw [hTr] at hcnt
    rw [hcnt, r.rowsD]

end DC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
