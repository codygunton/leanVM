module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Loop.Setup
public import ProverX64V3Clmul.Execute.SegWalk.PowKit

/-!
# `walk::<Segment>`'s `WindowsExp` handler (x86-64), the windows' loop: one window

The window's part of iteration `i`, a piece over the handler's context (`Xw`), from the head to
`start` with window `i`'s power `g^window(i)` in ghost 28 (`PS`):

- `head_next`: `width = 0`, the power `1` at `start`; else the bits' loop at `j = 0` (`PB`);
- `bits_next`: bit `j` of the word at `start + width · i + j` (its bound's panic dead under
  `WinBound`), or'ed into the window at `j`; then the next bit, or the window `0` (the power `1`
  at `start`), or `g_pow`'s loop from the window, the base `2`, the result `1`;
- `bits_run`: the bits' loop to `start` or `g_pow`'s loop; `pow_end`: `PowKit.pow_run` to `start`;
- `window_run`: from the head, `start` with `PS`, or a stop entry.

The window's arithmetic is `Execute.WindowArith`'s, shared with `walk::<Mem>`'s handler.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Loop

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF LPre KeptG gE regions_rs lookup_none
  keptGh)
open ProverX64V3Clmul.Execute.WindowArith (part part_succ part_lt wordBit_lt wordBit_eq idx_eval
  lane_eval laneSel_eval bit_eval orShl_eval more_eval zero_eval mul32_eval add32_eval u32_eval
  zero32_eval)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (wordBit window maxCells)
open ProverX64V3Clmul.Pool.GPowers (powAcc)
open LeanVM.Parameters (E g ofK)

@[expose] public section

/-- **At the window's part's end** (`start`): window `i`'s power's lane in ghost 28. -/
def PS [Kraken.Labels] (c : HCtx) (V : LV) (i : Nat) (s : SegMem GPow) (g : Nat → BitVec 64)
    (m : MachineData) : Prop :=
  PF (Xw c V i) frW s (fun _ ↦ True) g m ∧ g 28 = (V.f i).c0.lane.toBitVec

/-- **At the bits' head after `j` bits**: `start + width · i` (ghost 60), `j` (61), the window's
first `j` bits (62). -/
def PB [Kraken.Labels] (c : HCtx) (V : LV) (i : Nat) (s : SegMem GPow) (j : Nat)
    (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  PF (Xw c V i) frW s (fun _ ↦ True) g m ∧ g 60 = BitVec.ofNat 64 (V.start + V.width * i) ∧
    g 61 = BitVec.ofNat 64 j ∧ g 62 = BitVec.ofNat 64 (part V.w (V.start + i * V.width) j)

/-- **The iteration's bounds**: `i < count`, `width ≤ 64` (`hintWF`), the windows in the word
(`WinBound`), the hint's fields `u32`s. -/
structure IB (V : LV) (i : Nat) : Prop where
  hi : i < V.count
  w64 : V.width ≤ 64
  win : WinBound V.start V.width V.count
  cnt32 : V.count < 2 ^ 32

end

/-! ## Facts -/

public section

namespace IB

variable {V : LV} {i : Nat} (B : IB V i)
include B

theorem wi_le : V.start + V.width * i + V.width ≤ 192 := by
  have h1 : V.width * i + V.width ≤ V.width * V.count := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ B.hi
  have := B.win; unfold WinBound at this; omega

theorem start32 : V.start < 2 ^ 32 := by have := B.wi_le; omega

theorem base_lt : V.start + V.width * i < 2 ^ 32 := by have := B.wi_le; omega

theorem mul_lt : V.width * i < 2 ^ 32 := by have := B.wi_le; omega

theorem i32 : i < 2 ^ 32 := by have := B.hi; have := B.cnt32; omega

end IB

/-- The window `0`'s power is `1`. -/
theorem lane_one {V : LV} {i : Nat} (h : window V.w V.start V.width i = 0) :
    (V.f i).c0.lane.toBitVec = BitVec.ofNat 64 1 := by
  show (ofK (g ^ window V.w V.start V.width i)).c0.lane.toBitVec = _
  rw [h]
  rfl

/-- **`g^μ`'s word** is `F64::pow`'s loop from `1` and `2`. -/
theorem lane_pow {V : LV} {i : Nat} :
    (V.f i).c0.lane.toBitVec = powAcc 1#64 2#64 (window V.w V.start V.width i) :=
  PowKit.lane_pow _

end

/-! ## The cuts' facts -/

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {s1 : SegMem GPow} {V : LV} {i : Nat}

omit [Host] in
theorem frW_ok : ∀ q ∈ frW, 0 < q.2 ∧ q.1 + q.2 ≤ 2800 := by decide

omit [Host] in
theorem limC_ok : ∀ q ∈ limC, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧
    (q.2.1 - 8, q.2.2 - q.2.1) ∈ frW := by decide

omit [Host] in
/-- The loop's ghosts' numbers. -/
theorem loopKeys_eq [Kraken.Labels] {q : BitVec 64} :
    (loopEx q V i).map Prod.fst = [50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 69] := rfl

/-- **A loop piece's ghosts across an edge** whose new ghosts `ks` are none of the kit's and none
of the loop's (the bits' loop's `60` to `62`, the next index's `63`, among them). -/
theorem gh_over {X : PCtx} {q : BitVec 64} (hX : X.ex = loopEx q V i) {g : Nat → BitVec 64}
    (hg : Gh X g) {σ : List (Nat × Sym)} {ks : List Nat} (hk : σ.map Prod.fst = ks)
    (hd : ∀ j ∈ ks, j ∉ keptGh ∧ j ∉ [50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 69])
    {B : Cut2} {d : MachineData} : Gh X (gOf σ (B.envAt k g d)) := by
  have hn : ∀ j, (j ∈ keptGh ∨ j ∈ [50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 69]) →
      σ.lookup j = none := by
    intro j hj
    induction σ generalizing ks with
    | nil => rfl
    | cons q σ ih =>
      subst hk
      have hne : ¬ (j == q.1) = true := fun h ↦ by
        rw [beq_iff_eq] at h
        subst h
        obtain ⟨h1, h2⟩ := hd _ List.mem_cons_self
        rcases hj with hj | hj
        · exact h1 hj
        · exact h2 hj
      simp only [List.lookup, hne]
      exact ih rfl fun j' hj' ↦ hd j' (List.mem_cons_of_mem _ hj')
  have he : ∀ j, (j ∈ keptGh ∨ j ∈ [50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 69]) →
      gOf σ (B.envAt k g d) j = g j := fun j hj ↦ by
    simp only [gOf, sv, hn j hj, Option.getD_none]
    rfl
  exact ⟨(he 17 (.inl (by decide))).trans hg.base, (he 20 (.inl (by decide))).trans hg.sa,
    (he 30 (.inl (by decide))).trans hg.v0, (he 31 (.inl (by decide))).trans hg.v1,
    (he 32 (.inl (by decide))).trans hg.v2, (he 33 (.inl (by decide))).trans hg.t,
    (he 40 (.inl (by decide))).trans hg.own0, (he 41 (.inl (by decide))).trans hg.own1,
    (he 42 (.inl (by decide))).trans hg.own2, (he 43 (.inl (by decide))).trans hg.own3,
    (he 44 (.inl (by decide))).trans hg.used, (he 45 (.inl (by decide))).trans hg.pgt,
    (he 46 (.inl (by decide))).trans hg.n, fun p hp ↦ (he p.1 (.inr (by
      rw [← loopKeys_eq (q := q) (V := V) (i := i), ← hX]
      exact List.mem_map.2 ⟨p, hp, rfl⟩))).trans (hg.ex p hp)⟩

/-- **The window's part's facts**: the handler's frame, its ghosts, its writes in the frame. -/
theorem lpreW (H : HFrame c) : LPre (Xw c V i) frW [] where
  toHFrame := H
  ex := loopEx_ok
  tlt := by show 0 < 2 ^ 28; decide
  frIn := PutKit.frIn_of H frW_ok
  osOk := by simp

/-- A cut over the frame, the segment, the hint and the lookup: its bases. -/
theorem bases {B : Cut2} (hrs : B.rs = rsL) {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).base 0 = g 17 ∧ (B.envAt k g d).base 2 = g 56 ∧
      (B.envAt k g d).base 3 = g 69 := by
  have hreg := regions_rs (k := k) (B := B) (rest := [(56, 32), (69, 16)]) hrs (g := g) (d := d)
  exact ⟨Env.base_eq (by rw [hreg]; rfl), Env.base_eq (by rw [hreg]; rfl),
    Env.base_eq (by rw [hreg]; rfl)⟩

/-- Such a cut's alias: the hint's ghost its base. -/
theorem al_rsL {B : Cut2} (hrs : B.rs = rsL) (hal : B.aliases = [(.var 56, 2, 0)])
    {g : Nat → BitVec 64} {d : MachineData} :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [hal, List.mem_singleton] at hq
  subst hq
  show g 56 = (B.envAt k g d).base 2 + BitVec.ofInt 64 0
  rw [(bases (k := k) hrs).2.1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- The lookup's alignment at such a cut. -/
theorem lk_align (H : HFrame c) {B : Cut2} (hrs : B.rs = rsL) {g : Nat → BitVec 64}
    (hg : Gh (Xw c V i) g) {d : MachineData} :
    ((alignFact 3 16).1.eval (B.envAt k g d)).toNat < (alignFact 3 16).2 := by
  have hlk := H.on.consts.1 spillLabel spill_mem
  show (BinOp.apply .and .W64 ((B.envAt k g d).base 3 + BitVec.ofInt 64 0)
    (BitVec.ofNat 64 15)).toNat < 1
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, (bases (k := k) hrs).2.2,
    (lgh hg).lk]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
  rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := hlk.2.1
  omega

/-- `head`'s and `powH`'s bounds: the lookup's alignment. -/
theorem bd_lk (H : HFrame c) {B : Cut2} (hrs : B.rs = rsL)
    (hbd : B.bounds = [alignFact 3 16]) {g : Nat → BitVec 64} (hg : Gh (Xw c V i) g)
    {d : MachineData} : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g d)).toNat < q.2 := by
  intro q hq
  rw [hbd, List.mem_singleton] at hq
  subst hq
  exact lk_align H hrs hg

/-- **`bitsH`'s bounds**: the word's copy's slots 16-aligned, the bit's lane below `3` (its index
below `192`), the lookup's alignment. -/
theorem bd_bits (H : HFrame c) {g : Nat → BitVec 64} (hg : Gh (Xw c V i) g) {x j : Nat}
    (h60 : g 60 = BitVec.ofNat 64 x) (h61 : g 61 = BitVec.ofNat 64 j) (hxj : x + j < 192)
    {d : MachineData} : ∀ q ∈ bitsH.bounds, (q.1.eval (bitsH.envAt k g d)).toNat < q.2 := by
  intro q hq
  simp only [bitsH, mkCutL, List.mem_append, List.mem_singleton] at hq
  rcases hq with (hq | rfl) | rfl
  · refine PutKit.bounds_ok (X := Xw c V i) H.align ?_ (os := [56, 200]) (by decide) q hq
    rw [(bases (k := k) (B := bitsH) rfl).1, hg.base]
  · have hidx : idxS.eval (bitsH.envAt k g d) = BitVec.ofNat 64 (x + j) :=
      idx_eval (e1 := .var 60) (e2 := .var 61) h60 h61 (by omega)
    show (laneS.eval (bitsH.envAt k g d)).toNat < 3
    rw [show laneS = .bin .shr .W32 idxS (.lit 6) from rfl, lane_eval hidx (by omega),
      BitVec.toNat_ofNat]
    omega
  · exact lk_align H rfl hg

end

/-! ## The head -/

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {s1 : SegMem GPow} {V : LV} {i : Nat}

/-- **From the head**: `width = 0`, the power `1` at `start`; else the bits' loop at `j = 0`. -/
theorem head_next (hp : On ρ k c) (H : HFrame c) (B : IB V i) {s : SegMem GPow}
    (hown : s.seg.own = c.s.seg.own) {g' : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH head (PF (Xw c V i) frW s fun _ ↦ True) g' st) :
    Eventually ρ.tr (fun st' ↦
      (∃ g, At2 k c.m0 8 (Out c) NoH start (PS c V i s) g st') ∨
      (0 < V.width ∧ ∃ g, At2 k c.m0 8 (Out c) NoH bitsH (PB c V i s 0) g st')) st := by
  have hg := hA.p.1
  have ho := lgh hg
  have L := lpreW (V := V) (i := i) H
  have hw32 : V.width < 2 ^ 32 := by have := B.w64; omega
  have hW : (u32v 58).eval (head.envAt k g' st.data) = BitVec.ofNat 64 V.width :=
    u32_eval (e := .var 58) ho.width hw32
  have hz := zero32_eval hW hw32
  refine hp.walk hA (On.hintL hg ho.q spill_mem ho.lk hp rfl rfl _) wHead ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩ <;>
    obtain ⟨hm, hcd, hpc⟩ := hl
  · -- `width = 0`: the power `1`.
    have h0 : (SBool.cmp .eq .W32 (.bin .and .W32 (u32v 58) (u32v 58)) (.lit 0)).eval
        (head.envAt k g' st.data) = true := hcd.1
    rw [hz] at h0
    have hw0 : V.width = 0 := of_decide_eq_true h0
    have hgW : Gh (Xw c V i) (gOf σW0 (head.envAt k g' st.data)) :=
      hg.over L.ex (lookup_none (ks := [28]) rfl (by decide))
    exact .done _ (.inl ⟨_, PutKit.frame_leaf L (A := head) (B := start)
      (restA := [(56, 32), (69, 16)]) rfl rfl hA (P' := PS c V i s) id hown (σ := σW0) (lim := [])
      (p := 2) ok_HS.1 (by rw [List.append_nil]; exact ok_HS.2) (fun q hq ↦ by cases hq) hgW hm
      hpc (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      fun hP' ↦ ⟨hP', by
        show BitVec.ofNat 64 1 = _
        rw [lane_one (by rw [WindowArith.window_eq_part, hw0]; rfl)]⟩⟩)
  · -- The bits' loop.
    have h0 : (SBool.cmp .eq .W32 (.bin .and .W32 (u32v 58) (u32v 58)) (.lit 0)).eval
        (head.envAt k g' st.data) = false := hcd.1
    rw [hz] at h0
    have hw0 : 0 < V.width := Nat.pos_of_ne_zero (of_decide_eq_false h0)
    have hgB : Gh (Xw c V i) (gOf σHB (head.envAt k g' st.data)) :=
      gh_over rfl hg (ks := [60, 61, 62]) rfl (by decide)
    have h60 : gOf σHB (head.envAt k g' st.data) 60 = BitVec.ofNat 64 (V.start + V.width * i) := by
      show baseS.eval (head.envAt k g' st.data) = _
      exact add32_eval (u32_eval (e := .var 57) ho.start B.start32)
        (mul32_eval (u32_eval (e := .var 58) ho.width hw32) (u32_eval (e := .var 50) ho.i B.i32)
          hw32 B.i32 B.mul_lt) B.base_lt
    have h61 : gOf σHB (head.envAt k g' st.data) 61 = BitVec.ofNat 64 0 := rfl
    have hx := B.wi_le
    exact .done _ (.inr ⟨hw0, _, PutKit.frame_leaf L (A := head) (B := bitsH)
      (restA := [(56, 32), (69, 16)]) rfl rfl hA (P' := PB c V i s 0) id hown (σ := σHB)
      (lim := []) (p := 4) ok_HB.1 (by rw [List.append_nil]; exact ok_HB.2)
      (fun q hq ↦ by cases hq) hgB hm hpc (fresh2_none (by decide)) (al_rsL rfl rfl)
      (bd_bits H hgB h60 h61 (by omega)) fun hP' ↦ ⟨hP', h60, h61, rfl⟩⟩)

/-! ## The window's bits -/

/-- **One bit**: from the bits' head after `j < width` bits, the next bit; or the window `0`, the
power `1` at `start`; or `g_pow`'s loop from the window (`PowKit.PH`). -/
theorem bits_next (hp : On ρ k c) (H : HFrame c) (B : IB V i) {s : SegMem GPow}
    (hown : s.seg.own = c.s.seg.own) {j : Nat} (hj : j < V.width) {g' : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH bitsH (PB c V i s j) g' st) :
    Eventually ρ.tr (fun st' ↦
      (j + 1 < V.width ∧ ∃ g, At2 k c.m0 8 (Out c) NoH bitsH (PB c V i s (j + 1)) g st') ∨
      (∃ g, At2 k c.m0 8 (Out c) NoH start (PS c V i s) g st') ∨
      (0 < window V.w V.start V.width i ∧ ∃ g, At2 k c.m0 8 (Out c) NoH powH
        (PowKit.PH (Xw c V i) frW s (fun _ ↦ True) (window V.w V.start V.width i)
          (window V.w V.start V.width i)) g st')) st := by
  obtain ⟨hP, h60, h61, h62⟩ := hA.p
  have hg := hP.1
  have ho := lgh hg
  have L := lpreW (V := V) (i := i) H
  have hx := B.wi_le
  have hw64 := B.w64
  set env := bitsH.envAt k g' st.data with henv
  set x := V.start + V.width * i + j with hxd
  -- The bit's index, its lane, the bit.
  have hidx : idxS.eval env = BitVec.ofNat 64 x :=
    idx_eval (e1 := .var 60) (e2 := .var 61) h60 h61 (by omega)
  have hl : laneS.eval env = BitVec.ofNat 64 (x / 64) := lane_eval hidx (by omega)
  have hsel := laneSel_eval (env := env) (S := laneS) (A := .var 51) (B := .var 52) (C := .var 53)
    hl (by omega) ho.l0 ho.l1 ho.l2
  have hbit : bitS.eval env = BitVec.ofNat 64 (wordBit V.w x) := by
    rw [show bitS = .bin .and .W32 (.bin .shr .W64
      (.ite (.cmp .eq .W64 laneS (.lit 0)) (.var 51) (.ite (.cmp .eq .W64 laneS (.lit 1))
        (.var 52) (.var 53))) idxS) (.lit 1) from rfl, bit_eval hidx hsel, wordBit_eq V.w (by omega)]
    congr 2
    rcases (show x / 64 = 0 ∨ x / 64 = 1 ∨ x / 64 = 2 by omega) with hq | hq | hq <;>
      simp only [hq, List.getD_cons_zero, List.getD_cons_succ] <;>
      rw [show ∀ l : UInt64, BitVec.ofNat 64 l.toNat = l.toBitVec from fun l ↦ by
        rw [show l.toNat = l.toBitVec.toNat from rfl, BitVec.ofNat_toNat, BitVec.setWidth_eq]]
  have hpart := part_lt V.w (V.start + i * V.width) j
  have hplt : part V.w (V.start + i * V.width) j < 2 ^ 64 :=
    Nat.lt_of_lt_of_le hpart (Nat.pow_le_pow_right (by decide) (by omega))
  have hacc : accS.eval env = BitVec.ofNat 64 (part V.w (V.start + i * V.width) (j + 1)) := by
    rw [show accS = .bin .or .W64 (.var 62) (.bin .shl .W64 bitS (.un .trunc .W32 (.var 61)))
      from rfl, orShl_eval (show (Sym.var 62).eval env = _ from h62) hbit
        (show (Sym.var 61).eval env = _ from h61) hplt
        (wordBit_lt V.w x) (by omega), part_succ]
    rw [hxd, Nat.mul_comm V.width i]
  have hacc64 : part V.w (V.start + i * V.width) (j + 1) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (part_lt _ _ _) (Nat.pow_le_pow_right (by decide) (by omega))
  have hmore := more_eval (env := env) (W := u32v 58) (J := .var 61)
    (u32_eval (e := .var 58) ho.width (by omega)) h61 (by omega) (by omega)
  have hzero := zero_eval hacc hacc64
  have hwin : window V.w V.start V.width i = part V.w (V.start + i * V.width) V.width := rfl
  have hbnd : (SBool.cmp .ult .W32 idxS (.lit 192)).eval env = true := by
    show CmpOp.apply .ult .W32 (idxS.eval env) (BitVec.ofNat 64 192) = true
    rw [hidx]
    simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    simp only [decide_eq_true_eq]
    omega
  refine hp.walk hA (On.hintL hg ho.q spill_mem ho.lk hp rfl rfl _) wBits ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl' ↦ ?_, fun st' hl' ↦ ?_, fun st' hl' ↦ ?_, fun st' hl' ↦ ?_, trivial⟩ <;>
    obtain ⟨hm, hcd, hpc⟩ := hl'
  · -- The bound's panic: dead.
    have h : !((SBool.cmp .ult .W32 idxS (.lit 192)).eval env) = true := hcd.1
    rw [hbnd] at h
    cases h
  · -- The next bit.
    have h : (SBool.cmp .eq .W32 (u32v 58) (.bin .add .W32 (.var 61) (.lit 1))).not.eval env =
      true := hcd.1
    rw [hmore] at h
    have hne : V.width ≠ j + 1 := by simpa using h
    have hgB : Gh (Xw c V i) (gOf σBB env) := gh_over rfl hg (ks := [61, 62]) rfl (by decide)
    have h61' : gOf σBB env 61 = BitVec.ofNat 64 (j + 1) :=
      add32_eval (e1 := .var 61) (e2 := .lit 1) h61 rfl (by omega)
    have h60' : gOf σBB env 60 = BitVec.ofNat 64 (V.start + V.width * i) := h60
    exact .done _ (.inl ⟨by omega, _, PutKit.frame_leaf L (A := bitsH) (B := bitsH)
      (restA := [(56, 32), (69, 16)]) rfl rfl hA (P' := PB c V i s (j + 1)) (fun h ↦ h.1) hown
      (σ := σBB) (lim := limC) (p := 4) ok_BB.1 ok_BB.2 limC_ok hgB hm hpc
      (fresh2_none (by decide)) (al_rsL rfl rfl) (bd_bits H hgB h60' h61' (by omega))
      fun hP' ↦ ⟨hP', h60', h61', hacc⟩⟩)
  · -- The window `0`: the power `1`.
    have h : (SBool.cmp .eq .W32 (u32v 58) (.bin .add .W32 (.var 61) (.lit 1))).not.eval env =
      false := hcd.2.1
    rw [hmore] at h
    have he : V.width = j + 1 := by simpa using h
    have hz : (SBool.cmp .eq .W64 (.bin .and .W64 accS accS) (.lit 0)).eval env = true := hcd.1
    rw [hzero] at hz
    have h0 : window V.w V.start V.width i = 0 := by
      have h' := of_decide_eq_true hz
      rw [← he] at h'
      rw [hwin]
      exact h'
    have hgW : Gh (Xw c V i) (gOf σW0 env) :=
      hg.over L.ex (lookup_none (ks := [28]) rfl (by decide))
    exact .done _ (.inr (.inl ⟨_, PutKit.frame_leaf L (A := bitsH) (B := start)
      (restA := [(56, 32), (69, 16)]) rfl rfl hA (P' := PS c V i s) (fun h ↦ h.1) hown
      (σ := σW0) (lim := limC) (p := 2) ok_BS.1 ok_BS.2 limC_ok hgW hm hpc
      (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      fun hP' ↦ ⟨hP', by show BitVec.ofNat 64 1 = _; rw [lane_one h0]⟩⟩))
  · -- `g_pow`'s loop.
    have h : (SBool.cmp .eq .W32 (u32v 58) (.bin .add .W32 (.var 61) (.lit 1))).not.eval env =
      false := hcd.2.1
    rw [hmore] at h
    have he : V.width = j + 1 := by simpa using h
    have hz : (SBool.cmp .eq .W64 (.bin .and .W64 accS accS) (.lit 0)).eval env = false := hcd.1
    rw [hzero] at hz
    have hne : window V.w V.start V.width i ≠ 0 := by
      have h' := of_decide_eq_false hz
      rw [← he] at h'
      rw [hwin]
      exact h'
    have hgP : Gh (Xw c V i) (gOf σBP env) :=
      hg.over L.ex (lookup_none (ks := [24, 25, 26, 28]) rfl (by decide))
    have h24 : gOf σBP env 24 = BitVec.ofNat 64 (window V.w V.start V.width i) := by
      show accS.eval env = _
      rw [hacc, hwin, he]
    exact .done _ (.inr (.inr ⟨Nat.pos_of_ne_zero hne, _, PutKit.frame_leaf L (A := bitsH)
      (B := powH) (restA := [(56, 32), (69, 16)]) rfl rfl hA (P' := PowKit.PH (Xw c V i) frW s
        (fun _ ↦ True) (window V.w V.start V.width i) (window V.w V.start V.width i))
      (fun h ↦ h.1) hown (σ := σBP) (lim := limC) (p := 4) ok_BP.1 ok_BP.2 limC_ok hgP hm hpc
      (fresh2_none (by decide)) (al_rsL rfl rfl) (bd_lk H rfl rfl hgP)
      fun hP' ↦ ⟨hP', trivial, h24, rfl, rfl⟩⟩))

/-- **The bits' loop**: from the bits' head after `j < width` bits, `start` with the window `0`'s
power, or `g_pow`'s loop from the window. -/
theorem bits_run (hp : On ρ k c) (H : HFrame c) (B : IB V i) {s : SegMem GPow}
    (hown : s.seg.own = c.s.seg.own) :
    ∀ d j, V.width - j = d → j < V.width → ∀ {g' : Nat → BitVec 64} {st : MachineState},
      At2 k c.m0 8 (Out c) NoH bitsH (PB c V i s j) g' st →
      Eventually ρ.tr (fun st' ↦
        (∃ g, At2 k c.m0 8 (Out c) NoH start (PS c V i s) g st') ∨
        (0 < window V.w V.start V.width i ∧ ∃ g, At2 k c.m0 8 (Out c) NoH powH
          (PowKit.PH (Xw c V i) frW s (fun _ ↦ True) (window V.w V.start V.width i)
            (window V.w V.start V.width i)) g st')) st := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro j hd hj g' st hA
  refine (bits_next hp H B hown hj hA).bindR fun st' h ↦ ?_
  rcases h with ⟨hlt, _, hB⟩ | h | h
  · exact ih (V.width - (j + 1)) (by omega) (j + 1) rfl hlt hB
  · exact .done _ (.inl h)
  · exact .done _ (.inr h)

/-! ## `g_pow` -/

/-- **`g_pow`'s loop** from the window `e > 0`: `start` with `g^window`'s lane, or a stop entry. -/
theorem pow_end (hp : On ρ k c) (H : HFrame c) (B : IB V i) {s : SegMem GPow}
    (hown : s.seg.own = c.s.seg.own) {g' : Nat → BitVec 64} {st : MachineState}
    (he : 0 < window V.w V.start V.width i)
    (hA : At2 k c.m0 8 (Out c) NoH powH (PowKit.PH (Xw c V i) frW s (fun _ ↦ True)
      (window V.w V.start V.width i) (window V.w V.start V.width i)) g' st) :
    Eventually ρ.tr (fun st' ↦
      (∃ g, At2 k c.m0 8 (Out c) NoH start (PS c V i s) g st') ∨ ρ.Stp st') st := by
  have hw : window V.w V.start V.width i < 2 ^ 64 := by
    rw [WindowArith.window_eq_part]
    exact Nat.lt_of_lt_of_le (part_lt _ _ _) (Nat.pow_le_pow_right (by decide) B.w64)
  refine (PowKit.pow_run (lpreW (V := V) (i := i) H) hown (fun _ _ _ h ↦ h) (A := powH) (D := start)
    (restA := [(56, 32), (69, 16)]) rfl rfl
    (fun hg ↦ On.hintL hg (lgh hg).q spill_mem (lgh hg).lk hp rfl rfl _) (S := fun set ↦ if set then wPow.S1 else wPow.S0)
    (pA := 4) (pD := 2) ?_ ?_ ?_ (fresh2_none (by decide)) (fresh2_none (by decide))
    (al_rsL rfl rfl) (fun q hq ↦ by cases hq) (fun hg ↦ bd_lk H rfl rfl hg)
    (by intro _ _ _ q hq; cases hq) _ he hw hA).monoR fun st' h ↦ ?_
  · -- The walk's leaves: the bit clear (`S0`), set (`S1`); done or not.
    intro P g st R hA hin k1 k2
    refine hp.walk hA hin wPow ⟨trivial, trivial, trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ k1 false st' hm hcd.1 hcd.2.1 hpc,
        fun st' ⟨hm, hcd, hpc⟩ ↦ k2 false st' hm hcd.1 hcd.2.1 hpc,
        fun st' ⟨hm, hcd, hpc⟩ ↦ k1 true st' hm hcd.1 hcd.2.1 hpc,
        fun st' ⟨hm, hcd, hpc⟩ ↦ k2 true st' hm hcd.1 hcd.2.1 hpc, trivial⟩
  · intro set; cases set
    · exact ⟨ok_PP.1, ok_PP.2.2.1⟩
    · exact ⟨ok_PP.2.1, ok_PP.2.2.2⟩
  · intro set; cases set
    · exact ⟨ok_PS.1, ok_PS.2.2.1⟩
    · exact ⟨ok_PS.2.1, ok_PS.2.2.2⟩
  · rcases h with ⟨g, hD⟩ | h
    · exact .inl ⟨g, PutKit.at2_withP hD ⟨hD.p.1, by rw [hD.p.2.2]; exact lane_pow.symm⟩⟩
    · exact .inr h

/-- **The window's part**: from the head, `start` with window `i`'s power, or a stop entry. -/
theorem window_run (hp : On ρ k c) (H : HFrame c) (B : IB V i) {s : SegMem GPow}
    (hown : s.seg.own = c.s.seg.own) {g' : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH head (PF (Xw c V i) frW s fun _ ↦ True) g' st) :
    Eventually ρ.tr (fun st' ↦
      (∃ g, At2 k c.m0 8 (Out c) NoH start (PS c V i s) g st') ∨ ρ.Stp st') st := by
  refine (head_next hp H B hown hA).bindR fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨hw0, _, hB⟩
  · exact .done _ (.inl h1)
  · refine (bits_run hp H B hown _ 0 rfl hw0 hB).bindR fun st2 h2 ↦ ?_
    rcases h2 with h2 | ⟨he, _, hP⟩
    · exact .done _ (.inl h2)
    · exact pow_end hp H B hown he hP

end

end ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Loop
