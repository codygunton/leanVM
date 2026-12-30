module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Loop.Walks
public import ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Obs.Tail
public import ProverX64V3Clmul.Execute.SegWalk.PieceFrame
public import ProverX64V3Clmul.Execute.WindowArith
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `WindowsExp` handler (x86-64), the windows' loop: the head

Iteration `i` of the loop runs in two pieces: the window's part (`head` to `start`) is a piece over
the handler's own context `c` (`Xw`, `At2` from the handler's entry, as `Log2Ceil.Pow`), so that
the hint and the product's lookup are the entry's; the put (`pstart` to `next`) is a piece over the
context at `start`.

- `LV`: the loop's values (the word, the bits' base, `count`, `start`, `width`, `pos`);
- `loopEx`, `Xw`, `frW`, `LGh`: the window's part's ghosts, its piece, its writes (the whole
  frame);
- `LCtx`: the handler's facts the loop keeps; `HeadAt`: at the head after `i` windows;
- `head_at`: the head's machine is at the cut `head`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Loop

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt
  out_frame out_seg out_hint out_lookup)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF WP gE ExOk Stepped regions_rs base_rs)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (PutStep putEachSeg)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (wordOf maxCells)
open LeanVM.Parameters (E)

@[expose] public section

/-- **The loop's values**: the observed word, the bits' base, `count`, `start`, `width`, `pos`. -/
structure LV where
  w : E
  bb : Nat
  count : Nat
  start : Nat
  width : Nat
  pos : Nat

/-- The windows' words. -/
abbrev LV.f (V : LV) : Nat → E := Obs.winF V.w V.start V.width

/-- The first window's cell. -/
abbrev LV.base (V : LV) : Nat := V.bb + V.pos

/-- **The loop's ghosts** at iteration `i`: `i`, the word's lanes, the bits' base, `count`, the
hint, `start`, `width`, `pos`, the lookup. -/
def loopEx [Kraken.Labels] (q : BitVec 64) (V : LV) (i : Nat) : List (Nat × BitVec 64) :=
  [(50, BitVec.ofNat 64 i), (51, V.w.c0.lane.toBitVec), (52, V.w.c1.lane.toBitVec),
    (53, V.w.c2.lane.toBitVec), (54, BitVec.ofNat 64 V.bb), (55, BitVec.ofNat 64 V.count),
    (56, q), (57, BitVec.ofNat 64 V.start), (58, BitVec.ofNat 64 V.width),
    (59, BitVec.ofNat 64 V.pos), (69, addrOf spillLabel)]

/-- **The window's part**: a piece over the handler's context, no cell, no word. -/
def Xw [Kraken.Labels] (c : HCtx) (V : LV) (i : Nat) : PCtx := ⟨c, 0, wordOf 0, loopEx c.q V i⟩

/-- The window's part's writes: the whole frame (and the word's copy at `192(%rsp)`, a range of
its edges). -/
def frW : List (Nat × Nat) := [(0, 2800), (192, 24)]

/-- **The loop's ghosts** among a cut's. -/
structure LGh [Kraken.Labels] (q : BitVec 64) (V : LV) (i : Nat) (g : Nat → BitVec 64) : Prop where
  i : g 50 = BitVec.ofNat 64 i
  l0 : g 51 = V.w.c0.lane.toBitVec
  l1 : g 52 = V.w.c1.lane.toBitVec
  l2 : g 53 = V.w.c2.lane.toBitVec
  bb : g 54 = BitVec.ofNat 64 V.bb
  cnt : g 55 = BitVec.ofNat 64 V.count
  q : g 56 = q
  start : g 57 = BitVec.ofNat 64 V.start
  width : g 58 = BitVec.ofNat 64 V.width
  pos : g 59 = BitVec.ofNat 64 V.pos
  lk : g 69 = addrOf spillLabel

/-- **The handler's facts the loop keeps**: its code placed, its callees' contracts, its
precondition, the hint's `pos`, `start` and `width`, the bounds (`count` a `u32`, the windows in
the word, the cells below `MAX_CELLS`), the loop's first machine's ranges. -/
structure LCtx [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (s1 : SegMem GPow) (V : LV) : Prop where
  hp : On ρ k c
  hO : OverE ρ c.rt c.S
  hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
    c.rt c.S
  hSp : SpreadE ρ c.rt c.S
  H : HandlerPre c
  posW : WordAt c.m0.dmem (c.q + BitVec.ofNat 64 8) 4 V.pos
  startW : WordAt c.m0.dmem (c.q + BitVec.ofNat 64 12) 4 V.start
  widthW : WordAt c.m0.dmem (c.q + BitVec.ofNat 64 16) 4 V.width
  cnt32 : V.count < 2 ^ 32
  w64 : V.width ≤ 64
  win : WinBound V.start V.width V.count
  cells : V.bb + V.pos + V.count ≤ maxCells
  rng : SegMem.SameRanges c.s s1
  room : Room ρ s1 1 1

/-- **At the loop's head after `i` windows**, over the handler's context `c`, the machine `s1` at
the loop's entry: RSP `R`, RBP the word's third lane, R15 the entry's; the segment at `0(%rsp)`,
`i` at `24`, the hint at `32`, the word's first lanes at `48`, `56`, the bits' base at `144`,
`count` at `160`; the frame outside the handler's writes the entry's; the machine stepped from the
handler's entry to the first `i` windows' writes. -/
structure HeadAt [Host] (k : Nat) (c : HCtx) (s1 : SegMem GPow) (V : LV) (i : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2696)
  rsp : rspOf st.data = c.R
  df : st.data.df = false
  rbp : reg st.data .rbp = V.w.c2.lane.toBitVec
  r15 : reg st.data .r15 = reg c.m0 .r15
  segW : WordAt st.data.dmem c.R 8 c.sa.toNat
  iW : WordAt st.data.dmem (c.R + BitVec.ofNat 64 24) 8 i
  qW : WordAt st.data.dmem (c.R + BitVec.ofNat 64 32) 8 c.q.toNat
  l0W : WordAt st.data.dmem (c.R + BitVec.ofNat 64 48) 8 V.w.c0.lane.toNat
  l1W : WordAt st.data.dmem (c.R + BitVec.ofNat 64 56) 8 V.w.c1.lane.toNat
  bbW : WordAt st.data.dmem (c.R + BitVec.ofNat 64 144) 8 V.bb
  cntW : WordAt st.data.dmem (c.R + BitVec.ofNat 64 160) 4 V.count
  keep : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
    st.data.dmem.get? p = c.m0.dmem.get? p
  step : PutStep c s1 V.base V.f i st.data

end

/-! ## The ghosts -/

public section

variable [Kraken.Labels] {q : BitVec 64} {V : LV} {i : Nat}

/-- The loop's ghosts are numbered from `50`, each once. -/
theorem loopEx_ok {d : HCtx} {t : Nat} {v : E} : ExOk ⟨d, t, v, loopEx q V i⟩ := by
  intro p hp
  simp only [loopEx, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, rfl⟩

/-- **The loop's ghosts**, from the kit's. -/
theorem lgh {d : HCtx} {t : Nat} {v : E} {g : Nat → BitVec 64}
    (hg : Gh ⟨d, t, v, loopEx q V i⟩ g) : LGh q V i g := by
  have e : ∀ p ∈ loopEx q V i, g p.1 = p.2 := hg.ex
  have m : ∀ {j : Nat} {x : BitVec 64}, (j, x) ∈ loopEx q V i → g j = x := fun h ↦ e _ h
  exact ⟨m (by simp [loopEx]), m (by simp [loopEx]), m (by simp [loopEx]), m (by simp [loopEx]),
    m (by simp [loopEx]), m (by simp [loopEx]), m (by simp [loopEx]), m (by simp [loopEx]),
    m (by simp [loopEx]), m (by simp [loopEx]), m (by simp [loopEx])⟩

end

/-! ## The head -/

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {s1 : SegMem GPow} {V : LV} {i : Nat}

omit [Host] in
/-- A piece's writes over the whole frame are the window's part's. -/
theorem wp_frW {X : PCtx} {p : BitVec 64} (h : WP X [(0, 2800)] p) : WP X frW p := by
  rcases h with h | h | ⟨q, hq, hin⟩
  · exact .inl h
  · exact .inr (.inl h)
  · rw [List.mem_singleton] at hq
    subst hq
    exact .inr (.inr ⟨(0, 2800), List.mem_cons_self, hin⟩)

omit [Host] in
/-- The handler's writes, each within the frame. -/
theorem fwRs_ok : ∀ r ∈ fwRs, 0 < r.2 ∧ r.1 + r.2 ≤ 2800 := by decide

omit [Host] in
/-- The handler's frame writes are the window's part's cuts' dirty ranges. -/
theorem obs_dirty : (0, 0, 8) ∈ Obs.dirtyRs ∧ (1, 0, 272) ∈ Obs.dirtyRs ∧
    ∀ r ∈ fwRs, (0, r.1 + 8, r.1 + 8 + r.2) ∈ Obs.dirtyRs ∧ 0 < r.2 ∧ r.1 + r.2 ≤ 2800 := by
  decide

omit [Host] in
/-- The lookup's label. -/
theorem spill_mem : spillLabel ∈ lookupLabels := by simp [lookupLabels, spillLabel]

/-- **The head's machine is at the cut `head`**, the ghosts `gE (Xw c V i)`, the machine stepped to
the first `i` windows' writes. -/
theorem head_at (L : LCtx ρ k c s1 V) {st : MachineState} (hA : HeadAt k c s1 V i st) :
    At2 k c.m0 8 (Out c) NoH head (PF (Xw c V i) frW (putEachSeg s1 V.base V.f i) fun _ ↦ True)
      (gE (Xw c V i)) st := by
  have H := L.H
  have HF := H.toHFrame
  obtain ⟨σ', h', tb', hs⟩ := hA.step
  have hg : Gh (Xw c V i) (gE (Xw c V i)) := PutKit.gE_gh HF loopEx_ok
  have ho := lgh hg
  have hk0 : Kept c.m0.dmem st.data.dmem := L.hp.kept HF hs
  have hlk := H.on.consts.1 spillLabel spill_mem
  have hreg := regions_rs (k := k) (B := head) (rest := [(56, 32), (69, 16)]) rfl
    (g := gE (Xw c V i)) (d := st.data)
  rw [hg.base, hg.sa] at hreg
  simp only [List.map_cons, List.map_nil, ho.q, ho.lk] at hreg
  have hb : ∀ r b n, (head.envAt k (gE (Xw c V i)) st.data).regions[r]? = some (b, n) →
      (head.envAt k (gE (Xw c V i)) st.data).base r = b := fun _ _ _ h ↦ Env.base_eq h
  have b0 := hb 0 _ _ (by rw [hreg]; rfl)
  have b1 := hb 1 _ _ (by rw [hreg]; rfl)
  have b2 := hb 2 _ _ (by rw [hreg]; rfl)
  have b3 := hb 3 _ _ (by rw [hreg]; rfl)
  have hnS : NoWrap c.sa 272 := H.on.held.disj.1 (c.sa, segBytes) List.mem_cons_self
  have hnQ := H.hint.noWrap
  -- A hint byte and a lookup byte are the entry's.
  have hintSame : ∀ j < 32, st.data.dmem.get? (c.q + BitVec.ofNat 64 j) =
      c.m0.dmem.get? (c.q + BitVec.ofNat 64 j) := fun j hj ↦ by
    have hq := ProverX64V3Clmul.Hints.inRange_off0 (b := c.q) (n := hintBytes) (i := j)
      (by simp only [hintBytes]; omega)
    exact PieceFrame.same_at HF hs (out_hint H j (by simp only [hintBytes]; omega))
      (H.hint.mapped j (by simp only [hintBytes]; omega))
      (ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnQ hnS
        (H.hint.seg (c.sa, segBytes) List.mem_cons_self) hq)
      (ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnQ H.frame.noWrap H.hint.frame hq)
  have lkSame : ∀ j < 16, st.data.dmem.get? (addrOf spillLabel + BitVec.ofNat 64 j) =
      c.m0.dmem.get? (addrOf spillLabel + BitVec.ofNat 64 j) := fun j hj ↦ by
    have hq := ProverX64V3Clmul.Hints.inRange_off0 (b := addrOf spillLabel) (n := 16) hj
    refine PieceFrame.same_at HF hs (out_lookup HF j hj) ?_
      (ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hlk.2.2.1 hnS
        ((H.on.held.consts (c.sa, segBytes) List.mem_cons_self).1 spillLabel spill_mem) hq)
      (ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hlk.2.2.1 H.frame.noWrap
        (H.frame.lookups spillLabel spill_mem _ List.mem_cons_self) hq)
    rw [hlk.1 j (by simp [Field.Inv.spillBytes]; omega)]
    rfl
  have kw := fun {o n v : Nat} (hon : o + n ≤ 2800)
      (hav : ∀ r ∈ fwRs, o + n ≤ r.1 ∨ r.1 + r.2 ≤ o)
      (hv : WordAt c.m0.dmem (c.R + BitVec.ofNat 64 o) n v) ↦
    PieceFrame.kept_fw HF hA.keep fwRs_ok hon hav hv
  have hintW : ∀ {o v : Nat}, WordAt c.m0.dmem (c.q + BitVec.ofNat 64 o) 4 v → o + 4 ≤ 32 →
      WordAt st.data.dmem (c.q + BitVec.ofNat 64 o) 4 v := fun hv ho' ↦
    WordAt.of_agree hv fun j hj ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hintSame (_ + j) (by omega)
  refine
    { pc := hA.pc
      fixed := PutKit.gE_fixed (X := Xw c V i)
      wf := ?_
      m := ?_
      kept := hk0
      frame := ?_
      outer := ?_
      born := fun r hr ↦ by cases hr
      p := ⟨hg, hA.df, σ', h', tb', hs.mono fun _ h ↦ wp_frW (PieceFrame.cW_wp HF h), trivial⟩ }
  · -- The regions: the frame, the segment, the hint, the lookup.
    have A01 := H.frame.seg (c.sa, segBytes) List.mem_cons_self
    have A02 := (FrameAddress.apart_shrink H.hint.frame (n' := 32) (by decide)).symm
    have A03 := (H.frame.lookups spillLabel spill_mem _ List.mem_cons_self).symm
    have A12 := (FrameAddress.apart_shrink (H.hint.seg (c.sa, segBytes) List.mem_cons_self)
      (n' := 32) (by decide)).symm
    have A13 := ((H.on.held.consts (c.sa, segBytes) List.mem_cons_self).1 spillLabel spill_mem).symm
    refine Env.wf_of_ro (by
      rw [hreg]
      exact ⟨⟨fun j hj ↦ hk0 _ (H.frame.mapped j hj), H.frame.noWrap⟩,
        ⟨fun j hj ↦ hk0 _ (H.on.held.mapped (c.sa, segBytes) List.mem_cons_self j hj), hnS⟩,
        ⟨fun j hj ↦ hk0 _ (H.hint.mapped j (by simp only [hintBytes]; omega)),
          by simp only [NoWrap, hintBytes] at *; omega⟩,
        ⟨fun j hj ↦ by
          have := hlk.1 j (by simp [Field.Inv.spillBytes]; omega)
          exact hk0 _ (by rw [this]; rfl), hlk.2.2.1⟩, trivial⟩) ?_
    intro r r' b b' n n' hr hne h1 h2
    rw [hreg] at h1 h2
    have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
    have hr'4 : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
    have hro : (head.envAt k (gE (Xw c V i)) st.data).roRegions = [2, 3] := rfl
    rw [hro] at hr
    interval_cases r <;> simp at hr <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h1 <;>
      obtain ⟨rfl, rfl⟩ := h1 <;>
      interval_cases r' <;> simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at h2 <;> obtain ⟨rfl, rfl⟩ := h2
    all_goals first
      | exact absurd rfl hne
      | exact A01 | exact A02 | exact A03 | exact A01.symm | exact A12 | exact A13
  · refine Cut2.match_of (fun p hp ↦ ?_) (fun w' hw j hj ↦ ?_) (fun p hp ↦ ?_)
      (fun p hp ↦ ?_) (fun p hp ↦ by cases hp) (fun p hp ↦ ?_)
    · simp only [head, mkCutL, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · show rspOf st.data = (head.envAt k _ st.data).base 0 + BitVec.ofInt 64 8
        rw [b0, hA.rsp]; exact (BitVec.sub_add_cancel _ _).symm
      · show st.data.regs.get64 .rbp = gE (Xw c V i) 53
        rw [ho.l2]; exact hA.rbp
      · show st.data.regs.get64 .r15 = gE (Xw c V i) 15
        rw [show st.data.regs.get64 .r15 = reg c.m0 .r15 from hA.r15]
        exact ((PutKit.gE_fixed (X := Xw c V i)).regs .r15).symm
    · simp only [head, mkCutL, Put.frameWords, roWords, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hw
      change st.data.dmem.get? ((head.envAt k _ st.data).base w'.r + BitVec.ofNat 64 (w'.off + j)) =
        some (Sym.byteOf (w'.v.eval (head.envAt k _ st.data)) j)
      rcases hw with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
          (rfl | rfl | rfl | rfl | rfl) <;> dsimp only at hj ⊢
      · rw [b0]
        refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hA.segW)) ?_ j hj
        show ((head.envAt k _ st.data).base 1 + BitVec.ofInt 64 0).toNat = _
        rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rfl
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW hA.iW)
          (by show (gE _ 50).toNat = _; rw [ho.i]
              exact toNat_ofNat_of_wordAt hA.iW le_rfl) j hj
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW hA.l0W)
          (by show (gE _ 51).toNat = _; rw [ho.l0]; rfl) j hj
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW hA.l1W)
          (by show (gE _ 52).toNat = _; rw [ho.l1]; rfl) j hj
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW hA.bbW)
          (by show (gE _ 54).toNat = _; rw [ho.bb]
              exact toNat_ofNat_of_wordAt hA.bbW le_rfl) j hj
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW hA.cntW)
          (by show (gE _ 55).toNat = _; rw [ho.cnt]
              exact toNat_ofNat_of_wordAt hA.cntW (by decide)) j hj
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW hA.qW) (by show (gE _ 56).toNat = _; rw [ho.q])
          j hj
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW (kw (by decide) (by decide) H.locals.c27.1))
          rfl j hj
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW (kw (by decide) (by decide) H.locals.c27.2))
          rfl j hj
      · rw [b2]
        exact known_of_wordAt (hintW L.posW (by decide))
          (by show (gE _ 59).toNat = _; rw [ho.pos]
              exact toNat_ofNat_of_wordAt L.posW (by decide)) j hj
      · rw [b2]
        exact known_of_wordAt (hintW L.startW (by decide))
          (by show (gE _ 57).toNat = _; rw [ho.start]
              exact toNat_ofNat_of_wordAt L.startW (by decide)) j hj
      · rw [b2]
        exact known_of_wordAt (hintW L.widthW (by decide))
          (by show (gE _ 58).toNat = _; rw [ho.width]
              exact toNat_ofNat_of_wordAt L.widthW (by decide)) j hj
      · rw [b3]
        show st.data.dmem.get? (addrOf spillLabel + BitVec.ofNat 64 (0 + j)) =
          some (Sym.byteOf (BitVec.ofNat 64 Field.Inv.spillLo) j)
        rw [lkSame (0 + j) (by omega), hlk.1 (0 + j) (by simp [Field.Inv.spillBytes]; omega)]
        interval_cases j <;> rfl
      · rw [b3]
        show st.data.dmem.get? (addrOf spillLabel + BitVec.ofNat 64 (8 + j)) =
          some (Sym.byteOf (BitVec.ofNat 64 Field.Inv.spillHi) j)
        rw [lkSame (8 + j) (by omega), hlk.1 (8 + j) (by simp [Field.Inv.spillBytes]; omega)]
        interval_cases j <;> rfl
    · simp only [head, mkCutL, List.mem_singleton] at hp
      subst hp
      exact b3
    · simp only [head, mkCutL, List.mem_singleton] at hp
      subst hp
      show gE (Xw c V i) 56 = (head.envAt k _ st.data).base 2 + BitVec.ofInt 64 0
      rw [b2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, ho.q]
    · simp only [head, mkCutL, List.nil_append, List.mem_singleton] at hp
      subst hp
      show (BinOp.apply .and .W64 ((head.envAt k _ st.data).base 3 + BitVec.ofInt 64 0)
        (BitVec.ofNat 64 15)).toNat < 1
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, b3]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
      rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      have := hlk.2.1
      omega
  · obtain ⟨hD0, hD1, hD⟩ := obs_dirty
    exact PieceFrame.frame_at HF hs hA.keep (by rw [hreg]; rfl) (by rw [hreg]; rfl) hD0 hD1 hD
  · intro r b n hr _
    have hr' : (head.envAt k (gE (Xw c V i)) st.data).regions[r]? = some (b, n) := hr
    rw [hreg] at hr'
    have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp hr').1
    interval_cases r <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
    · exact out_frame HF
    · exact out_seg HF
    · exact fun j hj ↦ out_hint H j (by simp only [hintBytes]; omega)
    · exact out_lookup HF

end

end ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Loop
