module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow.Mu
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Body.Loop
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Contract
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Ends
public import ProverX64V3Clmul.Execute.SegWalk.Streams
public import ProverX64V3Clmul.Execute.SegWalk.PieceFrame
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Log2Ceil` handler (x86-64), from the word to the put: the piece

After the read loop (`Body.EndAt`, its machine stepped from the handler's entry by `SegStep`),
the rest of the handler runs as a `PutKit` piece over the handler's own context `c` (`X`): its
cuts are `At2` from the handler's entry `c.m0`, so that the destination's fault composes with the
loop's steps (`ObsKit.err_leaf`). Its writes `fr` are the whole frame.

- `powEx`, `X`, `fr`: the piece, its own ghosts (the hint, the word's halves, `fp`, the program,
  the pc, `dst`, `floor`, the lookup, the cell, `μ`);
- `frame_at`, `kept_fw`: the frame condition of `At2` after a step, a frame word kept
  (`PieceFrame`'s, for this handler's writes);
- `cW_wp`: the handler's writes are the piece's;
- `ends_at`: the word's end (`Body.EndAt`) is at the cut `ends`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt
  out_frame out_seg out_hint out_lookup)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF WP gE ExOk Stepped regions_rs base_rs)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (wordOf maxCells)

@[expose] public section

/-- **The piece's own ghosts**: the hint (`50`), the word's halves (`53`, `54`), `fp` (`55`), the
program (`56`), the pc (`57`), `dst` (`60`), `floor` (`62`), the lookup (`69`), the cell (`74`),
`μ` (`75`). -/
def powEx [Kraken.Labels] (c : HCtx) (w fl dst : Nat) : List (Nat × BitVec 64) :=
  [(50, c.q), (53, BitVec.ofNat 64 (w % 2 ^ 64)), (54, BitVec.ofNat 64 (w / 2 ^ 64)),
    (55, BitVec.ofNat 64 c.fp), (56, BitVec.ofNat 64 c.prog), (57, BitVec.ofNat 64 c.pc),
    (60, BitVec.ofNat 64 dst), (62, BitVec.ofNat 64 fl), (69, addrOf spillLabel),
    (74, BitVec.ofNat 64 (c.fp + dst)), (75, BitVec.ofNat 64 (max (ceilLog w) fl))]

/-- **The piece**: the handler's context, no cell, no word, its own ghosts. -/
def X [Kraken.Labels] (c : HCtx) (w fl dst : Nat) : PCtx := ⟨c, 0, wordOf 0, powEx c w fl dst⟩

/-- The piece's writes: the whole frame. -/
def fr : List (Nat × Nat) := [(0, 2800)]

/-- **The piece's own ghosts** among a cut's. -/
structure PGh [Kraken.Labels] (c : HCtx) (w fl dst : Nat) (g : Nat → BitVec 64) : Prop where
  q : g 50 = c.q
  w0 : g 53 = BitVec.ofNat 64 (w % 2 ^ 64)
  w1 : g 54 = BitVec.ofNat 64 (w / 2 ^ 64)
  fp : g 55 = BitVec.ofNat 64 c.fp
  prog : g 56 = BitVec.ofNat 64 c.prog
  pc : g 57 = BitVec.ofNat 64 c.pc
  dstV : g 60 = BitVec.ofNat 64 dst
  flV : g 62 = BitVec.ofNat 64 fl
  lk : g 69 = addrOf spillLabel
  cell : g 74 = BitVec.ofNat 64 (c.fp + dst)
  mu : g 75 = BitVec.ofNat 64 (max (ceilLog w) fl)

end

public section

variable [Kraken.Labels] {c : HCtx} {w fl dst : Nat}

theorem X_exOk : ExOk (X c w fl dst) := by
  intro p hp
  simp only [X, powEx, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by dsimp only; omega, by simp [X, powEx, List.lookup]⟩

theorem pgh {g : Nat → BitVec 64} (hg : Gh (X c w fl dst) g) : PGh c w fl dst g := by
  have e : ∀ p ∈ powEx c w fl dst, g p.1 = p.2 := fun p hp ↦ hg.ex p hp
  simp only [powEx, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at e
  obtain ⟨a, b, d, e', f, h, i, j, l, m, n⟩ := e
  exact ⟨a, b, d, e', f, h, i, j, l, m, n⟩

end

/-! ## A step from the handler's entry -/

public section

variable [Host] {ρ : RunCfg} {c : HCtx} {w fl dst : Nat}

/-- **The handler's frame writes as a cut's dirty ranges** (`PieceFrame.fw_inLim`). -/
theorem fw_inLim (H : HFrame c) {env : Env} (h0 : env.regions[0]? = some (c.R - 8#64, 2808))
    {D : List (Nat × Nat × Nat)} (hD0 : (0, 0, 8) ∈ D)
    (hD : ∀ r ∈ fwRs, (0, r.1 + 8, r.1 + 8 + r.2) ∈ D ∧ 0 < r.2 ∧ r.1 + r.2 ≤ 2800)
    {p : BitVec 64} (h : fw c p) : InLim env D p :=
  PieceFrame.fw_inLim H h0 hD0 hD h

/-- **`At2`'s frame after a step from the handler's entry** (`PieceFrame.frame_at`). -/
theorem frame_at (H : HFrame c) {σ' : RtState} {h' : SegHdrs} {s' : SegMem GPow}
    {tb' : Option GPowHdr} {m : MachineData}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ' h' s' tb'
      c.m0 m)
    (hk : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
      m.dmem.get? p = c.m0.dmem.get? p)
    {env : Env} (h0 : env.regions[0]? = some (c.R - 8#64, 2808))
    (h1 : env.regions[1]? = some (c.sa, 272)) {D : List (Nat × Nat × Nat)} (hD0 : (0, 0, 8) ∈ D)
    (hD1 : (1, 0, 272) ∈ D)
    (hD : ∀ r ∈ fwRs, (0, r.1 + 8, r.1 + 8 + r.2) ∈ D ∧ 0 < r.2 ∧ r.1 + r.2 ≤ 2800)
    {Y : BitVec 64 → Prop} :
    SameOutside c.m0.dmem m.dmem (fun a ↦ InLim env D a ∨ Y a ∨ Out c a ∨ Unm c.m0 a) :=
  PieceFrame.frame_at H hs hk h0 h1 hD0 hD1 hD

/-- **The handler's writes are the piece's**: the callees' stack, the return slot, the frame. -/
theorem cW_wp (H : HFrame c) {p : BitVec 64} (h : c.W p) : WP (X c w fl dst) fr p :=
  PieceFrame.cW_wp H h

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {w fl dst : Nat}

/-- **A frame word outside the handler's writes** is kept (`PieceFrame.kept_fw`). -/
theorem kept_fw (H : HFrame c) {m : MachineData}
    (hk : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
      m.dmem.get? p = c.m0.dmem.get? p)
    {o n v : Nat} (hon : o + n ≤ 2800) (hav : ∀ r ∈ fwRs, o + n ≤ r.1 ∨ r.1 + r.2 ≤ o)
    (hv : WordAt c.m0.dmem (c.R + BitVec.ofNat 64 o) n v) :
    WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v :=
  PieceFrame.kept_fw H hk (by decide) hon hav hv

omit [Host] in
/-- The frame's handler writes are `ends`'s dirty ranges. -/
theorem ends_dirty : (0, 0, 8) ∈ ends.dirty ∧ (1, 0, 272) ∈ ends.dirty ∧
    ∀ r ∈ fwRs, (0, r.1 + 8, r.1 + 8 + r.2) ∈ ends.dirty ∧ 0 < r.2 ∧ r.1 + r.2 ≤ 2800 := by
  decide

/-- **The word's end is at the cut `ends`**: the handler's precondition at its entry, the loop's
locals, the hint's `dst` and `floor`; at `st` (the word's end, 1106) RSP `R`, the direction flag
clear, the word's halves in R13 and R14, R15 the entry's, the frame outside the handler's writes
the entry's, the machine stepped from the entry to `s'`. -/
theorem ends_at (hp : On ρ k c) (H : HandlerPre c) (hl2 : HintLocals2 c.m0.dmem c.R c.prog c.pc)
    (hdst : WordAt c.m0.dmem (c.q + 4#64) 4 dst) (hfl : WordAt c.m0.dmem (c.q + 12#64) 4 fl)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 1106)) (hrsp : rspOf st.data = c.R)
    (hdf : st.data.df = false) (hr13 : reg st.data .r13 = BitVec.ofNat 64 (w % 2 ^ 64))
    (hr14 : reg st.data .r14 = BitVec.ofNat 64 (w / 2 ^ 64))
    (hr15 : reg st.data .r15 = reg c.m0 .r15)
    (hk : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
      st.data.dmem.get? p = c.m0.dmem.get? p)
    {σ' : RtState} {h' : SegHdrs} {s' : SegMem GPow} {tb' : Option GPowHdr}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ' h' s' tb'
      c.m0 st.data) :
    At2 k c.m0 8 (Out c) NoH ends (PF (X c w fl dst) fr s' fun _ ↦ True) (gE (X c w fl dst))
      st := by
  have HF := H.toHFrame
  have hg : Gh (X c w fl dst) (gE (X c w fl dst)) := PutKit.gE_gh HF X_exOk
  have ho := pgh hg
  have hk0 : Kept c.m0.dmem st.data.dmem := hp.kept HF hs
  have hl : spillLabel ∈ lookupLabels := by simp [lookupLabels, spillLabel]
  have hlk := H.on.consts.1 spillLabel hl
  have hlS : FrameAddress.spillLabel = spillLabel := rfl
  have hreg := regions_rs (k := k) (B := ends) (rest := [(50, 24), (69, 16)]) rfl
    (g := gE (X c w fl dst)) (d := st.data)
  rw [hg.base, hg.sa] at hreg
  simp only [List.map_cons, List.map_nil, ho.q, ho.lk] at hreg
  have hb : ∀ r b n, (ends.envAt k (gE (X c w fl dst)) st.data).regions[r]? = some (b, n) →
      (ends.envAt k (gE (X c w fl dst)) st.data).base r = b := fun _ _ _ h ↦ Env.base_eq h
  have b0 := hb 0 _ _ (by rw [hreg]; rfl)
  have b1 := hb 1 _ _ (by rw [hreg]; rfl)
  have b2 := hb 2 _ _ (by rw [hreg]; rfl)
  have b3 := hb 3 _ _ (by rw [hreg]; rfl)
  have hnS : NoWrap c.sa 272 := H.on.held.disj.1 (c.sa, segBytes) List.mem_cons_self
  have hnQ := H.hint.noWrap
  -- A hint byte and a lookup byte are the entry's.
  have hintSame : ∀ i < 24, st.data.dmem.get? (c.q + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (c.q + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hq := ProverX64V3Clmul.Hints.inRange_off0 (b := c.q) (n := hintBytes) (i := i)
      (by simp only [hintBytes]; omega)
    exact PieceFrame.same_at HF hs (out_hint H i (by simp only [hintBytes]; omega))
      (H.hint.mapped i (by simp only [hintBytes]; omega))
      (ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnQ hnS
        (H.hint.seg (c.sa, segBytes) List.mem_cons_self) hq)
      (ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnQ H.frame.noWrap H.hint.frame hq)
  have lkSame : ∀ i < 16, st.data.dmem.get? (addrOf spillLabel + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (addrOf spillLabel + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hq := ProverX64V3Clmul.Hints.inRange_off0 (b := addrOf spillLabel) (n := 16) hi
    refine PieceFrame.same_at HF hs (out_lookup HF i hi) ?_
      (ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hlk.2.2.1 hnS
        ((H.on.held.consts (c.sa, segBytes) List.mem_cons_self).1 spillLabel hl) hq)
      (ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hlk.2.2.1 H.frame.noWrap
        (H.frame.lookups spillLabel hl _ List.mem_cons_self) hq)
    rw [hlk.1 i (by simp [Field.Inv.spillBytes]; omega)]
    rfl
  have L := H.locals
  have kw := fun {o n v : Nat} (hon : o + n ≤ 2800)
      (hav : ∀ r ∈ fwRs, o + n ≤ r.1 ∨ r.1 + r.2 ≤ o)
      (hv : WordAt c.m0.dmem (c.R + BitVec.ofNat 64 o) n v) ↦ kept_fw HF hk hon hav hv
  refine
    { pc := hpc
      fixed := PutKit.gE_fixed (X := X c w fl dst)
      wf := ?_
      m := ?_
      kept := hk0
      frame := ?_
      outer := ?_
      born := fun r hr ↦ by cases hr
      p := ⟨hg, hdf, σ', h', tb', hs.mono fun _ h ↦ cW_wp HF h, trivial⟩ }
  · -- The regions: the frame, the segment, the hint, the lookup.
    have A01 := H.frame.seg (c.sa, segBytes) List.mem_cons_self
    have A02 := (FrameAddress.apart_shrink H.hint.frame (n' := 24) (by decide)).symm
    have A03 := (H.frame.lookups spillLabel hl _ List.mem_cons_self).symm
    have A12 := (FrameAddress.apart_shrink (H.hint.seg (c.sa, segBytes) List.mem_cons_self)
      (n' := 24) (by decide)).symm
    have A13 := ((H.on.held.consts (c.sa, segBytes) List.mem_cons_self).1 spillLabel hl).symm
    refine Env.wf_of_ro (by
      rw [hreg]
      exact ⟨⟨fun i hi ↦ hk0 _ (H.frame.mapped i hi), H.frame.noWrap⟩,
        ⟨fun i hi ↦ hk0 _ (H.on.held.mapped (c.sa, segBytes) List.mem_cons_self i hi), hnS⟩,
        ⟨fun i hi ↦ hk0 _ (H.hint.mapped i (by simp only [hintBytes]; omega)),
          by simp only [NoWrap, hintBytes] at *; omega⟩,
        ⟨fun i hi ↦ by
          have := hlk.1 i (by simp [Field.Inv.spillBytes]; omega)
          exact hk0 _ (by rw [this]; rfl), hlk.2.2.1⟩, trivial⟩) ?_
    intro r r' b b' n n' hr hne h1 h2
    rw [hreg] at h1 h2
    have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
    have hr'4 : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
    have hro : (ends.envAt k (gE (X c w fl dst)) st.data).roRegions = [2, 3] := rfl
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
  · refine Cut2.match_of (fun p hp ↦ ?_) (fun w' hw i hi ↦ ?_) (fun p hp ↦ ?_)
      (fun p hp ↦ ?_) (fun p hp ↦ by cases hp) (fun p hp ↦ ?_)
    · simp only [ends, mkCut, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show rspOf st.data = (ends.envAt k _ st.data).base 0 + BitVec.ofInt 64 8
        rw [b0, hrsp]; exact (BitVec.sub_add_cancel _ _).symm
      · show st.data.regs.get64 .r13 = gE (X c w fl dst) 53
        rw [ho.w0]; exact hr13
      · show st.data.regs.get64 .r14 = gE (X c w fl dst) 54
        rw [ho.w1]; exact hr14
      · show st.data.regs.get64 .r15 = gE (X c w fl dst) 15
        rw [show st.data.regs.get64 .r15 = reg c.m0 .r15 from hr15]
        exact ((PutKit.gE_fixed (X := X c w fl dst)).regs .r15).symm
    · simp only [ends, mkCut, frameWords, ObsKit.frameWords, roWords, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hw
      change st.data.dmem.get? ((ends.envAt k _ st.data).base w'.r + BitVec.ofNat 64 (w'.off + i)) =
        some (Sym.byteOf (w'.v.eval (ends.envAt k _ st.data)) i)
      rcases hw with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl) | rfl | rfl | rfl | rfl <;>
        dsimp only at hi ⊢
      · rw [b0]
        refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
          have := kw (o := 0) (n := 8) (v := c.sa.toNat) (by decide) (by decide)
            (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact L.seg)
          rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this)) ?_ i hi
        show ((ends.envAt k _ st.data).base 1 + BitVec.ofInt 64 0).toNat = _
        rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rfl
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW (kw (by decide) (by decide) H.hintW))
          (by show (gE _ 50).toNat = _; rw [ho.q]) i hi
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW (kw (by decide) (by decide) L.fpW))
          (by show (gE _ 55).toNat = _; rw [ho.fp]
              exact toNat_ofNat_of_wordAt L.fpW le_rfl) i hi
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW (kw (by decide) (by decide) L.progW))
          (by show (gE _ 56).toNat = _; rw [ho.prog]
              exact toNat_ofNat_of_wordAt L.progW le_rfl) i hi
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW (kw (by decide) (by decide) L.pcW))
          (by show (gE _ 57).toNat = _; rw [ho.pc]
              exact toNat_ofNat_of_wordAt L.pcW (by decide)) i hi
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW (kw (by decide) (by decide) hl2.progW))
          (by show (gE _ 56).toNat = _; rw [ho.prog]
              exact toNat_ofNat_of_wordAt hl2.progW le_rfl) i hi
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW (kw (by decide) (by decide) hl2.pcW))
          (by show (gE _ 57).toNat = _; rw [ho.pc]
              exact toNat_ofNat_of_wordAt hl2.pcW (by decide)) i hi
      · rw [b0]; exact known_of_wordAt (FrameAddress.frameW (kw (by decide) (by decide) L.c27.1)) rfl i hi
      · rw [b0]; exact known_of_wordAt (FrameAddress.frameW (kw (by decide) (by decide) L.c27.2)) rfl i hi
      · rw [b2]
        exact known_of_wordAt (WordAt.of_agree hdst fun j hj ↦ by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            exact hintSame (4 + j) (by omega))
          (by show (gE _ 60).toNat = _; rw [ho.dstV]
              exact toNat_ofNat_of_wordAt hdst (by decide)) i hi
      · rw [b2]
        exact known_of_wordAt (WordAt.of_agree hfl fun j hj ↦ by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            exact hintSame (12 + j) (by omega))
          (by show (gE _ 62).toNat = _; rw [ho.flV]
              exact toNat_ofNat_of_wordAt hfl (by decide)) i hi
      · rw [b3]
        show st.data.dmem.get? (addrOf spillLabel + BitVec.ofNat 64 (0 + i)) =
          some (Sym.byteOf (BitVec.ofNat 64 Field.Inv.spillLo) i)
        rw [lkSame (0 + i) (by omega), hlk.1 (0 + i) (by simp [Field.Inv.spillBytes]; omega)]
        interval_cases i <;> rfl
      · rw [b3]
        show st.data.dmem.get? (addrOf spillLabel + BitVec.ofNat 64 (8 + i)) =
          some (Sym.byteOf (BitVec.ofNat 64 Field.Inv.spillHi) i)
        rw [lkSame (8 + i) (by omega), hlk.1 (8 + i) (by simp [Field.Inv.spillBytes]; omega)]
        interval_cases i <;> rfl
    · simp only [ends, mkCut, List.mem_singleton] at hp
      subst hp
      exact b3
    · simp only [ends, mkCut, List.mem_singleton] at hp
      subst hp
      show gE (X c w fl dst) 50 = (ends.envAt k _ st.data).base 2 + BitVec.ofInt 64 0
      rw [b2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, ho.q]
    · simp only [ends, mkCut, List.mem_singleton] at hp
      subst hp
      show (BinOp.apply .and .W64 ((ends.envAt k _ st.data).base 3 + BitVec.ofInt 64 0)
        (BitVec.ofNat 64 15)).toNat < 1
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, b3]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
      rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      have := hlk.2.1
      omega
  · obtain ⟨hD0, hD1, hD⟩ := ends_dirty
    exact frame_at HF hs hk (by rw [hreg]; rfl) (by rw [hreg]; rfl) hD0 hD1 hD
  · intro r b n hr _
    have hr' : (ends.envAt k (gE (X c w fl dst)) st.data).regions[r]? = some (b, n) := hr
    rw [hreg] at hr'
    have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp hr').1
    interval_cases r <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
    · exact out_frame HF
    · exact out_seg HF
    · exact fun i hi ↦ out_hint H i (by simp only [hintBytes]; omega)
    · exact out_lookup HF

end

end ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow
