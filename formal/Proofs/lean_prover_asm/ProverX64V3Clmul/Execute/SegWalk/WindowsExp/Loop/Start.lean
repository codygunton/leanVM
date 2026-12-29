module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Loop.Window
public import ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Put.Steps
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Loop
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `WindowsExp` handler (x86-64), the windows' loop: the put's entry

At the window's part's end (`start`, a cut of the piece over the handler's context), the machine's
facts (`StartAt`: the registers, the loop's frame words, the frame outside the handler's writes
the entry's, the step from the handler's entry); then the put's piece over the context there
(`Xp`): its entry cut `pstart` (`pstart_at`), `ensure(bb + pos + i)` (`pst_ens`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Loop

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt
  out_frame out_seg sub8_add toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF PN AtP LPre gE regions_rs base_rs
  cut_word cut_rsp)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (PutStep putEachSeg)
open ProverX64V3Clmul.Execute.WindowArith (add32_eval u32_eval)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)

@[expose] public section

/-- **At the window's part's end** (`start`, 2780), over the handler's context: RSP `R`, RBP the
word's third lane, R12 `pos`, R14 window `i`'s power's lane, R9 the segment, R15 the entry's; the
loop's frame words; the frame outside the handler's writes the entry's; the machine stepped from
the handler's entry to `s`. -/
structure StartAt [Host] (k : Nat) (c : HCtx) (s : SegMem GPow) (V : LV) (i : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2780)
  rsp : rspOf st.data = c.R
  df : st.data.df = false
  rbp : reg st.data .rbp = V.w.c2.lane.toBitVec
  r12 : reg st.data .r12 = BitVec.ofNat 64 V.pos
  r14 : reg st.data .r14 = (V.f i).c0.lane.toBitVec
  r9 : reg st.data .r9 = c.sa
  r15 : reg st.data .r15 = reg c.m0 .r15
  segW : WordAt st.data.dmem c.R 8 c.sa.toNat
  iW : WordAt st.data.dmem (c.R + BitVec.ofNat 64 24) 8 i
  qW : WordAt st.data.dmem (c.R + BitVec.ofNat 64 32) 8 c.q.toNat
  l0W : WordAt st.data.dmem (c.R + BitVec.ofNat 64 48) 8 V.w.c0.lane.toNat
  l1W : WordAt st.data.dmem (c.R + BitVec.ofNat 64 56) 8 V.w.c1.lane.toNat
  bbW : WordAt st.data.dmem (c.R + BitVec.ofNat 64 144) 8 V.bb
  cntW : WordAt st.data.dmem (c.R + BitVec.ofNat 64 160) 4 V.count
  c27 : WordAt st.data.dmem (c.R + BitVec.ofNat 64 96) 8 27 ∧
    WordAt st.data.dmem (c.R + BitVec.ofNat 64 104) 8 0
  keep : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
    st.data.dmem.get? p = c.m0.dmem.get? p
  step : ∃ σ' h' tb', SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
    σ' h' s tb' c.m0 st.data

/-- **The put's piece** at `start`'s machine `m`: the context there, the cell `bb + pos + i`, window
`i`'s power, the loop's ghosts. -/
def Xp [Kraken.Labels] (c : HCtx) (σ' : RtState) (h' : SegHdrs) (s : SegMem GPow)
    (tb' : Option GPowHdr) (m : MachineData) (V : LV) (i : Nat) : PCtx :=
  ⟨c.at σ' h' s tb' m, V.base + i, V.f i, loopEx c.q V i⟩

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {s1 : SegMem GPow} {V : LV} {i : Nat}

/-- A frame word of a cut over the frame and the segment, as a word from `R`. -/
theorem frame_word {B : Cut2} {rest : List (Nat × Nat)} (hrs : B.rs = PutKit.rs ++ rest)
    {X : PCtx} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH B P g st) (hg : Gh X g)
    {off n : Nat} {v : Sym} (hw : ⟨0, off, n, v⟩ ∈ B.words) (h8 : 8 ≤ off) {x : Nat}
    (hx : (v.eval (B.envAt k g st.data)).toNat = x) (hxn : x < 256 ^ n) :
    WordAt st.data.dmem (X.d.R + BitVec.ofNat 64 (off - 8)) n x := by
  have := cut_word hA hw hx hxn
  rwa [(base_rs (k := k) hrs).1, hg.base, sub8_add _ _ h8] at this

/-- **At the window's part's end**: `StartAt`. -/
theorem start_of (L : LCtx ρ k c s1 V) (hi : i < V.count) {s : SegMem GPow}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 8 (Out c) NoH start (PS c V i s) g st) : StartAt k c s V i st := by
  have H := L.H
  have HF := H.toHFrame
  obtain ⟨⟨hg, hdf, σ', h', tb', hsW, -⟩, h28⟩ := hA.p
  have ho := lgh hg
  have hA' : At2 k (Xw c V i).d.m0 8 (Out (Xw c V i).d) NoH start (PS c V i s) g st := hA
  have hpos : V.pos < 2 ^ 32 := by have := L.cells; unfold maxCells at this; omega
  have hreg := regions_rs (k := k) (B := start) (rest := []) rfl (g := g) (d := st.data)
  rw [hg.base, hg.sa] at hreg
  have h0 : (start.envAt k g st.data).regions[0]? = some (c.R - 8#64, 2808) := by rw [hreg]; rfl
  have h1 : (start.envAt k g st.data).regions[1]? = some (c.sa, 272) := by rw [hreg]; rfl
  have hfw : ∀ {off n : Nat} {v : Sym} {x : Nat}, (⟨0, off, n, v⟩ : Write) ∈ start.words →
      8 ≤ off → (v.eval (start.envAt k g st.data)).toNat = x → x < 256 ^ n →
      WordAt st.data.dmem (c.R + BitVec.ofNat 64 (off - 8)) n x :=
    fun hw h8 hx hxn ↦ frame_word (X := Xw c V i) (rest := []) rfl hA' hg hw h8 hx hxn
  refine
    { pc := hA.pc
      rsp := cut_rsp (X := Xw c V i) (B := start) (rest := []) rfl rfl hA' hg
      df := hdf
      rbp := ?_, r12 := ?_, r14 := ?_, r9 := ?_, r15 := ?_
      segW := ?_
      iW := hfw (off := 32) (v := .var 50) (by decide) (by decide)
        (by
          show (g 50).toNat = i
          rw [ho.i]
          exact toNat_ofNat_lt (by have := L.cnt32; omega))
        (by have := L.cnt32; omega)
      qW := hfw (off := 40) (v := .var 56) (by decide) (by decide) (by show (g 56).toNat = _; rw [ho.q])
        (lt_of_lt_of_eq c.q.isLt (by decide))
      l0W := hfw (off := 56) (v := .var 51) (by decide) (by decide) (by show (g 51).toNat = _; rw [ho.l0]; rfl)
        (lt_of_lt_of_eq (UInt64.toNat_lt _) (by decide))
      l1W := hfw (off := 64) (v := .var 52) (by decide) (by decide) (by show (g 52).toNat = _; rw [ho.l1]; rfl)
        (lt_of_lt_of_eq (UInt64.toNat_lt _) (by decide))
      bbW := hfw (off := 152) (v := .var 54) (by decide) (by decide)
        (by
          show (g 54).toNat = _
          rw [ho.bb]
          exact toNat_ofNat_lt (by have := L.cells; unfold maxCells at this; omega))
        (by have := L.cells; unfold maxCells at this; omega)
      cntW := hfw (off := 168) (v := .var 55) (by decide) (by decide)
        (by
          show (g 55).toNat = _
          rw [ho.cnt]
          exact toNat_ofNat_lt (by have := L.cnt32; omega))
        (by have := L.cnt32; omega)
      c27 := ⟨hfw (off := 104) (v := .lit 27) (by decide) (by decide) rfl (by decide),
        hfw (off := 112) (v := .lit 0) (by decide) (by decide) rfl (by decide)⟩
      keep := ?_
      step := ⟨σ', h', tb', hsW.mono fun _ h ↦ ObsKit.wp_W (X := Xw c V i) HF
        (PutKit.frIn_of HF frW_ok) h⟩ }
  · show st.data.regs.get64 .rbp = _
    rw [hA.m.regs .rbp (.var 53) (by decide)]
    exact ho.l2
  · show st.data.regs.get64 .r12 = _
    rw [hA.m.regs .r12 (u32v 59) (by decide)]
    exact u32_eval (e := .var 59) ho.pos hpos
  · show st.data.regs.get64 .r14 = _
    rw [hA.m.regs .r14 (.var 28) (by decide)]
    exact h28
  · show st.data.regs.get64 .r9 = _
    rw [hA.m.regs .r9 (.ptr 1 0) (by decide)]
    show (start.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = c.sa
    rw [(base_rs (k := k) (B := start) (rest := []) rfl).2, hg.sa,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  · show st.data.regs.get64 .r15 = _
    rw [hA.m.regs .r15 (.var 15) (by decide)]
    exact hA.fixed.regs .r15
  · have := hfw (off := 8) (n := 8) (v := .ptr 1 0) (by decide) (by decide) (x := c.sa.toNat)
      (by
        show ((start.envAt k g st.data).base 1 + BitVec.ofInt 64 0).toNat = _
        rw [(base_rs (k := k) (B := start) (rest := []) rfl).2, hg.sa,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rfl)
      (lt_of_lt_of_eq c.sa.isLt (by decide))
    rwa [show BitVec.ofNat 64 (8 - 8) = 0#64 from rfl, BitVec.add_zero] at this
  · intro p hp hn
    refine hA.frame p fun h ↦ ?_
    rcases h with h | h | h | h
    · exact hn (ObsKit.dirty_fw HF Obs.dirty_ok h0 h1 h hp)
    · exact h
    · have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
        ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by have := H.on.rt.1.1; rw [H.rsp] at this; omega)
      have hpF : c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < c.R.toNat - 8 + 2808 := by
        have := (ProverX64V3Clmul.Runtime.inRange_iff H.frame.noWrap).1 hp
        rw [show (frameReg c.R).1 = c.R - 8#64 from rfl, e8] at this
        exact this
      obtain ⟨j, hj, hpj⟩ := addr_of_range (b := c.R - 8#64) (n := 2808) (a := p)
        (by rw [e8]; omega) (by rw [e8]; omega)
      rw [hpj] at h
      exact out_frame HF j hj h
    · have hm : (c.m0.dmem.get? p).isSome := mapped_byte H.frame.mapped hp
      unfold Unm at h
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at hm
      cases hm

/-! ## The put's entry -/

variable {s : SegMem GPow} {σ' : RtState} {h' : SegHdrs} {tb' : Option GPowHdr} {st : MachineState}

omit [Host] in
/-- Window `i`'s power: its high lanes `0`. -/
theorem f_lanes : (V.f i).c1.lane.toNat = 0 ∧ (V.f i).c2.lane.toNat = 0 := ⟨rfl, rfl⟩

/-- **The put's entry is at `pstart`**, the ghosts `gE`, the machine the context's own. -/
theorem pstart_at (H : HFrame (c.at σ' h' s tb' st.data)) (S : StartAt k c s V i st)
    (hpos : V.pos < 2 ^ 32) :
    At2 k st.data 8 (Out (c.at σ' h' s tb' st.data)) NoH pstart
      (PF (Xp c σ' h' s tb' st.data V i) Put.fr s fun _ ↦ True)
      (gE (Xp c σ' h' s tb' st.data V i)) st := by
  set X := Xp c σ' h' s tb' st.data V i with hX
  have hg : Gh X (gE X) := PutKit.gE_gh H loopEx_ok
  have ho := lgh hg
  have hS := H.on.held.full
  obtain ⟨b0, b1⟩ := base_rs (k := k) (B := pstart) (rest := []) rfl (g := gE X) (d := st.data)
  rw [hg.base] at b0
  rw [hg.sa] at b1
  have hst : st = ⟨st.data, Host.addrOf (k + 2780)⟩ := by rw [← S.pc]
  rw [hst]
  refine
    { pc := rfl
      fixed := PutKit.gE_fixed (X := X)
      wf := PutKit.wf_rs H rfl hg H.frame.mapped (H.on.held.mapped _ List.mem_cons_self)
      m := ?_
      kept := fun _ h ↦ h
      frame := fun _ _ ↦ rfl
      outer := ?_
      born := fun r hr ↦ by cases hr
      p := ⟨hg, S.df, PutKit.stepped_refl H⟩ }
  · refine Cut2.match_of (fun p hp ↦ ?_) (fun w' hw j hj ↦ ?_) (fun p hp ↦ by cases hp)
      (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
    · simp only [pstart, mkCut, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · show rspOf st.data = (pstart.envAt k _ st.data).base 0 + BitVec.ofInt 64 8
        rw [b0, S.rsp]; exact (BitVec.sub_add_cancel _ _).symm
      · show st.data.regs.get64 .rbp = gE X 53
        rw [ho.l2]; exact S.rbp
      · show st.data.regs.get64 .r12 = (u32v 59).eval (pstart.envAt k (gE X) st.data)
        rw [u32_eval (env := pstart.envAt k (gE X) st.data) (e := .var 59) ho.pos hpos]
        exact S.r12
      · show st.data.regs.get64 .r14 = gE X 30
        exact S.r14
      · show st.data.regs.get64 .r9 = (pstart.envAt k _ st.data).base 1 + BitVec.ofInt 64 0
        rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact S.r9
      · show st.data.regs.get64 .r15 = gE X 15
        rw [show st.data.regs.get64 .r15 = reg X.d.m0 .r15 from rfl]
        exact ((PutKit.gE_fixed (X := X)).regs .r15).symm
    · simp only [pstart, mkCut, words, Put.frameWords, Put.segWords, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hw
      change st.data.dmem.get? ((pstart.envAt k _ st.data).base w'.r + BitVec.ofNat 64 (w'.off + j)) =
        some (Sym.byteOf (w'.v.eval (pstart.envAt k _ st.data)) j)
      have F := fun {o n v : Nat} (h : WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) n v) ↦
        FrameAddress.frameW h
      rcases hw with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
          (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> dsimp only at hj ⊢
      · rw [b0]
        refine known_of_wordAt (F (o := 0) (by
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact S.segW)) ?_ j hj
        show ((pstart.envAt k _ st.data).base 1 + BitVec.ofInt 64 0).toNat = _
        rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rfl
      · rw [b0]
        exact known_of_wordAt (F S.iW)
          (by
            show (gE X 50).toNat = _
            rw [ho.i]
            exact toNat_ofNat_of_wordAt S.iW le_rfl) j hj
      · rw [b0]; exact known_of_wordAt (F S.l0W) (by show (gE X 51).toNat = _; rw [ho.l0]; rfl) j hj
      · rw [b0]; exact known_of_wordAt (F S.l1W) (by show (gE X 52).toNat = _; rw [ho.l1]; rfl) j hj
      · rw [b0]
        exact known_of_wordAt (F S.bbW)
          (by show (gE X 54).toNat = _; rw [ho.bb]
              exact toNat_ofNat_of_wordAt S.bbW le_rfl) j hj
      · rw [b0]
        exact known_of_wordAt (F S.cntW)
          (by show (gE X 55).toNat = _; rw [ho.cnt]
              exact toNat_ofNat_of_wordAt S.cntW (by decide)) j hj
      · rw [b0]
        exact known_of_wordAt (F S.qW) (by show (gE X 56).toNat = _; rw [ho.q]) j hj
      · rw [b0]; exact known_of_wordAt (F S.c27.1) rfl j hj
      · rw [b0]; exact known_of_wordAt (F S.c27.2) rfl j hj
      · rw [b1]
        exact known_of_wordAt hS.seg.used
          (by show (gE X 44).toNat = _; rw [hg.used]
              exact toNat_ofNat_of_wordAt hS.seg.used le_rfl) j hj
      · rw [b1]
        exact known_of_wordAt hS.seg.own.1
          (by show (gE X 40).toNat = _; rw [hg.own0]
              exact toNat_ofNat_of_wordAt hS.seg.own.1 (by decide)) j hj
      · rw [b1]
        exact known_of_wordAt hS.seg.own.2.1
          (by show (gE X 41).toNat = _; rw [hg.own1]
              exact toNat_ofNat_of_wordAt hS.seg.own.2.1 (by decide)) j hj
      · rw [b1]
        exact known_of_wordAt hS.seg.own.2.2.1
          (by show (gE X 42).toNat = _; rw [hg.own2]
              exact toNat_ofNat_of_wordAt hS.seg.own.2.2.1 (by decide)) j hj
      · rw [b1]
        exact known_of_wordAt hS.seg.own.2.2.2
          (by show (gE X 43).toNat = _; rw [hg.own3]
              exact toNat_ofNat_of_wordAt hS.seg.own.2.2.2 (by decide)) j hj
      · rw [b1]
        exact known_of_wordAt hS.pages.1 (by show (gE X 45).toNat = _; rw [hg.pgt]; rfl) j hj
      · rw [b1]
        exact known_of_wordAt hS.pages.2
          (by show (gE X 46).toNat = _; rw [hg.n]
              exact toNat_ofNat_of_wordAt hS.pages.2 le_rfl) j hj
  · intro r b n hr _
    have hreg := regions_rs (k := k) (B := pstart) (rest := []) rfl (g := gE X) (d := st.data)
    rw [hg.base, hg.sa] at hreg
    have hr' : (pstart.envAt k (gE X) st.data).regions[r]? = some (b, n) := hr
    rw [hreg] at hr'
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp hr').1
    interval_cases r <;>
      simp only [List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
    · exact out_frame H
    · exact out_seg H

end

end ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Loop
