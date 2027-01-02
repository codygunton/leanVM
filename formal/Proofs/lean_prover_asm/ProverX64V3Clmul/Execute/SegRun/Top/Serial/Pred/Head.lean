module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Edge
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Walks1c
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.Walks1c

/-!
# `segments::run`'s serial part (x86-64): `predict`'s loop, the offset's cells

From 704 (`pl`): `used` against iteration 2's cell's index. Below it (718, `pc`), its page is in the table (the bounds
panic does not occur) and the cell's window opens (722, `pc2`); at or past it (752, `pv`) the cell is unwritten.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Cell)
open ProverAsm.Model.Segments
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.SegRun (CellAt stateCode pageCells cellAddr cellBytes)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (shr16 off32)
open ProverX64V3Clmul.Trace (add_apply mul_apply eval_load ofNat_toNat')

public section

/-! ## The decided checks -/

/-- `pl` with the return address of its walk's call, the bounds panic's. -/
@[expose] def pl' : Cut2 := { pl with ret := 4986 }

theorem h_ok : edOk pl' pv wPl.S0 = true ∧ edOk pl' pc wPl.S2 = true ∧ edOk pc pc2 wPc.S0 = true := by
  decide +kernel

/-- `frame1`'s cell's ghosts from `pl`'s loads. -/
@[expose] def c1Sg (s : List (Nat × Sym)) : Bool :=
  decide (sv s 156 = .var 156 ∧ sv s 157 = .var 157 ∧
    sv s 158 = .bin .add .W64 (.var 157) (.lit 18446744073709551588) ∧ sv s 159 = .load 13 0 8 ∧
    sv s 160 = .load 13 8 8 ∧ sv s 161 = .load 13 16 8 ∧ sv s 162 = .load 13 24 4 ∧
    sv s 163 = .un (.zext .W8) .W32 (.load 13 28 1))

theorem h_sg : c1Sg (sg pl' pv wPl.S0) = true ∧ c1Sg (sg pl' pc wPl.S2) = true ∧
    sv (sg pl' pc wPl.S2) 165 = .bin .add .W64 (.var 154) (.bin .mul .W64 (.bin .shr .W32 c2S (.lit 16)) (.lit 8)) := by
  decide +kernel

theorem h_sg2 : sv (sg pc pc2 wPc.S0) 156 = .var 156 ∧ sv (sg pc pc2 wPc.S0) 157 = .var 157 ∧
    sv (sg pc pc2 wPc.S0) 158 = .bin .add .W64 (.var 157) (.lit 18446744073709551588) ∧
    sv (sg pc pc2 wPc.S0) 164 = .load 14 0 8 ∧
    sv (sg pc pc2 wPc.S0) 166 = .bin .add .W64 (.load 14 0 8) (cellOff c2S) ∧
    ∀ j ∈ [159, 160, 161, 162, 163], sv (sg pc pc2 wPc.S0) j = .var j := by
  decide +kernel

/-! ## The index -/

section
variable [Host] {c : Ctx} {X : PredX} {A : Cut2} {o : Nat} {a : List Arg} {σ : RtState} {g : Nat → BitVec 64}
  {st : MachineState}

/-- Iteration 2's cell's index fits. -/
theorem AtP.idx (h : AtP c X A o a σ g st) (hM : PredM c X) : (X.at2 c).fp + o < 2 ^ 32 := by
  have h1 : X.u.2.1.fp < 2 ^ 28 := h.held.core.going.fp
  have h2 := h.loop.oLt
  have h3 := hM.f1Low
  show X.u.2.1.fp + o < _
  omega

/-- `at1.fp + o` fits. -/
theorem AtP.idx1 (h : AtP c X A o a σ g st) (hM : PredM c X) : (X.at1 c).fp + o < 2 ^ 32 := by
  have h1 : X.u.2.1.fp < 2 ^ 28 := h.held.core.going.fp
  have h2 := h.loop.oLt
  have h3 := hM.f1Low
  have h4 := hM.fpLt
  show X.t.2.1.fp + o < _
  omega

/-- **The `Mem`'s words**: `used`, the page table, the page count. -/
theorem AtP.memW (h : AtP c X A o a σ g st) {hm : WalkMem.MemHdrs}
    (hF : WalkMem.MemFullAt st.data.dmem c.ma hm X.u.1) :
    (g 153).toNat = X.u.1.used ∧ g 154 = hm.pt.ptr ∧ (g 155).toNat = X.u.1.pages :=
  ⟨h.loop.g153.2.symm.trans hF.mem.used.2, BitVec.eq_of_toNat_eq (h.loop.g154.2.symm.trans hF.mem.pages.hdr.2.2),
    h.loop.g155.2.symm.trans hF.mem.pages.len.2⟩

omit [Host] in
/-- The test `used ≤ k`. -/
theorem ev_used [Host] {E : Env} {u k : Nat} (hu : (E.vars 153).toNat = u)
    (hk : c2S.eval E = BitVec.ofNat 64 k) (hlt : k < 2 ^ 32) :
    (SBool.or (.cmp .ult .W64 (.var 153) c2S) (.cmp .eq .W64 (.var 153) c2S)).eval E = decide (u ≤ k) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, hk]
  show (BitVec.ult (E.vars 153) (BitVec.ofNat 64 k) || E.vars 153 == BitVec.ofNat 64 k) = _
  have hk' : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  rw [Bool.eq_iff_iff, Bool.or_eq_true, beq_iff_eq, decide_eq_true_iff]
  unfold BitVec.ult
  rw [decide_eq_true_iff, hk', hu]
  constructor
  · rintro (h | h)
    · omega
    · rw [h, hk'] at hu
      omega
  · intro h
    by_cases e : u = k
    · exact .inr (BitVec.eq_of_toNat_eq (by rw [hu, hk', e]))
    · exact .inl (by omega)

omit [Host] in
/-- The page's bounds test. -/
theorem ev_page [Host] {E : Env} {p k : Nat} (hp : (E.vars 155).toNat = p)
    (hk : c2S.eval E = BitVec.ofNat 64 k) (hlt : k < 2 ^ 32) :
    (SBool.not (.cmp .ult .W64 (.bin .shr .W32 c2S (.lit 16)) (.var 155))).eval E = !decide (k / pageCells < p) := by
  show (!BitVec.ult (BinOp.apply .shr .W32 (c2S.eval E) (BitVec.ofNat 64 16)) (E.vars 155)) = _
  rw [hk, shr16 hlt]
  unfold BitVec.ult
  rw [hp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]

end

/-! ## The edges -/

section
variable [Host] {c : Ctx} {X : PredX} {o : Nat} {a : List Arg} {σ : RtState} {g : Nat → BitVec 64}
  {st : MachineState} (hp : PlacedBut 2006 code c.k) (hpre : EntryPre c) (hL : Layout c) (hM : PredM c X)
  {R : MachineState → Prop}
include hp hpre hL hM

omit hp hpre hL hM in
/-- `frame1`'s cell from the loads at `pl`. -/
theorem c1_of (h : AtP c X pl' o a σ g st) {s : List (Nat × Sym)} (hs : c1Sg s = true) :
    let g' := gOf s (pl'.envAt c.k g st.data)
    C1 (X.f1.getD o Cell.unwritten) g' ∧ g' 156 = BitVec.ofNat 64 o ∧
      g' 157 = g 90 + BitVec.ofNat 64 (32 * o + 28) ∧ g' 158 = g' 157 + BitVec.ofNat 64 18446744073709551588 := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := of_decide_eq_true hs
  have hb : (pl'.envAt c.k g st.data).base 13 = g 90 + BitVec.ofNat 64 (32 * o) := by
    have hal := h.held.at2.m.aliases (.var 157) 13 28 (by decide +kernel)
    rw [base_13 h.held.baseG (A := pl') (r := []) rfl] at hal ⊢
    have e : g 157 = g 158 + BitVec.ofInt 64 28 := hal
    have e' := cur_base (g 90) o
    rw [← h.loop.g157, e, BitVec.add_assoc,
      show BitVec.ofInt 64 28 + BitVec.ofNat 64 18446744073709551588 = 0#64 by decide, BitVec.add_zero] at e'
    exact e'
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := cell_loads (E := pl'.envAt c.k g st.data) (r := 13)
    (k := X.f1.getD o Cell.unwritten) (by rw [hb]; exact h.loop.f1At)
  intro g'
  have ev : ∀ {j : Nat} {x : Sym}, sv s j = x → g' j = x.eval (pl'.envAt c.k g st.data) := fun hj ↦ by
    show (sv s _).eval _ = _
    rw [hj]
  have h157 : g' 157 = g 157 := ev e2
  refine ⟨⟨(ev e4).trans l1, (ev e5).trans l2, (ev e6).trans l3, (ev e7).trans l4, ?_, l6⟩,
    (ev e1).trans h.loop.g156, h157.trans h.loop.g157, ?_⟩
  · rw [ev e8]
    show UnOp.apply _ _ ((pl'.envAt c.k g st.data).load 13 28 1) = _
    rw [l5, zext_code]
  · rw [ev e3, h157]
    exact add_apply _ _

/-- **From `pc`** (718): iteration 2's cell's window. -/
theorem pc_step (h : AtP c X pc o a σ g st) (hc : C1 (X.f1.getD o Cell.unwritten) g)
    {k : Nat} (hk : (X.at2 c).fp + o = k) (hu : k < X.u.1.used)
    (k2 : ∀ g' st', AtP c X pc2 o a σ g' st' → C1 (X.f1.getD o Cell.unwritten) g' →
      CellAt st'.data.dmem (g' 166) (X.u.1.cells k) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hlt := h.idx hM
  rw [hk] at hlt
  refine At2.walkB hp h.held.at2 wPc ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h_sg2
  obtain ⟨mh, hb, hF⟩ := h.held.core.mem
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := cell2 hb hF hu
  obtain ⟨-, w154, -⟩ := h.memW hF
  set E := pc.envAt c.k g st.data with hE
  have hcS : c2S.eval E = BitVec.ofNat 64 k := by
    rw [← hk]
    exact ev_c2S (E := E) h.loop.ghosts.fp2 h.loop.g156 (hk ▸ hlt)
  have ev : ∀ {j : Nat} {x : Sym}, sv (sg pc pc2 wPc.S0) j = x → gOf (sg pc pc2 wPc.S0) E j = x.eval E := fun hj ↦ by
    show (sv _ _).eval _ = _
    rw [hj]
  have hb14 : E.base 14 = mh.pt.ptr + BitVec.ofNat 64 (8 * (k / pageCells)) := by
    have hal := h.held.at2.m.aliases (.bin .add .W64 (.var 154) (.bin .mul .W64 (.bin .shr .W32 c2S (.lit 16)) (.lit 8))) 14 0
      (by decide +kernel)
    have h2 := Merge.slot_eval (E := E) (b := .var 154) (k := c2S) (pt := mh.pt.ptr) w154 hcS hlt
    exact (BitVec.add_zero _).symm.trans (hal.symm.trans h2)
  have hld : E.load 14 0 8 = mh.pg (k / pageCells) := by
    rw [eval_load (v := (mh.pg (k / pageCells)).toNat) (by rw [hb14, BitVec.add_zero]; exact c4), ofNat_toNat']
  have hoff : ∀ {F : Env}, c2S.eval F = BitVec.ofNat 64 k → (cellOff c2S).eval F =
      BitVec.ofNat 64 (cellBytes * (k % pageCells)) := fun {F} hF ↦ by
    show BinOp.apply .shl .W32 (UnOp.apply (.zext .W16) .W32 (c2S.eval F)) (BitVec.ofNat 64 5) = _
    rw [hF, off32]
  have h166 : gOf (sg pc pc2 wPc.S0) E 166 = cellAddr mh.pg k := by
    rw [ev e5]
    show BinOp.apply .add .W64 (E.load 14 0 8) ((cellOff c2S).eval E) = _
    rw [hld, hoff hcS, add_apply]
    rfl
  have h157 : gOf (sg pc pc2 wPc.S0) E 157 = g 157 := ev e2
  have h156 : gOf (sg pc pc2 wPc.S0) E 156 = g 156 := ev e1
  obtain ⟨h1, h2⟩ := h.to2 hpre hL (B := pc2) (ra := [(158, 32), (165, 8)]) rfl hm h_ok.2.2 hpc h.loop.oLt
    (h156.trans h.loop.g156) (h157.trans h.loop.g157) h.loop.args (u := 166) (n := 32)
    (x := .bin .add .W64 (.var 164) (cellOff c2S)) rfl rfl (by decide) (by decide) rfl
    (by rw [ev e3, h157]; exact add_apply _ _) (by
      rw [h166]
      exact h.held.core.win hL (List.mem_append_left _ c5) (by decide) c6) (by
      show BinOp.apply .add .W64 (gOf (sg pc pc2 wPc.S0) E 164) ((cellOff c2S).eval _) = _
      rw [ev e4, ev e5, hoff (by
        rw [← hk]
        refine ev_c2S (fp := (X.at2 c).fp) (o := o) ?_ (h156.trans h.loop.g156) (hk ▸ hlt)
        show (gOf (sg pc pc2 wPc.S0) E 105).toNat / 2 ^ 32 = _
        rw [edOk_3 h_ok.2.2 105 (by decide)]
        exact h.loop.ghosts.fp2)]
      show _ = BinOp.apply .add .W64 (E.load 14 0 8) ((cellOff c2S).eval E)
      rw [hoff hcS]
      rfl)
  refine k2 _ _ h1 ?_ ?_
  · have k0 : ∀ j ∈ [159, 160, 161, 162, 163], gOf (sg pc pc2 wPc.S0) E j = g j := fun j hj ↦ ev (e6 j hj)
    exact ⟨(k0 159 (by decide)).trans hc.w0, (k0 160 (by decide)).trans hc.w1, (k0 161 (by decide)).trans hc.w2,
      (k0 162 (by decide)).trans hc.n, (k0 163 (by decide)).trans hc.s, hc.lt⟩
  · have := h.held.core.cell h2 (bs := []) (List.mem_append_left _ c5) (fun _ hy ↦ absurd hy List.not_mem_nil) c6
      (k := X.u.1.cells k) c7
    rw [h166]
    exact this

/-- **From the loop's head** (704): the offset's two cells. -/
theorem pl_step (h : AtP c X pl o a σ g st) {k : Nat} (hk : (X.at2 c).fp + o = k)
    (k1 : ∀ g' st', AtP c X pv o a σ g' st' → C1 (X.f1.getD o Cell.unwritten) g' →
      X.u.1.cells k = Cell.unwritten → Eventually (step1 Host.exe) R st')
    (k2 : ∀ g' st', AtP c X pc2 o a σ g' st' → C1 (X.f1.getD o Cell.unwritten) g' →
      CellAt st'.data.dmem (g' 166) (X.u.1.cells k) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hlt := h.idx hM
  rw [hk] at hlt
  obtain ⟨mh, hb, hF⟩ := h.held.core.mem
  obtain ⟨w153, w154, w155⟩ := h.memW hF
  have h0 : AtP c X pl' o a σ g st := ⟨h.held.ret 4986 (by decide +kernel), h.loop⟩
  have hcS : c2S.eval (pl'.envAt c.k g st.data) = BitVec.ofNat 64 k := by
    rw [← hk]
    exact ev_c2S (E := pl'.envAt c.k g st.data) h.loop.ghosts.fp2 h.loop.g156 (hk ▸ hlt)
  have hused := ev_used (E := pl'.envAt c.k g st.data) w153 hcS hlt
  have hpage := ev_page (E := pl'.envAt c.k g st.data) w155 hcS hlt
  refine At2.walkB hp h0.held.at2 wPl ⟨trivial, rfl, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_, trivial⟩
  · have hu : X.u.1.used ≤ k := of_decide_eq_true (hused.symm.trans hc'.1)
    obtain ⟨d1, d2, d3, d4⟩ := c1_of h0 h_sg.1
    exact k1 _ _ (h0.to1 hpre hL (B := pv) (ra := [(158, 32)]) rfl hm h_ok.1 hpc h.loop.oLt d2 d3 h.loop.args
      rfl rfl (by decide) rfl d4).1 d1 ((h.held.core.going.go.counts).2 k hu)
  · have h1 : decide (k / pageCells < X.u.1.pages) = false := by
      have := hpage.symm.trans hc'.1
      simpa using this
    have h2 : ¬ X.u.1.used ≤ k := of_decide_eq_false (hused.symm.trans hc'.2.1)
    exact absurd (cell2 hb hF (Nat.lt_of_not_le h2)).1 (of_decide_eq_false h1)
  · have h2 : ¬ X.u.1.used ≤ k := of_decide_eq_false (hused.symm.trans hc'.2.1)
    have hu := Nat.lt_of_not_le h2
    obtain ⟨c1, c2, c3, -⟩ := cell2 hb hF hu
    obtain ⟨d1, d2, d3, d4⟩ := c1_of h0 h_sg.2.1
    have h165 : gOf (sg pl' pc wPl.S2) (pl'.envAt c.k g st.data) 165 =
        mh.pt.ptr + BitVec.ofNat 64 (8 * (k / pageCells)) := by
      show (sv _ _).eval _ = _
      rw [h_sg.2.2]
      exact Merge.slot_eval (E := pl'.envAt c.k g st.data) (b := .var 154) (k := c2S) (pt := mh.pt.ptr) w154 hcS hlt
    refine pc_step hp hpre hL hM (h0.to2 hpre hL (B := pc) (ra := [(158, 32)]) rfl hm h_ok.2.1 hpc h.loop.oLt d2 d3
      h.loop.args (u := 165) (n := 8)
      (x := .bin .add .W64 (.var 154) (.bin .mul .W64 (.bin .shr .W32 c2S (.lit 16)) (.lit 8))) rfl rfl (by decide)
      (by decide) rfl d4 (by
        rw [show gOf (sg pl' pc wPl.S2) (pl'.envAt c.k g st.data) 165 = _ from h165]
        exact h.held.core.win hL (List.mem_append_left _ c2) (by decide) c3) ?_).1 d1 hk hu k2
    rw [show gOf (sg pl' pc wPl.S2) (pl'.envAt c.k g st.data) 165 = _ from h165]
    refine Merge.slot_eval (b := .var 154) (k := c2S) (pt := mh.pt.ptr) ?_ ?_ hlt
    · exact (edOk_3 h_ok.2.1 154 (by decide)).trans w154
    · rw [← hk]
      refine ev_c2S (fp := (X.at2 c).fp) (o := o) ?_ d2 (hk ▸ hlt)
      show (gOf (sg pl' pc wPl.S2) _ 105).toNat / 2 ^ 32 = _
      rw [edOk_3 h_ok.2.1 105 (by decide)]
      exact h.loop.ghosts.fp2

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred
