module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.StepKit
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Edge
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.TwoNone
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksD
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksD

/-!
# `segments::run`'s serial part (x86-64): the start of `predict`'s loop

`dj_step`: from the end of the cursors' steps (642) to the head of `predict`'s loop (704, `PredAt704`): the marked stream's step is 1,
`frame1` has the frame's length, and the loop's words are set.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr Disjoint)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Trace (eval_load)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred (PCore PHeld base_13 ev_hi32 ev_lo32 b32 b32_ext b32_lit eq_b32)

@[expose] public section

/-- The pass as `predict`'s loop has it. -/
def Ps.X [Host] (c : Ctx) (p : Ps) : PredX := twX c p.s p.y p.t p.u p.mark p.es' p.bl p.tb

/-- The stride, in 32 bits. -/
def sdS : Sym := .bin .sub .W32 (hi32 105) (hi32 61)

/-- To 647: the stream's step's window. -/
def σd : List (Nat × Sym) := [(145, .bin .add .W64 (.var 140) (.bin .mul .W64 (.var 51) (.lit 8)))]

/-- To 704: the stride, the arguments' `Vec`, the `Mem`'s words, the offset, `frame1`'s cursor and cell. -/
def σp : List (Nat × Sym) :=
  [(146, sdS), (150, .lit 0), (151, .lit 8), (152, .lit 0), (153, .load 3 736 8), (154, .load 3 8 8), (155, .load 3 16 8),
    (156, .lit 0), (157, .bin .add .W64 (.var 90) (.lit 28)),
    (158, .bin .add .W64 (.bin .add .W64 (.var 90) (.lit 28)) (.lit 18446744073709551588))]

end

public section

theorem end_edges : stFree none dj.S = true ∧
    (edgeOk2 σd (dj.withRet 5015) p0 13 wSd.S1 Pred.limA = true ∧
      ((dj.withRet 5015).dirty ++ Pred.limA).all (covered σd [] (dj.withRet 5015) p0) = true) ∧
    (edgeOk2 σp p0 pl 13 wSp.S3 Pred.limA = true ∧ (p0.dirty ++ Pred.limA).all (covered σp [] p0 pl) = true) := by
  decide +kernel

/-- The tests after the steps that fail, to the drops (1015). -/
theorem quit_edges : (edgeOk2 [] p0 pn2 13 wSp.S0 Pred.limA = true ∧ edgeOk2 [] p0 pn2 13 wSp.S1 Pred.limA = true) ∧
    (p0.dirty ++ Pred.limA).all (covered [] [] p0 pn2) = true := by
  decide +kernel

theorem end_ghosts : (∀ j ∈ 132 :: stGh, sv σd j = .var j) ∧ (∀ j ∈ 132 :: stGh, sv σp j = .var j) ∧ (∀ q ∈ σd, 45 ≤ q.1) ∧
    ∀ q ∈ σp, 45 ≤ q.1 := by
  decide

/-- The stride's value. -/
theorem sdS_val [Host] {E : Env} {a b : Nat} (h105 : (E.vars 105).toNat / 2 ^ 32 = a) (h61 : (E.vars 61).toNat / 2 ^ 32 = b)
    (hab : b ≤ a) : sdS.eval E = BitVec.ofNat 64 (a - b) := by
  have ha : a < 2 ^ 32 := by have := (E.vars 105).isLt; omega
  show BinOp.apply .sub .W32 ((hi32 105).eval E) ((hi32 61).eval E) = _
  rw [ev_hi32 h105, ev_hi32 h61]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- `=` in 32 bits. -/
theorem eq32' [Host] {E : Env} {x y : Sym} {a b : Nat} {r : Bool} (hx : x.eval E = BitVec.ofNat 64 a)
    (hy : y.eval E = BitVec.ofNat 64 b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : (SBool.cmp .eq .W32 x y).eval E = r) :
    a = b ↔ r = true := by
  subst h
  show _ ↔ CmpOp.apply .eq .W32 (x.eval E) (y.eval E) = true
  rw [hx, hy, Merge.eq32_apply ha hb, decide_eq_true_eq]

/-- A negated condition. -/
theorem not_iff_b [Host] {E : Env} {b : SBool} {r : Bool} (h : (SBool.not b).eval E = r) : b.eval E = !r := by
  subst h
  simp [SBool.eval]

variable [Host] {c : Ctx} {p : Ps} {σ : RtState} {g : Nat → BitVec 64} {st : MachineState} {cp pp : BitVec 64}

/-- **`predict`'s loop's own blocks.** -/
theorem own_pred {sd : List Region} (hM : Mid c p g st.data.dmem) (hf : p.fb = [(g 90, 32 * grew p.y p.t)]) (h141 : g 141 = cp)
    (h140 : g 140 = pp) (h150 : g 150 = 0#64) (h0 : cp ≠ 0) (hs : sd = [(pp, 8 * cp.toNat)]) :
    (predOwn (p.X c) g).Perm (sd ++ ownR p.N g p.fb) := by
  have hl : (p.X c).f1.length = grew p.y p.t := f1Of_len (c := c)
  unfold predOwn
  rw [hM.blk.1, hM.blk.2, Pred.block_nil (h := ⟨g 150, g 151⟩) h150, Pred.block_one (h := ⟨g 141, g 140⟩) (by rw [h141]; exact h0), hl,
    hs]
  unfold ownR
  rw [hf, h141, h140]
  exact (List.Perm.swap _ _ _).trans (((List.Perm.swap _ _ _).cons _).cons _)

/-- **The start of `predict`'s loop** (647 to 704). -/
theorem p0_step (G : Lib c) (h : Sta c p p0 p.N cp pp σ g st) (h141 : g 141 = cp) (h140 : g 140 = pp)
    (h145 : g 145 = pp + BitVec.ofNat 64 (8 * p.mark)) (hn47 : ProverAsm.Model.Segments.streamLen p.y p.mark ≤ 2 ^ 47) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ σ' g', PredAt704 c (p.X c) 0 [] σ' g' st') ∨ Quit c p st') st := by
  have hM := h.bas.mid
  have hT := hM.tw
  have hI := hT.one.it1
  have hg := h.bas.held.baseG
  have hmk := hM.mkLt
  have h2 := hT.two
  have hfp := h.fpLt
  have hsm := hT.small
  -- the values of the tests
  have v1 : (Sym.load 13 0 8).eval (p0.envAt c.k g st.data) = BitVec.ofNat 64 (stp c p.t p.u p.mark) :=
    load8 (E := p0.envAt c.k g st.data) (i := 13) (by
      rw [base_13 hg (A := p0) (r := []) rfl, h145]
      exact h.fill p.mark hmk)
  have hstp : stp c p.t p.u p.mark < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (fill_lt hM.cur hmk)
  have hfu : p.u.2.1.fp < 2 ^ 32 := by have := hT.fp2; have := (g 105).isLt; omega
  have vs : sdS.eval (p0.envAt c.k g st.data) = BitVec.ofNat 64 (p.u.2.1.fp - p.t.2.1.fp) :=
    sdS_val (E := p0.envAt c.k g st.data) hT.fp2 hI.fp (Nat.le_of_lt hfp)
  have vl : (lo32 102).eval (p0.envAt c.k g st.data) = BitVec.ofNat 64 (grew p.y p.t) :=
    ev_lo32 (E := p0.envAt c.k g st.data) (by
      show (g 102).toNat % 2 ^ 32 = _
      rw [hM.f1.len, BitVec.toNat_ofNat]
      omega)
  have t1 := fun {b : Bool} (hc : (SBool.not (.cmp .eq .W32 (lo32 102) sdS)).eval (p0.envAt c.k g st.data) = b) ↦
    eq32' (E := p0.envAt c.k g st.data) vl vs (by omega) (by omega) (not_iff_b hc)
  have t2 := fun {b : Bool} (hc : (SBool.not (.cmp .eq .W64 (.load 13 0 8) (.lit 1))).eval (p0.envAt c.k g st.data) = b) ↦
    eq64' (E := p0.envAt c.k g st.data) v1 (y := .lit 1) (b := 1) rfl hstp (by decide) (not_iff_b hc)
  have t3 := fun {b : Bool} (hc : (SBool.cmp .eq .W32 sdS (.lit 0)).eval (p0.envAt c.k g st.data) = b) ↦
    eq32' (E := p0.envAt c.k g st.data) vs (y := .lit 0) (b := 0) rfl (by omega) (by decide) hc
  -- a test that fails
  have no : ∀ {st1 : MachineState} {S : SState}, edgeOk2 [] p0 pn2 13 S Pred.limA = true → Match (p0.envAt c.k g st.data) S st1.data →
      st1.pc = Host.addrOf (c.k + 1015) → ¬ TwoT c p.y p.t p.u p.mark → Eventually (step1 Host.exe) (fun st' ↦
        (∃ σ' g', PredAt704 c (p.X c) 0 [] σ' g' st') ∨ Quit c p st') st1 := fun hok hm hpc hn ↦
    ((h.next G (ra := [(145, 8)]) rfl hm (B := pn2) (rest := []) rfl rfl (fun _ hi ↦ absurd hi (Nat.not_lt_zero _))
      (.inl (Nat.zero_le _)) hpc (σs := []) (fun _ hq ↦ absurd hq List.not_mem_nil) (fun _ _ ↦ rfl) hok quit_edges.2
      (fun _ hq ↦ absurd hq List.not_mem_nil) fun _ hq ↦ absurd hq List.not_mem_nil).1.quit1015 G (hT.quits hn) h141 h140).mono
        fun _ h ↦ .inr h
  refine At2.walkB G.placed h.bas.held.at2 wSp ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ ↦ no quit_edges.1.1 hm hpc fun hT ↦ absurd ((t1 hc.1).1 hT.len) nofun,
      fun _ ⟨hm, hc, hpc⟩ ↦ no quit_edges.1.2 hm hpc fun hT ↦ absurd ((t2 hc.1).1 hT.one) nofun,
      fun _ ⟨_, hc, _⟩ ↦ absurd ((t3 hc.1).2 rfl) (by omega), fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hTT : TwoT c p.y p.t p.u p.mark := ⟨hfp, h.nfLe, h.le, (t2 hc.2.1).2 rfl, (t1 hc.2.2.1).2 rfl⟩
  have hgr : 0 < grew p.y p.t := by rw [hTT.len]; exact Nat.sub_pos_of_lt hfp
  have hgu : p.y.2.1.fp < p.t.2.1.fp := Nat.lt_of_sub_pos hgr
  rw [← hTT.len] at vs
  obtain ⟨-, -, hok, hcv⟩ := end_edges
  -- `frame1`'s block
  obtain ⟨hfl, hfb⟩ := (hM.f1.flag.resolve_left fun h' ↦ by exact Nat.not_lt.mpr h'.1 hgu).2
  have e158 : gOf σp (p0.envAt c.k g st.data) 158 = g 90 := by
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 90) (BitVec.ofNat 64 28)) (BitVec.ofNat 64 18446744073709551588) = _
    rw [ProverX64V3Clmul.Trace.add_apply, ProverX64V3Clmul.Trace.add_apply, BitVec.add_assoc, show BitVec.ofNat 64 28 + BitVec.ofNat 64 18446744073709551588 = 0#64 by decide,
      BitVec.add_zero]
  have hg' : BaseG c (itOf c) (gOf σp (p0.envAt c.k g st.data)) := hg.of_gOf end_ghosts.2.2.2 fun _ ↦ rfl
  obtain ⟨h', hs⟩ := h.next G (ra := [(145, 8)]) rfl hm (B := pl) (rest := [(158, 32)]) rfl rfl (fun i hi ↦ by
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      decide) (.inl (Nat.le_refl _)) hpc end_ghosts.2.2.2 end_ghosts.2.1 hok hcv (fun q hq ↦ by
      rw [List.mem_singleton] at hq
      subst hq
      dsimp only
      rw [e158]
      have W := h.bas.held.core.win G.layout (b := g 90) (N := 32 * grew p.y p.t) (h.bas.own_mem (by simp [ownR, hfb])) (x := 0) (n := 32)
        (by decide) (by omega)
      rwa [BitVec.add_zero] at W) fun q hq ↦ by
      have hq' : q ∈ [(Sym.var 157, 13, (28 : Int))] := hq
      rw [List.mem_singleton] at hq'
      subst hq'
      dsimp only
      rw [base_13 hg' (A := pl) (r := []) rfl, e158]
      show BinOp.apply .add .W64 (g 90) (BitVec.ofNat 64 28) = _
      rw [ProverX64V3Clmul.Trace.add_apply]
      rfl
  -- the `Mem`'s words
  obtain ⟨mh, -, hMm⟩ := h.bas.held.core.mem
  have hb3 : (p0.envAt c.k g st.data).base 3 = c.ma := Env.base_eq (n := 768)
    ((base_get (X := px (fun _ ↦ false) c (itOf c) g p.tb p.bl [] σ st.data.dmem) hg (B := p0) (ws := [(145, 8)]) rfl (by decide)).trans rfl)
  have hma : ∀ {o v : Nat}, o + 8 ≤ 768 → WordAt st.data.dmem (c.ma + BitVec.ofNat 64 o) 8 v →
      WordAt st1.data.dmem (c.ma + BitVec.ofNat 64 o) 8 ((p0.envAt c.k g st.data).load 3 o 8).toNat := fun {o v} ho hw ↦ by
    have hw' := h.bas.held.core.maWord G.layout hs (fun _ hy ↦ absurd hy List.not_mem_nil) ho hw
    have e := eval_load (env := p0.envAt c.k g st.data) (r := 3) (off := o) (n := 8) (v := v) (by rw [hb3]; exact hw)
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Merge.wordAt8_lt hw)]
    exact hw'
  have w1 := hma (o := 736) (by decide) hMm.mem.used
  have w2 := hma (o := 8) (by decide) hMm.mem.pages.hdr.2
  have w3 := hma (o := 16) (by decide) hMm.mem.pages.len
  have k141 : gOf σp (p0.envAt c.k g st.data) 141 = cp := h141
  have k140 : gOf σp (p0.envAt c.k g st.data) 140 = pp := h140
  have k90 : gOf σp (p0.envAt c.k g st.data) 90 = g 90 := rfl
  have k157 : gOf σp (p0.envAt c.k g st.data) 157 = g 90 + BitVec.ofNat 64 28 := ProverX64V3Clmul.Trace.add_apply _ _
  have k146 : gOf σp (p0.envAt c.k g st.data) 146 = BitVec.ofNat 64 (grew p.y p.t) := vs
  have k150 : gOf σp (p0.envAt c.k g st.data) 150 = 0#64 := rfl
  have k152 : gOf σp (p0.envAt c.k g st.data) 152 = 0#64 := rfl
  have k156 : gOf σp (p0.envAt c.k g st.data) 156 = 0#64 := rfl
  replace w1 : WordAt st1.data.dmem (c.ma + 736#64) 8 (gOf σp (p0.envAt c.k g st.data) 153).toNat := w1
  replace w2 : WordAt st1.data.dmem (c.ma + 8#64) 8 (gOf σp (p0.envAt c.k g st.data) 154).toNat := w2
  replace w3 : WordAt st1.data.dmem (c.ma + 16#64) 8 (gOf σp (p0.envAt c.k g st.data) 155).toNat := w3
  clear hma hm hpc hs e158
  generalize gOf σp (p0.envAt c.k g st.data) = g1 at *
  have hM1 := h'.bas.mid
  have hT1 := hM1.tw
  have hI1 := hT1.one.it1
  have hcp : cp ≠ 0 := fun e ↦ by
    have := h.cap4
    rw [e] at this
    exact absurd this (by decide)
  rw [← k90] at hfb
  have hc := h'.bas.held.core.perm (own_pred (sd := [(pp, 8 * cp.toNat)]) hM1 hfb k141 k140 k150 hcp rfl)
  have hl : (p.X c).f1.length = grew p.y p.t := f1Of_len (c := c)
  have l2 : ((p.X c).at2 c).cursors.length = p.N := (curs_len c p.u).trans h2.size
  have l1 : ((p.X c).at1 c).cursors.length = p.N := curs_len c p.t
  exact .done _ (.inl ⟨σ, g1,
    { at2 := h'.bas.held.at2
      baseG := hg'
      itEq := rfl
      df := h'.bas.held.df
      sofar := hc.sofar
      apart := hc.apart
      site := hc.site
      pre := hc.pre G.pre G.layout
      model := hT1.predM hTT hn47 p.bl p.tb
      ghosts :=
        { pc := hI1.ghosts.pc
          stream := hI1.ghosts.mark
          n := hT1.one.n57
          nf0 := hI1.ghosts.nextFree
          fp1 := hI1.fp
          nf1 := hI1.nextFree
          len1 := hM1.g64
          flag := (hM1.f1.flag.resolve_left fun h' ↦ by exact Nat.not_lt.mpr h'.1 hgu).2.1
          f1Len := by rw [hl]; exact hM1.f1.len
          fp2 := hT1.fp2
          nf2 := hT1.nf2
          len2 := by rw [show (p.X c).u.2.1.streams.size = p.t.2.1.streams.size from h2.size]; exact hT1.cnt2
          lenD := by rw [show (p.X c).u.2.1.streams.size = p.N from h2.size]; exact h'.cnt
          capD := by rw [show (p.X c).u.2.1.streams.size = p.N from h2.size, k141]; exact h'.cap
          stride := by rw [k146, hl, BitVec.toNat_ofNat]; omega }
      data :=
        { curs := fun i hi ↦ by
            exact (congrArg (WordAt st1.data.dmem _ 8) (curs_get (c := c) (x := p.u) hi)).mpr (hM1.cur i (l2 ▸ hi))
          steps := fun i hi ↦ by
            have hi' : i < (List.zipWith (· - ·) ((p.X c).at2 c).cursors ((p.X c).at1 c).cursors).length := hi
            have hi2 := hi'
            rw [List.length_zipWith, l1, l2, Nat.min_self] at hi2
            rw [k140]
            have e : ((p.X c).pred c []).dcur[i] = stp c p.t p.u i := by
              show (List.zipWith (· - ·) ((p.X c).at2 c).cursors ((p.X c).at1 c).cursors)[i] = _
              rw [List.getElem_zipWith]
              exact congrArg₂ (· - ·) (curs_get (c := c) (x := p.u) (l2 ▸ hi2)) (curs_get (c := c) (x := p.t) (l1 ▸ hi2))
            exact (congrArg (WordAt st1.data.dmem _ 8) e).mpr (h'.fill i hi2)
          cells := fun i hi ↦ by
            rw [show (p.X c).f1[i] = p.t.1.cells (p.t.2.1.fp + i) from f1Of_get (c := c) (y := p.y) (t := p.t) hi]
            exact hM1.f1.data.2 i (hl ▸ hi) }
      oLt := by rw [hl]; exact hgr
      g156 := k156
      g157 := by rw [k157, k90]
      args := rfl
      aLen := k152
      aCap := Nat.zero_le _
      aEl := ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), fun _ hi ↦ absurd hi (Nat.not_lt_zero _), fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
      g153 := w1
      g154 := w2
      g155 := w3 }⟩)

/-- **After the cursors' steps** (642) to `predict`'s loop. -/
theorem dj_step (G : Lib c) (h : Sta c p dj p.N cp pp σ g st) (h141 : g 141 = cp) (h140 : g 140 = pp)
    (hn47 : ProverAsm.Model.Segments.streamLen p.y p.mark ≤ 2 ^ 47) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ σ' g', PredAt704 c (p.X c) 0 [] σ' g' st') ∨ Quit c p st') st := by
  obtain ⟨hS, ⟨hok, hcv⟩, -⟩ := end_edges
  have hM := h.bas.mid
  have hmk := hM.mkLt
  have hA : Sta c p (dj.withRet 5015) p.N cp pp σ g st :=
    { h with bas := ⟨hM, h.bas.held.ret 5015 hS⟩ }
  have h51 : g 51 = BitVec.ofNat 64 p.mark := hM.tw.one.it1.ghosts.mark
  refine At2.walkRetB G.placed h.bas.held.at2 hS wSd 5015 ⟨fun _ ↦ rfl, fun _ ↦ trivial, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · have := (le64 (E := (dj.withRet 5015).envAt c.k g st.data) (x := .var 132) (y := .var 51) (a := p.N) (b := p.mark) (by
      show (g 132).toNat = _
      rw [h.cnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hM.nLt]) (by
      show (g 51).toNat = _
      rw [h51, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hM.nLt; omega)]) hc.1).2 rfl
    omega
  have e145 : gOf σd ((dj.withRet 5015).envAt c.k g st.data) 145 = pp + BitVec.ofNat 64 (8 * p.mark) := by
    show BinOp.apply .add .W64 (g 140) (BinOp.apply .mul .W64 (g 51) (BitVec.ofNat 64 8)) = _
    rw [h140, h51, off_word]
  have hg' : BaseG c (itOf c) (gOf σd ((dj.withRet 5015).envAt c.k g st.data)) :=
    h.bas.held.baseG.of_gOf end_ghosts.2.2.1 fun _ ↦ rfl
  obtain ⟨h', -⟩ := hA.next G (ra := []) rfl hm (B := p0) (rest := [(145, 8)]) rfl rfl (fun i hi ↦ by
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      decide) (.inl (Nat.le_refl _)) hpc end_ghosts.2.2.1 end_ghosts.1 hok hcv (fun q hq ↦ by
      rw [List.mem_singleton] at hq
      subst hq
      dsimp only
      rw [e145]
      exact h.bas.held.core.win G.layout (N := 8 * cp.toNat) (by simp) (by decide) (by have := h.cap; omega)) fun q hq ↦ by
      have hq' : q ∈ [(Sym.bin .add .W64 (.var 140) (.bin .mul .W64 (.var 51) (.lit 8)), 13, (0 : Int))] := hq
      rw [List.mem_singleton] at hq'
      subst hq'
      dsimp only
      rw [base_13 hg' (A := p0) (r := []) rfl]
      exact (BitVec.add_zero _).symm
  exact p0_step G h' h141 h140 e145 hn47

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
