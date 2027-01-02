module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.DropPred
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Again
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.FrameOne
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.NoReady
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksZ

/-!
# `segments::run`'s serial part (x86-64): iteration 1's frame

`one_go`: from iteration 1's cursors (287) to the walk to iteration 2 (360, `One360`), with `frame1` in a block of its own
when the frame grew; or, the frame having grown by more than `LOW` cells, back to the loop's head.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (WalkState Stream)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (execDriver)
open ProverX64V3Clmul.Hints (GPowHdr inRange_off)
open ProverX64V3Clmul.Trace (eval_load)
open ProverX64V3Clmul.Execute.WalkMem (memBytes)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (FrLim)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred (PCore PHeld ev_hi32 base_13)
open ProverAsm.Model.Segments (prep Walk execInterp)
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

/-- How many cells the frame grew by to iteration 1. -/
abbrev grew (y t : WalkState GPow) : Nat := t.2.1.fp - y.2.1.fp

/-- **`frame1` and iteration 1's cursors**: `fb` is `frame1`'s block, none for no cells (the flag 101 then set). -/
structure F1Own [Host] (c : Ctx) (y t : WalkState GPow) (g : Nat → BitVec 64) (fb : List Region) (d : DataMem) :
    Prop where
  small : grew y t ≤ 65536
  len : g 102 = BitVec.ofNat 64 (grew y t)
  flag : (t.2.1.fp ≤ y.2.1.fp ∧ (g 101).toNat % 256 ≠ 0 ∧ fb = []) ∨
    (y.2.1.fp < t.2.1.fp ∧ (g 101).toNat % 256 = 0 ∧ fb = [(g 90, 32 * grew y t)])
  data : F1D c t t.2.1.streams.size (grew y t) g d

/-- **Before the walk to iteration 2** (360). -/
def One360 [Host] (c : Ctx) (s : WalkState GPow) (es' : List ProverAsm.Model.Trace.Emit) (st : MachineState) : Prop :=
  ∃ (y t : WalkState GPow) (mk : Nat) (e : BitVec 64 × Nat) (sm : Stream) (g : Nat → BitVec 64) (bl : List Region)
    (tb : Option GPowHdr) (σ : RtState) (fb : List Region), One c s y t mk e sm es' g ∧ g 65 ≠ 0#64 ∧
      PHeld c (itOf c) t (c.es0 ++ it1Es c s y mk es') bl (fb ++ [(g 65, 8 * t.2.1.streams.size)]) tb σ zc g st ∧
      F1Own c y t g fb st.data.dmem

/-- **Back at the loop's head** from `s`: the walk to the marked stream from `s` stopped at `y`, and the tests from
`y` went on without a dispatch. -/
def AtHead [Host] (c : Ctx) (s : WalkState GPow) (st : MachineState) : Prop :=
  ∃ (y s' : WalkState GPow) (es' : List ProverAsm.Model.Trace.Emit) (bl : List Region) (σ : RtState)
    (tb : Option GPowHdr), Walk (execInterp c.plan) .first s (.ok (true, y)) ∧
      prep (execDriver (T := GPow) c.plan) c.threads y (.exit (.cont s')) ∧ Head c s' es' bl σ tb st

/-! ## The edges -/

def σjz : List (Nat × Sym) := [(101, .lit 1), (90, .lit 8), (102, .lit 0)]
def σjf : List (Nat × Sym) := [(180, .var 65)]
def σjm : List (Nat × Sym) := [(89, lowS)]
def σmh : List (Nat × Sym) :=
  [(89, .un .trunc .W32 (.var 89)), (91, .load 3 736 8), (92, .load 3 8 8), (93, .load 3 16 8), (94, hi32 61),
    (95, .un .trunc .W32 (.var 89)), (96, .var 90), (100, .var 90), (189, f1End)]

def limJ : List (Nat × Nat × Nat) := [(0, 15, 16), (0, 32, 40), (0, 56, 64), (0, 264, 272)]
def limC : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 32, 40)]
def limH : List (Nat × Nat × Nat) := [(0, 56, 64), (0, 264, 272)]

/-- The ghosts from `frame1`'s allocation to its loop: the start's and the block. -/
def fmFx (j : Nat) : Bool := decide (j < 66 ∨ j = 90)

end

public section

theorem go_edges : (edgeOk2 σjz (a1j.withRet 315) zc 13 wZj.S0 (limJ ++ []) = true ∧
      ((a1j.withRet 315).dirty ++ limJ).all (covered σjz [] (a1j.withRet 315) zc) = true) ∧
    (edgeOk2 σjf (a1j.withRet 315) fr 13 wZj.S2 [] = true ∧
      ((a1j.withRet 315).dirty ++ []).all (covered σjf [] (a1j.withRet 315) fr) = true) ∧
    (callOk2 σjm [(.rax, 90)] [] (a1j.withRet 315) f1m 13 wZj.S1 limC [] [] = true ∧
      ((a1j.withRet 315).dirty ++ limC ++ []).all (covered σjm (exOf [(.rax, 90)] []) (a1j.withRet 315) f1m) = true) ∧
    (edgeOk2 σmh (f1m.withRet 5009) f1h 13 wZm.S1 (limH ++ []) = true ∧
      ((f1m.withRet 5009).dirty ++ limH).all (covered σmh [] (f1m.withRet 5009) f1h) = true) := by
  decide +kernel

theorem go_leaves : wZj.S1.reg .rsp = some (.ptr 0 0) ∧
    wZj.S1.reg .rdi = some (.bin .shl .W32 (.un .trunc .W32 lowS) (.lit 5)) ∧ stFree none a1j.S = true ∧
    stFree none f1m.S = true ∧ FrLim limJ ∧ FrLim limC ∧ FrLim limH := by
  decide +kernel

/-- `handle_error`'s alignment. -/
theorem go_stop : wZm.S0.reg .rdi = some (.lit 8) := by
  decide +kernel

/-! ## Values -/

section
variable [Host] {E : Env} {x : Sym} {a b L : Nat}

/-- The frame's growth, as the code computes it. -/
theorem lowS_val (h61 : (E.vars 61).toNat / 2 ^ 32 = a) (h47 : (E.vars 47).toNat / 2 ^ 32 = b) :
    lowS.eval E = BitVec.ofNat 64 (a - b) := by
  have ha : a < 2 ^ 32 := by have := (E.vars 61).isLt; omega
  have hb : b < 2 ^ 32 := by have := (E.vars 47).isLt; omega
  show (if CmpOp.apply .ult .W32 ((hi32 61).eval E) ((hi32 47).eval E) = true then BitVec.ofNat 64 0 else
    BinOp.apply .sub .W32 ((hi32 61).eval E) ((hi32 47).eval E)) = _
  rw [ev_hi32 h61, ev_hi32 h47]
  have hu : CmpOp.apply .ult .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true ↔ a < b := by
    simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_true_eq]
    omega
  by_cases h : a < b
  · rw [ite_eq_left (hu.2 h), Nat.sub_eq_zero_of_le (Nat.le_of_lt h)]
  · rw [ite_eq_right (mt hu.1 h)]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

/-- A sum in 32 bits that does not carry. -/
theorem sum32_val (hx : x.eval E = BitVec.ofNat 64 L) (h61 : (E.vars 61).toNat / 2 ^ 32 = a) (h : a + L < 2 ^ 32) :
    (Sym.un .trunc .W32 (.bin .add .W64 x (hi32 61))).eval E = BitVec.ofNat 64 (a + L) := by
  show UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (x.eval E) ((hi32 61).eval E)) = _
  rw [hx, ev_hi32 h61]
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `frame1`'s bytes. -/
theorem shl5_val (hx : x.eval E = BitVec.ofNat 64 L) (hL : L ≤ 65536) :
    ((Sym.bin .shl .W32 (.un .trunc .W32 x) (.lit 5)).eval E).toNat = 32 * L := by
  show (BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 (x.eval E)) (BitVec.ofNat 64 5)).toNat = _
  rw [hx]
  simp only [BinOp.apply, UnOp.apply, ext, low, Width.bits, shiftCount, shiftMask, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_shiftLeft]
  simp [Nat.shiftLeft_eq]
  omega

/-- A small number in 32 bits. -/
theorem trunc32_val {j : Nat} (hx : E.vars j = BitVec.ofNat 64 L) (hL : L < 2 ^ 32) :
    (Sym.un .trunc .W32 (.var j)).eval E = BitVec.ofNat 64 L := by
  show UnOp.apply .trunc .W32 (E.vars j) = _
  rw [hx]
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

end

variable [Host] {c : Ctx} {st : MachineState} {s : WalkState GPow} {es' : List ProverAsm.Model.Trace.Emit}

/-- `frame1`'s facts go with their ghosts and the bytes of the two blocks. -/
theorem F1Own.congr {y t : WalkState GPow} {g g' : Nat → BitVec 64} {fb : List Region} {d d' : DataMem}
    (h : F1Own c y t g fb d) (hg : ∀ j ∈ [65, 90, 101, 102], g' j = g j)
    (hd : ∀ q, InRegions (fb ++ [(g 65, 8 * t.2.1.streams.size)]) q → d'.get? q = d.get? q) : F1Own c y t g' fb d' := by
  have e65 := hg 65 (by simp)
  have e90 := hg 90 (by simp)
  have hF : F1D c t t.2.1.streams.size (grew y t) g d' :=
    ⟨h.data.1.keep fun q hq ↦ hd q ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hq⟩, fun i hi ↦ by
      rcases h.flag with ⟨h1, -, -⟩ | ⟨-, -, hfb⟩
      · exact absurd (Nat.lt_of_lt_of_eq hi (Nat.sub_eq_zero_of_le h1)) (Nat.not_lt_zero i)
      · refine ExecOnce.CellAt.same (h.data.2 i hi) fun k hk ↦ hd _ ?_
        have hw : 32 * i + k < 32 * grew y t := by generalize grew y t = L at hi ⊢; omega
        have hr : InRange (g 90) (32 * grew y t) (g 90 + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 k) := inRange_off hw
        exact ⟨(g 90, 32 * grew y t), by rw [hfb]; exact List.mem_append_left _ (List.mem_singleton_self _), hr⟩⟩
  exact ⟨h.small, (hg 102 (by simp)).trans h.len, by rw [hg 101 (by simp), e90]; exact h.flag, by
    unfold F1D at hF ⊢
    rw [e65, e90]
    exact hF⟩

/-- **From iteration 1's cursors** (287) to the walk to iteration 2, or to the loop's head. -/
theorem one_go (G : Lib c) (h : One287 c s es' st) :
    Eventually (step1 Host.exe) (fun st' ↦ One360 c s es' st' ∨ (AtHead c s st' ∧ NoReady c s) ∨ AllocAbort st') st := by
  obtain ⟨y, t, mk, e, sm, g, bl, tb, σ0, d0, hO, hg, hC, h65, h⟩ := h
  have hX : (px C1Fx c (itOf c) g tb bl [] σ0 d0).Ok := PCore.ok hC G hg (by decide)
  have hI := hO.it1
  have hpre0 := hC.pre G.pre G.layout
  have hfp : t.2.1.fp < 2 ^ 28 := hC.going.fp
  obtain ⟨-, -, -, hF⟩ := h.p
  have hlow := lowS_val (E := (a1j.withRet 315).envAt c.k g st.data) hI.fp hI.ghosts.fp
  have hfp1 : (hi32 61).eval ((a1j.withRet 315).envAt c.k g st.data) = BitVec.ofNat 64 t.2.1.fp :=
    ev_hi32 (E := (a1j.withRet 315).envAt c.k g st.data) hI.fp
  have hD : (execDriver (T := GPow) c.plan).mark ((execDriver (T := GPow) c.plan).pc y) = some mk := hI.mark
  have hgw : grew y t = t.2.1.fp - y.2.1.fp := rfl
  have hgr : grew y t < 2 ^ 28 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hfp
  have t1 := fun {b : Bool} (h : (SBool.or (.cmp .ult .W32 lowS (.lit 65536)) (.cmp .eq .W32 lowS (.lit 65536))).eval
      ((a1j.withRet 315).envAt c.k g st.data) = b) ↦
    le32 (E := (a1j.withRet 315).envAt c.k g st.data) hlow (b := 65536) rfl (by omega) (by decide) h
  have t2 := fun {b : Bool} (hs : grew y t ≤ 65536) (h : (SBool.or (.cmp .ult .W32 (.un .trunc .W32 (.bin .add .W64 lowS
      (hi32 61))) (hi32 61)) (.cmp .eq .W32 (.un .trunc .W32 (.bin .add .W64 lowS (hi32 61))) (hi32 61))).eval
      ((a1j.withRet 315).envAt c.k g st.data) = b) ↦
    le32 (E := (a1j.withRet 315).envAt c.k g st.data)
      (sum32_val (E := (a1j.withRet 315).envAt c.k g st.data) hlow hI.fp (by omega)) hfp1 (by omega) (by omega) h
  have h' : (px C1Fx c (itOf c) g tb bl [] σ0 d0).At (a1j.withRet 315) _ _ g st := At2.withRet h go_leaves.2.2.1 315
  refine At2.walkRetB G.placed h go_leaves.2.2.1 wZj 315 ⟨fun _ ↦ trivial, fun _ ↦ rfl, fun _ ↦ trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no cell
    have hs := (t1 hc.2.1).2 rfl
    have hz : grew y t = 0 := by have := (t2 hs hc.1).2 rfl; omega
    have hA := Px.next0 hX h' (ws0 := []) rfl (B := zc) rfl rfl rfl (bd := []) rfl
      (fun q hq ↦ absurd hq List.not_mem_nil) hm hpc (σs := σjz) (by decide) go_edges.1.1 go_edges.1.2
      go_leaves.2.2.2.2.1 (fun q hq ↦ .inl (by rwa [List.append_nil] at hq))
      (Q' := fun g' d ↦ F1Own c y t g' [] d) fun σ hS _ hso ↦ ⟨hs, by rw [hz]; rfl,
        .inl ⟨by omega, by show ((1#64 : BitVec 64)).toNat % 256 ≠ 0; decide, rfl⟩,
        hF.keep fun q hq ↦ h'.keep hX (ws0 := []) rfl (limW := []) go_leaves.2.2.2.2.1 hso
          ⟨_, List.mem_singleton_self _, hq⟩ fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil,
        fun i hi ↦ absurd hi (by omega)⟩
    obtain ⟨σ, hH⟩ := hA.held hC G hX (i' := 360) (ret' := 0) rfl
    refine .done _ (.inl ⟨y, t, mk, e, sm, _, bl, tb, σ, [], hO.congr fun j hj ↦ hA.p.1 j (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl), h65, ?_, hA.p.2.2.2⟩)
    rw [List.append_nil] at hH
    exact hH
  · -- `frame1`'s block
    have hs := (t1 hc.2.1).2 rfl
    have hz : 0 < grew y t := by have := mt (t2 hs hc.1).1 nofun; omega
    have hrdi : (reg st1.data .rdi).toNat = 32 * grew y t := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ go_leaves.2.1]
      exact shl5_val hlow hs
    refine (Px.alloc hX h' (ws0 := []) rfl (fun q hq ↦ absurd hq List.not_mem_nil) (B := f1m) rfl rfl (bd := []) rfl
      (fun q hq ↦ absurd hq List.not_mem_nil) hm go_leaves.1 hpc (σs := σjm) (j := 90) (by decide) rfl go_edges.2.2.1.1
      go_edges.2.2.1.2 go_leaves.2.2.2.2.2.1 (n := 32 * grew y t) (Z := fun _ ↦ True)
      (fun σ' hrt hdf' ↦ (G.malloc σ' st1.data ⟨hrt, by rw [hrdi]; omega, hdf'⟩).mono
        fun s' ⟨p1, p2, ⟨σ2, ha⟩, p3⟩ ↦ ⟨p1, p2, ⟨σ2, hrdi ▸ ha⟩, trivial, p3⟩)
      (Q' := fun nb g' d ↦ Got (g' 90) (32 * grew y t) nb ∧ g' 89 = BitVec.ofNat 64 (grew y t) ∧
        Fill (g' 65) (curs c t) t.2.1.streams.size d)
      fun σ' m2 nb hgot _ _ _ hk ej ↦ ⟨by rw [ej]; exact hgot,
        (gC_gok _ _ _ _ _ 89 (by decide)).trans hlow, ?_⟩).bindR fun st2 ⟨nb, h2⟩ ↦ ?_
    · rw [show gC σjm [(.rax, 90)] [] ((a1j.withRet 315).envAt c.k g st.data) m2 65 = g 65 from
        gC_gok _ _ _ _ _ 65 (by decide)]
      exact hF.keep fun q hq ↦ hk _ (List.mem_singleton_self _) q hq
    generalize gC σjm [(Reg64.rax, 90)] [] ((a1j.withRet 315).envAt c.k g st.data) st2.data = g2 at h2
    have hg2 : BaseG c (itOf c) g2 := h2.p.1.base hX
    have hO2 : One c s y t mk e sm es' g2 := hO.congr fun j hj ↦ h2.p.1 j (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    have e65 : g2 65 = g 65 := h2.p.1 65 rfl
    obtain ⟨hgot, h89, hF2⟩ := h2.p.2.2.2
    have hX2 : (px fmFx c (itOf c) g2 tb bl [] σ0 d0).Ok := PCore.ok hC G hg2 (by decide)
    have h2' : (px fmFx c (itOf c) g2 tb bl [] σ0 d0).At (f1m.withRet 5009) _ _ g2 st2 :=
      At2.withRet h2.re go_leaves.2.2.2.1 5009
    refine At2.walkRetB G.placed h2 go_leaves.2.2.2.1 wZm 5009 ⟨fun _ ↦ rfl, fun _ ↦ trivial, trivial⟩
      ⟨fun st3 ⟨hm3, hc3, hpc3⟩ ↦ .done _ (.inr (.inr (.of_raw hpc3.1 (by
        rw [show reg st3.data .rdi = _ from hm3.regs .rdi _ go_stop]
        exact show (BitVec.ofNat 64 8 : BitVec 64) ≠ 0 by decide)
        (hgot.elim (·.2.2) fun h ↦ absurd ((Merge.cond_nz (E := (f1m.withRet 5009).envAt c.k g2 st2.data) hc3.1).2 rfl) h.1)))), fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, trivial⟩
    have h90 : g2 90 ≠ 0#64 := fun h0 ↦ absurd ((Merge.cond_nz (E := (f1m.withRet 5009).envAt c.k g2 st2.data) hc3.1).1 h0)
      (by decide)
    obtain rfl : nb = [(g2 90, 32 * grew y t)] := hgot.elim (fun h ↦ absurd h.1 h90) (·.2)
    -- the `Mem`'s words
    obtain ⟨mh, hb, hM⟩ := hC.mem
    obtain ⟨σ2, hS2⟩ := h2'.p.2.2.1
    have hma : ∀ {o v : Nat}, o + 8 ≤ 768 → WordAt d0 (c.ma + BitVec.ofNat 64 o) 8 v →
        ((f1m.withRet 5009).envAt c.k g2 st2.data).load 3 o 8 = BitVec.ofNat 64 v := fun {o v} ho hw ↦ by
      have hb3 : ((f1m.withRet 5009).envAt c.k g2 st2.data).base 3 = c.ma := Env.base_eq (n := 768)
        ((base_get (X := px fmFx c (itOf c) g2 tb bl [] σ0 d0) hg2 (B := f1m.withRet 5009) (ws := []) rfl (by decide)).trans rfl)
      refine eval_load ?_
      rw [hb3]
      exact hw.of_agree fun i hi ↦ hS2.eq (hX2.sofar.obj_safe G.layout (r := (c.ma, memBytes))
        (List.mem_cons_of_mem _ List.mem_cons_self) (inRange_off (by show o + i < 768; omega)))
    have w91 := hma (o := 736) (by decide) hM.mem.used
    have w92 := hma (o := 8) (by decide) hM.mem.pages.hdr.2
    have w93 := hma (o := 16) (by decide) hM.mem.pages.len
    have hG3 : F1G t (grew y t) 0 (gOf σmh ((f1m.withRet 5009).envAt c.k g2 st2.data)) := by
      have e0 : g2 90 = g2 90 + BitVec.ofNat 64 (32 * 0) := (BitVec.add_zero _).symm
      refine ⟨?_, trunc32_val (E := (f1m.withRet 5009).envAt c.k g2 st2.data) h89 (by omega), e0, e0, ?_⟩
      · exact ev_hi32 (E := (f1m.withRet 5009).envAt c.k g2 st2.data) hO2.it1.fp
      · exact sum32_val (E := (f1m.withRet 5009).envAt c.k g2 st2.data) (x := .var 89) h89 hO2.it1.fp (by omega)
    have h3 := Px.next hX2 h2' (ws0 := []) rfl (B := f1h) (ws := [(100, 32)]) rfl (ro := []) rfl (by decide) (bd := []) rfl
      hm3 hpc3 (σs := σmh) (by decide) go_edges.2.2.2.1 go_edges.2.2.2.2 go_leaves.2.2.2.2.2.2
      (fun q hq ↦ .inl (by rwa [List.append_nil] at hq))
      (Q' := fun g' d ↦ F1G t (grew y t) 0 g' ∧ F1D c t t.2.1.streams.size 0 g' d) (fun σ hS _ ↦ by
        have W := live_win G.layout hS.sofar (List.mem_append_left _ List.mem_cons_self) (x := 0) (n := 32) (by decide)
          (by show 0 + 32 ≤ 32 * grew y t; omega)
        have hg' : BaseG c (itOf c) (gOf σmh ((f1m.withRet 5009).envAt c.k g2 st2.data)) :=
          (gSame_gOf (E := (f1m.withRet 5009).envAt c.k g2 st2.data) h2'.p.1 (fx := fmFx) (by decide) fun _ ↦ rfl).base hX2
        rw [BitVec.add_zero] at W
        refine ⟨Wins.one W.1 fun _ ↦ W.2, fun q hq ↦ ?_, fun q hq ↦ absurd hq List.not_mem_nil⟩
        obtain rfl := List.mem_singleton.mp hq
        rw [base_13 hg' (A := f1h) (r := []) rfl]
        exact (BitVec.add_zero _).symm)
      fun σ hS _ hso ↦ ⟨hG3, hF2.keep fun q hq ↦ h2'.keep hX2 (ws0 := []) rfl (limW := []) go_leaves.2.2.2.2.2.2 hso
        ⟨(g2 65, 8 * t.2.1.streams.size), by rw [e65]; exact List.mem_cons_of_mem _ List.mem_cons_self, hq⟩ fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil,
        fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
    have hg3 := h3.p.1.base hX2
    have k3 : ∀ j, fmFx j = true → gOf σmh ((f1m.withRet 5009).envAt c.k g2 st2.data) j = g2 j := h3.p.1
    have hX3 : (px f1Fx c (itOf c) (gOf σmh ((f1m.withRet 5009).envAt c.k g2 st2.data)) tb bl [] σ0 d0).Ok :=
      PCore.ok hC G hg3 (by decide)
    have hlt : ∀ {v : Nat} {a : BitVec 64}, WordAt d0 a 8 v → v < 2 ^ 64 := fun hw ↦ Merge.wordAt8_lt hw
    have hCx : F1Ctx (px f1Fx c (itOf c) (gOf σmh ((f1m.withRet 5009).envAt c.k g2 st2.data)) tb bl [] σ0 d0) t
        (grew y t) mh :=
      { fp := hO2.it1.fp
        lt := by omega
        len := trunc32_val (E := (f1m.withRet 5009).envAt c.k g2 st2.data) h89 (by omega)
        used := by
          show (((f1m.withRet 5009).envAt c.k g2 st2.data).load 3 736 8).toNat = _
          rw [w91, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt hM.mem.used)]
        pt := by
          show ((f1m.withRet 5009).envAt c.k g2 st2.data).load 3 8 8 = _
          rw [w92, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        pages := by
          show (((f1m.withRet 5009).envAt c.k g2 st2.data).load 3 16 8).toNat = _
          rw [w93, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt hM.mem.pages.len)]
        mem := hM
        blk := hb
        clean := hC.going.go.counts.2 }
    refine frame1_walk hX3 hCx (N := t.2.1.streams.size) (fun g4 st4 h4 ↦ .done _ (.inl ?_)) (grew y t - 1) 0 _ st3
      (by omega) (by
        have h3' := h3.re (fx' := f1Fx)
        rw [← e65] at h3'
        exact h3')
    obtain ⟨σ4, hH⟩ := h4.held hC G hX3 (i' := 360) (ret' := 0) rfl
    have k4 : ∀ j, f1Fx j = true → g4 j = gOf σmh ((f1m.withRet 5009).envAt c.k g2 st2.data) j := h4.p.1
    have f90 : g4 90 = g2 90 := (k4 90 rfl).trans (k3 90 rfl)
    have f65 : g4 65 = g 65 := ((k4 65 rfl).trans (k3 65 rfl)).trans e65
    obtain ⟨⟨z1, z2⟩, z3⟩ := h4.p.2.2.2
    refine ⟨y, t, mk, e, sm, g4, bl, tb, σ4, [(g4 90, 32 * grew y t)], hO2.congr fun j hj ↦ ?_, f65 ▸ h65, ?_,
      ⟨hs, z2, .inr ⟨by omega, z1, rfl⟩, z3⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact (k4 _ rfl).trans (k3 _ rfl)
    · rw [List.append_nil] at hH
      rw [k4 90 rfl, k4 65 rfl]
      exact hH
  · -- the frame grew too much
    have hs := mt (t1 hc.1).1 nofun
    have hp : prep (execDriver c.plan) c.threads y (.exit (.cont t)) :=
      (prep_eq (execDriver c.plan) c.threads hD _).mpr (walkThen_ok hI.walk2 (kAt1_cont (by
        show ProverAsm.Model.Segments.low < t.2.1.fp - y.2.1.fp
        exact Nat.lt_of_not_le hs)))
    have hA := Px.next0 hX h' (ws0 := []) rfl (B := fr) rfl rfl rfl (bd := []) rfl
      (fun q hq ↦ absurd hq List.not_mem_nil) hm hpc (σs := σjf) (by decide) (limF := []) go_edges.2.1.1 go_edges.2.1.2
      (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) (Q' := fun _ _ ↦ True)
      fun _ _ _ _ ↦ trivial
    obtain ⟨σ, hH⟩ := hA.held hC G hX (i' := 1591) (ret' := 0) rfl
    obtain ⟨σ1, hS1⟩ := h.p.2.2.1
    rw [List.append_nil] at hH
    refine (free_head G.placed G.pre G.layout G.free (b := (g 65, 8 * t.2.1.streams.size))
      (base_of_at2 hH.at2 (C := fr) rfl G.layout hH.df hH.core.sofar) (hH.at2.m.regs .r12 (.var 180) (by decide))
      (hH.core.pre G.pre G.layout) ⟨_, sc_headSlots hH.at2 (C := fr) rfl hH.baseG⟩
      (fun hm ↦ hS1.new _ (List.mem_singleton_self _) (hC.sofar.live_of_lv (List.mem_append_left _ hm))) hH.core.site
      (cont_of_prep c hO.cont hI.walk1 hp) (hO.rows.contE hI.walk1 hp)).mono fun st' ⟨σ', h'⟩ ↦
        .inr (.inl ⟨⟨_, _, _, _, _, _, hI.walk1, hp, h'⟩, .grown hI.walk1 hI.mark hI.walk2 (Nat.lt_of_not_le hs)⟩)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
