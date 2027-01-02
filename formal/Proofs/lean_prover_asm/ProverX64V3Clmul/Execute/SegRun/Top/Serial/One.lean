module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A1
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.CopyOne
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PassRows
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Start
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksA

/-!
# `segments::run`'s serial part (x86-64): iteration 1's cursors

`One287`: at 287 the block of ghost 65 holds iteration 1's cursors. `iter1_curs`: from iteration 1 (`Iter1`, 126) there,
or the run stops.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.Execute (WalkState Stream)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (execDriver Start)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred (PCore)
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

/-- A state's cursors, by the stream's number. -/
def curs [Host] (c : Ctx) (t : WalkState GPow) (i : Nat) : Nat :=
  (((execDriver (T := GPow) c.plan).startOf t).cursors).getD i 0

/-- **The model's facts from iteration 1 on**: the pass so far, its rows, and the stream's length as the code keeps it
(57). -/
structure One [Host] (c : Ctx) (s y t : WalkState GPow) (mk : Nat) (e : BitVec 64 × Nat) (sm : Stream)
    (es' : List ProverAsm.Model.Trace.Emit) (g : Nat → BitVec 64) : Prop where
  cont : Cont c s
  rows : PassRows c s y t (it1Es c s y mk es')
  it1 : It1 c s y t mk e sm g
  len : g 57 = if e.1 = 0#64 then 0#64 else BitVec.ofNat 64 e.2

/-- **After iteration 1's cursors** (287). -/
def One287 [Host] (c : Ctx) (s : WalkState GPow) (es' : List ProverAsm.Model.Trace.Emit) (st : MachineState) : Prop :=
  ∃ (y t : WalkState GPow) (mk : Nat) (e : BitVec 64 × Nat) (sm : Stream) (g : Nat → BitVec 64) (bl : List Region)
    (tb : Option GPowHdr) (σ0 : RtState) (d0 : DataMem), One c s y t mk e sm es' g ∧ BaseG c (itOf c) g ∧
      PCore c t (c.es0 ++ it1Es c s y mk es') bl [] tb σ0 d0 ∧ g 65 ≠ 0#64 ∧
      (px C1Fx c (itOf c) g tb bl [] σ0 d0).At a1j [(g 65, 8 * t.2.1.streams.size)]
        (fun g d ↦ Fill (g 65) (curs c t) t.2.1.streams.size d) g st

end

public section

variable [Host] {c : Ctx} {st : MachineState} {s : WalkState GPow} {es' : List ProverAsm.Model.Trace.Emit}

/-- The facts of the model stay where their ghosts do. -/
theorem One.congr {y t : WalkState GPow} {mk : Nat} {e : BitVec 64 × Nat} {sm : Stream}
    {es' : List ProverAsm.Model.Trace.Emit} {g g' : Nat → BitVec 64} (h : One c s y t mk e sm es' g)
    (hg : ∀ j ∈ [47, 51, 55, 56, 57, 58, 61, 62, 64], g' j = g j) : One c s y t mk e sm es' g' where
  cont := h.cont
  rows := h.rows
  it1 := h.it1.congr fun j hj ↦ hg j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
    tauto)
  len := by rw [hg 57 (by decide)]; exact h.len

/-- **The streams in the objects' blocks**, and their cursors. -/
theorem streams_block {d : DataMem} {σ : RtState} {t : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {bl : List Region} {tb : Option GPowHdr}
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads t es bl tb (c.virt d)) (h0 : 0 < t.2.1.streams.size) :
    ∃ hs : VecHdr, WordAt d (c.ra + BitVec.ofNat 64 8) 8 hs.ptr.toNat ∧ t.2.1.streams.size ≤ hs.cap.toNat ∧
      (hs.ptr, 40 * hs.cap.toNat) ∈ bl ∧
      ∀ i < t.2.1.streams.size, WordAt d (hs.ptr + BitVec.ofNat 64 (40 * i + 32)) 8 (curs c t i) := by
  obtain ⟨_, hs, _, _, _, _, _, -, hR, -, -, -, -, -, rfl, -⟩ := h.objs
  have hle : t.2.1.streams.size ≤ hs.cap.toNat := hR.streams.2.2.2
  have hc : hs.cap ≠ 0 := fun h ↦ by
    have h1 : t.2.1.streams.size ≤ 0 := by rw [h] at hle; exact hle
    omega
  refine ⟨hs, hR.streams.2.1, hle, ?_, fun i hi ↦ ?_⟩
  · have hm : (hs.ptr, 40 * hs.cap.toNat) ∈ hs.block 40 := by
      rw [Pred.block_one hc]
      exact List.mem_singleton_self _
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm)))
  · have hn := (hR.stream i hi).next
    have e : curs c t i = t.2.1.streams[i].next := by
      show (ProverAsm.Model.Execute.interpCursors t).getD i 0 = _
      rw [List.getD_eq_getElem?_getD, ProverAsm.Model.Segments.interpCursors_getElem?, Array.getElem?_eq_getElem hi]
      rfl
    rw [e]
    have e2 : hs.ptr + BitVec.ofNat 64 (40 * i) + 32#64 = hs.ptr + BitVec.ofNat 64 (40 * i + 32) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    rwa [e2] at hn

/-- **Iteration 1's cursors** (126 to 287). -/
theorem iter1_curs (G : Lib c) (hcont : Cont c s) (hE : ContE c s es') (hcl : s.1.Clean) (h : Iter1 c (itOf c) s es' st) :
    Eventually (step1 Host.exe) (fun st' ↦ One287 c s es' st' ∨ AllocAbort st') st := by
  obtain ⟨y, t, mk, e, sm, g, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, σ, bl, tb, hA⟩ := h
  have hI : It1 c s y t mk e sm g := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  obtain ⟨hg, hdf, hso, hP, hpre⟩ := hA.p
  rw [List.append_assoc c.es0, List.append_assoc c.es0] at hpre
  have hC : PCore c t (c.es0 ++ it1Es c s y mk es') bl [] tb σ st.data.dmem :=
    ⟨by rw [List.append_nil]; exact hso, by
      rw [List.append_nil]
      exact (LoopEntry.disjoint_append_iff.mp hpre.disj).2.1, by rw [List.append_nil]; exact hP, going_of_pre hpre⟩
  obtain ⟨hs, w8, hle, hsb, hcu⟩ := streams_block hpre h12
  have hwR : w2n.regions g = baseRegions c := by
    have h : w2n.regions g = _ := hg.regions _ _ _ [] _ _ _ _ _ _ _ _
    exact h.trans (List.append_nil _)
  have h4' : (w2n.envAt c.k g st.data).base 4 = c.ra :=
    Env.base_eq (n := 288) (by show (w2n.regions g)[4]? = _; rw [hwR]; rfl)
  have h63 : g 63 = hs.ptr := BitVec.eq_of_toNat_eq
    ((run_ghost (j := 63) (o := 8) hA h4' (List.mem_append_right _ (by simp))).2.symm.trans w8.2)
  obtain ⟨hw, hrsp, hdi, hok, hcv⟩ := w2n_leaf
  refine At2.walkB G.placed hA wW2n ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have hrdi : (reg st1.data .rdi).toNat = 8 * t.2.1.streams.size := by
    have e1 : reg st1.data .rdi = BinOp.apply .mul .W64 (g 64) (BitVec.ofNat 64 8) := hm1.regs .rdi _ hdi
    rw [e1]
    exact mul8_toNat h11 hpre.streams_le
  -- the block
  have hX0 := PCore.ok (fx := fun j ↦ decide (j < 65) && decide (j ≠ 57)) hC G hg (by decide)
  refine (Px.alloc hX0 (hC.at0 (it := itOf c) (Q := fun _ _ ↦ True) hA hdf trivial) (ws0 := []) rfl
    (fun q hq ↦ absurd hq List.not_mem_nil) (B := a1m) rfl rfl (bd := []) rfl (fun q hq ↦ absurd hq List.not_mem_nil)
    hm1 hrsp hpc1 (σs := [(57, lenSym)]) (j := 65) rfl rfl hok hcv limM_fr (n := 8 * t.2.1.streams.size)
    (Z := fun _ ↦ True) (fun σ' hrt hdf' ↦ (G.malloc σ' st1.data ⟨hrt, by rw [hrdi]; omega, hdf'⟩).mono
      fun s' ⟨p1, p2, ⟨σ2, ha⟩, p3⟩ ↦ ⟨p1, p2, ⟨σ2, hrdi ▸ ha⟩, trivial, p3⟩)
    (Q' := fun nb g' _ ↦ Got (g' 65) (8 * t.2.1.streams.size) nb ∧
      g' 57 = if e.1 = 0#64 then 0#64 else BitVec.ofNat 64 e.2)
    fun σ' m2 nb hgot _ _ _ _ ej ↦ ⟨by rw [ej]; exact hgot, ?_⟩).bindR fun st2 ⟨nb, h2'⟩ ↦ ?_
  · refine (gC_gok _ _ _ _ _ 57 (by decide)).trans ?_
    have e55 : (w2n.envAt c.k g st.data).vars 55 = e.1 := h7.ents
    have e56 : (w2n.envAt c.k g st.data).vars 56 = BitVec.ofNat 64 e.2 := h7.len
    show lenSym.eval _ = _
    simp only [lenSym, Sym.eval, SBool.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq,
      e55, e56]
    by_cases he : e.1 = 0#64 <;> simp [he]
  -- the copy
  generalize gC [(57, lenSym)] [(Reg64.rax, 65)] [] (w2n.envAt c.k g st.data) st2.data = g2 at h2'
  obtain ⟨hgot, h57⟩ := h2'.p.2.2.2
  have hk : ∀ j, (decide (j < 65) && decide (j ≠ 57)) = true → g2 j = g j := h2'.p.1
  have hg2 : BaseG c (itOf c) g2 := h2'.p.1.base hX0
  have hX : (px C1Fx c (itOf c) g2 tb bl [] σ st.data.dmem).Ok := PCore.ok hC G hg2 (by decide)
  have hO : One c s y t mk e sm es' g2 :=
    ⟨hcont, (PassRows.first hE hcl h1).next (ProverAsm.Model.Segments.walk_clean h1 hcl) h8, hI.congr fun j hj ↦ hk j (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl), h57⟩
  have hN : g2 64 = BitVec.ofNat 64 t.2.1.streams.size := by
    rw [hk 64 rfl, ← h11, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hnb : g2 65 ≠ 0#64 → nb ++ [] = [(g2 65, 8 * t.2.1.streams.size)] := fun h0 ↦ by
    rw [List.append_nil]
    exact hgot.elim (fun h ↦ absurd h.1 h0) (·.2)
  refine Cps.copy_walk (N := t.2.1.streams.size) (sp := hs.ptr) (v := curs c t) C1_ok hX
    ⟨(hk 63 rfl).trans h63, hN, rfl⟩ (fun _ h' ↦ .inr h') (fun h0 ↦ hgot.elim (·.2.2) fun h ↦ absurd h0 h.1)
    (fun h0 ↦ ⟨h12, ⟨hs.cap.toNat, hle, List.mem_append_left _ hsb⟩, hcu, by
      rw [hnb h0]
      exact List.mem_singleton_self _⟩) h2'.re fun h0 g3 st3 h3 ↦ .done _ (.inl ?_)
  have hk3 : ∀ j, C1Fx j = true → g3 j = g2 j := h3.p.1
  have e65 : g3 65 = g2 65 := hk3 65 rfl
  refine ⟨y, t, mk, e, sm, g3, bl, tb, σ, _, hO.congr fun j hj ↦ hk3 j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl), h3.p.1.base hX, hC, e65 ▸ h0, ?_⟩
  rw [e65, ← hnb h0]
  exact (h3.imp fun _ h ↦ by
    show Fill (g3 65) _ _ _
    rw [e65]
    exact h.1).re

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
