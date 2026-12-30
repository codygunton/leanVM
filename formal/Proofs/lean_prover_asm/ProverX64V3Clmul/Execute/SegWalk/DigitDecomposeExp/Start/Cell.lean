module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Start.Own
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.Arith
public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Obs.Cell
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `DigitDecomposeExp` handler (x86-64): the start cell's observe

As `Obs.Cell`, over the second observe's piece (`X2`) and the machine `b` it observes: from the
slot's cell the cell's state decides (`GetKit`, over `b`); `obs_done`: from the own test, the
observe done at `obs` (`ObsKit.obs_run`), or a stop entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Start

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH wordAt_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF PCb AtP LPre lookup_none flag_eval
  cell_regions)
open ProverX64V3Clmul.Execute.SegWalk.GetKit (slAt ODAt OEAt OGAt OVAt keep_leaf abandon_leaf
  event_leaf room_leaf grow_leaf evSlot_leaf push_leaf so_keep so_abandon evNext_of)
open ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Obs (DHint fr σW dirtyRs)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (load_word)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (st0_eval st1_eval st1b_eval)
open ProverAsm.Model.Segments (inRange)
open ProverAsm.Model.Execute (CellState)
open LeanVM.Prover

public section

theorem cell_dirty : ∀ x ∈ cell.dirty, x ∈ dirtyRs ∨ (x.1 = 2 ∧ x.2.2 ≤ 32) := by decide +kernel

theorem cellO_dirty : ∀ x ∈ cellO.dirty, x ∈ dirtyRs ∨ (x.1 = 2 ∧ x.2.2 ≤ 32) := by
  decide +kernel

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {y : DHint} {t n : Nat} {b : SegMem GPow}



/-- **The state byte** at a cut over the slot's cell. -/
theorem state_load {C : Cut2} (hrs : C.rs = PutKit.rs ++ [(22, 32)])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH C (PCb (X2 c y t n) fr b) g st) :
    (Sym.load 2 28 1).eval (C.envAt k g st.data) =
      BitVec.ofNat 64 (stateCode (slAt b (X2 c y t n)).1.state) := by
  obtain ⟨hg, -, -, -, -, -, hcell, -, -⟩ := hA.p
  have hb2 : (C.envAt k g st.data).base 2 = g 22 :=
    Env.base_eq (by rw [PutKit.regions_eq (k := k) (B := C) hrs hg]; rfl)
  exact load_word hb2 hcell.state

/-- **From the first own range's cell**: linked, given up; else kept. -/
theorem cellO_next (hp : On ρ k c) (H : LPre (X2 c y t n) fr []) (hbo : b.seg.own = c.s.seg.own)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH cellO (PC c y t n b cellO) g st) :
    Eventually ρ.tr (AtP k (X2 c y t n) obs (ODAt b (X2 c y t n) fr))
      st := by
  have hA' := PutKit.at2_withP (P' := PCb (X2 c y t n) fr b) hA hA.p.1
  have hown : b.own t = true := by rw [own_eq hbo]; exact hA.p.2 rfl
  have hx := state_load (C := cellO) rfl hA'
  refine hp.walk hA (run_cut hp hA.p) wCellO ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩ <;>
    intro st' ⟨hm, hcd, hpc⟩ <;>
    simp only [CondsOk, AllOf, st1b_eval hx, decide_eq_true_eq, decide_eq_false_iff_not,
      and_true] at hcd
  · obtain ⟨hok, hcov, hw⟩ := ok_cellOAb
    exact .done _ (abandon_leaf H (A := cellO) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cellO_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_abandon hcd (.inl hown)) Obs.σW_none ⟨rfl, rfl, rfl⟩ hok hcov
      (fun _ h ↦ by cases h) hw hm hpc hbo)
  · have hk : (slAt b (X2 c y t n)).1.state = .written ∨
        ((slAt b (X2 c y t n)).1.state = .unwritten ∧ b.own t = true) := by
      cases h : (slAt b (X2 c y t n)).1.state
      · exact .inr ⟨rfl, hown⟩
      · exact absurd h hcd
      · exact .inl rfl
    exact .done _ (keep_leaf H (A := cellO) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cellO_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_keep hk) Obs.σW_none ⟨rfl, rfl, rfl⟩ ok_cellOKeep.1 ok_cellOKeep.2
      (fun _ h ↦ by cases h) hm hpc hbo)

/-- **From the slot's cell**: kept, given up, or an event `Unwritten(t)` (`ev`). -/
theorem cell_next (hp : On ρ k c) (HL : LPre (X2 c y t n) fr []) (hbo : b.seg.own = c.s.seg.own)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH cell (PC c y t n b cell) g st) :
    Eventually ρ.tr (fun st' ↦
      AtP k (X2 c y t n) obs (ODAt b (X2 c y t n) fr) st' ∨
      AtP k (X2 c y t n) ev (OEAt b (X2 c y t n) fr) st') st := by
  have hA' := PutKit.at2_withP (P' := PCb (X2 c y t n) fr b) hA hA.p.1
  obtain ⟨hg, -, σ2, h2, tb2, hs, -, -, hflag⟩ := hA'.p
  have hx := state_load (C := cell) rfl hA'
  have hb1 : (cell.envAt k g st.data).base 1 = c.sa :=
    Env.base_eq (by rw [PutKit.regions_eq (k := k) (B := cell) (rest := [(22, 32)]) rfl hg]; rfl)
  have hnx : (b.slot (X2 c y t n).t).2.seg.next = b.seg.next :=
    ObsKit.sl_next (X := (X2 c y t n)) (b := b)
  have hS := hs.held.full.seg.next
  rw [hnx] at hS
  have hc : (X2 c y t n).t < 2 ^ 28 := HL.tlt
  have ht : (X2 c y t n).t = t := rfl
  have hn1 := wordAt_lt hS.1
  have hn2 := wordAt_lt hS.2
  have eN1 := ObsKit.belowL_eval (env := cell.envAt k g st.data) (L := .load 1 240 4) hg.t
    (load_word hb1 hS.1) (by omega) (by simpa using hn1)
  have eN2 := ObsKit.atLeastL_eval (env := cell.envAt k g st.data) (L := .load 1 244 4) hg.t
    (load_word hb1 hS.2) (by omega) (by simpa using hn2)
  have hown := flag_eval (env := cell.envAt k g st.data) hflag
  have hbown : b.own = c.s.own := own_eq hbo
  have cv : ∀ {v : Bool}, c.s.own t = v → b.own t = v := fun h ↦ by rw [hbown]; exact h
  refine hp.walk hA (run_cut hp hA.p) wCell ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> intro st' ⟨hm, hcd, hpc⟩ <;>
    simp only [CondsOk, AllOf, st0_eval hx, st1_eval hx, hown, eN1, eN2, Bool.not_eq_true',
      Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, and_true] at hcd
  · -- unwritten, own: kept
    exact .done _ (.inl (keep_leaf HL (A := cell) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_keep (.inr ⟨hcd.2, cv hcd.1⟩)) Obs.σW_none ⟨rfl, rfl, rfl⟩
      ok_cellKeep.1 ok_cellKeep.2.2 (fun _ h ↦ by cases h) hm hpc hbo))
  · -- unwritten, not own: an event
    exact .done _ (.inr (event_leaf HL (A := cell) (B := ev) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (evNext_of (cv hcd.1) (.inl hcd.2)) Obs.σW_none ⟨rfl, rfl, rfl⟩
      ok_cellEv.1 ok_cellEv.2.2.2 (fun _ h ↦ by cases h) hm hpc hbo))
  · -- written: kept
    have hw : (slAt b (X2 c y t n)).1.state = .written := by
      cases h : (slAt b (X2 c y t n)).1.state <;> simp_all
    exact .done _ (.inl (keep_leaf HL (A := cell) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_keep (.inl hw)) Obs.σW_none ⟨rfl, rfl, rfl⟩ ok_cellKeep.2.1
      ok_cellKeep.2.2 (fun _ h ↦ by cases h) hm hpc hbo))
  · -- linked, own: given up
    obtain ⟨hok, -, hcov, hw, -⟩ := ok_cellAb
    exact .done _ (.inl (abandon_leaf HL (A := cell) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_abandon hcd.2.1 (.inl (cv hcd.1))) Obs.σW_none ⟨rfl, rfl, rfl⟩ hok
      hcov (fun _ h ↦ by cases h) hw hm hpc hbo))
  · -- linked, not own, below the next segment's first frame: an event
    have hr : inRange b.seg.next t = false :=
      Bool.eq_false_iff.2 fun h ↦ by simp [inRange] at h; omega
    exact .done _ (.inr (event_leaf HL (A := cell) (B := ev) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (evNext_of (cv hcd.2.1) (.inr ⟨hcd.2.2.1, hr⟩)) Obs.σW_none ⟨rfl, rfl, rfl⟩
      ok_cellEv.2.1 ok_cellEv.2.2.2 (fun _ h ↦ by cases h) hm hpc hbo))
  · -- linked, not own, at or past its end: an event
    have hr : inRange b.seg.next t = false :=
      Bool.eq_false_iff.2 fun h ↦ by simp [inRange] at h; omega
    exact .done _ (.inr (event_leaf HL (A := cell) (B := ev) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (evNext_of (cv hcd.2.2.1) (.inr ⟨hcd.2.2.2.1, hr⟩)) Obs.σW_none
      ⟨rfl, rfl, rfl⟩ ok_cellEv.2.2.1 ok_cellEv.2.2.2 (fun _ h ↦ by cases h) hm hpc hbo))
  · -- linked, not own, in the next segment's first frame: given up
    obtain ⟨-, hok, hcov, -, hw⟩ := ok_cellAb
    have hr : inRange b.seg.next t = true := by
      simp [inRange]; omega
    exact .done _ (.inl (abandon_leaf HL (A := cell) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_abandon hcd.2.2.2.1 (.inr ⟨cv hcd.2.2.1, hr⟩)) Obs.σW_none
      ⟨rfl, rfl, rfl⟩ hok hcov (fun _ h ↦ by cases h) hw hm hpc hbo))

/-- **The event's `Vec`**: room, or `grow_one<Event>`, at `evR`. -/
theorem ev_next (hp : On ρ k c) (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 c.rt c.S)
    (H : LPre (X2 c y t n) fr []) (hbo : b.seg.own = c.s.seg.own) (hrb : Room ρ b 1 1) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH ev (OEAt b (X2 c y t n) fr) g st) :
    Eventually ρ.tr (fun st' ↦
      AtP k (X2 c y t n) evR (OGAt b (X2 c y t n) fr) st' ∨ ρ.Stp st') st := by
  refine hp.walk hA (run_cut hp hA.p) wEv ⟨trivial, rfl, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · obtain ⟨hm, hcd, hpc⟩ := hl
    have hroom : CmpOp.apply .eq .W64 ((Sym.load 1 16 8).eval (ev.envAt k g st.data))
        ((Sym.load 1 0 8).eval (ev.envAt k g st.data)) = false := by
      have := hcd.1
      revert this
      show (!(CmpOp.apply .eq .W64 _ _)) = true → _
      cases CmpOp.apply .eq .W64 _ _ <;> simp
    exact .done _ (.inl (room_leaf H (A := ev) (B := evR) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl hA
      rfl ok_evRoom.1 ok_evRoom.2 hm hroom hpc hbo))
  · obtain ⟨hm, hcd, hpc⟩ := hl
    obtain ⟨hok, hlim, hcov, hrsp, hrdi⟩ := ok_evGrow
    exact grow_leaf hp.full hp.hin hG H (A := ev) (B := evR) ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl hA rfl hok
      hlim hcov hrsp hrdi hm (PutKit.full_of hcd.1) hpc hbo (.inr hrb)

/-- **The event's slot**, at `evS`. -/
theorem evR_next (hp : On ρ k c) (H : LPre (X2 c y t n) fr []) (hbo : b.seg.own = c.s.seg.own)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH evR (OGAt b (X2 c y t n) fr) g st) :
    Eventually ρ.tr (AtP k (X2 c y t n) evS (OVAt b (X2 c y t n) fr))
      st :=
  hp.walk hA (run_cut hp hA.p) wEvR ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (evSlot_leaf H (A := evR) (B := evS) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA rfl rfl
      ok_evSlot.1 ok_evSlot.2 hl.1 hl.2.2 hbo), trivial⟩

/-- **`Unwritten(t)` pushed**: the observe done at `obs`. -/
theorem evS_next (hp : On ρ k c) (H : LPre (X2 c y t n) fr []) (hbo : b.seg.own = c.s.seg.own)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH evS (OVAt b (X2 c y t n) fr) g st) :
    Eventually ρ.tr (AtP k (X2 c y t n) obs (ODAt b (X2 c y t n) fr))
      st := by
  obtain ⟨hok, hcov, p0, p1, p2⟩ := ok_evPush
  exact hp.walk hA (run_cut hp hA.p) wEvS ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (push_leaf H (A := evS) ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl hA hok hcov p0 p1 p2 hl.1
      hl.2.2 hbo), trivial⟩

/-- **The observe**: from the own test, the observe done at `obs`, or a stop entry. -/
theorem obs_done (hp : On ρ k c) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 c.rt c.S)
    (HL : LPre (X2 c y t n) fr []) (hbr : SegMem.SameRanges c.s b) (hrb : Room ρ b 1 1) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH own1 (PF (X2 c y t n) fr b fun _ ↦ True) g st) :
    Eventually ρ.tr (fun st' ↦
      AtP k (X2 c y t n) obs (ODAt b (X2 c y t n) fr) st' ∨ ρ.Stp st') st :=
  ObsKit.obs_run (own_run hp hO HL hbr hA)
    (fun C hC _ ⟨_, h⟩ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl
      · exact (cellO_next hp HL hbr.1 h).monoR fun _ h ↦ .inl h
      · exact cell_next hp HL hbr.1 h)
    (fun _ ⟨_, h⟩ ↦ ev_next hp hG HL hbr.1 hrb h) (fun _ ⟨_, h⟩ ↦ evR_next hp HL hbr.1 h)
    (fun _ ⟨_, h⟩ ↦ evS_next hp HL hbr.1 h)

end

#guard_axioms obs_done

end ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Start
