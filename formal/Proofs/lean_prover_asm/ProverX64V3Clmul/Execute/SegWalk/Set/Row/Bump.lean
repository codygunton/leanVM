module

public import ProverX64V3Clmul.Execute.SegWalk.Set.Row.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Set.Mid
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Cert
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Stop
import Mathlib.Tactic.IntervalCases
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Cuts

/-!
# `walk::<Segment>`'s `Set` handler (x86-64), `row`: `bump(c)`

`RowKit.Bump`'s edges on `Set`'s cuts:

- `rc`, `bpre_of`: the piece's context and `bump`'s precondition from `RowPre`;
- `entry_at`: the entry (directive 5390) is at the cut `entry`;
- `to_tag`: from the entry, `bump(c)` (an own cell through its page, any other through
  `Segment::over` and the pending count) to the drain's start `tagCut` (5581), or a stop entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Set.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC PageIdx CellOff rs0)
open ProverX64V3Clmul.Execute.SegWalk.RowKit.RC (gE gE_gh gE_fixed base_gh regions_gh got_facts
  out_frame out_seg env_gh loads stop_at)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (SegLoads low32_ofNat shr16 page_eval add1_64)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (known_of_wordAt toNat_ofNat_of_wordAt)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (trunc32)

public section

/-! ## The code's values -/

theorem own_iff {T : Type} (s : SegMem T) (c : Nat) :
    s.own c = true ↔ (s.seg.own.1.1 ≤ c ∧ c < s.seg.own.1.2) ∨
      (s.seg.own.2.1 ≤ c ∧ c < s.seg.own.2.2) := by
  simp [SegMem.own, ProverAsm.Model.Segments.inRange, Nat.ble_eq, Nat.blt_eq]

theorem pageIdx_ok [Kraken.Labels] : PageIdx pageIdx := fun env c hc h30 ↦ by
  simp only [pageIdx, acS, Sym.eval, h30, trunc32 hc]
  exact shr16 hc

theorem cellOff_ok [Kraken.Labels] : CellOff cellOffS := fun env c h30 ↦ by
  have e : (Sym.un (.zext .W16) .W32 acS).eval env = BitVec.ofNat 64 (c % 65536) := by
    simp only [acS, Sym.eval, h30]
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, ext, Sym.low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [cellOffS, Sym.eval, e]
  apply BitVec.eq_of_toNat_eq
  have hm : c % 65536 < 65536 := Nat.mod_lt _ (by decide)
  simp only [Sym.eval, BinOp.apply, ext, Sym.low, Width.bits, shiftCount, shiftMask,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    cellBytes, pageCells]
  norm_num
  omega

/-- The page test, the cell's `u32` shifted. -/
theorem page_test [Kraken.Labels] {env : Env} {hc : SegHdrs} {sc : SegMem GPow} {pgt : BitVec 64}
    {n c : Nat} (L : SegLoads env hc sc pgt n) (h30 : env.vars 30 = BitVec.ofNat 64 c)
    (hac : c < 2 ^ 32) :
    (SBool.not (.cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.var 30)) (.lit 16))
      (.load 1 80 8))).eval env = !decide (c / pageCells < n) := by
  have hv : (Sym.un .trunc .W32 (.var 30)).eval env = BitVec.ofNat 64 c := by
    simp only [Sym.eval, h30, trunc32 hac]
  have hp := page_eval (e := .un .trunc .W32 (.var 30)) hv L.pages hac L.lt.2.2.2.2.1
  simp only [SBool.eval] at hp ⊢
  rw [hp]

/-! ## The piece's context -/

/-- **The piece's context** at `row`'s entry: `Set`'s writes `fw`. -/
abbrev rc (c : OpCtx) (s : SegMem GPow) (m : MachineData) (σ : RtState) (h : SegHdrs)
    (tb : Option GPowHdr) : RC := ⟨c, fw c, s, m, σ, h, tb⟩

variable [Host] {c : OpCtx} {ac : Nat} {s : SegMem GPow} {m : MachineData}

/-- The loop's pc at `12(%rsp)`, outside `fw`, kept. -/
theorem pc_word (H : OpPre c) (M : Mid c s m) : WordAt m.dmem (c.R + 12#64) 4 c.pc :=
  H.opLocals.pc32.of_agree fun i hi ↦ by
    have HF := H.toHFrame
    have e : c.R + 12#64 + BitVec.ofNat 64 i = c.R + BitVec.ofNat 64 (12 + i) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [e]
    have hin : InRange (c.R + BitVec.ofNat 64 (12 + i)) 1 (c.R + BitVec.ofNat 64 (12 + i)) := by
      have := inRange_off0 (b := c.R + BitVec.ofNat 64 (12 + i)) (n := 1) (i := 0) (by decide)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    refine M.keep _ ((Arith.frame_range HF (o := 12 + i) (k := 1) (by decide) (by omega)).2.2 _ hin)
      ?_
    have hp := Arith.frame_in HF (o := 12 + i) (k := 1) (by decide) (by omega) hin
    rintro (h | ⟨q, hq, h⟩)
    · unfold InRange at h
      have e8 : c.R + BitVec.ofNat 64 (12 + i) - (c.R - 8#64) = BitVec.ofNat 64 (12 + i + 8) := by
        rw [BitVec.ofNat_add (12 + i)]; ring
      rw [e8, FrameAddress.toNat_ofNat_lt (by omega)] at h
      omega
    · simp only [show rowsOff 2 = 1216 by decide, errBytes, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · have := Arith.frame_in HF (by decide) (by decide) h
        omega

/-- **`bump`'s precondition from `RowPre`**, `Mid`'s witnesses. -/
theorem bpre_of (H : OpPre c) (M : RowPre c ac s m) :
    ∃ σ h tb, (rc c s m σ h tb).BPre ac := by
  obtain ⟨σ, h, tb, hs, hr, hon, hfr, hlk, hoff⟩ := M.step
  refine ⟨σ, h, tb, ⟨⟨⟨M.toOpEnd, hr, hon, hfr, hlk, hoff, M.own, H.ownPaged,
    M.align, M.segW, M.pendW, M.fixW, pc_word H M.toMid⟩, H, hs, M.entry⟩, M.acLt, M.fit,
    by rw [M.nbump]; decide⟩⟩

variable {E : RunCfg} {k : Nat} {r : RC}

/-- The entry's ghosts: the cell in every ghost from `18` on that `Gh` leaves. -/
abbrev gEnt (r : RC) (ac : Nat) : Nat → BitVec 64 := r.gE fun _ ↦ BitVec.ofNat 64 ac

/-- **The entry's environment is well formed.** -/
theorem entry_wf (P : r.Pre) {g : Nat → BitVec 64} (hg : r.Gh g) {d : MachineData}
    (hmF : Mapped d.dmem (r.c.R - 8#64) 2808) (hmS : Mapped d.dmem r.c.sa 272)
    (hmG : Mapped d.dmem (gotAddr "malloc") 8) : (entry.envAt k g d).WFRo := by
  have hreg := regions_gh (k := k) (B := entry) (more := []) rfl hg (d := d)
  obtain ⟨-, hgnw, hFG, hSG, -⟩ := got_facts P.toLoc
  have hFS : Apart (r.c.R - 8#64) 2808 r.c.sa 272 := P.fr.seg _ List.mem_cons_self
  refine Env.wf_of_ro (by
    rw [hreg]
    exact ⟨⟨hmF, P.fr.noWrap⟩, ⟨hmS, P.on.held.disj.1 _ List.mem_cons_self⟩, ⟨hmG, hgnw⟩,
      trivial⟩) ?_
  intro i j b b' n n' _ hne h1 h2
  rw [hreg] at h1 h2
  have hi : i < 3 := (List.getElem?_eq_some_iff.mp h1).1
  have hj : j < 3 := (List.getElem?_eq_some_iff.mp h2).1
  interval_cases i <;> interval_cases j <;>
    simp only [List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at h1 h2 <;> obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2
  all_goals first
    | exact absurd rfl hne | exact hFS | exact hFS.symm | exact hFG | exact hFG.symm
    | exact hSG | exact hSG.symm

/-- **The entry's state matches the cut `entry`**: the cell at `48(%rsp)` and `64(%rsp)`, `c + 1`
at `96(%rsp)`. -/
theorem entry_match (P : r.Pre)
    (acW : WordAt r.m.dmem (r.c.R + 64#64) 8 ac) (acW48 : WordAt r.m.dmem (r.c.R + 48#64) 8 ac)
    (ac1W : WordAt r.m.dmem (r.c.R + 96#64) 8 (ac + 1)) :
    Match (entry.envAt k (gEnt r ac) r.m) entry.S r.m := by
  have hg := gE_gh P.toLoc (fun _ ↦ BitVec.ofNat 64 ac)
  have hfx : Fixed r.m 8 (gEnt r ac) := gE_fixed _
  obtain ⟨b0, b1, b2⟩ := base_gh (k := k) (B := entry) (more := []) rfl hg (d := r.m)
  obtain ⟨hgw, -⟩ := got_facts P.toLoc
  have h30 : gEnt r ac 30 = BitVec.ofNat 64 ac := rfl
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
  · simp only [entry, RowKit.entryOf, RowKit.mkCut, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show rspOf r.m = (entry.envAt k _ r.m).base 0 + BitVec.ofInt 64 8
      rw [b0, P.mid.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · exact (hfx.regs .r15).symm
  · simp only [entry, RowKit.entryOf, RowKit.mkCut, RowKit.baseWords, acWords, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    change r.m.dmem.get? ((entry.envAt k _ r.m).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (entry.envAt k _ r.m)) i)
    rcases hw with (rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl <;> dsimp only at hi ⊢
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact P.segW)) ?_ i hi
      show ((entry.envAt k _ r.m).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW P.pendW) ?_ i hi
      show ((entry.envAt k _ r.m).base 1 + BitVec.ofInt 64 48).toNat = _
      rw [b1]; rfl
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW P.fixW) ?_ i hi
      show ((entry.envAt k _ r.m).base 1 + BitVec.ofInt 64 24).toNat = _
      rw [b1]; rfl
    · rw [b2]
      exact known_of_wordAt (off := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hgw) rfl i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW P.pcW)
        (by show (gEnt r ac 33).toNat = _; rw [show gEnt r ac 33 = _ from hg.pc]
            exact toNat_ofNat_of_wordAt P.pcW (by decide)) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW acW48)
        (by show (gEnt r ac 30).toNat = _; rw [h30]; exact toNat_ofNat_of_wordAt acW48 le_rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW acW)
        (by show (gEnt r ac 30).toNat = _; rw [h30]; exact toNat_ofNat_of_wordAt acW le_rfl) i hi
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW ac1W) ?_ i hi
      show (BinOp.apply .add .W64 (gEnt r ac 30) (BitVec.ofNat 64 1)).toNat = _
      rw [h30, add1_64]
      exact toNat_ofNat_of_wordAt ac1W le_rfl
  · simp only [entry, RowKit.entryOf, RowKit.mkCut, List.mem_singleton] at hp
    subst hp
    exact b2

/-- **The entry is at the cut `entry`.** -/
theorem entry_at (B : r.BPre ac) (acW : WordAt r.m.dmem (r.c.R + 64#64) 8 ac)
    (acW48 : WordAt r.m.dmem (r.c.R + 48#64) 8 ac)
    (ac1W : WordAt r.m.dmem (r.c.R + 96#64) 8 (ac + 1)) :
    r.At k entry (r.qE ac) (gEnt r ac) ⟨r.m, Host.addrOf (k + 5390)⟩ where
  pc := rfl
  fixed := gE_fixed _
  wf := entry_wf B.pre (gE_gh B.pre fun _ ↦ BitVec.ofNat 64 ac) B.pre.fr.mapped
    (B.pre.on.held.mapped _ List.mem_cons_self) (got_facts B.pre).1.1
  m := entry_match B.pre acW acW48 ac1W
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer i b n hr _ := by
    have hreg := regions_gh (k := k) (B := entry) (more := []) rfl (gE_gh B.pre.toLoc fun _ ↦ BitVec.ofNat 64 ac) (d := r.m)
    have hr' : (entry.envAt k (gEnt r ac) r.m).regions[i]? = some (b, n) := hr
    rw [hreg] at hr'
    have hi3 : i < 3 := (List.getElem?_eq_some_iff.mp hr').1
    interval_cases i <;>
      simp only [List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
    · exact out_frame B.pre
    · exact out_seg B.pre
    · exact (got_facts B.pre).2.2.2.2
  born i hi := by simp [entry, RowKit.entryOf, RowKit.mkCut] at hi
  p := ⟨gE_gh B.pre _, B.pre.mid.df, rfl, r.σ, r.h, r.tb, B.pre.seg, trivial⟩

/-! ## `bump(c)` -/

/-- The goal of `bump`'s run: the drain's start, or a stop entry. -/
abbrev TagGoal (E : RunCfg) (k : Nat) (r : RC) (ac : Nat) (st : MachineState) : Prop :=
  (∃ g', r.At k tagCut (r.qTag ac) g' st) ∨ E.Stp st

/-- **From the overlay cell to the drain's start**: the overlay cell's count, the pending count
pushed. -/
theorem over_tag (hR : E.Ok) (hF : E.Full) (hI : HIn E r.ctx) (B : r.BPre ac) (hp : Placed code k)
    (hG : GrowOneE E Arith.Reads.RC.pendGrowLabel 8 4 r.c.rt r.c.S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At k overRet (r.qOver ac) g st) :
    Eventually E.tr (TagGoal E k r ac) st := by
  obtain ⟨cg, cw, cc, ch, crd, crs⟩ := ok_overGrow
  obtain ⟨mo0, mo1⟩ := mem_over
  obtain ⟨ms1, ms2, ms3, ms4⟩ := mem_pendS
  obtain ⟨-, -, -, rO, rP, rS, -⟩ := rsp_bump
  have pend : ∀ g1 st1, r.At k pendCut (r.qPend ac) g1 st1 →
      Eventually E.tr (TagGoal E k r ac) st1 := by
    intro g1 st1 hP
    refine At2.walkE hR hp hP (hP.cut0 hR hI rfl (by decide)) wPend ⟨trivial, trivial⟩ ⟨fun st2 hl ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc⟩ := hl
    have hS := RowKit.RC.pend_store B rP hP hm hpc ok_pendStore
    refine At2.walkE hR hp hS (hS.cut_pendS hR hI) wPendS ⟨trivial, trivial⟩ ⟨fun st3 hl ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc⟩ := hl
    exact .done _ (.inl ⟨_, RowKit.RC.pend_tag B rS hS hm hpc ok_pendTag ms1 ms2 ms3 ms4⟩)
  refine At2.walkE hR hp hA (hA.cut_over hR hI) wOver ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · obtain ⟨hm, hc, hpc⟩ := hl
    exact pend _ _ (RowKit.RC.over_pend B rO hA hm hc hpc ok_overPend mo0)
  · obtain ⟨hm, hc, hpc⟩ := hl
    refine (RowKit.RC.over_grow hF hI B hG rO hA hm hc hpc cg cw cc ch crd crs mo1).bindR fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact pend _ _ h2
    · exact .done _ (.inr h2)

/-- **From an own cell's page to the drain's start.** -/
theorem page_tag (hR : E.Ok) (hI : HIn E r.ctx) (B : r.BPre ac) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k pageCut (r.qPage ac) g st) :
    Eventually E.tr (TagGoal E k r ac) st := by
  obtain ⟨-, rP, rC, -⟩ := rsp_bump
  obtain ⟨mc1, mc2, mc3⟩ := mem_cell
  refine At2.walkE hR hp hA (hA.cut_page hR hI) wPage ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hC := RowKit.RC.page_cell B cellOff_ok rP hA hm hpc ok_pageCell
  refine At2.walkE hR hp hC (hC.cut_cell hR hI) wCell ⟨trivial, trivial⟩ ⟨fun st2 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  exact .done _ (.inl ⟨_, RowKit.RC.cell_tag B rC hC hm hpc ok_cellTag mc1 mc2 mc3⟩)

/-- **`bump(c)`**: from the piece's entry to the drain's start, or a stop entry. -/
theorem to_tag (hR : E.Ok) (hF : E.Full) (hI : HIn E r.ctx) (B : r.BPre ac) (hp : Placed code k) (hO : OverE E r.c.rt r.c.S)
    (hG : GrowOneE E Arith.Reads.RC.pendGrowLabel 8 4 r.c.rt r.c.S)
    (acW : WordAt r.m.dmem (r.c.R + 64#64) 8 ac) (acW48 : WordAt r.m.dmem (r.c.R + 48#64) 8 ac)
    (ac1W : WordAt r.m.dmem (r.c.R + 96#64) 8 (ac + 1)) :
    Eventually E.tr (TagGoal E k r ac) ⟨r.m, Host.addrOf (k + 5390)⟩ := by
  have P := B.pre
  have hA := entry_at (k := k) B acW acW48 ac1W
  obtain ⟨hg, -, -, σc, hc, tbc, hS, -⟩ := hA.p
  set V := entry.envAt k (gEnt r ac) r.m with hV
  have L : SegLoads V hc r.s r.c.pgt r.c.n := loads (more := []) rfl hg hS.step.held
  have hacl := B.c_lt
  -- The page past the table (the bounds panic) is dead: an own cell's page is one of the `n`.
  have hpo : ∀ t, r.s.own t = true → t < pageCells * r.c.n := B.pre.hf.ownPaged
  have h30 : V.vars 30 = BitVec.ofNat 64 ac := rfl
  obtain ⟨o1, o2, o3, o4, -⟩ := RowKit.own_evals L h30 hacl
  have o5 := page_test L h30 hacl
  obtain ⟨ov0, ov1⟩ := ok_entryOver
  obtain ⟨u0, u1, u3⟩ := used_entry
  obtain ⟨rE, -⟩ := rsp_bump
  have over : ∀ {S}, overLeafOk S = true → UsedW S → ∀ st1, Match V S st1.data →
      Stop.Ok V k st1 (.call overLabel 5560) → r.s.own ac = false →
      Eventually E.tr (TagGoal E k r ac) st1 := by
    intro S hok hu st1 hm hpc hown
    simp only [overLeafOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨hcall, hwl⟩, hcov⟩, hhb⟩, hrsp1⟩, hrdi⟩, hrsi⟩ := hok
    refine (RowKit.RC.entry_over hF hI B hO (A := entry) (D := setDirty) (io := 5560) (regs := [(.rax, .ptr 3 0)])
      (ws := acWords) (ret := 5571) rfl rE hA hm hpc hcall hwl hcov hhb hrsp1 hrdi hrsi hu
      hown).bindR fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact over_tag hR hF hI B hp hG h2
    · exact .done _ (.inr h2)
  have page : ∀ st1, Match V wEntry.S2 st1.data → st1.pc = Host.addrOf (k + pageCut.i) →
      r.s.own ac = true → ac / pageCells < r.c.n →
      Eventually E.tr (TagGoal E k r ac) st1 :=
    fun st1 hm hpc hown hpg ↦ page_tag hR hI B hp
      (RowKit.RC.entry_page B pageIdx_ok (A := entry) rfl rE hA hm hpc ok_entryPage u3 hown hpg)
  refine At2.walkE hR hp hA (hA.cut0 hR hI rfl (by decide)) wEntry
    ⟨rfl, rfl, trivial, trivial, trivial, trivial, rfl, rfl, trivial, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      trivial⟩ <;> obtain ⟨hm, hc, hpc⟩ := hl <;> change CondsOk V _ at hc <;>
    simp only [CondsOk, AllOf, o1, o2, o3, o4, o5, decide_eq_true_eq, decide_eq_false_iff_not,
      Bool.not_eq_false', Bool.not_eq_true', and_true, not_lt] at hc
  · exact over ov0 u0 st1 hm hpc (Bool.eq_false_iff.2 fun h ↦ by rw [own_iff] at h; omega)
  · exact over ov1 u1 st1 hm hpc (Bool.eq_false_iff.2 fun h ↦ by rw [own_iff] at h; omega)
  · exact absurd (ownPaged_page_lt hpo (t := ac) ((own_iff _ _).2 (by omega))) (by omega)
  · exact page st1 hm hpc ((own_iff _ _).2 (by omega)) (by omega)
  · exact absurd (ownPaged_page_lt hpo (t := ac) ((own_iff _ _).2 (by omega))) (by omega)
  · exact page st1 hm hpc ((own_iff _ _).2 (by omega)) (by omega)
  · exact over ov0 u0 st1 hm hpc (Bool.eq_false_iff.2 fun h ↦ by rw [own_iff] at h; omega)
  · exact over ov1 u1 st1 hm hpc (Bool.eq_false_iff.2 fun h ↦ by rw [own_iff] at h; omega)
  · exact absurd (ownPaged_page_lt hpo (t := ac) ((own_iff _ _).2 (by omega))) (by omega)
  · exact page st1 hm hpc ((own_iff _ _).2 (by omega)) (by omega)

end

end ProverX64V3Clmul.Execute.SegWalk.Set.Row
