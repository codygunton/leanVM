module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Bumps.Bump
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `bumps`: `bump(a3)`

The second bump runs from the first's end (8377) in the piece's context there
(`RowKit.RC.after`, the machine `sB s a2`, `RowKit.RC.BPre.next`):

- `entry2_at`: the state at `bump(a2)`'s end is at the cut `entry2`, `a3` in R8 and at
  `48(%rsp)`;
- `to_tag2`: from there, `bump(a3)` to the drain's start of table `3` (8436), or a stop entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Bumps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC rs0)
open ProverX64V3Clmul.Execute.SegWalk.RowKit.RC (gE gE_gh gE_fixed base_gh regions_gh got_facts
  out_frame out_seg env_gh loads stop_at)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (SegLoads)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (known_of_wordAt toNat_ofNat_of_wordAt)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {k : Nat} {r : RC} {a3 : Nat}

/-- The second entry's ghosts: `a3` in every ghost from `18` on that `Gh` leaves. -/
abbrev gEnt2 (r : RC) (a3 : Nat) : Nat → BitVec 64 := r.gE fun _ ↦ BitVec.ofNat 64 a3

/-- **The second entry's state matches the cut `entry2`**: RDI the segment, R8 `a3`, `a3` at
`48(%rsp)`. -/
theorem entry2_match (P : r.Pre) (a3W48 : WordAt r.m.dmem (r.c.R + 48#64) 8 a3)
    (hrdi : reg r.m .rdi = r.c.sa) (hr8 : reg r.m .r8 = BitVec.ofNat 64 a3) :
    Match (entry2.envAt k (gEnt2 r a3) r.m) entry2.S r.m := by
  have hg := gE_gh P.toLoc (fun _ ↦ BitVec.ofNat 64 a3)
  have hfx : Fixed r.m 8 (gEnt2 r a3) := gE_fixed _
  obtain ⟨b0, b1, b2⟩ := base_gh (k := k) (B := entry2) (more := []) rfl hg (d := r.m)
  obtain ⟨hgw, -⟩ := got_facts P.toLoc.toLoc
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
  · simp only [entry2, RowKit.entryOf, RowKit.mkCut, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · show rspOf r.m = (entry2.envAt k _ r.m).base 0 + BitVec.ofInt 64 8
      rw [b0, P.mid.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show reg r.m .rdi = (entry2.envAt k _ r.m).base 1 + BitVec.ofInt 64 0
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hrdi
    · exact hr8
    · exact (hfx.regs .r15).symm
  · simp only [entry2, RowKit.entryOf, RowKit.mkCut, RowKit.baseWords, w2, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    change r.m.dmem.get? ((entry2.envAt k _ r.m).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (entry2.envAt k _ r.m)) i)
    rcases hw with (rfl | rfl | rfl | rfl | rfl) | rfl <;> dsimp only at hi ⊢
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact P.segW)) ?_ i hi
      show ((entry2.envAt k _ r.m).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW P.pendW) ?_ i hi
      show ((entry2.envAt k _ r.m).base 1 + BitVec.ofInt 64 48).toNat = _
      rw [b1]; rfl
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW P.fixW) ?_ i hi
      show ((entry2.envAt k _ r.m).base 1 + BitVec.ofInt 64 24).toNat = _
      rw [b1]; rfl
    · rw [b2]
      exact known_of_wordAt (off := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hgw) rfl i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW P.pcW)
        (by show (gEnt2 r a3 33).toNat = _; rw [show gEnt2 r a3 33 = _ from hg.pc]
            exact toNat_ofNat_of_wordAt P.pcW (by decide)) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW a3W48)
        (by show (BitVec.ofNat 64 a3).toNat = _; exact toNat_ofNat_of_wordAt a3W48 le_rfl) i hi
  · simp only [entry2, RowKit.entryOf, RowKit.mkCut, List.mem_singleton] at hp
    subst hp
    exact b2

/-- **The second entry is at the cut `entry2`.** -/
theorem entry2_at (B : r.BPre a3) (a3W48 : WordAt r.m.dmem (r.c.R + 48#64) 8 a3)
    (hrdi : reg r.m .rdi = r.c.sa) (hr8 : reg r.m .r8 = BitVec.ofNat 64 a3) :
    r.At k entry2 (r.qE a3) (gEnt2 r a3) ⟨r.m, Host.addrOf (k + 8377)⟩ where
  pc := rfl
  fixed := gE_fixed _
  wf := entry_wf B.pre (gE_gh B.pre _) B.pre.fr.mapped
    (B.pre.on.held.mapped _ List.mem_cons_self) (got_facts B.pre).1.1 rfl
  m := entry2_match B.pre a3W48 hrdi hr8
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer i b n hr _ := by
    have hreg := regions_gh (k := k) (B := entry2) (more := []) rfl
      (gE_gh B.pre.toLoc (fun _ ↦ BitVec.ofNat 64 a3)) (d := r.m)
    have hr' : (entry2.envAt k (gEnt2 r a3) r.m).regions[i]? = some (b, n) := hr
    rw [hreg] at hr'
    have hi3 : i < 3 := (List.getElem?_eq_some_iff.mp hr').1
    interval_cases i <;>
      simp only [List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
    · exact out_frame B.pre
    · exact out_seg B.pre
    · exact (got_facts B.pre).2.2.2.2
  born i hi := by simp [entry2, RowKit.entryOf, RowKit.mkCut] at hi
  p := ⟨gE_gh B.pre _, B.pre.mid.df, rfl, r.σ, r.h, r.tb, B.pre.seg, trivial⟩

/-! ## `bump(a3)` -/

/-- The goal of `bump(a3)`'s run: the drain's start of table `3`, or a stop entry. -/
abbrev TagGoal2 (k : Nat) (r : RC) (a3 : Nat) (st : MachineState) : Prop :=
  (∃ g', r.At k (RowKit.tagCut derefT) (r.qTag a3) g' st) ∨ AtStop st

/-- **From the overlay cell to `bump(a3)`'s end.** -/
theorem over_tag2 (B : r.BPre a3) (hp : Placed code k)
    (hG : GrowOneSpecFor Arith.Reads.RC.pendGrowLabel 8 4 r.c.rt r.c.S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At k overRet2 (r.qOver a3) g st) :
    Eventually (step1 Host.exe) (TagGoal2 k r a3) st := by
  obtain ⟨cg, cw, cc, ch, crd, crs⟩ := ok2_overGrow
  obtain ⟨mo0, mo1⟩ := mem2_over
  obtain ⟨ms1, ms2, ms3, ms4⟩ := mem2_pendS
  obtain ⟨-, -, -, rO, rP, rS, -⟩ := rsp2_bump
  have pend : ∀ g1 st1, r.At k pendCut2 (r.qPend a3) g1 st1 →
      Eventually (step1 Host.exe) (TagGoal2 k r a3) st1 := by
    intro g1 st1 hP
    refine hP.walk hp wPend2 ⟨trivial, trivial⟩ ⟨fun st2 hl ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc⟩ := hl
    have hS := RowKit.RC.pend_store B rP hP hm hpc ok2_pendStore
    refine hS.walk hp wPendS2 ⟨trivial, trivial⟩ ⟨fun st3 hl ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc⟩ := hl
    exact .done _ (.inl ⟨_, RowKit.RC.pend_tag B rS hS hm hpc ok2_pendTag ms1 ms2 ms3 ms4⟩)
  refine hA.walk hp wOver2 ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · obtain ⟨hm, hc, hpc⟩ := hl
    exact pend _ _ (RowKit.RC.over_pend B rO hA hm hc hpc ok2_overPend mo0)
  · obtain ⟨hm, -, hpc⟩ := hl
    refine (RowKit.RC.over_grow B hG rO hA hm hpc cg cw cc ch crd crs mo1).bind fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact pend _ _ h2
    · exact .done _ (.inr h2)

/-- **From an own cell's page to `bump(a3)`'s end.** -/
theorem page_tag2 (B : r.BPre a3) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k pageCut2 (r.qPage a3) g st) :
    Eventually (step1 Host.exe) (TagGoal2 k r a3) st := by
  obtain ⟨-, rP, rC, -⟩ := rsp2_bump
  obtain ⟨mc1, mc2, mc3⟩ := mem2_cell
  refine hA.walk hp wPage2 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hC := RowKit.RC.page_cell B cellOff_ok rP hA hm hpc ok2_pageCell
  refine hC.walk hp wCell2 ⟨trivial, trivial⟩ ⟨fun st2 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  exact .done _ (.inl ⟨_, RowKit.RC.cell_tag B rC hC hm hpc ok2_cellTag mc1 mc2 mc3⟩)

/-- A leaf at the bounds panic (9665): a stop entry. -/
theorem panic_leaf2 (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k entry2 (r.qE a3) g st) {st' : MachineState}
    (hm : Match (entry2.envAt k g st.data) wEntry2.S2 st'.data)
    (hpc : st'.pc = Host.addrOf (k + 9665)) :
    Eventually (step1 Host.exe) (TagGoal2 k r a3) st' := by
  obtain ⟨hg, -⟩ := hA.p
  obtain ⟨h0, -⟩ := env_gh (k := k) (B := entry2) (more := []) rfl hg (d := st.data)
  obtain ⟨d', pc'⟩ := st'
  simp only at hpc hm
  subst hpc
  exact (stop_at hA h0 hm rsp2_bump.2.2.2.2.2.2 fun m h1 h2 ↦ Arith.stop898 hp h1 h2).mono
    fun _ h ↦ .inr h

/-- **`bump(a3)`**: from the second entry to the drain's start of table `3`, or a stop entry. -/
theorem to_tag2 (B : r.BPre a3) (hp : Placed code k) (hO : OverSpec r.c.rt r.c.S)
    (hG : GrowOneSpecFor Arith.Reads.RC.pendGrowLabel 8 4 r.c.rt r.c.S)
    (a3W48 : WordAt r.m.dmem (r.c.R + 48#64) 8 a3) (hrdi : reg r.m .rdi = r.c.sa)
    (hr8 : reg r.m .r8 = BitVec.ofNat 64 a3) :
    Eventually (step1 Host.exe) (TagGoal2 k r a3) ⟨r.m, Host.addrOf (k + 8377)⟩ := by
  have P := B.pre
  have hA := entry2_at (k := k) B a3W48 hrdi hr8
  obtain ⟨hg, -, -, σc, hc, tbc, hS, -⟩ := hA.p
  set E := entry2.envAt k (gEnt2 r a3) r.m with hE
  have L : SegLoads E hc r.s r.c.pgt r.c.n := loads (more := []) rfl hg hS.step.held
  have hacl := B.c_lt
  have h30 : E.vars 30 = BitVec.ofNat 64 a3 := rfl
  obtain ⟨o1, o2, o3, o4, -⟩ := RowKit.own_evals L h30 hacl
  have o5 := page_test L h30 hacl
  obtain ⟨ov0, ov1⟩ := ok2_entryOver
  obtain ⟨u0, u1, u3⟩ := used2_entry
  obtain ⟨rE, -⟩ := rsp2_bump
  have over : ∀ {S}, overLeafOk entry2 overRet2 acS S = true → UsedW S → ∀ st1,
      Match E S st1.data → Stop.Ok E k st1 (.call overLabel 8415) → r.s.own a3 = false →
      Eventually (step1 Host.exe) (TagGoal2 k r a3) st1 := by
    intro S hok hu st1 hm hpc hown
    simp only [overLeafOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨hcall, hwl⟩, hcov⟩, hhb⟩, hrsp1⟩, hrdi⟩, hrsi⟩ := hok
    refine (RowKit.RC.entry_over B hO (A := entry2) (D := derefDirty) (io := 8415)
      (regs := [(.rax, .ptr 3 0)]) (ws := w2) (ret := 8426) rfl rE hA hm hpc hcall hwl hcov hhb
      hrsp1 hrdi hrsi hu hown).bind fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact over_tag2 B hp hG h2
    · exact .done _ (.inr h2)
  have page : ∀ st1, Match E wEntry2.S2 st1.data → st1.pc = Host.addrOf (k + pageCut2.i) →
      r.s.own a3 = true → a3 / pageCells < r.c.n →
      Eventually (step1 Host.exe) (TagGoal2 k r a3) st1 :=
    fun st1 hm hpc hown hpg ↦ page_tag2 B hp
      (RowKit.RC.entry_page B pageIdx_ok (A := entry2) rfl rE hA hm hpc ok2_entryPage u3 hown hpg)
  refine hA.walk hp wEntry2
    ⟨rfl, rfl, trivial, trivial, trivial, trivial, rfl, rfl, trivial, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      trivial⟩ <;> obtain ⟨hm, hc, hpc⟩ := hl <;> change CondsOk E _ at hc <;>
    simp only [CondsOk, AllOf, o1, o2, o3, o4, o5, decide_eq_true_eq, decide_eq_false_iff_not,
      Bool.not_eq_false', Bool.not_eq_true', and_true, not_lt] at hc
  · exact over ov0 u0 st1 hm hpc (Bool.eq_false_iff.2 fun h ↦ by rw [own_iff] at h; omega)
  · exact over ov1 u1 st1 hm hpc (Bool.eq_false_iff.2 fun h ↦ by rw [own_iff] at h; omega)
  · exact panic_leaf2 hp hA hm hpc
  · exact page st1 hm hpc ((own_iff _ _).2 (by omega)) (by omega)
  · exact panic_leaf2 hp hA hm hpc
  · exact page st1 hm hpc ((own_iff _ _).2 (by omega)) (by omega)
  · exact over ov0 u0 st1 hm hpc (Bool.eq_false_iff.2 fun h ↦ by rw [own_iff] at h; omega)
  · exact over ov1 u1 st1 hm hpc (Bool.eq_false_iff.2 fun h ↦ by rw [own_iff] at h; omega)
  · exact panic_leaf2 hp hA hm hpc
  · exact page st1 hm hpc ((own_iff _ _).2 (by omega)) (by omega)

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Bumps
