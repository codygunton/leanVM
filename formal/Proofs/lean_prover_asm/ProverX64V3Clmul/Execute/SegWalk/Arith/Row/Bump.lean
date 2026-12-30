module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Mid
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Pend
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Cert
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Stop
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: `bump(c)`

`RowKit.Bump`'s edges on `Xor`/`Mul`'s cuts:

- `rc`, `bpre_of`: the piece's context and `bump`'s precondition from `RowPre`;
- `entry_at`: the entry (directive 9257) is at the cut `entry`, the op's tag in ghost 32;
- `to_tag`: from the entry, `bump(c)` (an own cell through its page, any other through
  `Segment::over` and the pending count) to the op's table's drain start (`tblOf isXor`'s, 9294
  or 9374), or a stop entry. `bump`'s last leaves test the tag, which no edge of `bump` changes.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC PageIdx CellOff rs0 own_evals)
open ProverX64V3Clmul.Execute.SegWalk.RowKit.RC (gE gE_gh gE_fixed base_gh regions_gh got_facts
  out_frame out_seg env_gh loads)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (SegLoads low32_ofNat shr16 add1_64)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (known_of_wordAt toNat_ofNat_of_wordAt)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-! ## The code's values -/

theorem own_iff {T : Type} (s : SegMem T) (c : Nat) :
    s.own c = true ↔ (s.seg.own.1.1 ≤ c ∧ c < s.seg.own.1.2) ∨
      (s.seg.own.2.1 ≤ c ∧ c < s.seg.own.2.2) := by
  simp [SegMem.own, ProverAsm.Model.Segments.inRange, Nat.ble_eq, Nat.blt_eq]

theorem pageIdx_ok [Kraken.Labels] : PageIdx pageIdx := fun env c hc h30 ↦ by
  simp only [pageIdx, acS, Sym.eval, h30]
  exact shr16 hc

theorem cellOff_ok [Kraken.Labels] : CellOff cellOffS := fun env c h30 ↦ by
  have e : (Sym.un (.zext .W16) .W32 (.un (.bytes 0 2) .W64 acS)).eval env =
      BitVec.ofNat 64 (c % 65536) := by
    simp only [acS, Sym.eval, h30]
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, ext, Sym.low, Width.bits, Sym.bytesOf, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    omega
  rw [cellOffS, Sym.eval, e]
  apply BitVec.eq_of_toNat_eq
  have hm : c % 65536 < 65536 := Nat.mod_lt _ (by decide)
  simp only [Sym.eval, BinOp.apply, ext, Sym.low, Width.bits, shiftCount, shiftMask,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    cellBytes, pageCells]
  norm_num
  omega

/-- The table's test on the tag's byte: `XOR`'s tag is `0`. -/
theorem tag_eval [Kraken.Labels] {E : Env} {isXor : Bool}
    (h : E.vars 32 = BitVec.ofNat 64 (tagOf isXor)) :
    (SBool.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var 32)) (.lit 0)).eval E = isXor := by
  show CmpOp.apply .eq .W8 (UnOp.apply (.bytes 0 1) .W64 (E.vars 32)) (BitVec.ofNat 64 0) = _
  rw [h]
  cases isXor <;> decide

theorem tagNot_eval [Kraken.Labels] {E : Env} {isXor : Bool}
    (h : E.vars 32 = BitVec.ofNat 64 (tagOf isXor)) :
    (SBool.not (.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var 32)) (.lit 0))).eval E = !isXor := by
  show (!_) = _
  rw [tag_eval h]

/-- **The table's test at a leaf**, the tag in ghost 32: the op's table. -/
theorem tag_test [Kraken.Labels] {E : Env} {isXor b : Bool}
    (hc : (SBool.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var 32)) (.lit 0)).eval E = b)
    (h : E.vars 32 = BitVec.ofNat 64 (tagOf isXor)) : isXor = b :=
  (tag_eval h).symm.trans hc

theorem tagNot_test [Kraken.Labels] {E : Env} {isXor b : Bool}
    (hc : (SBool.not (.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var 32)) (.lit 0))).eval E = b)
    (h : E.vars 32 = BitVec.ofNat 64 (tagOf isXor)) : isXor = !b := by
  rw [← hc, tagNot_eval h, Bool.not_not]

/-! ## The piece's context -/

/-- **The piece's context** at `row`'s entry: `Xor`/`Mul`'s writes `fw`. -/
abbrev rc (c : OpCtx) (s : SegMem GPow) (m : MachineData) (σ : RtState) (h : SegHdrs)
    (tb : Option GPowHdr) : RC := ⟨c, fw c, s, m, σ, h, tb⟩

variable [Host] {ρ : RunCfg} {c : OpCtx} {isXor : Bool} {ac : Nat} {s : SegMem GPow} {m : MachineData}

/-- The loop's pc at `12(%rsp)`, outside `fw`, kept. -/
theorem pc_word (H : OpPre c) (M : Mid c isXor ac s m) : WordAt m.dmem (c.R + 12#64) 4 c.pc :=
  H.opLocals.pc32.of_agree fun i hi ↦ by
    have HF := H.toHFrame
    have e : c.R + 12#64 + BitVec.ofNat 64 i = c.R + BitVec.ofNat 64 (12 + i) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [e]
    have hin : InRange (c.R + BitVec.ofNat 64 (12 + i)) 1 (c.R + BitVec.ofNat 64 (12 + i)) := by
      have := inRange_off0 (b := c.R + BitVec.ofNat 64 (12 + i)) (n := 1) (i := 0) (by decide)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    refine M.keep _ ((frame_range HF (o := 12 + i) (k := 1) (by decide) (by omega)).2.2 _ hin) ?_
    have hp := frame_in HF (o := 12 + i) (k := 1) (by decide) (by omega) hin
    rintro (h | ⟨q, hq, h⟩)
    · unfold InRange at h
      have e8 : c.R + BitVec.ofNat 64 (12 + i) - (c.R - 8#64) = BitVec.ofNat 64 (12 + i + 8) := by
        rw [BitVec.ofNat_add (12 + i)]; ring
      rw [e8, FrameAddress.toNat_ofNat_lt (by omega)] at h
      omega
    · simp only [show rowsOff 0 = 1152 by decide, errBytes, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · have := frame_in HF (by decide) (by decide) h
        omega

/-- **`bump`'s precondition from `RowPre`**, `Mid`'s witnesses. -/
theorem bpre_of {ks : Nat × Nat} (H : OpPre c) (M : RowPre c isXor ac ks s m) :
    ∃ σ h tb, (rc c s m σ h tb).BPre ac := by
  obtain ⟨σ, h, tb, hs, hr, hon, hfr, hlk, hoff⟩ := M.step
  refine ⟨σ, h, tb, ⟨⟨⟨M.toOpEnd, hr, hon, hfr, hlk, hoff, M.own, H.ownPaged,
    M.align, M.segW, M.pendW, M.fixW, pc_word H M.toMid⟩, H, hs, M.entry⟩, M.acLt, M.fit,
    by rw [M.nbump]; decide⟩⟩

variable {k : Nat} {r : RC}

/-- The entry's ghosts: the op's tag in ghost 32, the cell in every other ghost from `18` on that
`Gh` leaves. -/
abbrev gEnt (r : RC) (isXor : Bool) (ac : Nat) : Nat → BitVec 64 :=
  r.gE fun j ↦ if j = 32 then BitVec.ofNat 64 (tagOf isXor) else BitVec.ofNat 64 ac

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

/-- **The entry's state matches the cut `entry`**: the cell at `48(%rsp)` and `96(%rsp)`, the
op's tag at `112(%rsp)`, RBX `c + 1`. -/
theorem entry_match (P : r.Pre) (hac : ac < 2 ^ 32)
    (acW : WordAt r.m.dmem (r.c.R + 96#64) 8 ac) (acW48 : WordAt r.m.dmem (r.c.R + 48#64) 8 ac)
    (tagW : WordAt r.m.dmem (r.c.R + 112#64) 1 (tagOf isXor))
    (rbx : (reg r.m .rbx).toNat = ac + 1) :
    Match (entry.envAt k (gEnt r isXor ac) r.m) entry.S r.m := by
  have hg := gE_gh P.toLoc (fun j ↦ if j = 32 then BitVec.ofNat 64 (tagOf isXor) else BitVec.ofNat 64 ac)
  have hfx : Fixed r.m 8 (gEnt r isXor ac) := gE_fixed _
  obtain ⟨b0, b1, b2⟩ := base_gh (k := k) (B := entry) (more := []) rfl hg (d := r.m)
  obtain ⟨hgw, -⟩ := got_facts P.toLoc
  have h30 : gEnt r isXor ac 30 = BitVec.ofNat 64 ac := rfl
  have h32 : gEnt r isXor ac 32 = BitVec.ofNat 64 (tagOf isXor) := rfl
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
  · simp only [entry, RowKit.entryOf, RowKit.mkCut, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · show rspOf r.m = (entry.envAt k _ r.m).base 0 + BitVec.ofInt 64 8
      rw [b0, P.mid.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show reg r.m .rbx = (Sym.bin .add .W64 acS (.lit 1)).eval (entry.envAt k _ r.m)
      have h30' : (entry.envAt k (gEnt r isXor ac) r.m).vars 30 = BitVec.ofNat 64 ac := h30
      simp only [acS, Sym.eval, h30']
      rw [add1_64]
      apply BitVec.eq_of_toNat_eq
      rw [rbx, FrameAddress.toNat_ofNat_lt (x := ac + 1) (by omega)]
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
        (by show (gEnt r isXor ac 33).toNat = _; rw [show gEnt r isXor ac 33 = _ from hg.pc]
            exact toNat_ofNat_of_wordAt P.pcW (by decide)) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW acW48)
        (by show (gEnt r isXor ac 30).toNat = _; rw [h30]
            exact toNat_ofNat_of_wordAt acW48 le_rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW acW)
        (by show (gEnt r isXor ac 30).toNat = _; rw [h30]
            exact toNat_ofNat_of_wordAt acW le_rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW tagW)
        (by show (gEnt r isXor ac 32).toNat = _; rw [h32]
            exact toNat_ofNat_of_wordAt tagW (by decide)) i hi
  · simp only [entry, RowKit.entryOf, RowKit.mkCut, List.mem_singleton] at hp
    subst hp
    exact b2

/-- **The entry is at the cut `entry`.** -/
theorem entry_at (B : r.BPre ac) (acW : WordAt r.m.dmem (r.c.R + 96#64) 8 ac)
    (acW48 : WordAt r.m.dmem (r.c.R + 48#64) 8 ac)
    (tagW : WordAt r.m.dmem (r.c.R + 112#64) 1 (tagOf isXor))
    (rbx : (reg r.m .rbx).toNat = ac + 1) :
    r.At k entry (r.qE ac) (gEnt r isXor ac) ⟨r.m, Host.addrOf (k + 9257)⟩ where
  pc := rfl
  fixed := gE_fixed _
  wf := entry_wf B.pre (gE_gh B.pre _) B.pre.fr.mapped
    (B.pre.on.held.mapped _ List.mem_cons_self) (got_facts B.pre).1.1
  m := entry_match B.pre B.c_lt acW acW48 tagW rbx
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer i b n hr _ := by
    have hreg := regions_gh (k := k) (B := entry) (more := []) rfl (gE_gh B.pre.toLoc
      (fun j ↦ if j = 32 then BitVec.ofNat 64 (tagOf isXor) else BitVec.ofNat 64 ac)) (d := r.m)
    have hr' : (entry.envAt k (gEnt r isXor ac) r.m).regions[i]? = some (b, n) := hr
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

/-- The goal of `bump`'s run: the op's table's drain start, or a stop entry. -/
abbrev TagGoal (ρ : RunCfg) (k : Nat) (r : RC) (isXor : Bool) (ac : Nat) (st : MachineState) : Prop :=
  (∃ g', r.At k (tagC (tblOf isXor)) (r.qTag ac) g' st) ∨ ρ.Stp st

/-- **From the overlay cell to the drain's start**: the overlay cell's count, the pending count
pushed. -/
theorem over_tag (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ r.ctx) (B : r.BPre ac) (hp : Placed code k)
    (hG : GrowOneE ρ Arith.Reads.RC.pendGrowLabel 8 4 r.c.rt r.c.S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At k overRet (r.qOver ac) g st)
    (h32 : g 32 = BitVec.ofNat 64 (tagOf isXor)) :
    Eventually ρ.tr (TagGoal ρ k r isXor ac) st := by
  obtain ⟨cg, cw, cc, ch, crd, crs⟩ := ok_overGrow
  obtain ⟨mo0, mo1⟩ := mem_over
  obtain ⟨ms1, ms2, ms3, ms4⟩ := mem_pendS
  obtain ⟨-, -, -, rO, rP, rS, -⟩ := rsp_bump
  have pend : ∀ g1 st1, r.At k pendCut (r.qPend ac) g1 st1 →
      g1 32 = BitVec.ofNat 64 (tagOf isXor) → Eventually ρ.tr (TagGoal ρ k r isXor ac) st1 := by
    intro g1 st1 hP h1
    refine At2.walkE hR hp hP (hP.cut0 hR hI rfl (by decide)) wPend ⟨trivial, trivial⟩ ⟨fun st2 hl ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc⟩ := hl
    have hS := RowKit.RC.pend_store B rP hP hm hpc ok_pendStore
    refine At2.walkE hR hp hS (hS.cut_pendS hR hI) wPendS ⟨trivial, trivial, trivial⟩
      ⟨fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, trivial⟩
    all_goals
      obtain ⟨hm, hc, hpc⟩ := hl
      have hc' := tagNot_test (isXor := isXor) hc.1 h1
      subst hc'
      exact .done _ (.inl ⟨_, RowKit.RC.pend_tag B rS hS hm hpc (ok_pendTag _ (by simp [tblOf]))
        ms1 ms2 ms3 ms4⟩)
  refine At2.walkE hR hp hA (hA.cut_over hR hI) wOver ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · obtain ⟨hm, hc, hpc⟩ := hl
    exact pend _ _ (RowKit.RC.over_pend B rO hA hm hc hpc ok_overPend mo0) h32
  · obtain ⟨hm, hc, hpc⟩ := hl
    refine (RowKit.RC.over_grow hF hI B hG rO hA hm hc hpc cg cw cc ch crd crs mo1).bindR fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact pend _ _ h2 h32
    · exact .done _ (.inr h2)

/-- **From an own cell's page to the drain's start.** -/
theorem page_tag (hR : ρ.Ok) (hI : HIn ρ r.ctx) (B : r.BPre ac) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k pageCut (r.qPage ac) g st) (h32 : g 32 = BitVec.ofNat 64 (tagOf isXor)) :
    Eventually ρ.tr (TagGoal ρ k r isXor ac) st := by
  obtain ⟨-, rP, rC, -⟩ := rsp_bump
  obtain ⟨mc1, mc2, mc3⟩ := mem_cell
  refine At2.walkE hR hp hA (hA.cut_page hR hI) wPage ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hC := RowKit.RC.page_cell B cellOff_ok rP hA hm hpc ok_pageCell
  refine At2.walkE hR hp hC (hC.cut_cell hR hI) wCell ⟨trivial, trivial, trivial⟩ ⟨fun st2 hl ↦ ?_, fun st2 hl ↦ ?_, trivial⟩
  all_goals
    obtain ⟨hm, hc, hpc⟩ := hl
    have hc' := tag_test (isXor := isXor) hc.1 h32
    subst hc'
    exact .done _ (.inl ⟨_, RowKit.RC.cell_tag B rC hC hm hpc (ok_cellTag _ (by simp [tblOf]))
      mc1 mc2 mc3⟩)

/-- **`bump(c)`**: from the piece's entry to the op's table's drain start, or a stop entry. -/
theorem to_tag (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ r.ctx) (B : r.BPre ac) (hp : Placed code k) (hO : OverE ρ r.c.rt r.c.S)
    (hG : GrowOneE ρ Arith.Reads.RC.pendGrowLabel 8 4 r.c.rt r.c.S)
    (acW : WordAt r.m.dmem (r.c.R + 96#64) 8 ac) (acW48 : WordAt r.m.dmem (r.c.R + 48#64) 8 ac)
    (tagW : WordAt r.m.dmem (r.c.R + 112#64) 1 (tagOf isXor))
    (rbx : (reg r.m .rbx).toNat = ac + 1) :
    Eventually ρ.tr (TagGoal ρ k r isXor ac) ⟨r.m, Host.addrOf (k + 9257)⟩ := by
  have hA := entry_at (k := k) B acW acW48 tagW rbx
  obtain ⟨hg, -, -, σc, hc, tbc, hS, -⟩ := hA.p
  set E := entry.envAt k (gEnt r isXor ac) r.m with hE
  have L : SegLoads E hc r.s r.c.pgt r.c.n := loads (more := []) rfl hg hS.step.held
  have hacl := B.c_lt
  -- The page past the table (the bounds panic) is dead: an own cell's page is one of the `n`.
  have hpo : ∀ t, r.s.own t = true → t < pageCells * r.c.n := B.pre.hf.ownPaged
  have h30 : E.vars 30 = BitVec.ofNat 64 ac := rfl
  have h32 : E.vars 32 = BitVec.ofNat 64 (tagOf isXor) := rfl
  obtain ⟨o1, o2, o3, o4, o5⟩ := own_evals L h30 hacl
  obtain ⟨ov0, ov1⟩ := ok_entryOver
  obtain ⟨u0, u1, u3⟩ := used_entry
  obtain ⟨rE, -⟩ := rsp_bump
  have over : ∀ {S}, overLeafOk S = true → UsedW S → ∀ st1, Match E S st1.data →
      Stop.Ok E k st1 (.call overLabel 9352) → r.s.own ac = false →
      Eventually ρ.tr (TagGoal ρ k r isXor ac) st1 := by
    intro S hok hu st1 hm hpc hown
    simp only [overLeafOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨hcall, hwl⟩, hcov⟩, hhb⟩, hrsp1⟩, hrdi⟩, hrsi⟩ := hok
    refine (RowKit.RC.entry_over hF hI B hO (A := entry) (D := arithDirty) (io := 9352)
      (regs := [(.rax, .ptr 3 0)]) (ws := acWords) (ret := 9363) rfl rE hA hm hpc hcall hwl hcov
      hhb hrsp1 hrdi hrsi hu hown).bindR fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact over_tag hR hF hI B hp hG h2 h32
    · exact .done _ (.inr h2)
  have page : ∀ st1, Match E wEntry.S2 st1.data → st1.pc = Host.addrOf (k + pageCut.i) →
      r.s.own ac = true → ac / pageCells < r.c.n →
      Eventually ρ.tr (TagGoal ρ k r isXor ac) st1 :=
    fun st1 hm hpc hown hpg ↦ page_tag hR hI B hp
      (RowKit.RC.entry_page B pageIdx_ok (A := entry) rfl rE hA hm hpc ok_entryPage u3 hown hpg) h32
  refine At2.walkE hR hp hA (hA.cut0 hR hI rfl (by decide)) wEntry
    ⟨rfl, rfl, trivial, trivial, trivial, trivial, rfl, rfl, trivial, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      trivial⟩ <;> obtain ⟨hm, hc, hpc⟩ := hl <;> change CondsOk E _ at hc <;>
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

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
