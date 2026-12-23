module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Loop
import ProverX64V3Clmul.Execute.SegRun.Own.Entry
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Evals

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: a fixup's store

From `bodyCut` at pass `i`, the leaf stores the fixup of pending count `i` (`fixupOf`: table `t`,
the table's next row, the count's place and cell) and raises the fixups' length: the machine
`D (i + 1)` (`SegHeld.fixupPush`, `drained_succ`). Then:

- `body_loop`: more pending counts, the drain's head at pass `i + 1`;
- `body_done`: the last one, the drain's end.

`body_seg` is the store itself; `endC_eval` the leaf's test.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (SegLoads eq64 add1_64)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (trunc32 inLim_range pend_block)

public section

theorem trunc8 {a : Nat} (ha : a < 2 ^ 8) :
    UnOp.apply .trunc .W8 (BitVec.ofNat 64 a) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, Sym.low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem word4_lt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 4 v) : v < 2 ^ 32 := by
  have := ProverX64V3Clmul.Execute.SegRun.Own.wordOf_lt d a 4
  rw [h.2] at this; simpa using this

theorem tblOf_tb (b : Bool) : (tblOf b).tb = tableOf b := by cases b <;> rfl

/-- `p + a = p + b` for offsets below `2^64`. -/
theorem add_ofNat_eq {p : BitVec 64} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (p + BitVec.ofNat 64 a = p + BitVec.ofNat 64 b) ↔ a = b := by
  constructor
  · intro h
    have h' := congrArg BitVec.toNat (add_left_cancel h)
    simp only [BitVec.toNat_ofNat] at h'
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'
  · rintro rfl; rfl

namespace RC

variable (r : RC)

theorem D_succ {i : Nat} (hi : i < r.P0.size) :
    r.D (i + 1) = { r.D i with
      seg.fixups := (r.D i).seg.fixups.push (r.sB.fixupOf r.t (r.P0[i]'hi)) } :=
  SegMem.drained_succ _ _ hi

end RC

end

public section

variable [Host] {k : Nat} {r : RC}

namespace RC

variable {T : Tbl} {ph : VecHdr} {i : Nat} {g : Nat → BitVec 64} {st : MachineState}

/-- The drain's end test: past pending count `i`, the pending counts' end. -/
theorem endC_eval {E : Env} (hi : i < r.P0.size) (h41 : E.vars 41 = ph.ptr + BitVec.ofNat 64 (8 * (i + 1)))
    (h44 : E.vars 44 = ph.ptr + BitVec.ofNat 64 (8 * r.P0.size)) (hN : 8 * r.P0.size < 2 ^ 64) :
    endC.eval E = decide (i + 1 = r.P0.size) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (E.vars 41) (BitVec.ofNat 64 0)) (E.vars 44) = _
  rw [add64, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h41, h44]
  simp only [CmpOp.apply, low_W64]
  have e := add_ofNat_eq (p := ph.ptr) (a := 8 * (i + 1)) (b := 8 * r.P0.size)
    (by have := hi; omega) hN
  by_cases h : i + 1 = r.P0.size
  · rw [← h]; simp
  · have hne : ph.ptr + BitVec.ofNat 64 (8 * (i + 1)) ≠ ph.ptr + BitVec.ofNat 64 (8 * r.P0.size) :=
      fun h' ↦ h (by have := e.1 h'; omega)
    simp [hne, h]

/-- **A fixup's store** (`bodyMem`): the machine `D (i + 1)` on its segment, the pending counts'
bytes kept. -/
theorem body_seg (P : r.Pre) (hT : T = mulT ∨ T = xorT) (hTr : r.T = T)
    (hrl : r.s.seg.rows r.t < 2 ^ 32) (W : TblW T)
    (hA : r.At k (bodyCut T) (r.qBody ph i) g st) {σ : List (Nat × Sym)} {B : Cut2}
    {d' : MachineData} (hm : Match ((bodyCut T).envAt k g st.data) W.body d')
    (hok : edgeOk2 σ (bodyCut T) B 3 W.body limBody = true) :
    i < r.P0.size ∧ ∃ σc hc tbc, r.Seg σc hc (r.D (i + 1)) tbc d' ∧ hc.x.pending = ph ∧
      r.PendIn ph d' := by
  obtain ⟨hg, -, hi, ⟨σc, hc, tbc, hS, hph, hPI, hlt, h26⟩, hL, h46, h47⟩ := hA.p
  set E := (bodyCut T).envAt k g st.data with hE
  have hrs : (bodyCut T).rs = rs0 ++ [(25, 8), (26, 12)] := rfl
  have hreg := regions_gh (k := k) hrs hg (d := st.data)
  obtain ⟨-, h1, -, -, -⟩ := env_gh (k := k) hrs hg (d := st.data)
  have h4 : E.regions[4]? = some (g 26, 12) := by rw [hreg]; rfl
  have H := hS.step.held
  have hnwS : NoWrap r.c.sa 272 := H.disj.1 _ List.mem_cons_self
  have hfb := fix_block hlt
  have hnwF : NoWrap hc.x.fixups.ptr (12 * hc.x.fixups.cap.toNat) :=
    H.disj.1 _ (mem_segRegions hfb)
  have hcaps := H.caps
  obtain ⟨hk, hso⟩ := leaf_same hA hm hok
  have hpi : i < hc.x.pending.cap.toNat := by rw [hph]; exact lt_of_lt_of_le hi hPI.1
  obtain ⟨w0, w4⟩ := hPI.2 i hi
  have hcell := word4_lt w4
  have hfield := byte_lt w0
  -- The writes.
  have hmem := W.mBody
  have e45 : E.vars 45 = BitVec.ofNat 64 (r.s.seg.rows r.t) := hL.2.2.2.2.trans (by rw [r.sB_rows])
  have wRow : WordAt d'.dmem (g 26 + BitVec.ofNat 64 0) 4 (r.s.seg.rows r.t) :=
    Pool.Fixups.wordAt_of_write hm h4 (r := 4) (off := 0) (n := 4) (by decide)
      (v := .un .trunc .W32 (.var 45))
      (fun i hi ↦ by rw [hmem]; rcases hT with rfl | rfl <;> revert i <;> decide)
      (by show UnOp.apply .trunc .W32 (E.vars 45) = _; rw [e45]; exact trunc32 hrl)
      (by show _ < 256 ^ 4; omega) (by decide)
  have wCell : WordAt d'.dmem (g 26 + BitVec.ofNat 64 4) 4 (r.P0[i]'hi).2 :=
    Pool.Fixups.wordAt_of_write hm h4 (r := 4) (off := 4) (n := 4) (by decide)
      (v := .un .trunc .W32 (.var 47))
      (fun i hi ↦ by rw [hmem]; rcases hT with rfl | rfl <;> revert i <;> decide)
      (by show UnOp.apply .trunc .W32 (E.vars 47) = _; rw [show E.vars 47 = g 47 from rfl, h47]
          exact trunc32 hcell)
      (by show _ < 256 ^ 4; omega) (by decide)
  have wField : WordAt d'.dmem (g 26 + BitVec.ofNat 64 8) 1 (r.P0[i]'hi).1 :=
    Pool.Fixups.wordAt_of_write hm h4 (r := 4) (off := 8) (n := 1) (by decide)
      (v := .un .trunc .W8 (.var 46))
      (fun i hi ↦ by rw [hmem]; rcases hT with rfl | rfl <;> revert i <;> decide)
      (by show UnOp.apply .trunc .W8 (E.vars 46) = _; rw [show E.vars 46 = g 46 from rfl, h46]
          exact trunc8 hfield)
      (by show _ < 256 ^ 1; omega) (by decide)
  have wTbl : WordAt d'.dmem (g 26 + BitVec.ofNat 64 9) 1 r.t :=
    Pool.Fixups.wordAt_of_write hm h4 (r := 4) (off := 9) (n := 1) (by decide) (v := .lit T.tb)
      (fun i hi ↦ by rw [hmem]; rcases hT with rfl | rfl <;> revert i <;> decide)
      (by show BitVec.ofNat 64 T.tb = _; rw [← hTr, RC.T, tblOf_tb])
      (by have := r.t_lt; show _ < 256 ^ 1; omega) (by decide)
  have wLen : WordAt d'.dmem (r.c.sa + BitVec.ofNat 64 40) 8 ((r.D i).seg.fixups.size + 1) :=
    Pool.Fixups.wordAt_of_write hm h1 (r := 1) (off := 40) (n := 8) (by decide)
      (v := .bin .add .W64 (.var 42) (.lit 1))
      (fun i hi ↦ by rw [hmem]; rcases hT with rfl | rfl <;> revert i <;> decide)
      (by show BinOp.apply .add .W64 (E.vars 42) _ = _
          rw [show E.vars 42 = g 42 from rfl, hL.2.1]; exact add1_64 _)
      (by show _ < 256 ^ 8; have := hcaps.2.1; omega) (by decide)
  -- The fixup.
  have hf : FixupAt d'.dmem (g 26) (r.sB.fixupOf r.t (r.P0[i]'hi)) := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at wRow
    exact ⟨by rw [SegMem.fixupOf, r.sB_rows]; exact wRow, wCell, wField, wTbl, r.t_lt⟩
  -- Memory changed only in the length and the slot.
  have hcls : ∀ a, InLim E limBody a →
      InRange (r.c.sa + 40#64) 8 a ∨ InRange (g 26) 12 a := fun a ha ↦ by
    obtain ⟨q, hq, hin⟩ := inLim_range ha
    simp only [limBody, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> dsimp only at hin
    · rw [Env.base_eq h1] at hin; exact .inl hin
    · rw [Env.base_eq h4, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hin
      exact .inr (inRange_of_off (o := 0) (k := 10) (hA.wf.noWrap 4 _ _ h4) (by decide)
        (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hin))
  have H2 := H.fixupPush hk hlt (hso.mono fun a ha ↦ by rw [← h26]; exact hcls a ha)
    (by simpa using wLen) (by rw [← h26]; exact hf)
  rw [← RC.D_succ r hi] at H2
  have hSeg : r.Seg σc hc (r.D (i + 1)) tbc d' :=
    leaf_seg P hrs (rsp_cuts _ (by rcases hT with rfl | rfl <;> simp [cuts])) hA hS hm hok
      (by decide) (fun a ha ↦ by
        obtain ⟨q, hq, hin⟩ := inLim_range ha
        have hq' : q = (4, 0, 10) := by simpa [limBody] using hq
        subst hq'
        dsimp only at hin
        rw [Env.base_eq h4, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h26] at hin
        exact .inr (.inl ⟨_, hfb, inRange_of_off hnwF (o := 12 * (r.D i).seg.fixups.size)
          (k := 10) (by omega) hin⟩))
      (by rw [RC.D_succ r hi]) (by rw [RC.D_succ r hi]) H2
  refine ⟨hi, σc, hc, tbc, hSeg, hph, hPI.1, PendingAt.agree hPI.2 (AgreeAt.of_inRange
    fun p hp ↦ hso p fun ha ↦ ?_)⟩
  have hpb := pend_block (hc := hc) hpi
  have hin : InRange hc.x.pending.ptr (8 * hc.x.pending.cap.toNat) p := by
    rw [hph]; have := hPI.1; unfold InRange at hp ⊢; omega
  rcases hcls p ha with h | h
  · exact blk_not_seg hS hpb hin (inRange_of_off hnwS (o := 40) (k := 8) (by decide) h)
  · rw [h26] at h
    have hnwP : NoWrap hc.x.pending.ptr (8 * hc.x.pending.cap.toNat) :=
      H.disj.1 _ (mem_segRegions hpb)
    exact not_inRange_of_apart' hnwP hnwF (pend_fix_apart H (by omega) (by omega)) hin
      (inRange_of_off hnwF (by omega) h)

/-- `8 N` below `2^64`: the pending counts fit their block. -/
theorem P0_fit (hA : r.At k (bodyCut T) (r.qBody ph i) g st) :
    8 * r.P0.size < 2 ^ 64 := by
  obtain ⟨-, -, -, ⟨σc, hc, tbc, hS, hph, hPI, -⟩, -⟩ := hA.p
  have := hS.step.held.caps.2.2
  rw [hph] at this
  have := hPI.1
  omega

/-- **A fixup's store, the last pending count**: the drain's end. -/
theorem body_done (P : r.Pre) (hT : T = mulT ∨ T = xorT) (hTr : r.T = T)
    (hrl : r.s.seg.rows r.t < 2 ^ 32) (W : TblW T) {st' : MachineState}
    (hA : r.At k (bodyCut T) (r.qBody ph i) g st)
    (hm : Match ((bodyCut T).envAt k g st.data) W.body st'.data)
    (hc : CondsOk ((bodyCut T).envAt k g st.data) [(endC, true)])
    (hpc : st'.pc = Host.addrOf (k + (drainedCut T).i)) :
    r.At k (drainedCut T) r.qDrained (gOf [] ((bodyCut T).envAt k g st.data)) st' := by
  obtain ⟨hg, -, -, -, hL, -⟩ := hA.p
  have hchk := W.ok
  simp only [drainOk, drainChecks, List.all_cons, List.all_nil, id_eq, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨-, -, -, -, -, -, ⟨hok, hcov⟩, -⟩ := hchk
  obtain ⟨hi, σc, hc', tbc, hSeg, -, -⟩ := body_seg P hT hTr hrl W hA hm hok
  have he : endC.eval ((bodyCut T).envAt k g st.data) = true := hc.1
  rw [endC_eval hi hL.1 hL.2.2.2.1 (P0_fit hA)] at he
  have hN : i + 1 = r.P0.size := of_decide_eq_true he
  refine next hA hm hpc hok hcov (by rcases hT with rfl | rfl <;> decide) (by decide)
    (fresh2_none (by simp [drainedCut, mkCut, rs0])) (fun q hq ↦ by simp [drainedCut, mkCut] at hq)
    rfl ⟨⟨σc, hc', tbc, by rw [← hN]; exact hSeg, trivial⟩, hL.2.2.2.2⟩

/-- **A fixup's store, more pending counts**: the drain's head at pass `i + 1`. -/
theorem body_loop (P : r.Pre) (hT : T = mulT ∨ T = xorT) (hTr : r.T = T)
    (hrl : r.s.seg.rows r.t < 2 ^ 32) (W : TblW T) {st' : MachineState}
    (hA : r.At k (bodyCut T) (r.qBody ph i) g st)
    (hm : Match ((bodyCut T).envAt k g st.data) W.body st'.data)
    (hc : CondsOk ((bodyCut T).envAt k g st.data) [(endC, false)])
    (hpc : st'.pc = Host.addrOf (k + (loopCut T).i)) :
    r.At k (loopCut T) (r.qLoop ph (i + 1)) (gOf σNext ((bodyCut T).envAt k g st.data)) st' := by
  obtain ⟨hg, -, -, -, hL, -⟩ := hA.p
  set E := (bodyCut T).envAt k g st.data with hE
  have hchk := W.ok
  simp only [drainOk, drainChecks, List.all_cons, List.all_nil, id_eq, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨-, -, -, -, -, ⟨hok, hcov⟩, -⟩ := hchk
  obtain ⟨hi, σc, hc', tbc, hSeg, hph, hPI⟩ := body_seg P hT hTr hrl W hA hm hok
  have he : endC.eval E = false := hc.1
  rw [endC_eval hi hL.1 hL.2.2.2.1 (P0_fit hA)] at he
  have hN : i + 1 < r.P0.size := by have := of_decide_eq_false he; omega
  set g' := gOf σNext E with hg'
  have hg2 : r.Gh g' := gh_of (k := k) (A := bodyCut T) (d := st.data) (by decide) hg
  have h25 : g' 25 = ph.ptr + BitVec.ofNat 64 (8 * (i + 1)) :=
    (gOf_of (σ := σNext) (E := E) (j := 25) rfl).trans hL.1
  have h41 : g' 41 = ph.ptr + BitVec.ofNat 64 (8 * (i + 1 + 1)) := by
    rw [hg', gOf_of (σ := σNext) (j := 41) rfl]
    show BinOp.apply .add .W64 (E.vars 41) (BitVec.ofNat 64 8) = _
    rw [show E.vars 41 = g 41 from rfl, hL.1, add64, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  have hfx : (r.D (i + 1)).seg.fixups.size = (r.D i).seg.fixups.size + 1 := by
    rw [r.D_fixups _ (by omega), r.D_fixups _ (by omega)]; omega
  have hpi : i + 1 < hc'.x.pending.cap.toNat := by rw [hph]; exact lt_of_lt_of_le hN hPI.1
  refine next hA hm hpc hok hcov (by rcases hT with rfl | rfl <;> decide) (by decide)
    (fresh2_blockCell (B := loopCut T) (more := []) P hSeg (by decide) rfl
      (by rcases hT with rfl | rfl <;> decide) (by rcases hT with rfl | rfl <;> decide) hg2
      (fun q hq ↦ by cases hq) (pend_block hpi) (o := 8 * (i + 1)) (by dsimp only; omega)
      (by show g' 25 = _; rw [h25, hph])) ?_ rfl
    ⟨hN, ⟨σc, hc', tbc, hSeg, hph, hPI, trivial⟩, h41, ?_, ?_,
      (Reads.RC.gOf_keep rfl).trans hL.2.2.2.1, (Reads.RC.gOf_keep rfl).trans hL.2.2.2.2⟩
  · intro q hq
    simp only [loopCut, mkCut, List.mem_singleton] at hq
    subst hq
    have hreg := regions_gh (k := k) (B := loopCut T) (more := [(25, 8)]) rfl hg2 (d := st'.data)
    show g' 41 = ((loopCut T).envAt k g' st'.data).base 3 + BitVec.ofInt 64 8
    rw [Env.base_eq (by rw [hreg]; rfl), h41, h25]
    exact alias8 _ _
  · rw [gOf_of (σ := σNext) (j := 42) rfl, hfx]
    show BinOp.apply .add .W64 (E.vars 42) (BitVec.ofNat 64 1) = _
    rw [show E.vars 42 = g 42 from rfl, hL.2.1]; exact add1_64 _
  · rw [gOf_of (σ := σNext) (j := 43) rfl, hfx]
    show BinOp.apply .add .W64 (E.vars 43) (BitVec.ofNat 64 12) = _
    rw [show E.vars 43 = g 43 from rfl, hL.2.2.1, addNat64]
    congr 1

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
