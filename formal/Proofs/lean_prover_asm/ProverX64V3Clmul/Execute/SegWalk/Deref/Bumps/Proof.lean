module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Bumps.Bump2
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Bumps.TblW
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Pieces
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.ToRow
public import ProverX64V3Clmul.Execute.SegWalk.Set.Row.Proof
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `bumps`: the piece's contract

`bumps_spec`: from the bumps' entry (directive 8317) under `BumpsPre`, `bump(a2)` (`to_tag`), a
bump after a bump (`RowKit.RC.BPre.next`), `bump(a3)` (`to_tag2`), then table `3`'s drain and the
row's push (`RowKit.DC.row_run` on `derefT`, `derefW`), to the back edge (9534) with `OpNext` to
`bumpsRow s a2 a3` (`end_next`), or a stop entry: `Pieces.lean`'s `BumpsSpec`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Bumps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC DC Callees rs0 dirtyMiss)
open ProverX64V3Clmul.Execute.SegWalk.RowKit.RC (env_gh frame_nums rsp_at base_gh)
open ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump (sB)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The bumps' callees' contracts**: `bump`'s (`Segment::over`, `grow_one` of the pending
counts) and table `3`'s row's (`RowKit.Callees`). -/
structure BumpsCallees [Host] (E : RunCfg) (rt : Runtime) (S : Nat) : Prop extends Callees E derefT rt S where
  over : OverE E rt S
  pend : GrowOneE E Arith.Reads.RC.pendGrowLabel 8 4 rt S

/-- The dirty ranges of the piece's cuts without new regions. -/
def cutDirty : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 56, 64), (0, 104, 112), (0, 200, 304), (1, 0, 272), (0, 40, 48), (0, 72, 80),
    (0, 1256, 1288)]

end

/-! ## The frame -/

public section

variable [Host] {k : Nat} {r : RC}

/-- **A dirty frame byte at a cut without new regions is `fw`'s.** -/
theorem dirty_fw (P : r.Pre) {B : Cut2} (hrs : B.rs = rs0 ++ []) (hd : ∀ q ∈ B.dirty, q ∈ cutDirty)
    {g : Nat → BitVec 64} (hg : r.Gh g) {d : MachineData} {p : BitVec 64}
    (hf : InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p)
    (hp : InLim (B.envAt k g d) B.dirty p) : fw r.c p := by
  have HF := P.op.toHFrame
  obtain ⟨h0, h1, -, -, -⟩ := env_gh (k := k) hrs hg (d := d)
  obtain ⟨h8, e8, htop⟩ := frame_nums P.toLoc
  obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := hp
  have fwr : ∀ {o n : Nat}, (o, n) ∈ [(24, 16), (48, 8), (64, 8), (96, 8), (112, 8), (144, 1),
      (160, 8), (192, errBytes), (528, 32), (rowsOff 3, 32)] → 0 < n → o + n ≤ 2800 →
      r.c.R.toNat + o ≤ p.toNat → p.toNat < r.c.R.toNat + o + n → fw r.c p :=
    fun hm hn hle h1' h2' ↦ .inr ⟨_, hm, by
      obtain ⟨hnw, he, -⟩ := Arith.frame_range HF hn hle
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, he]; exact ⟨h1', h2'⟩⟩
  replace hq := hd q hq
  simp only [cutDirty, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hb hlo hhi
  all_goals try (rw [h0, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb
                 rw [e8] at hlo hhi)
  · refine .inl ?_
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8]
    omega
  · exact fwr (o := 48) (n := 8) (by simp) (by decide) (by decide) (by omega) (by omega)
  · exact fwr (o := 96) (n := 8) (by simp) (by decide) (by decide) (by omega) (by omega)
  · exact fwr (o := 192) (n := errBytes) (by simp) (by decide) (by decide) (by omega)
      (by unfold errBytes; omega)
  · rw [h1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hnwS : NoWrap r.c.sa 272 := P.on.held.disj.1 _ List.mem_cons_self
    exact absurd ((ProverX64V3Clmul.Runtime.inRange_iff hnwS).2 ⟨by omega, by omega⟩)
      (not_inRange_of_apart' P.fr.noWrap hnwS (P.fr.seg _ List.mem_cons_self) hf)
  · exact fwr (o := 24) (n := 16) (by simp) (by decide) (by decide) (by omega) (by omega)
  · exact fwr (o := 64) (n := 8) (by simp) (by decide) (by decide) (by omega) (by omega)
  · exact fwr (o := rowsOff 3) (n := 32) (by simp) (by decide) (by decide)
      (by unfold rowsOff rowsOffs; simp; omega) (by unfold rowsOff rowsOffs; simp; omega)

end

/-! ## The back edge -/

public section

variable [Host] {k : Nat} {r : DC}

/-- **A frame byte outside `fw` at the back edge** holds the handler's entry's. -/
theorem end_keep (P : r.Pre) (hfw : r.fw = fw r.c) {g : Nat → BitVec 64} {st : MachineState}
    {Q : (Nat → BitVec 64) → MachineData → Prop} (hA : r.At k (RowKit.endCut derefT) Q g st)
    {p : BitVec 64} (hf : InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p) (hn : ¬ fw r.c p) :
    st.data.dmem.get? p = r.c.m0.dmem.get? p := by
  obtain ⟨hg, -, -⟩ := hA.p
  have hO : ¬ r.O p := DC.frame_not_O P hf
  have hU : ¬ Unm r.m p := not_isNone_of_isSome (mapped_byte P.fr.mapped hf)
  rw [hA.frame p fun h ↦ by
    rcases h with h | (h | h) | h | h
    · exact hn (dirty_fw (r := r.toRC) P rfl (by decide) hg hf h)
    · exact hO h
    · exact hU h
    · exact hO h
    · exact hU h]
  exact P.mid.keep p hf (by rw [hfw]; exact hn)

/-- **The back edge**: `OpNext` to the row's machine `sD.row t`, the row's fields `fs` from the
drain's start (`Src`). -/
theorem end_next (P : r.Pre) (hfw : r.fw = fw r.c)
    (hpc1 : r.c.pc + 1 < 2 ^ 32) {fs : List (Nat × Nat × Nat)} (hfs : r.Src fs) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k (RowKit.endCut derefT) r.qEnd g st) :
    OpNext r.c (fw r.c) (r.sD.row r.t) (r.c.pc + 1) r.c.fp r.t fs st.data := by
  obtain ⟨hg, hdf, -⟩ := hA.p
  obtain ⟨b, σc, x, -, RA, OS, hnew⟩ := DC.end_facts (T := derefT) P hA
  rw [r.sR_eq] at RA OS
  have hrs : (RowKit.endCut derefT).rs = RowKit.rs0 ++ [] := rfl
  refine ⟨⟨rsp_at hrs rfl hA, hdf, fun p hf hn ↦ end_keep P hfw hA hf hn,
    ((hA.m.regs .r15 _ rfl).trans (hA.fixed.regs .r15)).trans P.mid.r15⟩,
    ?_, ?_, ⟨σc, b.h1, b.tb1, _, OS, RA, hnew fs hfs⟩⟩
  · show (st.data.regs.get64 .rbp).toNat % 2 ^ 32 = _
    rw [hA.m.regs .rbp _ rfl]
    show (BinOp.apply .add .W32 (UnOp.apply (.bytes 0 4) .W64 (g 33)) (BitVec.ofNat 64 1)).toNat %
      2 ^ 32 = _
    rw [hg.pc]
    exact Set.Row.pc1_eval hpc1
  · refine P.op.opLocals.fp32.of_agree fun i hi ↦ ?_
    rw [show (124#64 : BitVec 64) = BitVec.ofNat 64 124 from rfl, RowKit.add_lit_ofNat]
    have hk := keep_byte P.op (m := st.data) (o := 124 + i)
      ⟨rsp_at hrs rfl hA, hdf, fun p hf hn ↦ end_keep P hfw hA hf hn,
        ((hA.m.regs .r15 _ rfl).trans (hA.fixed.regs .r15)).trans P.mid.r15⟩ rfl (by omega)
      fun q hq ↦ by
        simp only [show rowsOff 3 = 1248 by decide, errBytes, List.mem_cons, List.not_mem_nil,
          or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
          omega
    exact hk

end

/-! ## The piece -/

public section

variable [Host] {k : Nat}

omit [Host] in
theorem ofNat_of_toNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  subst h; apply BitVec.eq_of_toNat_eq; simp

omit [Host] in
/-- The machine after the two bumps and the row, by the row's machines. -/
theorem bumpsRow_eq (s : SegMem GPow) (a2 a3 : Nat) : bumpsRow s a2 a3 = (sB (sB s a2) a3).row 3 := by
  unfold sB bumpsRow
  rfl

/-- **Room after the first bump, and after both.** -/
theorem bumps_room {E : RunCfg} {s : SegMem GPow} (hroom : Room E s 1 3) {a2 a3 : Nat} (h2 : a2 < ProverAsm.Model.Execute.maxCells) (h3 : a3 < ProverAsm.Model.Execute.maxCells) :
    Room E (sB s a2) 1 1 ∧ Room E (sB (sB s a2) a3) 1 1 :=
  ⟨(hroom.uses (n := 1) (k := 0) (r := 2) (j := 1) (.bump s h2)).mono (by decide) (by decide),
    hroom.uses (n := 1) (k := 0) (r := 1) (j := 2) ((ProverAsm.Model.Segments.Uses.bump s h2).trans (.bump _ h3))⟩

/-- **The back edge, on the handler's own terms**: the context `c` and the machine `S` before the row, by equations. -/
theorem end_next_of {r : DC} {c : OpCtx} {S : SegMem GPow} (P : r.Pre) (hc : r.c = c) (hfw : r.fw = fw c) (ht : r.t = 3) (hS : r.sD = S)
    (hpc1 : c.pc + 1 < 2 ^ 32) {fs : List (Nat × Nat × Nat)} (hfs : r.Src fs) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k (RowKit.endCut derefT) r.qEnd g st) : OpNext c (fw c) (S.row 3) (c.pc + 1) c.fp 3 fs st.data := by
  subst hc hS
  have h := end_next P hfw hpc1 hfs hA
  rwa [ht] at h

omit [Host] in
/-- The row's machine after a bump after a step to `S`. For a variable `S`: for a `sB` in its place, `rfl` unfolds the bumps. -/
theorem rowDC_sD [Kraken.Labels] (r : RC) (S : SegMem GPow) {d d' : MachineData} {σ σ' : RtState} {h h' : SegHdrs} {tb tb' : Option GPowHdr} {T : RowKit.DT} {hT : T.Ok} {a : Nat} :
    (RowKit.rowDC (r.after S d σ h tb) T hT a d' σ' h' tb').sD = sB S a := rfl

/-- **From the second bump's end to the row's** (9534): the counts at `160`, `64` and `32`, the row of table `3`. -/
theorem bumps_row {E : RunCfg} (hR : E.Ok) (hF : E.Full) (hp : Placed code k) {c : OpCtx} (hI : HIn E c.toHCtx) (hC : BumpsCallees E c.rt c.S)
    (hop : OpPre c) (hpc1 : c.pc + 1 < 2 ^ 32) (hrl : c.s.seg.rows 3 < 2 ^ 32) (hcn : c.cnt < 2 ^ 32) (hfit0 : CountsFit 3 c.s)
    {a2 a3 : Nat} {s : SegMem GPow} {m : MachineData} (hpre : BumpsPre c a2 a3 s m) (hrm3 : Room E (sB (sB s a2) a3) 1 1)
    {σ : RtState} {h : SegHdrs} {tb : Option GPowHdr} (B : (rc c s m σ h tb).BPre a2) {g1 : Nat → BitVec 64} {d1 : MachineData} {pc1 : Int64}
    (hA1 : (rc c s m σ h tb).At k tag ((rc c s m σ h tb).qTag a2) g1 ⟨d1, pc1⟩) {σc : RtState} {hc : SegHdrs} {tbc : Option GPowHdr}
    (B2 : ((rc c s m σ h tb).after (sB s a2) d1 σc hc tbc).BPre a3) {g2 : Nat → BitVec 64} {st : MachineState}
    (hA2 : ((rc c s m σ h tb).after (sB s a2) d1 σc hc tbc).At k tag2 (((rc c s m σ h tb).after (sB s a2) d1 σc hc tbc).qTag a3) g2 st) :
    Eventually E.tr
      (fun st ↦ (st.pc = Host.addrOf (k + 9534) ∧
        OpNext c (fw c) (bumpsRow s a2 a3) (c.pc + 1) c.fp 3
          (drowFields c.pc c.fp [ProverAsm.Model.Segments.segCnt c.s (c.fp + opWord c 4 4),
            ProverAsm.Model.Segments.segCnt s a2, ProverAsm.Model.Segments.segCnt (sB s a2) a3] c.cnt) st.data) ∨ E.Stp st) st := by
  let r : RC := rc c s m σ h tb
  obtain ⟨-, -, ⟨-, h90⟩, -⟩ := hA1.p
  let r2 : RC := r.after (sB r.s a2) d1 σc hc tbc
  have hk1 : ProverAsm.Model.Segments.segCnt c.s (c.fp + opWord c 4 4) < 2 ^ 32 := by
    have := hfit0 (c.fp + opWord c 4 4)
    unfold ProverAsm.Model.Segments.segCnt
    omega
  have hk2 : ProverAsm.Model.Segments.segCnt s a2 < 2 ^ 32 := by
    have := hpre.fit a2
    unfold ProverAsm.Model.Segments.segCnt
    omega
  have w1 : WordAt d1.dmem (c.R + BitVec.ofNat 64 160) 8 _ :=
    RowKit.RC.At.keepWord (r := r) B.pre.toLoc (B := tag) rfl hA1 (o := 160) hpre.cntW
  have w2 : WordAt d1.dmem (c.R + BitVec.ofNat 64 64) 8
      (ProverAsm.Model.Segments.segCnt s a2) :=
    RowKit.RC.At.frameWord (r := r) (B := tag) rfl hA1 (o := 64) (v := .var 90)
      (by simp [tag, RowKit.tagOf, RowKit.mkCut, cw1])
      (by show (g1 90).toNat = _
          rw [show g1 90 = _ from h90]
          exact FrameAddress.toNat_ofNat_lt (lt_trans hk2 (by decide)))
      (lt_trans hk2 (by decide))
  have w1' := RowKit.RC.At.keepWord (r := r2) B2.pre.toLoc (B := tag2) rfl hA2 (o := 160) w1
  have w2' := RowKit.RC.At.keepWord (r := r2) B2.pre.toLoc (B := tag2) rfl hA2 (o := 64) w2
  have hrl' : r2.s.seg.rows 3 < 2 ^ 32 := by
    show (sB s a2).seg.rows 3 < 2 ^ 32
    rw [RowKit.sB_rows, hpre.rows]
    exact hrl
  obtain ⟨hg, -⟩ := hA2.p
  obtain ⟨tR, t15, tD, t14⟩ := regs_tag2
  obtain ⟨σ', h', tb', g', P, hnR, wc, hkc, hA'⟩ := RowKit.RC.BPre.to_row (T := derefT)
    (r := r2) (D := dirty2) (ws := cw2) derefOk B2 hA2 tR t15
    (fun p hp ↦ by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨.inl rfl, tD⟩
      · rw [List.mem_singleton.1 hp]
        exact ⟨.inr rfl, t14⟩) (.inr rfl)
    (fun p hf hp ↦ dirty_fw (r := r2) B2.pre rfl (by decide) hg hf hp) (o := 32)
    List.mem_cons_self hrl'
  have wfp := P.toLoc.keepWord (o := 124) rfl hop.opLocals.fp32
  have wn := P.toLoc.keepWord (o := 816) rfl hop.opLocals.cnt
  have hsrc := DC.drow_src (r := RowKit.rowDC r2 derefT derefOk a3 st.data σ' h' tb')
    (os := [160, 64, 32]) (cs := [ProverAsm.Model.Segments.segCnt c.s (c.fp + opWord c 4 4),
      ProverAsm.Model.Segments.segCnt s a2, ProverAsm.Model.Segments.segCnt (sB s a2) a3])
    rfl (.inr rfl) rfl (lt_trans (Nat.lt_succ_self _) hpc1)
    (show RowKit.offDirty derefT 124 4 = true by decide)
    (show RowKit.offDirty derefT 816 8 = true by decide) wfp wn hcn
    (fun i hi ↦ by
      match i, hi with
      | 0, _ => exact ⟨⟨by decide, (show RowKit.offDirty derefT 160 8 = true by decide)⟩, w1', hk1⟩
      | 1, _ => exact ⟨⟨by decide, (show RowKit.offDirty derefT 64 8 = true by decide)⟩, w2', hk2⟩
      | 2, _ => exact ⟨⟨by decide, (show RowKit.offDirty derefT 32 8 = true by decide)⟩, wc, hkc⟩)
  refine (DC.row_run (r := RowKit.rowDC r2 derefT derefOk a3 st.data σ' h' tb') hR hF (P.hin hI (hpre.ranges.trans ((SegMem.bump_ranges s a2).trans (SegMem.bump_ranges _ a3)))
    hrm3) rfl P hp rfl derefW hC.toCallees hnR hA').monoR fun st' h' ↦ ?_
  rcases h' with ⟨g', hE⟩ | h'
  · refine .inl ⟨hE.pc, ?_⟩
    rw [bumpsRow_eq]
    exact end_next_of P rfl rfl rfl (rowDC_sD r (sB s a2)) hpc1 hsrc hE
  · exact .inr h'

/-- **The bumps' contract** (8317 → 9534): `bump(a2)`, `bump(a3)`, the row of table `3`. -/
theorem bumps_spec {E : RunCfg} (hR : E.Ok) (hF : E.Full) (hp : Placed code k) {c : OpCtx} (hI : HIn E c.toHCtx) (hC : BumpsCallees E c.rt c.S) :
    BumpsSpec E k c := by
  intro hop hpc1 hrl hcn hfit0 a2 a3 s m hpre hroom
  obtain ⟨hrm2, hrm3⟩ := bumps_room hroom hpre.a2Lt hpre.a3Lt
  obtain ⟨σ, h, tb, B⟩ := bpre_of hop hpre
  -- `bump(a2)`: the word at `32(%rsp)`, its low 32 bits `a2`.
  have HF := hop.toHFrame
  obtain ⟨W, hW, hlow⟩ := word_of_u32 hpre.a2W fun i hi ↦ by
    have hin : InRange (c.R + 32#64 + BitVec.ofNat 64 i) 1 (c.R + 32#64 + BitVec.ofNat 64 i) := by
      have := inRange_off0 (b := c.R + 32#64 + BitVec.ofNat 64 i) (n := 1) (i := 0) (by decide)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, RowKit.add_lit_ofNat] at hin ⊢
    exact mapped_byte B.pre.fr.mapped
      ((Arith.frame_range HF (o := 32 + i) (k := 1) (by decide) (by omega)).2.2 _ hin)
  have hr12 : reg m .r12 = BitVec.ofNat 64 a2 := ofNat_of_toNat hpre.r12
  have hr14 : reg m .r14 = BitVec.ofNat 64 (a2 + 1) := ofNat_of_toNat hpre.r14
  let r : RC := rc c s m σ h tb
  have hIr : HIn E r.ctx := B.pre.hin hI hpre.ranges (hroom.mono (by decide) (by decide))
  refine (to_tag (r := r) hR hF hIr B hp hC.over hC.pend hW hlow hpre.a3W hpre.a3W48 hr12 hr14).bindR
    fun st h1 ↦ ?_
  rcases h1 with ⟨g1, hA1, hG1⟩ | h1
  · -- a bump after a bump
    obtain ⟨d1, pc1⟩ := st
    have hpc1' : pc1 = Host.addrOf (k + 8377) := hA1.pc
    subst hpc1'
    obtain ⟨rR, rD, r8, r15⟩ := regs_tag
    have hfit : CountsFit 2 r.s := hpre.fit
    have hnb : r.s.seg.nbump + 2 < 2 ^ 8 := by
      show s.seg.nbump + 2 < 2 ^ 8
      rw [hpre.nbump]; decide
    obtain ⟨-, -, -, σc, hc, tbc, hS, -⟩ := hA1.p
    have B2 : (r.after (sB r.s a2) d1 σc hc tbc).BPre a3 :=
      ⟨B.pre.after rfl rR r15 (fun w hw ↦ List.mem_append_left _ hw) hA1
          (fun p hf hp ↦ dirty_fw B.pre rfl (by decide) hA1.p.1 hf hp) hS (RowKit.sB_rows r.s a2),
        hpre.a3Lt, RowKit.fit_bump hfit a2, by
          show (sB r.s a2).seg.nbump + 1 < 2 ^ 8
          rw [RowKit.sB_nbump]; omega⟩
    obtain ⟨hg1, -⟩ := hA1.p
    obtain ⟨-, b1, -⟩ := base_gh (k := k) (B := tag) (more := []) rfl hg1 (d := d1)
    have ha3W48 : WordAt d1.dmem (c.R + 48#64) 8 a3 :=
      RowKit.RC.At.frameWord (o := 48) (n := 8) (v := a3S) rfl hA1 (by simp [tag, RowKit.tagOf,
        RowKit.mkCut]) (by show (g1 38).toNat = a3; rw [hG1.2]
                           exact FrameAddress.toNat_ofNat_of_wordAt hpre.a3W48 le_rfl)
        (FrameAddress.wordAt_lt hpre.a3W48)
    have hrdi : reg d1 .rdi = c.sa := by
      show d1.regs.get64 .rdi = _
      rw [hA1.m.regs .rdi _ rD]
      show (tag.envAt k g1 d1).base 1 + BitVec.ofInt 64 0 = _
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hr8 : reg d1 .r8 = BitVec.ofNat 64 a3 := by
      show d1.regs.get64 .r8 = _
      rw [hA1.m.regs .r8 _ r8]
      exact hG1.2
    have hI2 : HIn E (r.after (sB r.s a2) d1 σc hc tbc).ctx := B2.pre.hin hI (hpre.ranges.trans (SegMem.bump_ranges s a2))
      hrm2
    refine (to_tag2 (r := r.after (sB r.s a2) d1 σc hc tbc) hR hF hI2 B2 hp hC.over hC.pend ha3W48 hrdi
      hr8).bindR fun st h2 ↦ ?_
    rcases h2 with ⟨g2, hA2⟩ | h2
    · exact bumps_row hR hF hp hI hC hop hpc1 hrl hcn hfit0 hpre hrm3 B hA1 B2 hA2
    · exact .done _ (.inr h2)
  · exact .done _ (.inr h1)

end

#guard_axioms bumps_spec

end ProverX64V3Clmul.Execute.SegWalk.Deref.Bumps
