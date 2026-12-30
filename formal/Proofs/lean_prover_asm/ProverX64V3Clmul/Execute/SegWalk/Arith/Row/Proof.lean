module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Bump
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.TblW
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Contract
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.ToRow
public import ProverX64V3Clmul.Execute.SegWalk.RunStep
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the piece's contract

`RowSpec`: from `row`'s entry (directive 9257) under `RowPre`, `bump(c)` (`to_tag`), then the op's
table's drain and the row's push (`RowKit.DC.row_run` on `tblOf isXor`, `tblW isXor`), to the back
edge (9534) with `OpNext` to `rowOut` (`end_next`), or a stop entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC DC dirtyMiss)
open ProverX64V3Clmul.Execute.SegWalk.RowKit.RC (env_gh frame_nums rsp_at)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

/-! ## The back edge -/

public section

variable [Host] {ρ : RunCfg} {k : Nat} {r : DC}

omit [Host] in
/-- The next pc, `pc + 1` at 32 bits. -/
theorem pc1_eval {pc : Nat} (h : pc + 1 < 2 ^ 32) :
    (BinOp.apply .add .W32 (UnOp.apply (.bytes 0 4) .W64 (BitVec.ofNat 64 pc))
      (BitVec.ofNat 64 1)).toNat % 2 ^ 32 = pc + 1 := by
  have hb : Sym.bytesOf (BitVec.ofNat 64 pc) 0 4 = BitVec.ofNat 64 pc := by
    unfold Sym.bytesOf
    rw [FrameAddress.toNat_ofNat_lt (by omega), Nat.mul_zero, Nat.pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt (show pc < 2 ^ (8 * 4) by omega)]
  simp only [BinOp.apply, UnOp.apply, ext, Sym.low, Width.bits, hb, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **A dirty frame byte at a cut of the piece is `fw`'s.** -/
theorem dirty_fw {r : RC} (P : r.Pre) {B : Cut2} (hrsB : B.rs = RowKit.rs0 ++ [])
    (hd : ∀ q ∈ B.dirty, q ∈ [(0, 0, 8), (0, 56, 64), (0, 104, 112), (0, 200, 304), (1, 0, 272),
      (0, 32, 56), (0, 1160, 1224)] ∨ q = (0, 40, 48)) {g : Nat → BitVec 64} (hg : r.Gh g)
    {d : MachineData} {p : BitVec 64} (hf : InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p)
    (hp : InLim (B.envAt k g d) B.dirty p) : fw r.c p := by
  have HF := P.op.toHFrame
  obtain ⟨h0, h1, -, -, -⟩ := env_gh (k := k) hrsB hg (d := d)
  obtain ⟨h8, e8, htop⟩ := frame_nums P.toLoc
  obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := hp
  have fwr : ∀ {o n : Nat}, (o, n) ∈ [(24, 24), (48, 8), (64, 16), (96, 8), (112, 1), (144, 32),
      (192, errBytes), (472, 8), (528, 4), (rowsOff 0, 64), (2048, 32)] → 0 < n → o + n ≤ 2800 →
      r.c.R.toNat + o ≤ p.toNat → p.toNat < r.c.R.toNat + o + n → fw r.c p :=
    fun hm hn hle h1' h2' ↦ .inr ⟨_, hm, by
      obtain ⟨hnw, he, -⟩ := frame_range HF hn hle
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, he]; exact ⟨h1', h2'⟩⟩
  replace hq := hd q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> dsimp only at hb hlo hhi
  all_goals try (rw [h0, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; rw [e8] at hlo hhi)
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
  · exact fwr (o := 24) (n := 24) (by simp) (by decide) (by decide) (by omega) (by omega)
  · exact fwr (o := rowsOff 0) (n := 64) (by simp) (by decide) (by decide)
      (by unfold rowsOff rowsOffs; simp; omega) (by unfold rowsOff rowsOffs; simp; omega)
  · exact fwr (o := 24) (n := 24) (by simp) (by decide) (by decide) (by omega) (by omega)

/-- **A frame byte outside `fw` at the back edge** holds the handler's entry's. -/
theorem end_keep (P : r.Pre) (hfw : r.fw = fw r.c) {g : Nat → BitVec 64} {st : MachineState}
    {Q : (Nat → BitVec 64) → MachineData → Prop} (hA : r.At k endCut Q g st)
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
    (hA : r.At k endCut r.qEnd g st) :
    OpNext r.c (fw r.c) (r.sD.row r.t) (r.c.pc + 1) r.c.fp r.t fs st.data := by
  obtain ⟨hg, hdf, -⟩ := hA.p
  obtain ⟨b, σc, x, -, RA, OS, hnew⟩ := DC.end_facts P hA
  rw [r.sR_eq] at RA OS
  have hrs : endCut.rs = RowKit.rs0 ++ [] := rfl
  refine ⟨⟨rsp_at hrs rfl hA, hdf, fun p hf hn ↦ end_keep P hfw hA hf hn,
    ((hA.m.regs .r15 _ rfl).trans (hA.fixed.regs .r15)).trans P.mid.r15⟩,
    ?_, ?_, ⟨σc, b.h1, b.tb1, _, OS, RA, hnew fs hfs⟩⟩
  · show (st.data.regs.get64 .rbp).toNat % 2 ^ 32 = _
    rw [hA.m.regs .rbp _ rfl]
    show (BinOp.apply .add .W32 (UnOp.apply (.bytes 0 4) .W64 (g 33)) (BitVec.ofNat 64 1)).toNat %
      2 ^ 32 = _
    rw [hg.pc]
    exact pc1_eval hpc1
  · have HF := P.op.toHFrame
    refine P.op.opLocals.fp32.of_agree fun i hi ↦ ?_
    rw [show (124#64 : BitVec 64) = BitVec.ofNat 64 124 from rfl, RowKit.add_lit_ofNat]
    have hin : InRange (r.c.R + BitVec.ofNat 64 (124 + i)) 1 (r.c.R + BitVec.ofNat 64 (124 + i)) := by
      have := inRange_off0 (b := r.c.R + BitVec.ofNat 64 (124 + i)) (n := 1) (i := 0) (by decide)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    refine end_keep P hfw hA ((frame_range HF (o := 124 + i) (k := 1) (by decide)
      (by omega)).2.2 _ hin) ?_
    have hp := frame_in HF (o := 124 + i) (k := 1) (by decide) (by omega) hin
    rintro (h | ⟨q, hq, h⟩)
    · unfold InRange at h
      have e8 : r.c.R + BitVec.ofNat 64 (124 + i) - (r.c.R - 8#64) =
          BitVec.ofNat 64 (124 + i + 8) := by
        rw [BitVec.ofNat_add (124 + i)]; ring
      rw [e8, FrameAddress.toNat_ofNat_lt (by omega)] at h
      omega
    · simp only [show rowsOff 0 = 1152 by decide, errBytes, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · have := frame_in HF (by decide) (by decide) h
        omega

end

/-! ## The piece -/

public section

variable [Host] {ρ : RunCfg} {k : Nat}

omit [Host] in
/-- `rowOut` is `row(t)` of `bump(c)`'s machine, `t` the op's table. -/
theorem rowOut_eq (isXor : Bool) (s : SegMem GPow) (ac : Nat) :
    rowOut isXor s ac = (RowKit.Bump.sB s ac).row (tblOf isXor).t := by
  cases isXor <;> rfl

omit [Host] in
theorem tblOf_mem : ∀ b, tblOf b ∈ [mulT, xorT]
  | true => by simp [tblOf]
  | false => by simp [tblOf]

omit [Host] in
theorem tblOf_flds : ∀ b, (tblOf b).flds = rowFlds
  | true => rfl
  | false => rfl

omit [Host] in
theorem tblOf_t : ∀ b : Bool, (tblOf b).t = if b then 0 else 1
  | true => rfl
  | false => rfl

/-- **`row`'s contract** (9257 → 9534). -/
theorem row_spec (hR : ρ.Ok) (hF : ρ.Full) {c : OpCtx} (hI : HIn ρ c.toHCtx) (hp : Placed code k) {isXor : Bool} (hC : Callees ρ c.rt c.S) :
    Arith.RowSpec ρ k c isXor := by
  intro hop hpc1 hrl hcn ac ks s m hsr hroom hpre
  obtain ⟨σ, h, tb, B⟩ := bpre_of hop hpre
  have hI1 : HIn ρ (rc c s m σ h tb).ctx := hI.of_segStep hop.toPieceCore B.pre.step hsr (hroom.mono (Nat.le_refl _) (by decide))
  have hC' : RowKit.Callees ρ (tblOf isXor) c.rt c.S := ⟨hC.fixup, by cases isXor <;> exact hC.chunks,
    hC.malloc⟩
  rw [rowOut_eq]
  refine (to_tag hR hF hI1 B hp hC.over hC.pend hpre.acW hpre.acW48 hpre.tag hpre.rbx).bindR fun st h ↦ ?_
  rcases h with ⟨g, hA⟩ | h
  · obtain ⟨hg, -⟩ := hA.p
    obtain ⟨hrsp, hr15⟩ := tagC_ok _ (tblOf_mem isXor)
    have hdT : (tagC (tblOf isXor)).dirty = RowKit.kitDirty ++ arithDirty ++ [] := by
      cases isXor <;> rfl
    have hrl' : s.seg.rows (tblOf isXor).t < 2 ^ 32 := by
      have e1 := B.pre.rows.counts (tblOf isXor).t (tblOk isXor).ht
      have e2 := B.pre.op.rows.counts (tblOf isXor).t (tblOk isXor).ht
      show s.seg.rows (tblOf isXor).t < 2 ^ 32
      rw [← e1, e2]
      cases isXor <;> exact hrl
    obtain ⟨σ', h', tb', g', P, hnR, wc, hkc, hA'⟩ := RowKit.RC.BPre.to_row (tblOk isXor) B hA hrsp hr15
      (by cases isXor <;> decide) (.inl (tblOf_lenS isXor))
      (fun p hf hp ↦ dirty_fw B.pre rfl (by cases isXor <;> decide) hg hf hp) (o := 32)
      (List.mem_append_right _ List.mem_cons_self) hrl'
    have hmiss : ∀ o n, dirtyMiss (RowKit.kitDirty ++ arithDirty ++ []) o n = true →
        dirtyMiss (tagC (tblOf isXor)).dirty o n = true := fun o n h ↦ by rw [hdT]; exact h
    have hoff : ∀ o n, dirtyMiss (RowKit.kitDirty ++ tblDirty) o n = true →
        RowKit.offDirty (tblOf isXor) o n = true := fun o n h ↦ by
      cases isXor <;> exact h
    have wa := RowKit.RC.At.keepWord B.pre.toLoc (B := tagC (tblOf isXor)) rfl hA
      (o := 144) hpre.cnts.a (by decide) (hmiss _ _ (by decide))
    have wb := RowKit.RC.At.keepWord B.pre.toLoc (B := tagC (tblOf isXor)) rfl hA
      (o := 24) hpre.cnts.b (by decide) (hmiss _ _ (by decide))
    have wfp := P.toLoc.keepWord (o := 124) rfl hop.opLocals.fp32
    have wn := P.toLoc.keepWord (o := 816) rfl hop.opLocals.cnt
    have hsrc := DC.drow_src (r := RowKit.rowDC (rc c s m σ h tb) (tblOf isXor) (tblOk isXor) ac st.data σ' h' tb')
      (os := [144, 24, 32]) (cs := [ks.1, ks.2, ProverAsm.Model.Segments.segCnt s ac])
      (tblOf_flds isXor) (.inr rfl) rfl (lt_trans (Nat.lt_succ_self _) hpc1) (hoff _ _ (by decide))
      (hoff _ _ (by decide)) wfp wn hcn (fun i hi ↦ by
        match i, hi with
        | 0, _ => exact ⟨⟨by decide, hoff _ _ (by decide)⟩, wa, hpre.cnts.aLt⟩
        | 1, _ => exact ⟨⟨by decide, hoff _ _ (by decide)⟩, wb, hpre.cnts.bLt⟩
        | 2, _ => exact ⟨⟨by decide, hoff _ _ (by decide)⟩, wc, hkc⟩)
    have hI2 : HIn ρ (RowKit.rowDC (rc c s m σ h tb) (tblOf isXor) (tblOk isXor) ac st.data σ' h' tb').toRC.ctx :=
      hI.of_segStep hop.toPieceCore P.step (hsr.trans (SegMem.bump_ranges s ac)) (hroom.uses (n := 1) (k := 0) (r := 1) (j := 1) (.bump s hpre.acLt))
    refine (DC.row_run hR hF hI2 rfl P hp rfl (tblW isXor) hC' hnR hA').monoR fun st' h' ↦ ?_
    rcases h' with ⟨g', hE⟩ | h'
    · rw [endCut_eq] at hE
      have := end_next P rfl hpc1 hsrc hE
      rw [← tblOf_t]
      exact .inl ⟨hE.pc, this⟩
    · exact .inr h'
  · exact .done _ (.inr h)

end

#guard_axioms row_spec

/-! ## Satisfiability: `RowSpec`'s bounds and both ways of the push hold for some row counts -/

/-- The bounds `row_spec` assumes hold (pc `0`, no rows), and the two ways of the push occur: row `0`
opens a chunk (`n % 2^14 = 0`), row `1` goes to the last one. -/
theorem row_bounds_sat : (0 + 1 < 2 ^ 32 ∧ (0 : Nat) < 2 ^ 32) ∧ 0 % chunkRows = 0 ∧
    1 % chunkRows ≠ 0 := by decide

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
