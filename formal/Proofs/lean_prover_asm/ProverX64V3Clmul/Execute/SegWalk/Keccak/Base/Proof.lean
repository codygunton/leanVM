module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Base.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Base.Same
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit.Entry
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Arith
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Err
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the base: `BaseSpec`

`base = at(fp, out)?` (6260): from the rounds' end (`Rounds` of the output, a state after
`keccak_steps`' push), the entry cut `E` (`ErrKit.entry_at`, the words `fp`, the program, the pc,
`out`) and its walk (`wE`):

- `fp + out` below `MAX_CELLS`: at 6768 with `BaseDone`, RCX the base, memory as before
  (`Rounds.of_same`), the model's `cellAt fp out = .ok (fp + out)`;
- past it: `ExecError::new` of `OutOfMemory` (`ErrKit.err_call_at`, the error at `528(%rsp)`), the
  niche's `jne` to `.LBB520_1674` (10506) with `ErrOut` (`ErrKit.err_out`), the model's
  `cellAt fp out = .error .outOfMemory`; or a stop entry in the call.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Base

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Semantics
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (cellAt runAt maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (cellLt cellS gE regions_rs frameBytes)
open ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit (AtL zAt)

public section

/-- `at(fp, out)` below `MAX_CELLS`. -/
theorem cellAt_ok {fp out : Nat} (h : fp + out < maxCells) : cellAt fp out = .ok (fp + out) := by
  unfold cellAt runAt
  split
  · rfl
  · omega

/-- `at(fp, out)` past `MAX_CELLS`: `OutOfMemory`. -/
theorem cellAt_err {fp out : Nat} (h : ¬ fp + out < maxCells) :
    cellAt fp out = .error .outOfMemory := by
  unfold cellAt runAt
  split
  · omega
  · rfl

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}

/-- **A leaf of the base's walk that writes nothing**: still `Rounds`. -/
theorem rounds_leaf {out : Nat} {lanes a : KeccakState} {w : List Nat × UInt64} {s : SegMem GPow} {m : MachineData} (R : Rounds c la hk ks lanes out w s a m) {σ1 : RtState} {h1 : SegHdrs}
    {tb1 : Option GPowHdr} {st1 : MachineState} (hwf : (E.envAt k (gE (zAt c σ1 h1 s tb1 m) out) m).WFRo) (hb : gE (zAt c σ1 h1 s tb1 m) out 17 = c.R - 8#64)
    (hfx : gE (zAt c σ1 h1 s tb1 m) out 15 = reg m .r15) {S : SState} (hm : Match (E.envAt k (gE (zAt c σ1 h1 s tb1 m) out) m) S st1.data) (hw1 : writesWithin S [] = true)
    (hr1 : S.reg .rsp = some (.ptr 0 8)) (h15 : S.reg .r15 = some (.var 15)) : Rounds c la hk ks lanes out w s a st1.data := by
  have hsw := hm.sameOutside_within hwf hw1
  have hd : st1.data.dmem = m.dmem :=
    Std.ExtHashMap.ext_getElem? fun p ↦ by
      rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
      exact hsw p fun ⟨_, hq, _⟩ ↦ by cases hq
  have hb0 : (E.envAt k (gE (zAt c σ1 h1 s tb1 m) out) m).base 0 = c.R - 8#64 := by
    rw [CellsKit.base_rs (k := k) rfl]; exact hb
  have hr : rspOf st1.data = rspOf m := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hr1, R.rsp]
    show (E.envAt k (gE (zAt c σ1 h1 s tb1 m) out) m).base 0 + BitVec.ofInt 64 8 = c.R
    rw [hb0]
    exact BitVec.sub_add_cancel _ _
  have hr15 : reg st1.data .r15 = reg m .r15 := (hm.regs .r15 _ h15).trans hfx
  exact R.of_same hd hr hm.df hr15

/-- **The test of the base** (6260): `fp + out` in range at 6768 (`BaseDone`), past `MAX_CELLS` at 6756, still `Rounds`; no stop on the way. -/
theorem base_cut (hp : KOn ρ k c la) {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags} {lanes : KeccakState} {w : List Nat × UInt64}
    {s : SegMem GPow} {m : MachineData} (P : Pre c mo tail b8 cap out x flags la hk ks) (R : Rounds c la hk ks lanes out w s (keccakF1600 lanes) m) (hrm : Room ρ s 1 1) :
    Eventually ρ.tr (fun st ↦ st.pc = Host.addrOf (k + if c.fp + out < maxCells then 6768 else 6756) ∧ Rounds c la hk ks lanes out w s (keccakF1600 lanes) st.data ∧
      (c.fp + out < maxCells → BaseDone c la hk ks lanes out w s (c.fp + out) st.data)) ⟨m, Host.addrOf (k + 6260)⟩ := by
  have H := P.toOpPre
  have hmc : maxCells = 268435456 := rfl
  have hout : out < 2 ^ 32 := by
    have := FrameAddress.wordAt_lt P.op.2.2.2.2.2.2.2.2.1
    have e : (256 : Nat) ^ 4 = 2 ^ 32 := by norm_num
    omega
  have hfp : c.fp < 2 ^ 32 := H.locals.fpLt
  obtain ⟨σ1, h1, tb1, hk', A⟩ := R.toMidL.atL P
  have HZ := A.hframe H
  have hU := A.under hp P.readsOff hrm
  have hg := CellsKit.gE_gh HZ out
  -- The words the entry reads: `fp`, the program, the pc, `out`.
  have hprog : WordAt m.dmem (c.R + BitVec.ofNat 64 128) 8 c.prog :=
    ErrKit.kept_word H R.toOpEnd (by decide) (by decide) (by decide) H.locals.progW
  have hpc : WordAt m.dmem (c.R + BitVec.ofNat 64 136) 4 c.pc :=
    ErrKit.kept_word H R.toOpEnd (by decide) (by decide) (by decide) H.locals.pcW
  have hA := ErrKit.entry_at (k := k) HZ (xo := 1800) (x := out) (ws := CellsKit.knownWords 1800)
    (fun _ ↦ R.fpW) (fun _ ↦ hprog) (fun _ ↦ hpc) (fun _ ↦ R.flagsW.outW)
    (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)) (dl := dl) (i := 6260)
    (ret := 6764) (regs := [(.rsp, .ptr 0 8)]) (fun p hp ↦ .inl (List.mem_singleton.1 hp))
    (fun _ h ↦ List.mem_append_left _ h) []
  -- The cell `fp + out` and its test.
  have hsum : (cellS 33).eval (E.envAt k (gE (zAt c σ1 h1 s tb1 m) out) m) =
      BitVec.ofNat 64 (out + c.fp) :=
    CellsKit.cellS_eval hg.hi hg.fp hout hfp
  have h33 : out + c.fp < 2 ^ 33 := by omega
  have h64 : out + c.fp < 2 ^ 64 :=
    Nat.lt_of_lt_of_le h33 (Nat.pow_le_pow_right (by decide) (by decide))
  have hlt := CellsKit.cellLt_eval hsum h64
  obtain ⟨⟨wa, ra, fa⟩, wb, rb, fb, xb⟩ := ok_test
  refine hU.walk hA (hU.cut_rs rfl hg.base _) wEB_leaves ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · obtain ⟨hm, hc, hpc1⟩ := hl
    have h0 : (!((cellLt (cellS 33)).eval (E.envAt k (gE (zAt c σ1 h1 s tb1 m) out) m))) = true := hc.1
    rw [hlt] at h0
    have hge : ¬ c.fp + out < maxCells := by
      rw [hmc]
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h0
      omega
    rw [ite_eq_right hge]
    exact .done _ ⟨hpc1, rounds_leaf R hA.wf hg.base (hA.fixed.regs .r15) hm wa ra fa, fun h ↦ absurd h hge⟩
  · -- below `MAX_CELLS`: at 6768, RCX the base
    obtain ⟨hm, hc, hpc1⟩ := hl
    have h0 : (!((cellLt (cellS 33)).eval (E.envAt k (gE (zAt c σ1 h1 s tb1 m) out) m))) =
        false := hc.1
    rw [hlt] at h0
    have hlt' : c.fp + out < maxCells := by
      rw [hmc]
      simp only [Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at h0
      omega
    have hcx := xb
    have hrcx : (reg st1.data .rcx).toNat = c.fp + out := by
      have e1 : st1.data.regs.get64 .rcx = BitVec.ofNat 64 (out + c.fp) :=
        (hm.regs .rcx _ hcx).trans hsum
      show (st1.data.regs.get64 .rcx).toNat = _
      rw [e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
      omega
    have hR := rounds_leaf R hA.wf hg.base (hA.fixed.regs .r15) hm wb rb fb
    rw [ite_eq_left hlt']
    exact .done _ ⟨hpc1, hR, fun _ ↦ { toRounds := hR, rcx := hrcx, baseLt := hlt' }⟩

/-- **The base** (6260 to 6768, or the error exit 10506), `ExecError::new`'s contract given. -/
theorem base_spec (hp : KOn ρ k c la) (hE : ExecErrorNewE ρ c.rt c.S) :
    BaseSpec ρ k c la hk ks := by
  intro mo tail b8 cap out x flags lanes w s m P _ R hrm
  have H := P.toOpPre
  have hmc : maxCells = 268435456 := rfl
  have hout : out < 2 ^ 32 := by
    have := FrameAddress.wordAt_lt P.op.2.2.2.2.2.2.2.2.1
    have e : (256 : Nat) ^ 4 = 2 ^ 32 := by norm_num
    omega
  have hfp : c.fp < 2 ^ 32 := H.locals.fpLt
  obtain ⟨σ1, h1, tb1, hk', A⟩ := R.toMidL.atL P
  have HZ := A.hframe H
  have hU := A.under hp P.readsOff hrm
  have hg := CellsKit.gE_gh HZ out
  -- The words the entry reads: `fp`, the program, the pc, `out`.
  have hprog : WordAt m.dmem (c.R + BitVec.ofNat 64 128) 8 c.prog :=
    ErrKit.kept_word H R.toOpEnd (by decide) (by decide) (by decide) H.locals.progW
  have hpc : WordAt m.dmem (c.R + BitVec.ofNat 64 136) 4 c.pc :=
    ErrKit.kept_word H R.toOpEnd (by decide) (by decide) (by decide) H.locals.pcW
  have hA := ErrKit.entry_at (k := k) HZ (xo := 1800) (x := out) (ws := CellsKit.knownWords 1800)
    (fun _ ↦ R.fpW) (fun _ ↦ hprog) (fun _ ↦ hpc) (fun _ ↦ R.flagsW.outW)
    (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)) (dl := dl) (i := 6260)
    (ret := 6764) (regs := [(.rsp, .ptr 0 8)]) (fun p hp ↦ .inl (List.mem_singleton.1 hp))
    (fun _ h ↦ List.mem_append_left _ h) []
  -- The cell `fp + out` and its test.
  have hsum : (cellS 33).eval (E.envAt k (gE (zAt c σ1 h1 s tb1 m) out) m) =
      BitVec.ofNat 64 (out + c.fp) :=
    CellsKit.cellS_eval hg.hi hg.fp hout hfp
  have h33 : out + c.fp < 2 ^ 33 := by omega
  have h64 : out + c.fp < 2 ^ 64 :=
    Nat.lt_of_lt_of_le h33 (Nat.pow_le_pow_right (by decide) (by decide))
  have hlt := CellsKit.cellLt_eval hsum h64
  refine hU.walk hA (hU.cut_rs rfl hg.base _) wE_leaves ⟨rfl, trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · -- past `MAX_CELLS`: `ExecError::new`, the error exit
    obtain ⟨hm, hc, hpc1⟩ := hl
    have h0 : (!((cellLt (cellS 33)).eval (E.envAt k (gE (zAt c σ1 h1 s tb1 m) out) m))) =
        true := hc.1
    rw [hlt] at h0
    have hge : ¬ c.fp + out < maxCells := by
      rw [hmc]
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h0
      omega
    obtain ⟨hok, hlim, hcov, hlF, hrsp, hrdi, hrcx, hrsi, htag⟩ := ok_call
    have hreg : (E.envAt k (gE (zAt c σ1 h1 s tb1 m) out) m).regions =
        [((zAt c σ1 h1 s tb1 m).R - 8#64, frameBytes + 8)] := by
      rw [regions_rs (k := k) rfl, hg.base]
    have ht := CellsKit.tag_at (z := zAt c σ1 h1 s tb1 m) hm hreg (o := 1536) (t := 6)
      (by decide) (by decide) htag
    refine (ErrKit.err_call_at (z := zAt c σ1 h1 s tb1 m) (Q := fun g ↦ g 17 = c.R - 8#64) hU hE HZ
      (A.errReads H P.readsOff)
      (A := E) rfl rfl hA hg.base hg.prog R.df (fun _ _ ↦ rfl) (fun _ ↦ hg.base) hm hpc1 hok hlim
      hcov hlF hrsp hrdi hrcx hrsi (by decide) (by decide) (.inl (by decide)) (by decide)
      (by decide) ht).bindR fun st2 h2 ↦ ?_
    rcases h2 with hA2 | hs
    · obtain ⟨hw0, hr0, h15, hax, hcx, hdlK⟩ := ok_exit
      refine hU.walk hA2 (hU.cut_rs rfl hA2.p.1 _) wA_leaves ⟨trivial, trivial, trivial⟩
        ⟨fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, trivial⟩
      · obtain ⟨hm3, -, hpc3⟩ := hl
        have hO := ErrKit.err_out (e := 10506) H P.lanes A (Q := fun g ↦ g 17 = c.R - 8#64)
          (fun h ↦ h) hdlK hA2 hm3 hw0 hr0 h15 rfl (by decide) hax hcx (fun h ↦ h)
        exact .done _ (.inr (.inl ⟨.outOfMemory, cellAt_err hge, 10506,
          List.mem_singleton_self _, hpc3, hO⟩))
      · exact absurd ((FrameAddress.niche_ne hA2.p.2.2.1).symm.trans hl.2.1.1) (by decide)
    · exact .done _ (.inr (.inr hs))
  · -- below `MAX_CELLS`: at 6768, RCX the base
    obtain ⟨hm, hc, hpc1⟩ := hl
    have h0 : (!((cellLt (cellS 33)).eval (E.envAt k (gE (zAt c σ1 h1 s tb1 m) out) m))) =
        false := hc.1
    rw [hlt] at h0
    have hlt' : c.fp + out < maxCells := by
      rw [hmc]
      simp only [Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at h0
      omega
    obtain ⟨hw1, hr1, h15, hcx⟩ := ok_below
    have hrcx : (reg st1.data .rcx).toNat = c.fp + out := by
      have e1 : st1.data.regs.get64 .rcx = BitVec.ofNat 64 (out + c.fp) :=
        (hm.regs .rcx _ hcx).trans hsum
      show (st1.data.regs.get64 .rcx).toNat = _
      rw [e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
      omega
    exact .done _ (.inl ⟨hpc1, c.fp + out, cellAt_ok hlt',
      { toRounds := rounds_leaf R hA.wf hg.base (hA.fixed.regs .r15) hm hw1 hr1 h15, rcx := hrcx, baseLt := hlt' }⟩)
end

#guard_axioms base_spec

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Base
