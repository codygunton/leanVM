module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Cells.Err
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `cells`: the contract proved

`cells_spec`: from the entry (`entry_at`), each cell's walk: below `MAX_CELLS` on to the next
cut (`cutB`, `cutC`, then `back`'s entry `exitBack`, `back_pre`), past it `ExecError::new`
(`err_call`) and the error exit (`err_out`); the `Ok` niche's fall-through is excluded by the
error's capacity (`FrameAddress.niche_ne`). `ExecError::new`'s contract is a hypothesis.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH niche_ne wordOfN_lt toNat_ofNat_lt)
open ProverAsm.Model.Execute (maxCells)

public section

variable [Host] {k : Nat} {c : OpCtx} {isXor : Bool} {a b c' : Nat}

/-- The ghosts every cut has of the entry: `fp`, R8 (`a`), R13 (the op's word at `8`), the word
at `48(%rsp)` (`c'`). -/
theorem cut_vars (H : OpPre c) (hA0 : ArithAt c isXor a b c') {B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c.toHCtx) NoH B P g st) (hg : Gh c g) :
    (B.envAt k g st.data).vars 30 = BitVec.ofNat 64 c.fp ∧
      (B.envAt k g st.data).vars 8 = BitVec.ofNat 64 a ∧
      (B.envAt k g st.data).vars 13 = BitVec.ofNat 64 (opWord c 8 8) ∧
      (B.envAt k g st.data).vars 33 = BitVec.ofNat 64 c' := by
  obtain ⟨-, ha, -, hc⟩ := hA0
  refine ⟨hg.fp, var_reg hA .r8 (H.regs.r8.trans ha), var_reg hA .r13 H.regs.r13, ?_⟩
  show g 33 = _
  rw [hg.hi, hiOf, ← opWord_hi, hc]

/-- The numbers below `2 ^ 32`: `fp`, `a`, `b`, `c'`. -/
theorem nums (H : OpPre c) (hA0 : ArithAt c isXor a b c') :
    c.fp < 2 ^ 32 ∧ a < 2 ^ 32 ∧ opWord c 8 8 < 2 ^ 64 ∧ c' < 2 ^ 32 ∧
      opWord c 8 8 % 2 ^ 32 = b := by
  obtain ⟨hfp, hx, hw, hhi⟩ := vals H
  obtain ⟨-, ha, hb, hc⟩ := hA0
  refine ⟨hfp, ha ▸ hx, hw, ?_, by rw [← opWord_lo, hb]⟩
  rw [← hc, opWord_hi]
  exact hhi

/-- **`back`'s entry**: the cut `exitBack` is `BackPre`, the three cells below `MAX_CELLS`. -/
theorem back_pre (H : OpPre c) (hA0 : ArithAt c isXor a b c') {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 8 (Out c.toHCtx) NoH exitBack (PF c) g st) :
    BackPre c isXor (c.fp + a) (c.fp + b) (c.fp + c') st.data := by
  obtain ⟨hg, hdf, hsame⟩ := hA.p
  obtain ⟨h30, h8, h13, h33⟩ := cut_vars H hA0 hA hg
  obtain ⟨hfp, hx, hw, hy, hb⟩ := nums H hA0
  have htag := hA0.1
  have h5 : (exitBack.envAt k g st.data).vars 5 = BitVec.ofNat 64 (tagOf isXor) :=
    var_reg hA .rdi (H.regs.rdi.trans htag)
  have htl : tagOf isXor < 256 := by unfold tagOf; split <;> decide
  have hreg : ∀ r v, exitBack.S.reg r = some v →
      reg st.data r = v.eval (exitBack.envAt k g st.data) := fun r v h ↦ hA.m.regs r v h
  refine { op_end H rfl rfl rfl rfl hA hg hdf with
    kept := hA.kept
    same := hsame
    r10 := ?_
    r12 := ?_
    rbp := ?_
    acW := ?_
    tag := ?_
    dil := ?_ }
  · rw [hreg .r10 (.var 10) rfl]
    show g 10 = c.sa
    exact (hA.fixed.regs .r10).trans H.r10
  · rw [hreg .r12 aaS rfl, aaS_eval h8 h30 hx hfp, toNat_ofNat_lt (by omega)]
    omega
  · rw [hreg .rbp abS rfl, abS_eval h13 h30 hw hfp, toNat_ofNat_lt (by omega), hb]
  · refine frame_word rfl hA hg (off := 48) List.mem_cons_self ?_ (by omega)
    rw [acS_eval h33 h30 hy hfp, toNat_ofNat_lt (by omega)]
  · refine frame_word rfl hA hg (off := 112) (List.mem_cons_of_mem _ List.mem_cons_self) ?_
      (by simpa using htl)
    rw [tagS_eval, h5, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt htl]
  · rw [hreg .rdi (.var 5) rfl]
    show (g 5).toNat % 256 = _
    rw [show g 5 = (exitBack.envAt k g st.data).vars 5 from rfl, h5, toNat_ofNat_lt (by omega),
      Nat.mod_eq_of_lt htl]

/-- **The niche test after `ExecError::new` falls to the error exit**: the leaf to the next cut
is excluded. -/
theorem niche_exit {ret : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c.toHCtx) NoH (afterErr ret) (PE c) g st)
    (h : niche.eval ((afterErr ret).envAt k g st.data) = false) : False := by
  unfold niche at h
  rw [niche_ne (env := (afterErr ret).envAt k g st.data) hA.p.2.2.1] at h
  exact absurd h (by decide)

/-- **`cells`' contract** (`CellsSpec`), its code placed at `k`. -/
theorem cells_spec (hp : Placed code k) (hE : ExecErrorNewSpec c.rt c.S) (H : OpPre c)
    (hA0 : ArithAt c isXor a b c') : CellsSpec k c isXor a b c' := by
  obtain ⟨hfp, hx, hw, hy, hb⟩ := nums H hA0
  have hA := entry_at (k := k) H
  have hmc : maxCells = 268435456 := rfl
  have hlt : ∀ {x : Nat}, x < 268435456 → x < maxCells := fun h ↦ by rw [hmc]; exact h
  have hge : ∀ {x : Nat}, ¬ x < 268435456 → ¬ x < maxCells := fun h ↦ by rw [hmc]; exact h
  refine hA.walk hp wA ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · -- `aa` below `MAX_CELLS`: to `cutB`
    obtain ⟨hm, hc, hpc⟩ := hl
    obtain ⟨h30, h8, -, -⟩ := cut_vars H hA0 hA hA.p.1
    have h0 : (SBool.cmp .ult .W64 aaS (.lit 268435456)).eval (entry.envAt k (gE c) c.m0) =
        true := hc.1
    rw [lt_eval (aaS_eval h8 h30 hx hfp) (by omega)] at h0
    have hka : a + c.fp < 268435456 := of_decide_eq_true h0
    have hB := next_rs H (A := entry) (B := cutB) rfl rfl rfl rfl hA hm hpc ok_AB.1 ok_AB.2
      fun q hq ↦ .inl (List.mem_singleton.1 hq)
    refine hB.walk hp wB ⟨trivial, rfl, trivial⟩ ⟨fun st2 hl ↦ ?_, fun st2 hl ↦ ?_, trivial⟩
    · -- `ab` below: to `cutC`
      obtain ⟨hm, hc, hpc⟩ := hl
      obtain ⟨h30, -, h13, -⟩ := cut_vars H hA0 hB hB.p.1
      have h0 : (SBool.cmp .ult .W64 abS (.lit 268435456)).eval (cutB.envAt k _ st1.data) =
          true := hc.1
      rw [lt_eval (abS_eval h13 h30 hw hfp) (by omega), hb] at h0
      have hkb : c.fp + b < 268435456 := of_decide_eq_true h0
      have hC := next_rs H (A := cutB) (B := cutC) rfl rfl rfl rfl hB hm hpc ok_BC.1 ok_BC.2
        fun q hq ↦ by cases hq
      refine hC.walk hp wC ⟨trivial, rfl, trivial⟩ ⟨fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, trivial⟩
      · -- `ac` below: `back`'s entry
        obtain ⟨hm, hc, hpc⟩ := hl
        obtain ⟨h30, -, -, h33⟩ := cut_vars H hA0 hC hC.p.1
        have h0 : (SBool.cmp .ult .W64 acS (.lit 268435456)).eval (cutC.envAt k _ st2.data) =
            true := hc.1
        rw [lt_eval (acS_eval h33 h30 hy hfp) (by omega)] at h0
        have hkc : c.fp + c' < 268435456 := of_decide_eq_true h0
        have hX := next_rs H (A := cutC) (B := exitBack) rfl rfl rfl rfl hC hm hpc ok_CX.1 ok_CX.2
          fun q hq ↦ .inr (List.mem_singleton.1 hq)
        exact .done _ (.inl ⟨hpc, ⟨hlt (by omega), hlt hkb, hlt hkc⟩, back_pre H hA0 hX⟩)
      · -- `ac` past it
        obtain ⟨hm, hc, hpc⟩ := hl
        obtain ⟨h30, -, -, h33⟩ := cut_vars H hA0 hC hC.p.1
        have h0 : (SBool.cmp .ult .W64 acS (.lit 268435456)).eval (cutC.envAt k _ st2.data) =
            false := hc.1
        rw [lt_eval (acS_eval h33 h30 hy hfp) (by omega)] at h0
        have hno : ¬ CellsOk c.fp a b c' := fun h ↦ hge (of_decide_eq_false h0) h.2.2
        obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, -⟩ := ok_CErr
        refine (err_call hE H (A := cutC) (ret := 4560) rfl rfl hC hm hpc hok hlim hcov (by decide)
          hrsp hrdi hrcx hrsi
          ok_CErr_tag).bind fun st4 h4 ↦ ?_
        rcases h4 with hE4 | hs
        · refine hE4.walk hp wEC ⟨trivial, trivial, trivial⟩
            ⟨fun st5 hl ↦ ?_, fun st5 hl ↦ ?_, trivial⟩
          · obtain ⟨hm, -, hpc⟩ := hl
            exact .done _ (.inr (.inl ⟨9884, by decide, hpc, hno,
              err_out H (ret := 4560) (e := 9884) hE4 hm hpc
                ok_ECExit.1 ok_ECExit.2 (fun q hq ↦ List.mem_singleton.1 hq) ok_ECRegs
                (by decide)⟩))
          · exact (niche_exit hE4 hl.2.1.1).elim
        · exact .done _ (.inr (.inr hs))
    · -- `ab` past it
      obtain ⟨hm, hc, hpc⟩ := hl
      obtain ⟨h30, -, h13, -⟩ := cut_vars H hA0 hB hB.p.1
      have h0 : (SBool.cmp .ult .W64 abS (.lit 268435456)).eval (cutB.envAt k _ st1.data) =
          false := hc.1
      rw [lt_eval (abS_eval h13 h30 hw hfp) (by omega), hb] at h0
      have hno : ¬ CellsOk c.fp a b c' := fun h ↦ hge (of_decide_eq_false h0) h.2.1
      obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, -⟩ := ok_BErr
      refine (err_call hE H (A := cutB) (ret := 4541) rfl rfl hB hm hpc hok hlim hcov (by decide)
          hrsp hrdi hrcx hrsi
        ok_BErr_tag).bind fun st4 h4 ↦ ?_
      rcases h4 with hE4 | hs
      · refine hE4.walk hp wEB ⟨trivial, trivial, trivial⟩
          ⟨fun st5 hl ↦ ?_, fun st5 hl ↦ ?_, trivial⟩
        · obtain ⟨hm, -, hpc⟩ := hl
          exact .done _ (.inr (.inl ⟨9927, by decide, hpc, hno,
            err_out H (ret := 4541) (e := 9927) hE4 hm hpc
              ok_EBExit.1 ok_EBExit.2 (fun q hq ↦ by cases hq) ok_EBRegs (by decide)⟩))
        · exact (niche_exit hE4 hl.2.1.1).elim
      · exact .done _ (.inr (.inr hs))
  · -- `aa` past it
    obtain ⟨hm, hc, hpc⟩ := hl
    obtain ⟨h30, h8, -, -⟩ := cut_vars H hA0 hA hA.p.1
    have h0 : (SBool.cmp .ult .W64 aaS (.lit 268435456)).eval (entry.envAt k (gE c) c.m0) =
        false := hc.1
    rw [lt_eval (aaS_eval h8 h30 hx hfp) (by omega)] at h0
    have hno : ¬ CellsOk c.fp a b c' := fun h ↦ by
      have := of_decide_eq_false h0
      have := h.1
      rw [hmc] at this
      omega
    obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, -⟩ := ok_AErr
    refine (err_call hE H (A := entry) (ret := 4523) rfl rfl hA hm hpc hok hlim hcov (by decide)
          hrsp hrdi hrcx hrsi
      ok_AErr_tag).bind fun st4 h4 ↦ ?_
    rcases h4 with hE4 | hs
    · refine hE4.walk hp wEA ⟨trivial, trivial, trivial⟩
        ⟨fun st5 hl ↦ ?_, fun st5 hl ↦ ?_, trivial⟩
      · obtain ⟨hm, -, hpc⟩ := hl
        exact .done _ (.inr (.inl ⟨9660, by decide, hpc, hno,
          err_out H (ret := 4523) (e := 9660) hE4 hm hpc
            ok_EAExit.1 ok_EAExit.2 (fun q hq ↦ by cases hq) ok_EARegs (by decide)⟩))
      · exact (niche_exit hE4 hl.2.1.1).elim
    · exact .done _ (.inr (.inr hs))

end

#guard_axioms cells_spec

end ProverX64V3Clmul.Execute.SegWalk.Arith.Cells
