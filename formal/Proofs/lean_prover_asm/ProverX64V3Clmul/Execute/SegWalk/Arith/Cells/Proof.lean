module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Cells.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Cells.Walks
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Cell
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `cells`: the contract proved

`cells_spec`: from the entry (`CellsKit.op_entry`), each cell a step of the cells kit
(`CellsKit.cell_step`): below `MAX_CELLS` on to the next cut (`cutB`, `cutC`, then `back`'s entry
`exitBack`, `back_pre`), past it `ExecError::new` and the error exit. `ExecError::new`'s contract
is a hypothesis.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (Gh PF CW hiOf vals op_entry op_vars cell_step
  op_end var_reg frame_word cellS_eval cellLoS_eval cellHiS_eval)
open ProverAsm.Model.Execute (maxCells)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {isXor : Bool} {a b c' : Nat}

omit [Host] in
/-- **The tag**, DIL. -/
theorem tagS_eval [Kraken.Labels] {env : Env} :
    (tagS.eval env).toNat = (env.vars 5).toNat % 256 := by
  simp only [tagS, Sym.eval, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
  omega

/-- **`back`'s entry**: the cut `exitBack` is `BackPre`, the three cells below `MAX_CELLS`. -/
theorem back_pre (H : OpPre c) (hA0 : ArithAt c isXor a b c') {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k c.m0 8 (Out c.toHCtx) NoH exitBack (PF c.toHCtx (hiOf c) cw) g st) :
    BackPre c isXor (c.fp + a) (c.fp + b) (c.fp + c') st.data := by
  obtain ⟨hg, hdf, hsame⟩ := hA.p
  obtain ⟨htag, ha, hb, hc⟩ := hA0
  obtain ⟨h30, h8, h13, h33⟩ := op_vars H ha hc hA hg
  obtain ⟨hfp, hx, hw, hy, hb⟩ := vals H ha hb hc
  have h5 : (exitBack.envAt k g st.data).vars 5 = BitVec.ofNat 64 (tagOf isXor) :=
    var_reg hA .rdi (H.regs.rdi.trans htag)
  have htl : tagOf isXor < 256 := by unfold tagOf; split <;> decide
  have hreg : ∀ r v, exitBack.S.reg r = some v →
      reg st.data r = v.eval (exitBack.envAt k g st.data) := fun r v h ↦ hA.m.regs r v h
  have hE : OpEnd c (fw c) st.data := op_end H.toHFrame (by decide) rfl rfl rfl rfl hA hg hdf
  refine { hE with
    kept := hA.kept
    same := fun p hp ↦ hsame p fun ⟨q, hq, hin⟩ ↦ hp (by
      simp only [cw, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [.inl hin, .inr hin])
    r10 := ?_
    r12 := ?_
    rbp := ?_
    acW := ?_
    tag := ?_
    dil := ?_ }
  · rw [hreg .r10 (.var 10) rfl]
    show g 10 = c.sa
    exact (hA.fixed.regs .r10).trans H.r10
  · rw [hreg .r12 (CellsKit.cellS 8) rfl, cellS_eval h8 h30 hx hfp, toNat_ofNat_lt (by omega)]
    omega
  · rw [hreg .rbp (CellsKit.cellLoS 13) rfl, cellLoS_eval h13 h30 hw hfp,
      toNat_ofNat_lt (by omega), hb]
  · refine frame_word rfl hA hg (off := 48) (v := CellsKit.cellHiS 33) List.mem_cons_self ?_
      (by omega)
    rw [cellHiS_eval h33 h30 hy hfp, toNat_ofNat_lt (by omega)]
  · refine frame_word rfl hA hg (off := 112) (v := tagS)
      (List.mem_cons_of_mem _ List.mem_cons_self) ?_
      (by simpa using htl)
    rw [tagS_eval, h5, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt htl]
  · rw [hreg .rdi (.var 5) rfl]
    show (g 5).toNat % 256 = _
    rw [show g 5 = (exitBack.envAt k g st.data).vars 5 from rfl, h5, toNat_ofNat_lt (by omega),
      Nat.mod_eq_of_lt htl]

/-- **`cells`' contract** (`CellsSpec`), its code placed at `k`. -/
theorem cells_spec (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ c.toHCtx) (hp : Placed code k) (hE : ExecErrorNewE ρ c.rt c.S) (H : OpPre c)
    (hA0 : ArithAt c isXor a b c') : CellsSpec ρ k c isXor a b c' := by
  obtain ⟨htag, ha, hb, hc⟩ := hA0
  obtain ⟨hfp, hx, hw, hy, hb'⟩ := vals H ha hb hc
  have hA : At2 k c.m0 8 (Out c.toHCtx) NoH entry (PF c.toHCtx (hiOf c) cw)
      (CellsKit.gE c.toHCtx (hiOf c)) ⟨c.m0, Host.addrOf (k + 4510)⟩ :=
    op_entry H (by decide) (by decide) cw
  obtain ⟨h30, h8, -, -⟩ := op_vars H ha hc hA hA.p.1
  -- `aa = fp + a`
  refine cell_step hp hR hF hI hE H (by decide) rfl rfl rfl rfl rfl hA wA rfl rfl
    (cellS_eval h8 h30 hx hfp) (by omega) ok_AB ok_AErr wEA ok_EA (by decide) (by decide) rfl
    (fun hka st1 _ hB ↦ ?_)
    (fun hno st' hpc hO ↦ .done _ (.inr (.inl ⟨9660, by decide, hpc,
      fun h ↦ hno (by have := h.1; omega), hO⟩)))
    (fun st' hs ↦ .done _ (.inr (.inr hs)))
  -- `ab = fp + b`
  obtain ⟨h30, -, h13, -⟩ := op_vars H ha hc hB hB.p.1
  refine cell_step hp hR hF hI hE H (by decide) rfl rfl rfl rfl rfl hB wB rfl rfl
    (cellLoS_eval h13 h30 hw hfp) (by omega) ok_BC ok_BErr wEB ok_EB (by decide) (by decide) rfl
    (fun hkb st2 _ hC ↦ ?_)
    (fun hno st' hpc hO ↦ .done _ (.inr (.inl ⟨9927, by decide, hpc,
      fun h ↦ hno (by rw [hb']; exact h.2.1), hO⟩)))
    (fun st' hs ↦ .done _ (.inr (.inr hs)))
  -- `ac = fp + c`
  obtain ⟨h30, -, -, h33⟩ := op_vars H ha hc hC hC.p.1
  refine cell_step hp hR hF hI hE H (by decide) rfl rfl rfl rfl rfl hC wC rfl rfl
    (cellHiS_eval h33 h30 hy hfp) (by omega) ok_CX ok_CErr wEC ok_EC (by decide) (by decide) rfl
    (fun hkc st3 hpc hX ↦ .done _ (.inl ⟨hpc, ⟨by omega, by rw [← hb']; exact hkb, hkc⟩,
      back_pre H ⟨htag, ha, hb, hc⟩ hX⟩))
    (fun hno st' hpc hO ↦ .done _ (.inr (.inl ⟨9884, by decide, hpc, fun h ↦ hno h.2.2, hO⟩)))
    (fun st' hs ↦ .done _ (.inr (.inr hs)))

end

#guard_axioms cells_spec

end ProverX64V3Clmul.Execute.SegWalk.Arith.Cells
