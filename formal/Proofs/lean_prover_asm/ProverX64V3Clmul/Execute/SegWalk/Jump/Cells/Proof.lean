module

public import ProverX64V3Clmul.Execute.SegWalk.Jump.Cells.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Cells.Walks
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Cell
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64), `cells`: the contract proved

`cells_spec`: from the entry (`CellsKit.op_entry`), each cell a step of the cells kit
(`CellsKit.cell_step`), writing nothing in the frame on its way: below `MAX_CELLS` on to the next
cut (`cutB`, `cutC`, then the reads' entry `exitReads`, `done_pre`), past it `ExecError::new` and
the error exit. `ExecError::new`'s contract is a hypothesis.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.Arith (CellsOk)
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (PF hiOf vals op_entry op_vars cell_step op_end
  cellS_eval cellLoS_eval cellHiS_eval)
open ProverAsm.Model.Execute (maxCells)

public section

variable [Host] {k : Nat} {c : OpCtx} {oc od of : Nat}

/-- **The reads' entry**: the cut `exitReads` is `CellsDone`. -/
theorem done_pre (H : OpPre c) (hJ : JumpAt c oc od of) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k c.m0 8 (Out c.toHCtx) NoH exitReads (PF c.toHCtx (hiOf c) []) g st) :
    CellsDone c (c.fp + oc) (c.fp + od) (c.fp + of) st.data := by
  obtain ⟨hg, hdf, hsame⟩ := hA.p
  obtain ⟨ha, hb, hc⟩ := hJ
  obtain ⟨h30, h8, h13, h33⟩ := op_vars H ha hc hA hg
  obtain ⟨hfp, hx, hw, hy, hb⟩ := vals H ha hb hc
  have hreg : ∀ r v, exitReads.S.reg r = some v →
      reg st.data r = v.eval (exitReads.envAt k g st.data) := fun r v h ↦ hA.m.regs r v h
  have hE : OpEnd c (fw c) st.data := op_end H.toHFrame (by decide) rfl rfl rfl rfl hA hg hdf
  refine { hE with
    kept := hA.kept
    same := fun p _ ↦ hsame p fun ⟨_, hq, _⟩ ↦ by cases hq
    rbx := ?_
    r12 := ?_
    r14 := ?_ }
  · rw [hreg .rbx (CellsKit.cellS 8) rfl, cellS_eval h8 h30 hx hfp, toNat_ofNat_lt (by omega)]
    omega
  · rw [hreg .r12 (CellsKit.cellLoS 13) rfl, cellLoS_eval h13 h30 hw hfp,
      toNat_ofNat_lt (by omega), hb]
  · rw [hreg .r14 (CellsKit.cellHiS 33) rfl, cellHiS_eval h33 h30 hy hfp, toNat_ofNat_lt (by omega)]

/-- **`cells`' contract** (`CellsSpec`), its code placed at `k`. -/
theorem cells_spec (hp : Placed code k) {E : RunCfg} (hR : E.Ok) (hF : E.Full) (hI : HIn E c.toHCtx) (hE : ExecErrorNewE E c.rt c.S)
    (H : OpPre c)     (hJ : JumpAt c oc od of) : CellsSpec E k c oc od of := by
  obtain ⟨ha, hb, hc⟩ := hJ
  obtain ⟨hfp, hx, hw, hy, hb'⟩ := vals H ha hb hc
  have hA : At2 k c.m0 8 (Out c.toHCtx) NoH entry (PF c.toHCtx (hiOf c) [])
      (CellsKit.gE c.toHCtx (hiOf c)) ⟨c.m0, Host.addrOf (k + 4782)⟩ :=
    op_entry H (by decide) (by decide) []
  obtain ⟨h30, h8, -, -⟩ := op_vars H ha hc hA hA.p.1
  -- `ac = fp + oc`
  refine cell_step hp hR hF hI hE H (by decide) rfl rfl rfl rfl rfl hA wA rfl rfl
    (cellS_eval h8 h30 hx hfp) (by omega) ok_AB ok_AErr wEA ok_EA (by decide) (by decide) rfl
    (fun hka st1 _ hB ↦ ?_)
    (fun hno st' hpc hO ↦ .done _ (.inr (.inl ⟨9593, by decide, hpc,
      fun h ↦ hno (by have := h.1; omega), hO⟩)))
    (fun st' hs ↦ .done _ (.inr (.inr hs)))
  -- `ad = fp + od`
  obtain ⟨h30, -, h13, -⟩ := op_vars H ha hc hB hB.p.1
  refine cell_step hp hR hF hI hE H (by decide) rfl rfl rfl rfl rfl hB wB rfl rfl
    (cellLoS_eval h13 h30 hw hfp) (by omega) ok_BC ok_BErr wEB ok_EB (by decide) (by decide) rfl
    (fun hkb st2 _ hC ↦ ?_)
    (fun hno st' hpc hO ↦ .done _ (.inr (.inl ⟨9660, by decide, hpc,
      fun h ↦ hno (by rw [hb']; exact h.2.1), hO⟩)))
    (fun st' hs ↦ .done _ (.inr (.inr hs)))
  -- `af = fp + of`
  obtain ⟨h30, -, -, h33⟩ := op_vars H ha hc hC hC.p.1
  refine cell_step hp hR hF hI hE H (by decide) rfl rfl rfl rfl rfl hC wC rfl rfl
    (cellHiS_eval h33 h30 hy hfp) (by omega) ok_CX ok_CErr wEC ok_EC (by decide) (by decide) rfl
    (fun hkc st3 hpc hX ↦ .done _ (.inl ⟨hpc, ⟨by omega, by rw [← hb']; exact hkb, hkc⟩,
      done_pre H ⟨ha, hb, hc⟩ hX⟩))
    (fun hno st' hpc hO ↦ .done _ (.inr (.inl ⟨10464, by decide, hpc, fun h ↦ hno h.2.2, hO⟩)))
    (fun st' hs ↦ .done _ (.inr (.inr hs)))

end

#guard_axioms cells_spec

end ProverX64V3Clmul.Execute.SegWalk.Jump.Cells
