module

public import ProverX64V3Clmul.Execute.SegWalk.Set.Mid
public import ProverX64V3Clmul.Execute.SegWalk.Set.Cells.Walks
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Cell
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Set` handler (x86-64), `cells`: the contract proved

`cells_spec` (`CellsSpec`): from the entry (`CellsKit.op_entry`), the cell `c = fp + o` a step of
the cells kit (`CellsKit.cell_step`): below `MAX_CELLS`, `put`'s entry 4669 under `PutPre`
(`put_pre`, `mid_of_frame`: the walk wrote only `64(%rsp)`); past it, `ExecError::new` and the
error exit 10452, the error's `u32` at `8` copied to `64(%rsp)` (`ErrExitRegs`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Set.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt wordOfN_lt)
open ProverX64V3Clmul.Execute.SegWalk.Arith (ArithFrame)
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (PF hiOf op_entry cell_step op_end var_reg
  frame_word cellS_eval cw_single)
open ProverAsm.Model.Execute (maxCells)
open LeanVM.Parameters (E)

/-! ## The contract -/

@[expose] public section

/-- **`cells`' contract**, the code placed at `k`: from the handler's entry (4650), `put`'s entry
(4669) with the cell `c = fp + o` below `MAX_CELLS` under `PutPre`, the error exit (10452) with
`OutOfMemory`, or a stop entry. -/
def CellsSpec [Host] (ρ : RunCfg) (k : Nat) (c : OpCtx) (o : Nat) (v : E) : Prop :=
  Eventually ρ.tr
    (fun st ↦
      (st.pc = Host.addrOf (k + 4669) ∧ c.fp + o < maxCells ∧
        PutPre c (c.fp + o) c.s v st.data) ∨
      (st.pc = Host.addrOf (k + 10452) ∧ maxCells ≤ c.fp + o ∧
        OpErrOut c (fw c) (faultTag .outOfMemory) 10452 st.data) ∨ ρ.Stp st)
    ⟨c.m0, Host.addrOf (k + 4650)⟩

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {o : Nat} {v : E}

omit [Host] in
/-- An entry register holding the op's word: a lane of `v` as a `BitVec`. -/
theorem lane_reg {r : Reg64} {x : UInt64} (h : (reg c.m0 r).toNat = x.toNat) :
    reg c.m0 r = x.toBitVec :=
  BitVec.eq_of_toNat_eq h

omit [Host] in
/-- The offset `o`, the op's `u32` at `4`, below `2 ^ 32`. -/
theorem o_lt (hS : SetAt c o v) : o < 2 ^ 32 := by
  have := wordOfN_lt c.m0.dmem (c.q + BitVec.ofNat 64 4) 4
  rw [← hS.1]; unfold opWord; omega

/-- **`put`'s entry**: the cut `exitPut` is `PutPre`, the cell below `MAX_CELLS`. -/
theorem put_pre (H : OpPre c) (hS : SetAt c o v) (hF : ArithFrame c) (hfit : CountsFit 1 c.s)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c.toHCtx) NoH exitPut (PF c.toHCtx (hiOf c) cw) g st)
    (hlt : c.fp + o < maxCells) : PutPre c (c.fp + o) c.s v st.data := by
  obtain ⟨hg, hdf, hsame⟩ := hA.p
  obtain ⟨ho, h8, h16, h24⟩ := hS
  have hfp := H.locals.fpLt
  have hx := o_lt ⟨ho, h8, h16, h24⟩
  have hreg : ∀ r v, exitPut.S.reg r = some v →
      reg st.data r = v.eval (exitPut.envAt k g st.data) := fun r v h ↦ hA.m.regs r v h
  have hE : OpEnd c (fw c) st.data := op_end H.toHFrame (by decide) rfl rfl rfl rfl hA hg hdf
  have hfix : ∀ r : Reg64, exitPut.S.reg r = some (.var r.idx) → reg st.data r = reg c.m0 r :=
    fun r h ↦ (hreg r _ h).trans (hA.fixed.regs r)
  refine { mid_of_frame H hF hE.rsp hdf hE.r15 hA.kept
      (fun p hp ↦ hsame p fun h ↦ hp (cw_single.1 h)) with
    acLt := hlt
    acW := ?_
    val := ⟨?_, ?_, ?_⟩
    r10 := (hfix .r10 rfl).trans H.r10
    nbump := H.pending.2
    fit := hfit }
  · refine frame_word rfl hA hg (off := 64) (v := CellsKit.cellS 8) List.mem_cons_self ?_ (by
      have : c.fp + o < 2 ^ 28 := hlt
      show c.fp + o < 256 ^ 8
      omega)
    rw [cellS_eval (j := 8) (var_reg hA .r8 (H.regs.r8.trans ho)) hg.fp hx hfp,
      toNat_ofNat_lt (by omega), Nat.add_comm]
  · exact (hfix .r13 rfl).trans (lane_reg (H.regs.r13.trans h8))
  · exact (hfix .r12 rfl).trans (lane_reg (H.regs.r12.trans h16))
  · exact (hfix .r14 rfl).trans (lane_reg (H.regs.r14.trans h24))

/-- **`cells`' contract** (`CellsSpec`), its code placed at `k`. -/
theorem cells_spec (hp : Placed code k) (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ c.toHCtx) (hE : ExecErrorNewE ρ c.rt c.S) (H : OpPre c)
    (hS : SetAt c o v) (hAF : ArithFrame c) (hfit : CountsFit 1 c.s) : CellsSpec ρ k c o v := by
  have hA : At2 k c.m0 8 (Out c.toHCtx) NoH entry (PF c.toHCtx (hiOf c) cw)
      (CellsKit.gE c.toHCtx (hiOf c)) ⟨c.m0, Host.addrOf (k + 4650)⟩ :=
    op_entry H (by decide) (by decide) cw
  refine cell_step hp hR hF hI hE H (by decide) rfl rfl rfl rfl rfl hA wA rfl rfl
    (cellS_eval (var_reg hA .r8 (H.regs.r8.trans hS.1)) hA.p.1.fp (o_lt hS) H.locals.fpLt)
    (by have := o_lt hS; have := H.locals.fpLt; omega) ok_AX ok_AErr wE ok_E (by decide)
    (by decide) rfl
    (fun hlt st1 hpc hX ↦ .done _ (.inl ⟨hpc, by omega, put_pre H hS hAF hfit hX (by omega)⟩))
    (fun hge st' hpc hO ↦ .done _ (.inr (.inl ⟨hpc, by omega, hO⟩)))
    (fun st' hs ↦ .done _ (.inr (.inr hs)))

end

#guard_axioms cells_spec

end ProverX64V3Clmul.Execute.SegWalk.Set.Cells
