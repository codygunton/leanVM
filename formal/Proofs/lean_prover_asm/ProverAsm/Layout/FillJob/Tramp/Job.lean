module

public import ProverAsm.Layout.FillJob.Tramp.Loop
import ProverAsm.Heavy

/-!
# The fills' trampolines' claims, confined

`tramp_run`: a trampoline of the cut proof (`ARITH`'s, `SET`'s, `DEREF`'s, `JUMP`'s) placed at `k`, whose walks
pass their checks (`WalksOk`) and whose offsets meet their facts (`OffsOk`, `BufOk`, `CutRegs`), runs every claim of
its table's fill (`fillJob kind`) as `ClaimRunIn` asks, under its block closure's contract (`FillBlockIn`, the piece's
frame `fs` and buffer `bo` as the cuts have them, its live slots covering the cuts' frame words): a step reads what
the
fill's claims read (`FillRd`), the claim's rows (`fillW`) and its stack, and writes only the last two.
-/

namespace ProverAsm.Contract.Layout.FillTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Build.X64
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (TableKind runRows)

public section

/-- The windows' bytes written at the return: the claim's rows. -/
theorem wr_stop (x : Ctx) (i o : Nat) : x.Done x.cl.stop 0 0 i o ↔ x.cl.start ≤ o / 256 ∧ o / 256 < x.cl.stop := by
  unfold Ctx.Done
  constructor <;> intro h <;> omega

/-- **The frame's registers at the piece**: the trace rows' count in each of `rRows`. -/
theorem StdFrame.rows {O : Offs} {x : Ctx} {t : Nat} {m : MachineData} (h : StdFrame O x t m) {r r' : Reg64}
    (hr : r ∈ O.rRows) (hr' : r' ∈ O.rRows) :
    reg m r' = reg m r ∧ (reg m r).toNat = fillRows x.kind x.a.trace := by
  obtain ⟨-, hlt, hrows, -⟩ := h
  rw [hrows r hr, hrows r' hr', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact ⟨rfl, rfl⟩

section
variable [Host] {O : Offs} {k : Nat}

/-- **A fill's trampoline's claims, confined**, under its block closure's contract (`FillBlockIn`), with `Sb` bytes of
stack below the frame for the closure's piece and `Sm` for `memcpy`. -/
theorem tramp_run {code : List Directive} (hp : Placed code k) (hw : WalksOk O code (jumpTable code))
    (ho : OffsOk O) (hb : BufOk O) (hcr : CutRegs O) {kind : TableKind}
    (hentry : code[0]? = some (.label (fillTrampoline kind))) (hn : O.nCols = kind.nCommittedColumns)
    (hpos : 0 < O.nCols) {rt : Runtime} {S Sb Sm : Nat} (hS : O.fsz + Sb + Sm + 16 ≤ S)
    (hmc : rt.budget ≤ Sm) {fs bo : Nat} {keep : List (Nat × Nat)} {regs : List Reg64}
    {FA : FillEnv → FillArgs → Nat → MachineData → Prop} (hpo : PieceOk O fs bo)
    (hkeep : ∀ o ∈ frameOffs O, ∃ e ∈ keep, e.1 ≤ o ∧ o + 8 ≤ e.1 + e.2) (hrbx : O.woRbx = true → .rbx ∈ regs)
    (hFA : ∀ x : Ctx, x.kind = kind → ∀ t m, StdFrame O x t m → FA x.y x.a t m)
    (hbs : FillBlockIn rt Sb kind k O.hd O.tl fs bo keep regs FA) (T : Nat) (y : FillEnv) (vt : BitVec 64)
    (a : FillArgs) (tb : List (BitVec 64 × Nat)) (cell : BitVec 64)
    {Stp : MachineState → Prop} (hstp : FillStop a.trace a.prog Stp) :
    ClaimRunIn rt S T (fillJob kind y.data vt a.height) cell (FillInv kind y a tb) (FillBytes kind y a tb)
      (fillEff kind a) (fillW kind a) (fun _ ↦ FillRd kind y a tb) Stp := by
  intro cl hcl m ⟨hrdi, hrsi, hrdx, hst, hal, hnoJ, _, hinv, _, hdf⟩ hgot
  let x : Ctx := ⟨m, rt, S, Sb, Sm, cl, kind, y, a, tb, Stp⟩
  have hx : Ok O x :=
    { rdi := hrdi, rsi := hrsi, rdx := hrdx, claim := hcl.1, stopLe := hcl.2.1, stack := hst, align := hal,
      big := hS, fsz56 := ho.fsz48, fsz16 := ho.fsz16, stackJ := hnoJ, inv := hinv, got := hgot, df := hdf, nCols := hn, colsPos :=
          hpos, stops := hstp }
  have he : (fillJob kind y.data vt a.height).entry = Host.addrOf (k + 0) := hp.label hentry
  rw [he]
  refine (claim_step hp hw ho hb hcr hx hmc ⟨⟨fs, bo, keep, regs, FA, hpo, hkeep, hrbx, hFA x rfl, hbs⟩⟩).monoR
    fun st' h ↦ h.imp_left fun ⟨hpc, hsp, hsv, hso, hM, hW⟩ ↦ ⟨hpc, hsp, fun p hs ↦ ?_, hsv, hM.df⟩
  by_cases hwin : InRegions (fillColRegions kind a) p
  · exact winMem_eff hx.layout hW (wr_stop x) hwin
  rw [fillEff_get?_not hx.layout cl m.dmem fun h ↦ hwin (fillW_windows h)]
  by_cases hr : scratchRet m S p
  · -- the return address
    refine hso p fun h ↦ ?_
    rcases h with h | h | h
    · exact hs h
    · exact h.elim (fun h ↦ hs (hx.lowScratch h)) hwin
    · have := hx.stackMapped hr
      rw [Option.isNone_iff_eq_none.mp h] at this; cases this
  · exact hM.out p fun h ↦ h.elim hr hwin

end

#guard_axioms tramp_run

end

end ProverAsm.Contract.Layout.FillTramp
