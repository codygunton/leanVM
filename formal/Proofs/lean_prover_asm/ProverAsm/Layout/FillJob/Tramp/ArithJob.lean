module

public import ProverAsm.Layout.FillJob.Tramp.Job
public import ProverAsm.Layout.FillJob.Tramp.ArithWalks
public import ProverAsm.Layout.FillJob.Arith
import ProverAsm.Heavy

/-!
# `Arith`'s fill's claims, confined

`arith_run`: the trampoline (`ProverX64V3Clmul.Witness.Closure0Closure24.code`) runs every claim of its fill's job as
`ClaimRunIn` asks, under its block closure's contract (`ArithBlockIn`). The offsets' facts are checked here; the walks
are `ArithWalks`'; the piece's frame is `FillJobArith`'s.
-/

namespace ProverAsm.Contract.Layout.FillTramp.Arith

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverAsm.Contract.Layout.FillTramp
open ProverAsm.Model.Witness.Tables (TableKind)

public section

theorem offsOk : OffsOk O := ⟨by decide, by decide, by decide, by decide⟩

theorem bufOk : BufOk O := ⟨by decide, by decide, by decide⟩

theorem cutRegs [Kraken.Labels] : CutRegs O :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩

theorem pieceOk : PieceOk O FillJobArith.frameSize FillJobArith.bufOff := ⟨rfl, by decide, by decide, by decide⟩

theorem keepOk : ∀ o ∈ frameOffs O, ∃ e ∈ FillJobArith.keep, e.1 ≤ o ∧ o + 8 ≤ e.1 + e.2 := by decide

/-- The cuts' frame at the piece is the block closure's (`FillJobArith.FrameAt`). -/
theorem frameAt (isXor : Bool) : ∀ x : Ctx, x.kind = .arith isXor → ∀ t m, StdFrame O x t m →
    FillJobArith.FrameAt isXor x.y x.a t m := by
  intro x hk t m h
  obtain ⟨e, hr⟩ := h.rows (r := .rax) (r' := .rdx)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  rw [hk] at hr
  obtain ⟨h32, -, -, hh, hn, hL, hs, hb, hc, -⟩ := h
  exact ⟨h32, e, hr, hh, hn, hL, hs, hb, hc⟩

section
variable [Host] {k : Nat} (isXor : Bool)

/-- **`Arith`'s fill's claims, confined**, under its block closure's contract, with `Sb` and `Sm` bytes of stack below
its
frame. -/
theorem arith_run (hp : Placed ProverX64V3Clmul.Witness.Closure0Closure24.code k) {rt : Runtime} {S Sb Sm : Nat}
    (hspec : FillJobArith.ArithBlockIn rt Sb) (hmc : rt.budget ≤ Sm) (hS : O.fsz + Sb + Sm + 16 ≤ S) (T : Nat)
        (y : FillEnv)
    (vt : BitVec 64) (a : FillArgs) (tb : List (BitVec 64 × Nat)) (cell : BitVec 64)
    {Stp : MachineState → Prop} (hst : FillStop a.trace a.prog Stp) :
    ClaimRunIn rt S T (fillJob (.arith isXor) y.data vt a.height) cell
      (FillInv (.arith isXor) y a tb) (FillBytes (.arith isXor) y a tb)
      (fillEff (.arith isXor) a) (fillW (.arith isXor) a) (fun _ ↦ FillRd (.arith isXor) y a tb) Stp :=
  tramp_run hp walks offsOk bufOk cutRegs rfl rfl (by decide) hS hmc pieceOk keepOk
    (fun h ↦ absurd h (by decide)) (frameAt isXor) (hspec k hp isXor) T y vt a tb cell hst

end

#guard_axioms arith_run

end

end ProverAsm.Contract.Layout.FillTramp.Arith
