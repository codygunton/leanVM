module

public import ProverAsm.Layout.FillJob.Tramp.Job
public import ProverAsm.Layout.FillJob.Tramp.SetWalks
public import ProverAsm.Layout.FillJob.Set
import ProverAsm.Heavy

/-!
# `SET`'s fill's claims, confined

`set_run`: the trampoline (`ProverX64V3Clmul.Witness.Closure0Closure22.code`) runs every claim of its fill's job as
`ClaimRunIn` asks, under its block closure's contract (`SetBlockIn`). The offsets' facts are checked here; the walks
are `SetWalks`'; the piece's frame is `FillJobSet`'s.
-/

namespace ProverAsm.Contract.Layout.FillTramp.Set

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverAsm.Contract.Layout.FillTramp
open ProverAsm.Model.Witness.Tables (TableKind)

public section

theorem offsOk : OffsOk O := ⟨by decide, by decide, by decide, by decide⟩

theorem bufOk : BufOk O := ⟨by decide, by decide, by decide⟩

theorem cutRegs [Kraken.Labels] : CutRegs O :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩

theorem pieceOk : PieceOk O FillJobSet.frameSize FillJobSet.bufOff := ⟨rfl, by decide, by decide, by decide⟩

theorem keepOk : ∀ o ∈ frameOffs O, ∃ e ∈ FillJobSet.keep, e.1 ≤ o ∧ o + 8 ≤ e.1 + e.2 := by decide

/-- The cuts' frame at the piece is the block closure's (`FillJobSet.FrameAt`). -/
theorem frameAt : ∀ x : Ctx, x.kind = .set → ∀ t m, StdFrame O x t m → FillJobSet.FrameAt x.y x.a t m := by
  intro x hk t m h
  obtain ⟨e, hr⟩ := h.rows (r := .rax) (r' := .rdx)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  rw [hk] at hr
  obtain ⟨h32, -, -, hh, hn, hL, hs, hb, hc, -⟩ := h
  exact ⟨h32, e, hr, hh, hn, hL, hs, hb, hc⟩

section
variable [Host] {k : Nat}

/-- **`SET`'s fill's claims, confined**, under its block closure's contract, with `Sb` and `Sm` bytes of stack below
its
frame. -/
theorem set_run (hp : Placed ProverX64V3Clmul.Witness.Closure0Closure22.code k) {rt : Runtime} {S Sb Sm : Nat}
    (hspec : FillJobSet.SetBlockIn rt Sb) (hmc : rt.budget ≤ Sm) (hS : O.fsz + Sb + Sm + 16 ≤ S) (T : Nat) (y : FillEnv)
    (vt : BitVec 64) (a : FillArgs) (tb : List (BitVec 64 × Nat)) (cell : BitVec 64)
    {Stp : MachineState → Prop} (hst : FillStop a.trace a.prog Stp) :
    ClaimRunIn rt S T (fillJob .set y.data vt a.height) cell (FillInv .set y a tb) (FillBytes .set y a tb)
      (fillEff .set a) (fillW .set a) (fun _ ↦ FillRd .set y a tb) Stp :=
  tramp_run hp walks offsOk bufOk cutRegs rfl rfl (by decide) hS hmc pieceOk keepOk
    (fun h ↦ absurd h (by decide)) frameAt (hspec k hp) T y vt a tb cell hst

end

#guard_axioms set_run

end

end ProverAsm.Contract.Layout.FillTramp.Set
