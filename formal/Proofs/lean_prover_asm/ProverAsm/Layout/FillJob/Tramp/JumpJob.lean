module

public import ProverAsm.Layout.FillJob.Tramp.Job
public import ProverAsm.Layout.FillJob.Tramp.JumpWalks
public import ProverAsm.Layout.FillJob.Jump
import ProverAsm.Heavy

/-!
# `JUMP`'s fill's claims, confined

`jump_run`: the trampoline (`ProverX64V3Clmul.Witness.Closure2Closure2.code`) runs every claim of its fill's job as
`ClaimRunIn` asks, under its block closure's contract (`JumpBlockIn`). The offsets' facts are checked here; the walks
are `JumpWalks`'; the piece's frame is `FillJobJump`'s.
-/

namespace ProverAsm.Contract.Layout.FillTramp.Jump

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverAsm.Contract.Layout.FillTramp
open ProverAsm.Model.Witness.Tables (TableKind)

public section

theorem offsOk : OffsOk O := ⟨by decide, by decide, by decide, by decide⟩

theorem bufOk : BufOk O := ⟨by decide, by decide, by decide⟩

theorem cutRegs [Kraken.Labels] : CutRegs O :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩

theorem pieceOk : PieceOk O FillJobJump.frameSize FillJobJump.bufOff := ⟨rfl, by decide, by decide, by decide⟩

theorem keepOk : ∀ o ∈ frameOffs O, ∃ e ∈ FillJobJump.keep, e.1 ≤ o ∧ o + 8 ≤ e.1 + e.2 := by decide

/-- The cuts' frame at the piece is the block closure's (`FillJobJump.FrameAt`). -/
theorem frameAt : ∀ x : Ctx, x.kind = .jump → ∀ t m, StdFrame O x t m → FillJobJump.FrameAt x.y x.a t m := by
  intro x hk t m h
  obtain ⟨e, hr⟩ := h.rows (r := .rcx) (r' := .rdx)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  rw [hk] at hr
  obtain ⟨h32, -, -, hh, hn, hL, hs, hb, hc, hwo, hrbx, hex⟩ := h
  have hrb : reg m .rbx = x.y.wo := hrbx rfl
  have h240 : slotAt m 240 27 := hex (240, 27) (List.mem_cons_self ..)
  have h248 : slotAt m 248 0 := hex (248, 0) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact ⟨hrb, h32, e, hr, hh, hn, hL, hs, hb, hwo, hc, h240, h248⟩

section
variable [Host] {k : Nat}

/-- **`JUMP`'s fill's claims, confined**, under its block closure's contract, with `Sb` and `Sm` bytes of stack below
its
frame. -/
theorem jump_run (hp : Placed ProverX64V3Clmul.Witness.Closure2Closure2.code k) {rt : Runtime} {S Sb Sm : Nat}
    (hspec : FillJobJump.JumpBlockIn rt Sb) (hmc : rt.budget ≤ Sm) (hS : O.fsz + Sb + Sm + 16 ≤ S) (T : Nat)
        (y : FillEnv)
    (vt : BitVec 64) (a : FillArgs) (tb : List (BitVec 64 × Nat)) (cell : BitVec 64)
    {Stp : MachineState → Prop} (hst : FillStop a.trace a.prog Stp) :
    ClaimRunIn rt S T (fillJob .jump y.data vt a.height) cell (FillInv .jump y a tb) (FillBytes .jump y a tb)
      (fillEff .jump a) (fillW .jump a) (fun _ ↦ FillRd .jump y a tb) Stp :=
  tramp_run hp walks offsOk bufOk cutRegs rfl rfl (by decide) hS hmc pieceOk keepOk
    (fun _ ↦ List.mem_cons_self ..) frameAt (hspec k hp) T y vt a tb cell hst

end

#guard_axioms jump_run

end

end ProverAsm.Contract.Layout.FillTramp.Jump
