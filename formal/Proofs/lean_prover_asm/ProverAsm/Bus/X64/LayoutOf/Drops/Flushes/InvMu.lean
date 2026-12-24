module

public import ProverAsm.Bus.X64.LayoutOf.Drops.Flushes.Inv

/-!
# `drop_glue::<Flushes>`: the row loops' cuts, facts and measure
-/

namespace ProverAsm.Bus.X64.LayoutOf.Drops.Flushes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

theorem node_row (sd : Nat) (hsd : sd < 2) :
    node (rowNode sd 0) = hd sd ∧ node (rowNode sd 1) = dr sd ∧ node (rowNode sd 2) = fr sd := by
  match sd, hsd with
  | 0, _ => exact ⟨rfl, rfl, rfl⟩
  | 1, _ => exact ⟨rfl, rfl, rfl⟩

section
variable [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {m0 : MachineData} {f : FlushesRs} {s : FlushesShape}

theorem fact_row (sd : Nat) (hsd : sd < 2) :
    fact rt σ0 m0 f s (rowNode sd 0) = PHd rt σ0 m0 f s sd ∧ fact rt σ0 m0 f s (rowNode sd 1) = PDr rt σ0 m0 f s sd ∧
      fact rt σ0 m0 f s (rowNode sd 2) = PFr rt σ0 m0 f s sd := by
  match sd, hsd with
  | 0, _ => exact ⟨rfl, rfl, rfl⟩
  | 1, _ => exact ⟨rfl, rfl, rfl⟩

end

theorem μ_row {sd : Nat} (hsd : sd < 2) {g : Nat → BitVec 64} {d : MachineData} (c : Nat) (hc : c < 3) :
    μ (rowNode sd c) g d = (2 - sd) * blk + 3 * (g 20).toNat + (2 - c) := by
  match sd, hsd, c, hc with
  | 0, _, 0, _ => rfl
  | 0, _, 1, _ => rfl
  | 0, _, 2, _ => rfl
  | 1, _, 0, _ => rfl
  | 1, _, 1, _ => rfl
  | 1, _, 2, _ => rfl


end

end ProverAsm.Bus.X64.LayoutOf.Drops.Flushes
