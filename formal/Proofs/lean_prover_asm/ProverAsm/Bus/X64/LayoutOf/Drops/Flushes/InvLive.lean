module

public import ProverAsm.Bus.X64.LayoutOf.Drops.Flushes.Inv

/-!
# `drop_glue::<Flushes>`: the live blocks along the rows
-/

namespace ProverAsm.Bus.X64.LayoutOf.Drops.Flushes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-! ## The blocks -/

theorem blocks_side (s : FlushesShape) :
    s.blocks = (side s 0).blocks ++ (side s 1).blocks := rfl

theorem side_blocks_sub (s : FlushesShape) {sd : Nat} (hsd : sd < 2) {b : BitVec 64 × Nat}
    (hb : b ∈ (side s sd).blocks) : b ∈ s.blocks := by
  match sd, hsd with
  | 0, _ => exact List.mem_append_left _ hb
  | 1, _ => exact List.mem_append_right _ hb

theorem rows_drop (s : FormssShape) {i : Nat} (hi : i < s.rows.length) :
    (s.rows.drop i).flatMap FormsShape.blocks =
      s.rows[i].blocks ++ (s.rows.drop (i + 1)).flatMap FormsShape.blocks := by
  rw [List.drop_eq_getElem_cons hi, List.flatMap_cons]

/-- At a row's head: its forms' trees, then its buffer and the rest. -/
theorem live_split (s : FlushesShape) (sd : Nat) {i : Nat} (hi : i < (side s sd).rows.length) :
    (liveRow s sd i).Perm (((side s sd).rows[i]).forms.flatMap formBlocks ++
      (((side s sd).rows[i]).buf.block 24 ++ liveRow s sd (i + 1))) := by
  unfold liveRow
  rw [rows_drop _ hi]
  simpa only [FormsShape.blocks, List.append_assoc] using
    (List.perm_append_comm (l₁ := ((side s sd).rows[i]).buf.block 24)
      (l₂ := ((side s sd).rows[i]).forms.flatMap formBlocks)).append_right
      ((((side s sd).rows.drop (i + 1)).flatMap FormsShape.blocks ++ (side s sd).buf.block 24) ++ after s sd)

/-- At the head of the row `0`: every block of the side. -/
theorem live_zero (s : FlushesShape) (sd : Nat) :
    (liveRow s sd 0).Perm ((side s sd).blocks ++ after s sd) := by
  unfold liveRow FormssShape.blocks
  rw [List.drop_zero]
  exact (List.perm_append_comm.append_right _)

/-- Past the last row: the side's buffer and what is after it. -/
theorem live_end (s : FlushesShape) (sd : Nat) {n : Nat} (hn : (side s sd).rows.length ≤ n) :
    liveRow s sd n = (side s sd).buf.block 24 ++ after s sd := by
  unfold liveRow
  rw [List.drop_of_length_le hn]
  rfl


end

end ProverAsm.Bus.X64.LayoutOf.Drops.Flushes
