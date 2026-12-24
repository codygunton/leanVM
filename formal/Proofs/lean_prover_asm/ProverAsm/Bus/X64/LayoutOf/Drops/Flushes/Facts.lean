module

public import ProverAsm.Bus.X64.LayoutOf.Drops.Flushes.InvLive
public import ProverAsm.Bus.X64.LayoutOf.Drops.Flushes.InvToNat
public import ProverAsm.Bus.X64.LayoutOf.Drops.Flushes.InvMu
public import ProverAsm.Bus.X64.LayoutOf.DropForms.Kit

/-!
# `drop_glue::<Flushes>`: what the precondition gives

A side `sd` is a `Vec<Vec<Form>>` at `24 · sd` of the `Flushes` (`side_at`), each row a `Vec<Form>` in
its buffer (`row_at`), not empty (`row_pos`, `RowsFull`), so each buffer's block is one range. A
word of the `Flushes` (region 2) and of a live row (region 3) loads as at the entry (`load_hdr`,
`load_row`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.Drops.Flushes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

theorem off_off' (a : BitVec 64) (x y : Nat) : off (off a x) y = off a (x + y) := by
  simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem off_zero (a : BitVec 64) : off a 0 = a := BitVec.add_zero a

/-- A buffer of `cap ≠ 0` elements of 24 bytes is one block. -/
theorem block_one {b : Buf} (h : b.cap ≠ 0) : b.block 24 = [(b.ptr, 24 * b.cap)] := by
  simp [Buf.block, h]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f : FlushesRs} {s : FlushesShape}
  {m0 : MachineData}

theorem pre_in (h : DropFlushesPre rt S σ0 f s m0) : DropIn rt S σ0 [(reg m0 .rdi, 48)] s.blocks m0 := h.2.2

/-- **A side's `Vec<Vec<Form>>`** at `24 · sd` of the `Flushes`. -/
theorem side_at (h : DropFlushesPre rt S σ0 f s m0) {sd : Nat} (hsd : sd < 2) :
    FormssAt m0.dmem (off (reg m0 .rdi) (24 * sd)) (rows f sd) (side s sd) := by
  match sd, hsd with
  | 0, _ => rw [show 24 * 0 = 0 from rfl, off_zero]; exact h.1.1
  | 1, _ => exact h.1.2

theorem rows_len (h : DropFlushesPre rt S σ0 f s m0) {sd : Nat} (hsd : sd < 2) :
    (side s sd).rows.length = (rows f sd).length := (side_at h hsd).2.1

/-- **The row `i`**, a `Vec<Form>` at `24 · i` of the side's buffer. -/
theorem row_at (h : DropFlushesPre rt S σ0 f s m0) {sd : Nat} (hsd : sd < 2) {i : Nat}
    (hi : i < (rows f sd).length) :
    ∃ hi' : i < (side s sd).rows.length,
      FormsAt m0.dmem (off (side s sd).buf.ptr (24 * i)) (rows f sd)[i] ((side s sd).rows[i]) :=
  ⟨by rw [rows_len h hsd]; exact hi, (side_at h hsd).2.2 i hi _⟩

/-- A row is not empty. -/
theorem row_pos (h : DropFlushesPre rt S σ0 f s m0) {sd : Nat} (hsd : sd < 2) {i : Nat}
    (hi : i < (rows f sd).length) : 0 < ((rows f sd)[i]).length := by
  refine List.length_pos_iff.mpr (h.2.1 _ ?_)
  match sd, hsd with
  | 0, _ => exact List.mem_append_left _ (List.getElem_mem hi)
  | 1, _ => exact List.mem_append_right _ (List.getElem_mem hi)

/-- A side with a row: its buffer one block, the row inside it. -/
theorem side_cap (h : DropFlushesPre rt S σ0 f s m0) {sd : Nat} (hsd : sd < 2) {i : Nat}
    (hi : i < (rows f sd).length) : i < (side s sd).buf.cap ∧ (side s sd).buf.cap ≠ 0 := by
  have := (side_at h hsd).1.2.2.2.1
  omega

/-- A row's buffer: one block holding its forms. -/
theorem row_cap (h : DropFlushesPre rt S σ0 f s m0) {sd : Nat} (hsd : sd < 2) {i : Nat}
    (hi : i < (rows f sd).length) (hi' : i < (side s sd).rows.length) :
    ((rows f sd)[i]).length ≤ ((side s sd).rows[i]).buf.cap ∧ ((side s sd).rows[i]).buf.cap ≠ 0 := by
  have h1 := ((side_at h hsd).2.2 i hi hi').1.2.2.2.1
  have h2 := row_pos h hsd hi
  omega

/-- **The row `i`'s 24 bytes are inside the side's buffer's block.** -/
theorem row_inside (h : DropFlushesPre rt S σ0 f s m0) {sd : Nat} (hsd : sd < 2) {i : Nat}
    (hi : i < (rows f sd).length) {L : List (BitVec 64 × Nat)} (hL : (side s sd).buf.block 24 ⊆ L) :
    Inside L (off (side s sd).buf.ptr (24 * i)) 24 := by
  obtain ⟨hic, hc⟩ := side_cap h hsd hi
  refine ⟨_, hL (by rw [block_one hc]; exact List.mem_singleton_self _), 24 * i, by simp only; omega, rfl⟩

/-- **A word of the `Flushes`**, region 2 of a standard cut. -/
theorem load_hdr (h : DropFlushesPre rt S σ0 f s m0) (hS : 64 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k m0 S σ0 s c P g st) (hc : Std 64 c = true) (hr : c.rs[2]? = some (5, 48))
    {L : List (BitVec 64 × Nat)} (hM : Mem rt σ0 m0 s.blocks L st.data) {o v : Nat} (ho : o + 8 ≤ 48)
    (hv : UsizeAt m0.dmem (off (reg m0 .rdi) o) v) :
    (c.envAt k g st.data).load 2 o 8 = BitVec.ofNat 64 v :=
  load_in (pre_in h) hS hA hc hM (r := 2) (b := reg m0 .rdi) (n := 48)
    (by rw [Cut.regions_get, hr]; simp [show g 5 = reg m0 .rdi from hA.fixed.regs .rdi])
    (.inl ⟨_, List.mem_singleton_self _, 0, by omega, by simp⟩) ho hv

/-- **A word of a live row**, region 3 of a standard cut. -/
theorem load_row (h : DropFlushesPre rt S σ0 f s m0) (hS : 64 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k m0 S σ0 s c P g st) (hc : Std 64 c = true) (hr : c.rs[3]? = some (19, 24))
    {sd i : Nat} (hsd : sd < 2) (hi : i < (rows f sd).length) (h19 : g 19 = off (side s sd).buf.ptr (24 * i))
    {L : List (BitVec 64 × Nat)} (hM : Mem rt σ0 m0 s.blocks L st.data) (hL : (side s sd).buf.block 24 ⊆ L)
    {o v : Nat} (ho : o + 8 ≤ 24) (hv : UsizeAt m0.dmem (off (off (side s sd).buf.ptr (24 * i)) o) v) :
    (c.envAt k g st.data).load 3 o 8 = BitVec.ofNat 64 v :=
  load_in (pre_in h) hS hA hc hM (r := 3) (b := off (side s sd).buf.ptr (24 * i)) (n := 24)
    (by rw [Cut.regions_get, hr]; simp [h19]) (.inr (row_inside h hsd hi hL)) ho hv

end

end

end ProverAsm.Bus.X64.LayoutOf.Drops.Flushes
