module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.WalkProbe
public meta import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.WalkProbe
import ProverAsm.Heavy

/-!
# `Segment::over` (x86-64): the insert slot's search, run by the symbolic executor

hashbrown's `find_insert_slot` for the cell's hash (R15) in the overlay, after the new `Over` is
copied to the frame:

- `wSlot0`, from `.LBB522_22` (directive `158`): the probe's first group, at `ctrl + (R15 & mask)`;
  its special bytes (`slotMask`, the bytes' top bits) to `174` at the lowest's bucket, or none to
  `213`, R8 the stride `16`;
- `wSlotG`, from `.LBB522_24` (`213`): a further group, at `ctrl + ((R8 + R15) & mask)`, R8 16 up;
- `wByte`, from `174`: the slot's control byte (R8); special to `177`, full (a table of fewer than
  16 buckets, through the trailing group) to the fix-up `222`;
- `wFix`, from `222`: the group at `ctrl` (16-aligned), its lowest special byte (RDX) to `226`;
  `wFixB` from `226`: that byte (R8) to `177`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Over

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentOver

@[expose] public section

/-- The group's special bytes (`EMPTY` or `DELETED`): `VPMOVMSKB`, the bytes' top bits. -/
def slotMask : Sym := movmskB 16 grpL

/-- No byte of the group is special. -/
def zS : SBool := .cmp .eq .W32 (.bin .and .W32 slotMask slotMask) (.lit 0)

/-- The overlay's control pointer and mask in the segment. -/
def ctrlS : Sym := .load 1 120 8
def maskS : Sym := .load 1 128 8

/-- The lowest special byte's bucket, the group at `pos`: `(pos + tzcnt) & mask`. -/
def slotIdx (pos m : Sym) : Sym := .bin .and .W64 (.bin .add .W64 pos (.un .ctz .W32 slotMask)) m

/-- The slot's control byte, zero-extended. -/
def ctrlByte : Sym := .un (.zext .W8) .W32 (.load 2 0 1)

/-- The control byte is full: its top bit clear. -/
def zFull : SBool := (SBool.msb .W8 (.bin .and .W8 ctrlByte ctrlByte)).not

/-- The registers the search keeps. -/
def slotKept : List Reg64 := [.rax, .rbx, .rcx, .rsi, .rbp, .r11, .r12, .r13, .r14]

/-- What the slot walks keep: RSP at frame offset `0`, RDI the segment, XMM0 and XMM3 their atoms;
the registers `ks`. -/
def slotBase (S : SState) (ks : List Reg64) : Bool :=
  S.reg .rsp == some (.ptr 0 8) && S.reg .rdi == some (.ptr 1 0) &&
    S.vreg .mm0 == some (xL .mm0) && S.vreg .mm3 == some (xL .mm3) && keepsAll S ks

end

set_option Elab.async false

sym_walk wSlot0 := run code (jumpTable code) cuts 158 slot0S
sym_walk wSlotG := run code (jumpTable code) cuts 213 slotGS
sym_walk wByte := run code (jumpTable code) cuts 174 byteS
sym_walk wFix := run code (jumpTable code) cuts 222 fixS
sym_walk wFixB := run code (jumpTable code) cuts 226 byteS

public section

/-- `wSlot0`'s leaves: no special byte, to the next group; the lowest special byte's slot. -/
theorem wSlot0_eq : run code (jumpTable code) cuts 158 slot0S = some
    [⟨[(zS, true)], wSlot0.S0, .at 213⟩, ⟨[(zS, false)], wSlot0.S1, .at 174⟩] := by
  rw [wSlot0]
  decide +kernel

theorem wSlot0_S0 : slotBase wSlot0.S0 [.rbx, .rsi, .rbp, .r11, .r12, .r13, .r14] = true ∧
    wSlot0.S0.reg .rax = some maskS ∧ wSlot0.S0.reg .rcx = some ctrlS ∧
    wSlot0.S0.reg .r8 = some (.lit 16) ∧
    wSlot0.S0.reg .r15 = some (.bin .and .W64 (.reg .r15) maskS) := by
  decide +kernel

theorem wSlot0_S1 : slotBase wSlot0.S1 [.rbx, .rsi, .rbp, .r11, .r12, .r13, .r14] = true ∧
    wSlot0.S1.reg .rax = some maskS ∧ wSlot0.S1.reg .rcx = some ctrlS ∧
    wSlot0.S1.reg .rdx = some (slotIdx (.bin .and .W64 (.reg .r15) maskS) maskS) := by
  decide +kernel

/-- `wSlot0`'s writes: the new `Over`'s cell, from the frame's `24` to its `80`. -/
theorem wSlot0_mem : wSlot0.S0.mem = wSlot0.S1.mem := by decide +kernel

/-- `wSlotG`'s leaves: the lowest special byte's slot; no special byte, to the next group. -/
theorem wSlotG_eq : run code (jumpTable code) cuts 213 slotGS = some
    [⟨[(zS.not, true)], wSlotG.S0, .at 174⟩, ⟨[(zS.not, false)], wSlotG.S1, .at 213⟩] := by
  rw [wSlotG]
  decide +kernel

theorem wSlotG_S0 : slotBase wSlotG.S0 slotKept = true ∧
    wSlotG.S0.mem = [] ∧
    wSlotG.S0.reg .rdx =
      some (slotIdx (.bin .and .W64 (.bin .add .W64 (.reg .r8) (.reg .r15)) (.reg .rax)) (.reg .rax)) := by
  decide +kernel

theorem wSlotG_S1 : slotBase wSlotG.S1 slotKept = true ∧
    wSlotG.S1.mem = [] ∧ wSlotG.S1.reg .r8 = some (.bin .add .W64 (.lit 16) (.reg .r8)) ∧
    wSlotG.S1.reg .r15 =
      some (.bin .and .W64 (.bin .add .W64 (.reg .r8) (.reg .r15)) (.reg .rax)) := by
  decide +kernel

/-- `wByte`'s leaves: a full byte, to the fix-up; a special one, to the writes. -/
theorem wByte_eq : run code (jumpTable code) cuts 174 byteS = some
    [⟨[(zFull, true)], wByte.S0, .at 222⟩, ⟨[(zFull, false)], wByte.S0, .at 177⟩] := by
  rw [wByte]
  decide +kernel

theorem wByte_S0 : slotBase wByte.S0 (.rdx :: slotKept) = true ∧
    wByte.S0.mem = [] ∧ wByte.S0.reg .r8 = some ctrlByte := by
  decide +kernel

theorem wFix_eq : run code (jumpTable code) cuts 222 fixS = some [⟨[], wFix.S0, .at 226⟩] := by
  rw [wFix]

theorem wFix_S0 : slotBase wFix.S0 slotKept = true ∧
    wFix.S0.mem = [] ∧ wFix.S0.reg .rdx = some (.un .ctz .W32 slotMask) := by
  decide +kernel

theorem wFixB_eq : run code (jumpTable code) cuts 226 byteS = some [⟨[], wFixB.S0, .at 177⟩] := by
  rw [wFixB]

theorem wFixB_S0 : slotBase wFixB.S0 (.rdx :: slotKept) = true ∧
    wFixB.S0.mem = [] ∧ wFixB.S0.reg .r8 = some ctrlByte := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Over
