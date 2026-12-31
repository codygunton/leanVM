module

public import ProverAsm.Runtime.X64.Decoder.Gen.X64
import ProverAsm.Heavy

/-!
# The decoder on a longer window

`decode_mono`: what `decodeX64Instr` accepts on a window of bytes, it accepts with the same result on each longer window that begins with the same bytes (`Sub`). The old search decodes a function on more bytes than the verifier.
The proof goes through the decoder's sections (`Decoder/Gen/X64.lean`), one lemma for each.
-/

namespace ProverAsm.Runtime.X64.RdDec

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 Kraken.X64
open ParseFast (Rd)

/-- Each read that succeeds on `r` gives the same on `r'`. -/
public structure Sub (r r' : Rd) : Prop where
  u8 : ∀ i b, r.u8 i = some b → r'.u8 i = some b
  u16 : ∀ i b, r.u16 i = some b → r'.u16 i = some b
  u32 : ∀ i b, r.u32 i = some b → r'.u32 i = some b
  u64 : ∀ i b, r.u64 i = some b → r'.u64 i = some b

set_option linter.unusedVariables false

variable {r r' : Rd}

/-- `y` gives what `x` gives, if `x` is no error. -/
def Le {α : Type} (x y : Except String α) : Prop := ∀ v, x = .ok v → y = .ok v

theorem Le.rfl {α : Type} {x : Except String α} : Le x x := fun _ h ↦ h
theorem Le.err {α : Type} {e : String} {y : Except String α} : Le (.error e) y := fun _ h ↦ by cases h
theorem Le.throw {α : Type} {e : String} {y : Except String α} : Le (MonadExcept.throw e) y := fun _ h ↦ by cases h
theorem Le.bind {α β : Type} {x x' : Except String α} {f f' : α → Except String β} (h : Le x x') (hf : ∀ a, Le (f a) (f' a)) : Le (x >>= f) (x' >>= f') := fun v hv ↦ by
  cases x with
  | error e => cases hv
  | ok a => rw [h a _root_.rfl]; exact hf a v hv
theorem Le.ite {α : Type} {c : Prop} [Decidable c] {x y x' y' : Except String α} (h1 : Le x x') (h2 : Le y y') : Le (if c then x else y) (if c then x' else y') := by
  split
  · exact h1
  · exact h2
theorem Le.throwBind {α β : Type} {e : String} {f : α → Except String β} {y : Except String β} : Le ((MonadExcept.throw e : Except String α) >>= f) y := fun _ h ↦ by cases h

/-- The steps that do not depend on a section: `h` is the inclusion of the windows. -/
syntax "mono_step" ident : tactic
macro_rules
  | `(tactic| mono_step $h) => `(tactic| first
    | with_reducible exact Le.rfl
    | with_reducible_and_instances exact Le.throw
    | with_reducible_and_instances exact Le.err
    | with_reducible_and_instances exact Le.throwBind
    | with_reducible_and_instances refine Le.ite ?_ ?_
    | with_reducible_and_instances refine Le.bind ?_ (fun _ ↦ ?_)
    | (split <;>
        first
          | (rename_i heq; have e := Sub.u8 $h _ _ heq; simp only [e])
          | (rename_i heq; have e := Sub.u32 $h _ _ heq; simp only [e])
          | (rename_i heq; have e := Sub.u16 $h _ _ heq; simp only [e])
          | skip)
    | dsimp only)

theorem readS8_mono (h : Sub r r') (o : Nat) : Le (readS8 r o) (readS8 r' o) := by
  unfold readS8
  repeat' mono_step h

theorem readImmU8_mono (h : Sub r r') (o : Nat) : Le (readImmU8 r o) (readImmU8 r' o) := by
  unfold readImmU8
  repeat' mono_step h

theorem readS32_mono (h : Sub r r') (o : Nat) : Le (readS32 r o) (readS32 r' o) := by
  unfold readS32
  repeat' mono_step h

theorem readS64_mono (h : Sub r r') (o : Nat) : Le (readS64 r o) (readS64 r' o) := by
  unfold readS64
  cases e : r.u64 o with
  | none => exact Le.throw
  | some u => rw [h.u64 _ _ e]; exact Le.rfl

theorem decodeModRM_mono (h : Sub r r') (w : Width) (rex : Rex) (o : Nat) : Le (decodeModRM w rex r o) (decodeModRM w rex r' o) := by
  unfold decodeModRM
  have h8 := readS8_mono h
  have h32 := readS32_mono h
  repeat' first
    | exact h8 _
    | exact h32 _
    | mono_step h

theorem decodeVexModRM_mono (h : Sub r r') (v : Vex) (off : Nat) : Le (decodeVexModRM v r off) (decodeVexModRM v r' off) := by
  unfold decodeVexModRM
  repeat' first
    | with_reducible exact decodeModRM_mono h _ _ _
    | mono_step h

theorem decodeVexBmi_mono (h : Sub r r') (v : Vex) (off pos : Nat) : Le (decodeVexBmi v r off pos) (decodeVexBmi v r' off pos) := by
  unfold decodeVexBmi
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact decodeVexModRM_mono h _ _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx0_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx0 v op r off m) (avx0 v op r' off m) := by
  unfold avx0
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx1_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx1 v op r off m) (avx1 v op r' off m) := by
  unfold avx1
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx2_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx2 v op r off m) (avx2 v op r' off m) := by
  unfold avx2
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx3_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx3 v op r off m) (avx3 v op r' off m) := by
  unfold avx3
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx4_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx4 v op r off m) (avx4 v op r' off m) := by
  unfold avx4
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx5_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx5 v op r off m) (avx5 v op r' off m) := by
  unfold avx5
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx6_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx6 v op r off m) (avx6 v op r' off m) := by
  unfold avx6
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx7_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx7 v op r off m) (avx7 v op r' off m) := by
  unfold avx7
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx8_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx8 v op r off m) (avx8 v op r' off m) := by
  unfold avx8
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx9_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx9 v op r off m) (avx9 v op r' off m) := by
  unfold avx9
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx10_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx10 v op r off m) (avx10 v op r' off m) := by
  unfold avx10
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx11_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx11 v op r off m) (avx11 v op r' off m) := by
  unfold avx11
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx12_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx12 v op r off m) (avx12 v op r' off m) := by
  unfold avx12
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx13_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx13 v op r off m) (avx13 v op r' off m) := by
  unfold avx13
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx14_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx14 v op r off m) (avx14 v op r' off m) := by
  unfold avx14
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx15_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx15 v op r off m) (avx15 v op r' off m) := by
  unfold avx15
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx16_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx16 v op r off m) (avx16 v op r' off m) := by
  unfold avx16
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx17_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx17 v op r off m) (avx17 v op r' off m) := by
  unfold avx17
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx18_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx18 v op r off m) (avx18 v op r' off m) := by
  unfold avx18
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx19_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx19 v op r off m) (avx19 v op r' off m) := by
  unfold avx19
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx20_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx20 v op r off m) (avx20 v op r' off m) := by
  unfold avx20
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx21_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx21 v op r off m) (avx21 v op r' off m) := by
  unfold avx21
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx22_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx22 v op r off m) (avx22 v op r' off m) := by
  unfold avx22
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx23_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx23 v op r off m) (avx23 v op r' off m) := by
  unfold avx23
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx24_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx24 v op r off m) (avx24 v op r' off m) := by
  unfold avx24
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx25_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx25 v op r off m) (avx25 v op r' off m) := by
  unfold avx25
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx26_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx26 v op r off m) (avx26 v op r' off m) := by
  unfold avx26
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx27_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx27 v op r off m) (avx27 v op r' off m) := by
  unfold avx27
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx28_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx28 v op r off m) (avx28 v op r' off m) := by
  unfold avx28
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx29_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx29 v op r off m) (avx29 v op r' off m) := by
  unfold avx29
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx30_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx30 v op r off m) (avx30 v op r' off m) := by
  unfold avx30
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx31_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx31 v op r off m) (avx31 v op r' off m) := by
  unfold avx31
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx32_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx32 v op r off m) (avx32 v op r' off m) := by
  unfold avx32
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx33_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx33 v op r off m) (avx33 v op r' off m) := by
  unfold avx33
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx34_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx34 v op r off m) (avx34 v op r' off m) := by
  unfold avx34
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx35_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx35 v op r off m) (avx35 v op r' off m) := by
  unfold avx35
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx36_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx36 v op r off m) (avx36 v op r' off m) := by
  unfold avx36
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx37_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx37 v op r off m) (avx37 v op r' off m) := by
  unfold avx37
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx38_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx38 v op r off m) (avx38 v op r' off m) := by
  unfold avx38
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx39_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx39 v op r off m) (avx39 v op r' off m) := by
  unfold avx39
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx40_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx40 v op r off m) (avx40 v op r' off m) := by
  unfold avx40
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx41_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx41 v op r off m) (avx41 v op r' off m) := by
  unfold avx41
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx42_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx42 v op r off m) (avx42 v op r' off m) := by
  unfold avx42
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx43_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx43 v op r off m) (avx43 v op r' off m) := by
  unfold avx43
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx44_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx44 v op r off m) (avx44 v op r' off m) := by
  unfold avx44
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx45_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx45 v op r off m) (avx45 v op r' off m) := by
  unfold avx45
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx46_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx46 v op r off m) (avx46 v op r' off m) := by
  unfold avx46
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx47_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx47 v op r off m) (avx47 v op r' off m) := by
  unfold avx47
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx48_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx48 v op r off m) (avx48 v op r' off m) := by
  unfold avx48
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx49_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx49 v op r off m) (avx49 v op r' off m) := by
  unfold avx49
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx50_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx50 v op r off m) (avx50 v op r' off m) := by
  unfold avx50
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx51_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx51 v op r off m) (avx51 v op r' off m) := by
  unfold avx51
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx52_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx52 v op r off m) (avx52 v op r' off m) := by
  unfold avx52
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx53_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx53 v op r off m) (avx53 v op r' off m) := by
  unfold avx53
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx54_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx54 v op r off m) (avx54 v op r' off m) := by
  unfold avx54
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx55_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx55 v op r off m) (avx55 v op r' off m) := by
  unfold avx55
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx56_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx56 v op r off m) (avx56 v op r' off m) := by
  unfold avx56
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx57_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx57 v op r off m) (avx57 v op r' off m) := by
  unfold avx57
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx58_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx58 v op r off m) (avx58 v op r' off m) := by
  unfold avx58
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx59_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx59 v op r off m) (avx59 v op r' off m) := by
  unfold avx59
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx60_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx60 v op r off m) (avx60 v op r' off m) := by
  unfold avx60
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx61_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx61 v op r off m) (avx61 v op r' off m) := by
  unfold avx61
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx62_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx62 v op r off m) (avx62 v op r' off m) := by
  unfold avx62
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx63_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx63 v op r off m) (avx63 v op r' off m) := by
  unfold avx63
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx64_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx64 v op r off m) (avx64 v op r' off m) := by
  unfold avx64
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx65_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx65 v op r off m) (avx65 v op r' off m) := by
  unfold avx65
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx66_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx66 v op r off m) (avx66 v op r' off m) := by
  unfold avx66
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx67_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx67 v op r off m) (avx67 v op r' off m) := by
  unfold avx67
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx68_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx68 v op r off m) (avx68 v op r' off m) := by
  unfold avx68
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx69_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx69 v op r off m) (avx69 v op r' off m) := by
  unfold avx69
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx70_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx70 v op r off m) (avx70 v op r' off m) := by
  unfold avx70
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx71_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx71 v op r off m) (avx71 v op r' off m) := by
  unfold avx71
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx72_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx72 v op r off m) (avx72 v op r' off m) := by
  unfold avx72
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx73_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx73 v op r off m) (avx73 v op r' off m) := by
  unfold avx73
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx74_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx74 v op r off m) (avx74 v op r' off m) := by
  unfold avx74
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx75_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx75 v op r off m) (avx75 v op r' off m) := by
  unfold avx75
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx76_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx76 v op r off m) (avx76 v op r' off m) := by
  unfold avx76
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx77_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx77 v op r off m) (avx77 v op r' off m) := by
  unfold avx77
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx78_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx78 v op r off m) (avx78 v op r' off m) := by
  unfold avx78
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx79_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx79 v op r off m) (avx79 v op r' off m) := by
  unfold avx79
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx80_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx80 v op r off m) (avx80 v op r' off m) := by
  unfold avx80
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx81_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx81 v op r off m) (avx81 v op r' off m) := by
  unfold avx81
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx82_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx82 v op r off m) (avx82 v op r' off m) := by
  unfold avx82
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx83_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx83 v op r off m) (avx83 v op r' off m) := by
  unfold avx83
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx84_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx84 v op r off m) (avx84 v op r' off m) := by
  unfold avx84
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx85_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx85 v op r off m) (avx85 v op r' off m) := by
  unfold avx85
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx86_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx86 v op r off m) (avx86 v op r' off m) := by
  unfold avx86
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx87_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx87 v op r off m) (avx87 v op r' off m) := by
  unfold avx87
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx88_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx88 v op r off m) (avx88 v op r' off m) := by
  unfold avx88
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx89_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx89 v op r off m) (avx89 v op r' off m) := by
  unfold avx89
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx90_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx90 v op r off m) (avx90 v op r' off m) := by
  unfold avx90
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx91_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx91 v op r off m) (avx91 v op r' off m) := by
  unfold avx91
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx92_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx92 v op r off m) (avx92 v op r' off m) := by
  unfold avx92
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx93_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx93 v op r off m) (avx93 v op r' off m) := by
  unfold avx93
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx94_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx94 v op r off m) (avx94 v op r' off m) := by
  unfold avx94
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx95_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx95 v op r off m) (avx95 v op r' off m) := by
  unfold avx95
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx96_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx96 v op r off m) (avx96 v op r' off m) := by
  unfold avx96
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx97_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx97 v op r off m) (avx97 v op r' off m) := by
  unfold avx97
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx98_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx98 v op r off m) (avx98 v op r' off m) := by
  unfold avx98
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx99_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx99 v op r off m) (avx99 v op r' off m) := by
  unfold avx99
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx100_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx100 v op r off m) (avx100 v op r' off m) := by
  unfold avx100
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx101_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx101 v op r off m) (avx101 v op r' off m) := by
  unfold avx101
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx102_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx102 v op r off m) (avx102 v op r' off m) := by
  unfold avx102
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx103_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx103 v op r off m) (avx103 v op r' off m) := by
  unfold avx103
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx104_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx104 v op r off m) (avx104 v op r' off m) := by
  unfold avx104
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx105_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx105 v op r off m) (avx105 v op r' off m) := by
  unfold avx105
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx106_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx106 v op r off m) (avx106 v op r' off m) := by
  unfold avx106
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx107_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx107 v op r off m) (avx107 v op r' off m) := by
  unfold avx107
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx108_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx108 v op r off m) (avx108 v op r' off m) := by
  unfold avx108
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx109_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx109 v op r off m) (avx109 v op r' off m) := by
  unfold avx109
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem avx110_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avx110 v op r off m) (avx110 v op r' off m) := by
  unfold avx110
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem cast_const {α β : Type} {a b : α} (e : a = b) (x : β) : @Eq.rec α a (fun _ _ ↦ β) x b e = x := by subst e; rfl

/-- The table: its matcher is a tree of tests of equality. -/
theorem avxTable_mono (h : Sub r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : Le (avxTable v op r off m) (avxTable v op r' off m) := by
  unfold avxTable
  delta avxTable.match_1
  simp only [cast_const, dite_eq_ite]
  repeat' refine Le.ite ?_ ?_
  all_goals first
    | with_reducible exact avx0_mono h _ _ _ _
    | with_reducible exact avx1_mono h _ _ _ _
    | with_reducible exact avx2_mono h _ _ _ _
    | with_reducible exact avx3_mono h _ _ _ _
    | with_reducible exact avx4_mono h _ _ _ _
    | with_reducible exact avx5_mono h _ _ _ _
    | with_reducible exact avx6_mono h _ _ _ _
    | with_reducible exact avx7_mono h _ _ _ _
    | with_reducible exact avx8_mono h _ _ _ _
    | with_reducible exact avx9_mono h _ _ _ _
    | with_reducible exact avx10_mono h _ _ _ _
    | with_reducible exact avx11_mono h _ _ _ _
    | with_reducible exact avx12_mono h _ _ _ _
    | with_reducible exact avx13_mono h _ _ _ _
    | with_reducible exact avx14_mono h _ _ _ _
    | with_reducible exact avx15_mono h _ _ _ _
    | with_reducible exact avx16_mono h _ _ _ _
    | with_reducible exact avx17_mono h _ _ _ _
    | with_reducible exact avx18_mono h _ _ _ _
    | with_reducible exact avx19_mono h _ _ _ _
    | with_reducible exact avx20_mono h _ _ _ _
    | with_reducible exact avx21_mono h _ _ _ _
    | with_reducible exact avx22_mono h _ _ _ _
    | with_reducible exact avx23_mono h _ _ _ _
    | with_reducible exact avx24_mono h _ _ _ _
    | with_reducible exact avx25_mono h _ _ _ _
    | with_reducible exact avx26_mono h _ _ _ _
    | with_reducible exact avx27_mono h _ _ _ _
    | with_reducible exact avx28_mono h _ _ _ _
    | with_reducible exact avx29_mono h _ _ _ _
    | with_reducible exact avx30_mono h _ _ _ _
    | with_reducible exact avx31_mono h _ _ _ _
    | with_reducible exact avx32_mono h _ _ _ _
    | with_reducible exact avx33_mono h _ _ _ _
    | with_reducible exact avx34_mono h _ _ _ _
    | with_reducible exact avx35_mono h _ _ _ _
    | with_reducible exact avx36_mono h _ _ _ _
    | with_reducible exact avx37_mono h _ _ _ _
    | with_reducible exact avx38_mono h _ _ _ _
    | with_reducible exact avx39_mono h _ _ _ _
    | with_reducible exact avx40_mono h _ _ _ _
    | with_reducible exact avx41_mono h _ _ _ _
    | with_reducible exact avx42_mono h _ _ _ _
    | with_reducible exact avx43_mono h _ _ _ _
    | with_reducible exact avx44_mono h _ _ _ _
    | with_reducible exact avx45_mono h _ _ _ _
    | with_reducible exact avx46_mono h _ _ _ _
    | with_reducible exact avx47_mono h _ _ _ _
    | with_reducible exact avx48_mono h _ _ _ _
    | with_reducible exact avx49_mono h _ _ _ _
    | with_reducible exact avx50_mono h _ _ _ _
    | with_reducible exact avx51_mono h _ _ _ _
    | with_reducible exact avx52_mono h _ _ _ _
    | with_reducible exact avx53_mono h _ _ _ _
    | with_reducible exact avx54_mono h _ _ _ _
    | with_reducible exact avx55_mono h _ _ _ _
    | with_reducible exact avx56_mono h _ _ _ _
    | with_reducible exact avx57_mono h _ _ _ _
    | with_reducible exact avx58_mono h _ _ _ _
    | with_reducible exact avx59_mono h _ _ _ _
    | with_reducible exact avx60_mono h _ _ _ _
    | with_reducible exact avx61_mono h _ _ _ _
    | with_reducible exact avx62_mono h _ _ _ _
    | with_reducible exact avx63_mono h _ _ _ _
    | with_reducible exact avx64_mono h _ _ _ _
    | with_reducible exact avx65_mono h _ _ _ _
    | with_reducible exact avx66_mono h _ _ _ _
    | with_reducible exact avx67_mono h _ _ _ _
    | with_reducible exact avx68_mono h _ _ _ _
    | with_reducible exact avx69_mono h _ _ _ _
    | with_reducible exact avx70_mono h _ _ _ _
    | with_reducible exact avx71_mono h _ _ _ _
    | with_reducible exact avx72_mono h _ _ _ _
    | with_reducible exact avx73_mono h _ _ _ _
    | with_reducible exact avx74_mono h _ _ _ _
    | with_reducible exact avx75_mono h _ _ _ _
    | with_reducible exact avx76_mono h _ _ _ _
    | with_reducible exact avx77_mono h _ _ _ _
    | with_reducible exact avx78_mono h _ _ _ _
    | with_reducible exact avx79_mono h _ _ _ _
    | with_reducible exact avx80_mono h _ _ _ _
    | with_reducible exact avx81_mono h _ _ _ _
    | with_reducible exact avx82_mono h _ _ _ _
    | with_reducible exact avx83_mono h _ _ _ _
    | with_reducible exact avx84_mono h _ _ _ _
    | with_reducible exact avx85_mono h _ _ _ _
    | with_reducible exact avx86_mono h _ _ _ _
    | with_reducible exact avx87_mono h _ _ _ _
    | with_reducible exact avx88_mono h _ _ _ _
    | with_reducible exact avx89_mono h _ _ _ _
    | with_reducible exact avx90_mono h _ _ _ _
    | with_reducible exact avx91_mono h _ _ _ _
    | with_reducible exact avx92_mono h _ _ _ _
    | with_reducible exact avx93_mono h _ _ _ _
    | with_reducible exact avx94_mono h _ _ _ _
    | with_reducible exact avx95_mono h _ _ _ _
    | with_reducible exact avx96_mono h _ _ _ _
    | with_reducible exact avx97_mono h _ _ _ _
    | with_reducible exact avx98_mono h _ _ _ _
    | with_reducible exact avx99_mono h _ _ _ _
    | with_reducible exact avx100_mono h _ _ _ _
    | with_reducible exact avx101_mono h _ _ _ _
    | with_reducible exact avx102_mono h _ _ _ _
    | with_reducible exact avx103_mono h _ _ _ _
    | with_reducible exact avx104_mono h _ _ _ _
    | with_reducible exact avx105_mono h _ _ _ _
    | with_reducible exact avx106_mono h _ _ _ _
    | with_reducible exact avx107_mono h _ _ _ _
    | with_reducible exact avx108_mono h _ _ _ _
    | with_reducible exact avx109_mono h _ _ _ _
    | with_reducible exact avx110_mono h _ _ _ _

theorem avxOp_mono (h : Sub r r') (v : Vex) (op : Nat) (off pos : Nat) : Le (avxOp v op r off pos) (avxOp v op r' off pos) := by
  unfold avxOp
  repeat' first
    | with_reducible exact decodeVexModRM_mono h _ _
    | with_reducible exact avxTable_mono h _ _ _ _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem decodeVexAvx_mono (h : Sub r r') (v : Vex) (off pos : Nat) : Le (decodeVexAvx v r off pos) (decodeVexAvx v r' off pos) := by
  unfold decodeVexAvx
  repeat' first
    | with_reducible exact avxOp_mono h _ _ _ _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem two0_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : Le (two0 p66 rex opW op2 r off pc pos0 pos1 pos2) (two0 p66 rex opW op2 r' off pc pos0 pos1 pos2) := by
  unfold two0
  repeat' first
    | mono_step h

theorem two1_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : Le (two1 p66 rex opW op2 r off pc pos0 pos1 pos2) (two1 p66 rex opW op2 r' off pc pos0 pos1 pos2) := by
  unfold two1
  cases e : r.u8 pos2 with
  | none => simp only [show (rex.present || (none : Option UInt8) != some 0xF8) = true by cases rex.present <;> rfl, ite_true]; exact Le.throwBind
  | some b => rw [h.u8 _ _ e]; exact Le.rfl

theorem two2_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : Le (two2 p66 rex opW op2 r off pc pos0 pos1 pos2) (two2 p66 rex opW op2 r' off pc pos0 pos1 pos2) := by
  unfold two2
  repeat' first
    | with_reducible exact decodeModRM_mono h _ _ _
    | mono_step h

theorem two3_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : Le (two3 p66 rex opW op2 r off pc pos0 pos1 pos2) (two3 p66 rex opW op2 r' off pc pos0 pos1 pos2) := by
  unfold two3
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact decodeModRM_mono h _ _ _
    | mono_step h

theorem two4_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : Le (two4 p66 rex opW op2 r off pc pos0 pos1 pos2) (two4 p66 rex opW op2 r' off pc pos0 pos1 pos2) := by
  unfold two4
  repeat' first
    | with_reducible exact decodeModRM_mono h _ _ _
    | mono_step h

theorem two5_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : Le (two5 p66 rex opW op2 r off pc pos0 pos1 pos2) (two5 p66 rex opW op2 r' off pc pos0 pos1 pos2) := by
  unfold two5
  dsimp only
  split
  · exact Le.bind (readS32_mono h _) fun _ ↦ Le.rfl
  · exact Le.throw

theorem two6_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : Le (two6 p66 rex opW op2 r off pc pos0 pos1 pos2) (two6 p66 rex opW op2 r' off pc pos0 pos1 pos2) := by
  unfold two6
  dsimp only
  split
  · exact Le.bind (decodeModRM_mono h _ _ _) fun _ ↦ Le.rfl
  · exact Le.throw

theorem two7_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : Le (two7 p66 rex opW op2 r off pc pos0 pos1 pos2) (two7 p66 rex opW op2 r' off pc pos0 pos1 pos2) := by
  unfold two7
  repeat' first
    | with_reducible exact decodeModRM_mono h _ _ _
    | mono_step h

theorem two8_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : Le (two8 p66 rex opW op2 r off pc pos0 pos1 pos2) (two8 p66 rex opW op2 r' off pc pos0 pos1 pos2) := by
  unfold two8
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact decodeModRM_mono h _ _ _
    | mono_step h

theorem two9_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : Le (two9 p66 rex opW op2 r off pc pos0 pos1 pos2) (two9 p66 rex opW op2 r' off pc pos0 pos1 pos2) := by
  unfold two9
  repeat' first
    | with_reducible exact decodeModRM_mono h _ _ _
    | mono_step h

theorem two10_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : Le (two10 p66 rex opW op2 r off pc pos0 pos1 pos2) (two10 p66 rex opW op2 r' off pc pos0 pos1 pos2) := by
  unfold two10
  repeat' first
    | with_reducible exact decodeModRM_mono h _ _ _
    | mono_step h

theorem two11_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : Le (two11 p66 rex opW op2 r off pc pos0 pos1 pos2) (two11 p66 rex opW op2 r' off pc pos0 pos1 pos2) := by
  unfold two11
  repeat' first
    | with_reducible exact decodeModRM_mono h _ _ _
    | mono_step h

theorem two12_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : Le (two12 p66 rex opW op2 r off pc pos0 pos1 pos2) (two12 p66 rex opW op2 r' off pc pos0 pos1 pos2) := by
  unfold two12
  repeat' first
    | mono_step h

theorem twoChain_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : Le (twoChain p66 rex opW op2 r off pc pos0 pos1 pos2) (twoChain p66 rex opW op2 r' off pc pos0 pos1 pos2) := by
  unfold twoChain
  repeat' first
    | with_reducible exact two0_mono h _ _ _ _ _ _ _ _ _
    | with_reducible exact two1_mono h _ _ _ _ _ _ _ _ _
    | with_reducible exact two2_mono h _ _ _ _ _ _ _ _ _
    | with_reducible exact two3_mono h _ _ _ _ _ _ _ _ _
    | with_reducible exact two4_mono h _ _ _ _ _ _ _ _ _
    | with_reducible exact two5_mono h _ _ _ _ _ _ _ _ _
    | with_reducible exact two6_mono h _ _ _ _ _ _ _ _ _
    | with_reducible exact two7_mono h _ _ _ _ _ _ _ _ _
    | with_reducible exact two8_mono h _ _ _ _ _ _ _ _ _
    | with_reducible exact two9_mono h _ _ _ _ _ _ _ _ _
    | with_reducible exact two10_mono h _ _ _ _ _ _ _ _ _
    | with_reducible exact two11_mono h _ _ _ _ _ _ _ _ _
    | with_reducible exact two12_mono h _ _ _ _ _ _ _ _ _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem one0_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : Le (one0 p66 rex opW op r off pc pos1) (one0 p66 rex opW op r' off pc pos1) := by
  unfold one0
  repeat' first
    | with_reducible exact readS8_mono h _
    | with_reducible exact readS32_mono h _
    | with_reducible exact decodeModRM_mono h _ _ _
    | mono_step h

theorem one1_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : Le (one1 p66 rex opW op r off pc pos1) (one1 p66 rex opW op r' off pc pos1) := by
  unfold one1
  repeat' first
    | mono_step h

theorem one2_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : Le (one2 p66 rex opW op r off pc pos1) (one2 p66 rex opW op r' off pc pos1) := by
  unfold one2
  repeat' first
    | mono_step h

theorem one3_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : Le (one3 p66 rex opW op r off pc pos1) (one3 p66 rex opW op r' off pc pos1) := by
  unfold one3
  repeat' first
    | with_reducible exact decodeModRM_mono h _ _ _
    | mono_step h

theorem one4_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : Le (one4 p66 rex opW op r off pc pos1) (one4 p66 rex opW op r' off pc pos1) := by
  unfold one4
  repeat' first
    | with_reducible exact decodeModRM_mono h _ _ _
    | mono_step h

theorem one5_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : Le (one5 p66 rex opW op r off pc pos1) (one5 p66 rex opW op r' off pc pos1) := by
  unfold one5
  repeat' first
    | with_reducible exact readS8_mono h _
    | with_reducible exact readS32_mono h _
    | mono_step h

theorem one6_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : Le (one6 p66 rex opW op r off pc pos1) (one6 p66 rex opW op r' off pc pos1) := by
  unfold one6
  repeat' first
    | with_reducible exact readS8_mono h _
    | with_reducible exact readS32_mono h _
    | with_reducible exact decodeModRM_mono h _ _ _
    | mono_step h

theorem one7_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : Le (one7 p66 rex opW op r off pc pos1) (one7 p66 rex opW op r' off pc pos1) := by
  unfold one7
  repeat' first
    | with_reducible exact readS8_mono h _
    | mono_step h

theorem one8_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : Le (one8 p66 rex opW op r off pc pos1) (one8 p66 rex opW op r' off pc pos1) := by
  unfold one8
  repeat' first
    | with_reducible exact readS8_mono h _
    | with_reducible exact readS32_mono h _
    | with_reducible exact decodeModRM_mono h _ _ _
    | mono_step h

theorem one9_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : Le (one9 p66 rex opW op r off pc pos1) (one9 p66 rex opW op r' off pc pos1) := by
  unfold one9
  repeat' first
    | with_reducible exact decodeModRM_mono h _ _ _
    | mono_step h

theorem one10_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : Le (one10 p66 rex opW op r off pc pos1) (one10 p66 rex opW op r' off pc pos1) := by
  unfold one10
  repeat' first
    | with_reducible exact decodeModRM_mono h _ _ _
    | mono_step h

theorem one11_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : Le (one11 p66 rex opW op r off pc pos1) (one11 p66 rex opW op r' off pc pos1) := by
  unfold one11
  repeat' first
    | with_reducible exact decodeModRM_mono h _ _ _
    | mono_step h

theorem one12_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : Le (one12 p66 rex opW op r off pc pos1) (one12 p66 rex opW op r' off pc pos1) := by
  unfold one12
  repeat' first
    | with_reducible exact decodeModRM_mono h _ _ _
    | mono_step h

theorem one13_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : Le (one13 p66 rex opW op r off pc pos1) (one13 p66 rex opW op r' off pc pos1) := by
  unfold one13
  repeat' first
    | with_reducible exact readS8_mono h _
    | with_reducible exact readS32_mono h _
    | mono_step h

theorem one14_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : Le (one14 p66 rex opW op r off pc pos1) (one14 p66 rex opW op r' off pc pos1) := by
  unfold one14
  repeat' first
    | with_reducible exact readS8_mono h _
    | mono_step h

theorem one15_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : Le (one15 p66 rex opW op r off pc pos1) (one15 p66 rex opW op r' off pc pos1) := by
  unfold one15
  repeat' first
    | with_reducible exact readS32_mono h _
    | with_reducible exact readS64_mono h _
    | mono_step h

theorem one16_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : Le (one16 p66 rex opW op r off pc pos1) (one16 p66 rex opW op r' off pc pos1) := by
  unfold one16
  repeat' first
    | with_reducible exact readImmU8_mono h _
    | with_reducible exact decodeModRM_mono h _ _ _
    | mono_step h

theorem one17_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : Le (one17 p66 rex opW op r off pc pos1) (one17 p66 rex opW op r' off pc pos1) := by
  unfold one17
  repeat' first
    | mono_step h

theorem one18_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : Le (one18 p66 rex opW op r off pc pos1) (one18 p66 rex opW op r' off pc pos1) := by
  unfold one18
  repeat' first
    | with_reducible exact readS8_mono h _
    | with_reducible exact readS32_mono h _
    | with_reducible exact decodeModRM_mono h _ _ _
    | mono_step h

theorem one19_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : Le (one19 p66 rex opW op r off pc pos1) (one19 p66 rex opW op r' off pc pos1) := by
  unfold one19
  repeat' first
    | with_reducible exact readS32_mono h _
    | mono_step h

theorem one20_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : Le (one20 p66 rex opW op r off pc pos1) (one20 p66 rex opW op r' off pc pos1) := by
  unfold one20
  repeat' first
    | with_reducible exact readS8_mono h _
    | with_reducible exact readS32_mono h _
    | mono_step h

theorem one21_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : Le (one21 p66 rex opW op r off pc pos1) (one21 p66 rex opW op r' off pc pos1) := by
  unfold one21
  repeat' first
    | with_reducible exact readS8_mono h _
    | with_reducible exact readS32_mono h _
    | with_reducible exact decodeModRM_mono h _ _ _
    | mono_step h

theorem one22_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : Le (one22 p66 rex opW op r off pc pos1) (one22 p66 rex opW op r' off pc pos1) := by
  unfold one22
  repeat' first
    | with_reducible exact decodeModRM_mono h _ _ _
    | mono_step h

theorem one23_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : Le (one23 p66 rex opW op r off pc pos1) (one23 p66 rex opW op r' off pc pos1) := by
  unfold one23
  repeat' first
    | with_reducible exact decodeModRM_mono h _ _ _
    | mono_step h

theorem oneChain_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : Le (oneChain p66 rex opW op r off pc pos1) (oneChain p66 rex opW op r' off pc pos1) := by
  unfold oneChain
  repeat' first
    | with_reducible exact one0_mono h _ _ _ _ _ _ _
    | with_reducible exact one1_mono h _ _ _ _ _ _ _
    | with_reducible exact one2_mono h _ _ _ _ _ _ _
    | with_reducible exact one3_mono h _ _ _ _ _ _ _
    | with_reducible exact one4_mono h _ _ _ _ _ _ _
    | with_reducible exact one5_mono h _ _ _ _ _ _ _
    | with_reducible exact one6_mono h _ _ _ _ _ _ _
    | with_reducible exact one7_mono h _ _ _ _ _ _ _
    | with_reducible exact one8_mono h _ _ _ _ _ _ _
    | with_reducible exact one9_mono h _ _ _ _ _ _ _
    | with_reducible exact one10_mono h _ _ _ _ _ _ _
    | with_reducible exact one11_mono h _ _ _ _ _ _ _
    | with_reducible exact one12_mono h _ _ _ _ _ _ _
    | with_reducible exact one13_mono h _ _ _ _ _ _ _
    | with_reducible exact one14_mono h _ _ _ _ _ _ _
    | with_reducible exact one15_mono h _ _ _ _ _ _ _
    | with_reducible exact one16_mono h _ _ _ _ _ _ _
    | with_reducible exact one17_mono h _ _ _ _ _ _ _
    | with_reducible exact one18_mono h _ _ _ _ _ _ _
    | with_reducible exact one19_mono h _ _ _ _ _ _ _
    | with_reducible exact one20_mono h _ _ _ _ _ _ _
    | with_reducible exact one21_mono h _ _ _ _ _ _ _
    | with_reducible exact one22_mono h _ _ _ _ _ _ _
    | with_reducible exact one23_mono h _ _ _ _ _ _ _
    | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
    | mono_step h

theorem opcode_mono (h : Sub r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos0 pos1 : Nat) : Le (opcode p66 rex opW op r off pc pos0 pos1) (opcode p66 rex opW op r' off pc pos0 pos1) := by
  unfold opcode
  repeat' first
    | with_reducible exact twoChain_mono h _ _ _ _ _ _ _ _ _
    | with_reducible exact oneChain_mono h _ _ _ _ _ _ _
    | mono_step h

/-! ## The prefixes -/

theorem u8_or {i : Nat} (h : Sub r r') : (∃ b, r.u8 i = some b ∧ r'.u8 i = some b) ∨ r.u8 i = none := by
  cases e : r.u8 i with
  | none => exact .inr rfl
  | some b => exact .inl ⟨b, rfl, h.u8 _ _ e⟩

theorem modRM_none {w : Width} {rex : Rex} {o : Nat} (h : r.u8 o = none) : ∃ e, decodeModRM w rex r o = .error e := by
  unfold decodeModRM
  rw [h]
  exact ⟨_, rfl⟩

theorem parseVex_mono (h : Sub r r') {o : Nat} {x : Vex × Nat} (hx : parseVex r o = some x) : parseVex r' o = some x := by
  unfold parseVex at hx ⊢
  split at hx
  · next h0 h1 =>
    rw [h.u8 _ _ h0, h.u8 _ _ h1]
    exact hx
  · next h0 h1 h2 =>
    rw [h.u8 _ _ h0, h.u8 _ _ h1, h.u8 _ _ h2]
    exact hx
  · cases hx

/-- With no byte after the opcode, the opcodes that `0x66` may stand before are errors, but for the moves of an immediate. -/
theorem opcode_none {op : Nat} {p66 : Bool} {rex : Rex} {opW : Width} {off pc p q : Nat} (h : r.u8 q = none)
    (ho : op = 0x89 ∨ op = 0xC7 ∨ op = 0x39 ∨ op = 0x3B ∨ op = 0x81 ∨ op = 0x83 ∨ op = 0x85 ∨ op = 0x21 ∨ op = 0x03 ∨ op = 0xFF ∨ op = 0xF7) :
    ∃ e, opcode p66 rex opW op r off pc p q = .error e := by
  have hm := fun (w : Width) (rex : Rex) ↦ modRM_none (w := w) (rex := rex) h
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    obtain ⟨e1, h1⟩ := hm opW rex
    simp [opcode, oneChain, one0, one8, one9, one10, one18, one21, one23, h1, bind, Except.bind]

theorem afterRex_mono (h : Sub r r') (p66 pF3 pF0 : Bool) (rex : Rex) (opW : Width) (off pc pos0 : Nat) :
    Le (afterRex p66 pF3 pF0 rex opW r off pc pos0) (afterRex p66 pF3 pF0 rex opW r' off pc pos0) := by
  unfold afterRex
  rcases u8_or (i := pos0) h with ⟨b, e, e'⟩ | e
  · simp only [e, e']
    rcases u8_or (i := pos0 + 1) h with ⟨c, e1, e1'⟩ | e1
    · simp only [e1, e1']
      repeat' first
        | with_reducible exact decodeModRM_mono h _ _ _
        | with_reducible exact opcode_mono h _ _ _ _ _ _ _ _
        | mono_step h
    · simp only [e1, Option.map_none, Option.getD_none]
      generalize hn : (Option.map (fun x : UInt8 ↦ x.toNat) (r'.u8 (pos0 + 1))).getD 0 = n
      refine Le.ite (Le.ite Le.rfl (Le.ite Le.rfl ?_)) (Le.ite ?_ (Le.ite ?_ (opcode_mono h _ _ _ _ _ _ _ _)))
      · rw [ite_eq_right (by simp)]
        exact Le.throwBind
      · rw [ite_eq_right (by simp)]
        by_cases hb : (b.toNat == 255) = true
        · obtain ⟨x, hx⟩ := modRM_none (w := opW) (rex := rex) e1
          rw [ite_eq_left hb, hx]
          exact Le.err
        · rw [ite_eq_right hb]
          exact Le.throwBind
      · by_cases hB : (decide (0xB8 ≤ b.toNat) && decide (b.toNat ≤ 0xBF)) = true
        · simp only [hB, Bool.or_true, Bool.not_true, Bool.false_eq_true, ite_false]
          exact opcode_mono h _ _ _ _ _ _ _ _
        · split
          · exact Le.throwBind
          · next hk =>
            obtain ⟨x, hx⟩ := opcode_none (p66 := p66) (rex := rex) (opW := opW) (off := off) (pc := pc) (p := pos0) (op := b.toNat) e1 (by
              simp at hk hB
              omega)
            rw [hx]
            exact Le.err
  · simp only [e]
    exact Le.throw

theorem parseRex_eq (h : Sub r r') {o : Nat} {b : UInt8} (hb : r.u8 o = some b) : parseRex r' o = parseRex r o := by
  unfold parseRex
  rw [hb, h.u8 _ _ hb]

theorem afterPrefix_mono (h : Sub r r') (p66 pF3 pF0 : Bool) (off pc posP : Nat) : Le (afterPrefix p66 pF3 pF0 r off pc posP) (afterPrefix p66 pF3 pF0 r' off pc posP) := by
  unfold afterPrefix
  rcases u8_or (i := posP) h with ⟨b, e, e'⟩ | e
  · simp only [e, e', parseRex_eq h e]
    refine Le.ite Le.throwBind (Le.ite ?_ (Le.ite Le.throwBind (Le.ite Le.throwBind (afterRex_mono h _ _ _ _ _ _ _ _))))
    cases hv : parseVex r off with
    | none => exact Le.throwBind
    | some x =>
      rw [parseVex_mono h hv]
      dsimp only
      have hB := decodeVexBmi_mono h x.1 off x.2
      have hA := decodeVexAvx_mono h x.1 off x.2
      cases h1 : decodeVexBmi x.1 r off x.2 with
      | error e => exact Le.throwBind
      | ok o =>
        rw [hB _ h1]
        cases o with
        | some y => exact Le.rfl
        | none =>
          dsimp only
          cases h2 : decodeVexAvx x.1 r off x.2 with
          | error e => exact Le.throwBind
          | ok o => rw [hA _ h2]; exact Le.rfl
  · simp only [e]
    exact Le.throw

/-! ## The whole decoder -/

theorem nop_mono (h : Sub r r') {o n : Nat} (hn : tryDecodeNop r o = some n) : tryDecodeNop r' o = some n := by
  have hm := fun (w : Width) (rex : Rex) (p : Nat) ↦ decodeModRM_mono h w rex p
  have hd : ∀ p, (match decodeModRM .W32 {} r p with
      | .ok m => if m.regField == 0 then some (m.nextOff - o) else none
      | .error _ => none) = some n → (match decodeModRM .W32 {} r' p with
      | .ok m => if m.regField == 0 then some (m.nextOff - o) else none
      | .error _ => none) = some n := fun p hp ↦ by
    cases e : decodeModRM .W32 {} r p with
    | error x => rw [e] at hp; cases hp
    | ok m => rw [hm _ _ _ _ e]; rw [e] at hp; exact hp
  unfold tryDecodeNop at hn ⊢
  split at hn
  · next e => rw [h.u8 _ _ e]; exact hn
  · next e =>
    rw [h.u8 _ _ e]
    split at hn
    · next e => rw [h.u8 _ _ e]; exact hn
    · next e =>
      rw [h.u8 _ _ e]
      split at hn
      · next e e2 => rw [h.u8 _ _ e, h.u8 _ _ e2]; exact hd _ hn
      · cases hn
    · next e =>
      rw [h.u8 _ _ e]
      split at hn
      · next e => rw [h.u8 _ _ e]; exact hd _ hn
      · cases hn
    · cases hn
  · next e =>
    rw [h.u8 _ _ e]
    split at hn
    · next e => rw [h.u8 _ _ e]; exact hd _ hn
    · cases hn
  · cases hn

/-- After `0x66`, a byte that begins a longer no-operation is an error for the rest of the decoder. -/
theorem after66 {off pc p : Nat} {c : UInt8} (e : r.u8 p = some c) (hc : c = 0x2E ∨ c = 0x0F) (hp : (p == off) = false) : ∃ x, afterPrefix true false false r off pc p = .error x := by
  rcases hc with rfl | rfl
  · exact ⟨_, by unfold afterPrefix; rw [e]; rfl⟩
  · unfold afterPrefix
    rw [e]
    have hr : parseRex r p = ({}, p) := by unfold parseRex; rw [e]; rfl
    rw [hr]
    unfold afterRex
    simp only [e]
    cases r.u8 (p + 1) <;> exact ⟨_, rfl⟩

theorem prefix_none {p66 pF3 pF0 : Bool} {off pc p : Nat} (e : r.u8 p = none) : ∃ x, afterPrefix p66 pF3 pF0 r off pc p = .error x := by
  unfold afterPrefix
  rw [e]
  exact ⟨_, rfl⟩

/-- `0F 1F` is no instruction for the decoder after the no-operations. -/
theorem after0F {off pc : Nat} (e : r.u8 off = some 0x0F) (e1 : r.u8 (off + 1) = none ∨ r.u8 (off + 1) = some 0x1F) : ∃ x, afterPrefix false false false r off pc off = .error x := by
  unfold afterPrefix
  rw [e]
  have hr : parseRex r off = ({}, off) := by unfold parseRex; rw [e]; rfl
  rw [hr]
  unfold afterRex
  simp only [e]
  unfold opcode
  rcases e1 with e1 | e1 <;> simp only [e1] <;> exact ⟨_, rfl⟩

/-- The first two bytes of a no-operation that the window `r'` has and `r` has not. -/
theorem nop_err (h : Sub r r') {o n : Nat} (hn : tryDecodeNop r o = none) (hn' : tryDecodeNop r' o = some n) {b : UInt8} (e : r.u8 o = some b) :
    (b = 0x66 ∧ (r.u8 (o + 1) = none ∨ ∃ c, r.u8 (o + 1) = some c ∧ (c = 0x2E ∨ c = 0x0F))) ∨ (b = 0x0F ∧ (r.u8 (o + 1) = none ∨ r.u8 (o + 1) = some 0x1F)) := by
  have e' := h.u8 _ _ e
  have next : ∀ {c : UInt8}, r'.u8 (o + 1) = some c → r.u8 (o + 1) = none ∨ r.u8 (o + 1) = some c := fun {c} hc ↦ by
    rcases u8_or (i := o + 1) h with ⟨d, e1, e2⟩ | e1
    · rw [hc] at e2
      cases e2
      exact .inr e1
    · exact .inl e1
  unfold tryDecodeNop at hn'
  rw [e'] at hn'
  split at hn'
  · next hb =>
    cases hb
    unfold tryDecodeNop at hn
    rw [e] at hn
    cases hn
  · next hb =>
    cases hb
    refine .inl ⟨rfl, ?_⟩
    split at hn'
    · next hc =>
      rcases next hc with h1 | h1
      · exact .inl h1
      · unfold tryDecodeNop at hn
        rw [e] at hn
        simp only [h1] at hn
        cases hn
    · next hc => exact (next hc).imp id fun h1 ↦ ⟨_, h1, .inl rfl⟩
    · next hc => exact (next hc).imp id fun h1 ↦ ⟨_, h1, .inr rfl⟩
    · cases hn'
  · next hb =>
    cases hb
    refine .inr ⟨rfl, ?_⟩
    split at hn'
    · next hc => exact next hc
    · cases hn'
  · cases hn'

theorem core_mono (h : Sub r r') (off pc : Nat) : Le (decodeX64InstrCore r off pc) (decodeX64InstrCore r' off pc) := by
  unfold decodeX64InstrCore
  rcases u8_or (i := off) h with ⟨b, e, e'⟩ | e
  · cases hn : tryDecodeNop r off with
    | some n => rw [nop_mono h hn, e, e']; exact Le.rfl
    | none =>
      simp only [e, e']
      refine Le.ite Le.throwBind ?_
      cases hn' : tryDecodeNop r' off with
      | some n =>
        dsimp only
        rcases nop_err h hn hn' e with ⟨rfl, e1 | ⟨c, e1, hc⟩⟩ | ⟨rfl, e1⟩
        · rw [e1]
          obtain ⟨x, hx⟩ := prefix_none (p66 := true) (pF3 := false) (pF0 := false) (off := off) (pc := pc) e1
          exact hx ▸ Le.err
        · rw [e1]
          obtain ⟨x, hx⟩ := after66 (pc := pc) e1 hc (beq_eq_false_iff_ne.mpr (Nat.succ_ne_self off))
          rcases hc with rfl | rfl <;> exact hx ▸ Le.err
        · obtain ⟨x, hx⟩ := after0F (pc := pc) e e1
          exact hx ▸ Le.err
      | none =>
        dsimp only
        rcases u8_or (i := off + 1) h with ⟨c, e1, e1'⟩ | e1
        · rw [e1, e1']
          exact afterPrefix_mono h _ _ _ _ _ _
        · rw [e1]
          by_cases hb : b = 0x66
          · subst hb
            obtain ⟨x, hx⟩ := prefix_none (p66 := true) (pF3 := false) (pF0 := false) (off := off) (pc := pc) e1
            exact hx ▸ Le.err
          · by_cases h3 : b = 0xF3
            · subst h3
              cases r'.u8 (off + 1) <;> exact afterPrefix_mono h _ _ _ _ _ _
            · by_cases h0 : b = 0xF0
              · subst h0
                cases r'.u8 (off + 1) <;> exact afterPrefix_mono h _ _ _ _ _ _
              · split
                split
                all_goals first
                  | (exfalso; simp_all; done)
                  | (split
                     all_goals first
                      | (exfalso; simp_all; done)
                      | exact afterPrefix_mono h _ _ _ _ _ _)

  · rw [e]
    exact Le.throwBind

/-- **What the decoder accepts, it accepts on each longer window**, with the same instruction and length. -/
public theorem decode_mono (h : Sub r r') {off pc : Nat} {x : Instr × Nat} (hx : decodeX64Instr r off pc = .ok x) : decodeX64Instr r' off pc = .ok x := by
  unfold decodeX64Instr ud2Ok at hx ⊢
  exact Le.bind (core_mono h off pc) (fun _ ↦ Le.rfl) x hx

/-- The same for the no-operations of an alignment. -/
public theorem nopPadding_mono (h : Sub r r') {off n : Nat} (hx : checkNopPadding r off n = true) : checkNopPadding r' off n = true := by
  have key : ∀ fuel pos rem, checkNopPadding.go r pos rem fuel = true → checkNopPadding.go r' pos rem fuel = true := by
    intro fuel
    induction fuel with
    | zero => exact fun _ _ h ↦ h
    | succ fuel ih =>
      intro pos rem hg
      unfold checkNopPadding.go at hg ⊢
      split
      · rfl
      · next hr =>
        rw [ite_eq_right hr] at hg
        cases hn : tryDecodeNop r pos with
        | none => rw [hn] at hg; cases hg
        | some n =>
          rw [nop_mono h hn]
          rw [hn] at hg
          dsimp only at hg ⊢
          split
          · next hc => rw [ite_eq_left hc] at hg; exact ih _ _ hg
          · next hc => rw [ite_eq_right hc] at hg; cases hg
  unfold checkNopPadding at hx ⊢
  rw [Bool.and_eq_true] at hx ⊢
  exact ⟨hx.1, key _ _ _ hx.2⟩

/-- A slice of bytes that begins with another one. -/
public theorem sub_of {s s' : ByteArray} (h : s = s'.extract 0 s.size) : Sub (Rd.of s) (Rd.of s') := by
  have h8 : ∀ i b, readU8 s i = some b → readU8 s' i = some b := fun i b hb ↦ by
    by_cases hi : i < s.size
    · have hl : i < s'.size := by
        have := congrArg ByteArray.size h
        rw [ByteArray.size_extract] at this
        omega
      rw [ParseFast.readU8_in hi] at hb
      rw [ParseFast.readU8_in hl, ← hb]
      refine congrArg some ?_
      show s'.data[i] = s.data[i]
      have h2 : s.data[i]? = (s'.data.extract 0 s.size)[i]? := by rw [← ByteArray.data_extract, ← h]
      rw [Array.getElem?_extract, ite_eq_left (by have : s'.data.size = s'.size := rfl; omega), Nat.zero_add, Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hl] at h2
      exact (Option.some.inj h2).symm
    · rw [ParseFast.readU8_out hi] at hb
      cases hb
  refine ⟨h8, fun i b hb ↦ ?_, fun i b hb ↦ ?_, fun i b hb ↦ ?_⟩
  · change readU16LE s i = some b at hb
    show readU16LE s' i = some b
    rw [ParseFast.u16_eq] at hb ⊢
    unfold ParseFast.u16Of at hb ⊢
    simp only [Option.bind_eq_some_iff] at hb ⊢
    obtain ⟨b0, h0, b1, h1, hb⟩ := hb
    exact ⟨b0, h8 _ _ h0, b1, h8 _ _ h1, hb⟩
  · change readU32LE s i = some b at hb
    show readU32LE s' i = some b
    rw [ParseFast.u32_eq] at hb ⊢
    unfold ParseFast.u32Of at hb ⊢
    simp only [Option.bind_eq_some_iff] at hb ⊢
    obtain ⟨b0, h0, b1, h1, b2, h2, b3, h3, hb⟩ := hb
    exact ⟨b0, h8 _ _ h0, b1, h8 _ _ h1, b2, h8 _ _ h2, b3, h8 _ _ h3, hb⟩
  · change readU64LE s i = some b at hb
    show readU64LE s' i = some b
    rw [ParseFast.u64_eq] at hb ⊢
    unfold ParseFast.u64Of at hb ⊢
    simp only [Option.bind_eq_some_iff] at hb ⊢
    obtain ⟨b0, h0, b1, h1, b2, h2, b3, h3, b4, h4, b5, h5, b6, h6, b7, h7, hb⟩ := hb
    exact ⟨b0, h8 _ _ h0, b1, h8 _ _ h1, b2, h8 _ _ h2, b3, h8 _ _ h3, b4, h8 _ _ h4, b5, h8 _ _ h5, b6, h8 _ _ h6, b7, h8 _ _ h7, hb⟩

#guard_axioms decode_mono
#guard_axioms nopPadding_mono
#guard_axioms sub_of

end ProverAsm.Runtime.X64.RdDec
