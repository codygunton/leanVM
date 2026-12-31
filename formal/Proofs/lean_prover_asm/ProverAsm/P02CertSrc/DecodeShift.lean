module

public import ProverAsm.P02CertSrc.DecodeMono
import ProverAsm.Heavy

/-!
# The decoder at another place of the window

`decode_shift`: what `decodeX64Instr` accepts at the offset `off` of some bytes, it accepts at `off + k` of the bytes with `k` more before them, with the same result.
The proof goes through the decoder's sections (`Decoder/Gen/X64.lean`), one lemma for each.
-/

namespace ProverAsm.Runtime.X64.RdDec

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 Kraken.X64
open ParseFast (Rd)

set_option linter.unusedVariables false

/-- `r'` has `k` more bytes before those of `r`. -/
public structure Sh (k : Nat) (r r' : Rd) : Prop where
  u8 : ∀ i, r'.u8 (i + k) = r.u8 i
  u16 : ∀ i, r'.u16 (i + k) = r.u16 i
  u32 : ∀ i, r'.u32 (i + k) = r.u32 i
  u64 : ∀ i, r'.u64 (i + k) = r.u64 i

variable {k : Nat} {r r' : Rd}

/-- `y` gives what `x` gives, changed by `φ`, if `x` is no error. -/
def LeS {α β : Type} (φ : α → β) (x : Except String α) (y : Except String β) : Prop := ∀ v, x = .ok v → y = .ok (φ v)

theorem LeS.rfl {α : Type} {x : Except String α} : LeS id x x := fun _ h ↦ h
theorem LeS.pure {α β : Type} {φ : α → β} {a : α} {b : β} (h : b = φ a) : LeS φ (pure a) (pure b) := fun v e ↦ by cases e; rw [h]; rfl
theorem LeS.err {α β : Type} {φ : α → β} {e : String} {y : Except String β} : LeS φ (.error e) y := fun _ h ↦ by cases h
theorem LeS.throw {α β : Type} {φ : α → β} {e : String} {y : Except String β} : LeS φ (MonadExcept.throw e) y := fun _ h ↦ by cases h
theorem LeS.throwBind {α β γ : Type} {φ : β → γ} {e : String} {f : α → Except String β} {y : Except String γ} : LeS φ ((MonadExcept.throw e : Except String α) >>= f) y := fun _ h ↦ by cases h
theorem LeS.bind {α β γ δ : Type} {φ : α → γ} {ψ : β → δ} {x : Except String α} {x' : Except String γ} {f : α → Except String β} {f' : γ → Except String δ}
    (h : LeS φ x x') (hf : ∀ a, LeS ψ (f a) (f' (φ a))) : LeS ψ (x >>= f) (x' >>= f') := fun v hv ↦ by
  cases x with
  | error e => cases hv
  | ok a => rw [h a _root_.rfl]; exact hf a v hv
theorem LeS.ite {α β : Type} {φ : α → β} {c : Prop} [Decidable c] {x y : Except String α} {x' y' : Except String β} (h1 : LeS φ x x') (h2 : LeS φ y y') : LeS φ (if c then x else y) (if c then x' else y') := by
  split
  · exact h1
  · exact h2

/-- A number and the place after it. -/
abbrev shP {α : Type} (k : Nat) (x : α × Nat) : α × Nat := (x.1, x.2 + k)
abbrev shM {w : Width} (k : Nat) (m : DecodedModRM w) : DecodedModRM w := { m with nextOff := m.nextOff + k }
abbrev shV (k : Nat) (m : VexModRM) : VexModRM := { m with nextOff := m.nextOff + k }

theorem add_one_right (a k : Nat) : a + k + 1 = a + 1 + k := Nat.add_right_comm a k 1
theorem add_two_right (a k : Nat) : a + k + 2 = a + 2 + k := Nat.add_right_comm a k 2
theorem add_three_right (a k : Nat) : a + k + 3 = a + 3 + k := Nat.add_right_comm a k 3
theorem add_four_right (a k : Nat) : a + k + 4 = a + 4 + k := Nat.add_right_comm a k 4
theorem add_eight_right (a k : Nat) : a + k + 8 = a + 8 + k := Nat.add_right_comm a k 8
theorem beq_right (a b k : Nat) : (a + k == b + k) = (a == b) := by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; omega
theorem bne_right (a b k : Nat) : (a + k != b + k) = (a != b) := by unfold bne; rw [beq_right]

/-- The places without the shift, and each read as the one of `r`. -/
macro "sh_norm" h:ident : tactic => `(tactic| simp only [id, add_one_right, add_two_right, add_three_right, add_four_right, add_eight_right, Nat.add_sub_add_right, beq_right, bne_right, Sh.u8 $h, Sh.u16 $h, Sh.u32 $h, Sh.u64 $h])

/-- The steps that do not depend on a section. -/
macro "sh_step" h:ident : tactic => `(tactic| first
    | with_reducible exact LeS.rfl
    | with_reducible_and_instances exact LeS.throw
    | with_reducible_and_instances exact LeS.err
    | with_reducible_and_instances exact LeS.throwBind
    | with_reducible_and_instances refine LeS.ite ?_ ?_
    | with_reducible_and_instances exact LeS.pure rfl
    | dsimp only [id]
    | sh_norm $h
    | with_reducible_and_instances refine LeS.bind (φ := id) LeS.rfl (fun _ ↦ ?_)
    | with_reducible_and_instances refine LeS.bind (φ := shP k) ?_ (fun _ ↦ ?_)
    | with_reducible_and_instances refine LeS.bind (φ := id) ?_ (fun _ ↦ ?_)
    | split)

theorem readS8_sh (h : Sh k r r') (o : Nat) : LeS (shP k) (readS8 r o) (readS8 r' (o + k)) := by
  unfold readS8
  repeat' sh_step h

theorem readImmU8_sh (h : Sh k r r') (o : Nat) : LeS (shP k) (readImmU8 r o) (readImmU8 r' (o + k)) := by
  unfold readImmU8
  repeat' sh_step h

theorem readS32_sh (h : Sh k r r') (o : Nat) : LeS (shP k) (readS32 r o) (readS32 r' (o + k)) := by
  unfold readS32
  repeat' sh_step h

theorem readS64_sh (h : Sh k r r') (o : Nat) : LeS (shP k) (readS64 r o) (readS64 r' (o + k)) := by
  unfold readS64
  repeat' sh_step h

theorem decodeModRM_sh (h : Sh k r r') (w : Width) (rex : Rex) (o : Nat) : LeS (shM k) (decodeModRM w rex r o) (decodeModRM w rex r' (o + k)) := by
  unfold decodeModRM
  repeat' first
    | with_reducible exact readS8_sh h _
    | with_reducible exact readS32_sh h _
    | sh_step h

theorem avx0_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx0 v op r off m) (avx0 v op r' (off + k) (shV k m)) := by
  unfold avx0
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx1_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx1 v op r off m) (avx1 v op r' (off + k) (shV k m)) := by
  unfold avx1
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx2_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx2 v op r off m) (avx2 v op r' (off + k) (shV k m)) := by
  unfold avx2
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx3_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx3 v op r off m) (avx3 v op r' (off + k) (shV k m)) := by
  unfold avx3
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx4_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx4 v op r off m) (avx4 v op r' (off + k) (shV k m)) := by
  unfold avx4
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx5_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx5 v op r off m) (avx5 v op r' (off + k) (shV k m)) := by
  unfold avx5
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx6_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx6 v op r off m) (avx6 v op r' (off + k) (shV k m)) := by
  unfold avx6
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx7_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx7 v op r off m) (avx7 v op r' (off + k) (shV k m)) := by
  unfold avx7
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx8_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx8 v op r off m) (avx8 v op r' (off + k) (shV k m)) := by
  unfold avx8
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx9_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx9 v op r off m) (avx9 v op r' (off + k) (shV k m)) := by
  unfold avx9
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx10_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx10 v op r off m) (avx10 v op r' (off + k) (shV k m)) := by
  unfold avx10
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx11_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx11 v op r off m) (avx11 v op r' (off + k) (shV k m)) := by
  unfold avx11
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx12_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx12 v op r off m) (avx12 v op r' (off + k) (shV k m)) := by
  unfold avx12
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx13_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx13 v op r off m) (avx13 v op r' (off + k) (shV k m)) := by
  unfold avx13
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx14_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx14 v op r off m) (avx14 v op r' (off + k) (shV k m)) := by
  unfold avx14
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx15_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx15 v op r off m) (avx15 v op r' (off + k) (shV k m)) := by
  unfold avx15
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx16_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx16 v op r off m) (avx16 v op r' (off + k) (shV k m)) := by
  unfold avx16
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx17_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx17 v op r off m) (avx17 v op r' (off + k) (shV k m)) := by
  unfold avx17
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx18_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx18 v op r off m) (avx18 v op r' (off + k) (shV k m)) := by
  unfold avx18
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx19_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx19 v op r off m) (avx19 v op r' (off + k) (shV k m)) := by
  unfold avx19
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx20_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx20 v op r off m) (avx20 v op r' (off + k) (shV k m)) := by
  unfold avx20
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx21_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx21 v op r off m) (avx21 v op r' (off + k) (shV k m)) := by
  unfold avx21
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx22_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx22 v op r off m) (avx22 v op r' (off + k) (shV k m)) := by
  unfold avx22
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx23_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx23 v op r off m) (avx23 v op r' (off + k) (shV k m)) := by
  unfold avx23
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx24_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx24 v op r off m) (avx24 v op r' (off + k) (shV k m)) := by
  unfold avx24
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx25_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx25 v op r off m) (avx25 v op r' (off + k) (shV k m)) := by
  unfold avx25
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx26_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx26 v op r off m) (avx26 v op r' (off + k) (shV k m)) := by
  unfold avx26
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx27_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx27 v op r off m) (avx27 v op r' (off + k) (shV k m)) := by
  unfold avx27
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx28_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx28 v op r off m) (avx28 v op r' (off + k) (shV k m)) := by
  unfold avx28
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx29_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx29 v op r off m) (avx29 v op r' (off + k) (shV k m)) := by
  unfold avx29
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx30_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx30 v op r off m) (avx30 v op r' (off + k) (shV k m)) := by
  unfold avx30
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx31_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx31 v op r off m) (avx31 v op r' (off + k) (shV k m)) := by
  unfold avx31
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx32_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx32 v op r off m) (avx32 v op r' (off + k) (shV k m)) := by
  unfold avx32
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx33_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx33 v op r off m) (avx33 v op r' (off + k) (shV k m)) := by
  unfold avx33
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx34_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx34 v op r off m) (avx34 v op r' (off + k) (shV k m)) := by
  unfold avx34
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx35_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx35 v op r off m) (avx35 v op r' (off + k) (shV k m)) := by
  unfold avx35
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx36_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx36 v op r off m) (avx36 v op r' (off + k) (shV k m)) := by
  unfold avx36
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx37_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx37 v op r off m) (avx37 v op r' (off + k) (shV k m)) := by
  unfold avx37
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx38_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx38 v op r off m) (avx38 v op r' (off + k) (shV k m)) := by
  unfold avx38
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx39_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx39 v op r off m) (avx39 v op r' (off + k) (shV k m)) := by
  unfold avx39
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx40_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx40 v op r off m) (avx40 v op r' (off + k) (shV k m)) := by
  unfold avx40
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx41_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx41 v op r off m) (avx41 v op r' (off + k) (shV k m)) := by
  unfold avx41
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx42_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx42 v op r off m) (avx42 v op r' (off + k) (shV k m)) := by
  unfold avx42
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx43_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx43 v op r off m) (avx43 v op r' (off + k) (shV k m)) := by
  unfold avx43
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx44_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx44 v op r off m) (avx44 v op r' (off + k) (shV k m)) := by
  unfold avx44
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx45_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx45 v op r off m) (avx45 v op r' (off + k) (shV k m)) := by
  unfold avx45
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx46_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx46 v op r off m) (avx46 v op r' (off + k) (shV k m)) := by
  unfold avx46
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx47_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx47 v op r off m) (avx47 v op r' (off + k) (shV k m)) := by
  unfold avx47
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx48_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx48 v op r off m) (avx48 v op r' (off + k) (shV k m)) := by
  unfold avx48
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx49_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx49 v op r off m) (avx49 v op r' (off + k) (shV k m)) := by
  unfold avx49
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx50_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx50 v op r off m) (avx50 v op r' (off + k) (shV k m)) := by
  unfold avx50
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx51_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx51 v op r off m) (avx51 v op r' (off + k) (shV k m)) := by
  unfold avx51
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx52_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx52 v op r off m) (avx52 v op r' (off + k) (shV k m)) := by
  unfold avx52
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx53_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx53 v op r off m) (avx53 v op r' (off + k) (shV k m)) := by
  unfold avx53
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx54_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx54 v op r off m) (avx54 v op r' (off + k) (shV k m)) := by
  unfold avx54
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx55_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx55 v op r off m) (avx55 v op r' (off + k) (shV k m)) := by
  unfold avx55
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx56_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx56 v op r off m) (avx56 v op r' (off + k) (shV k m)) := by
  unfold avx56
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx57_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx57 v op r off m) (avx57 v op r' (off + k) (shV k m)) := by
  unfold avx57
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx58_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx58 v op r off m) (avx58 v op r' (off + k) (shV k m)) := by
  unfold avx58
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx59_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx59 v op r off m) (avx59 v op r' (off + k) (shV k m)) := by
  unfold avx59
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx60_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx60 v op r off m) (avx60 v op r' (off + k) (shV k m)) := by
  unfold avx60
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx61_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx61 v op r off m) (avx61 v op r' (off + k) (shV k m)) := by
  unfold avx61
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx62_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx62 v op r off m) (avx62 v op r' (off + k) (shV k m)) := by
  unfold avx62
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx63_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx63 v op r off m) (avx63 v op r' (off + k) (shV k m)) := by
  unfold avx63
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx64_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx64 v op r off m) (avx64 v op r' (off + k) (shV k m)) := by
  unfold avx64
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx65_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx65 v op r off m) (avx65 v op r' (off + k) (shV k m)) := by
  unfold avx65
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx66_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx66 v op r off m) (avx66 v op r' (off + k) (shV k m)) := by
  unfold avx66
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx67_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx67 v op r off m) (avx67 v op r' (off + k) (shV k m)) := by
  unfold avx67
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx68_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx68 v op r off m) (avx68 v op r' (off + k) (shV k m)) := by
  unfold avx68
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx69_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx69 v op r off m) (avx69 v op r' (off + k) (shV k m)) := by
  unfold avx69
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx70_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx70 v op r off m) (avx70 v op r' (off + k) (shV k m)) := by
  unfold avx70
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx71_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx71 v op r off m) (avx71 v op r' (off + k) (shV k m)) := by
  unfold avx71
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx72_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx72 v op r off m) (avx72 v op r' (off + k) (shV k m)) := by
  unfold avx72
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx73_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx73 v op r off m) (avx73 v op r' (off + k) (shV k m)) := by
  unfold avx73
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx74_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx74 v op r off m) (avx74 v op r' (off + k) (shV k m)) := by
  unfold avx74
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx75_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx75 v op r off m) (avx75 v op r' (off + k) (shV k m)) := by
  unfold avx75
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx76_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx76 v op r off m) (avx76 v op r' (off + k) (shV k m)) := by
  unfold avx76
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx77_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx77 v op r off m) (avx77 v op r' (off + k) (shV k m)) := by
  unfold avx77
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx78_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx78 v op r off m) (avx78 v op r' (off + k) (shV k m)) := by
  unfold avx78
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx79_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx79 v op r off m) (avx79 v op r' (off + k) (shV k m)) := by
  unfold avx79
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx80_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx80 v op r off m) (avx80 v op r' (off + k) (shV k m)) := by
  unfold avx80
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx81_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx81 v op r off m) (avx81 v op r' (off + k) (shV k m)) := by
  unfold avx81
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx82_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx82 v op r off m) (avx82 v op r' (off + k) (shV k m)) := by
  unfold avx82
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx83_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx83 v op r off m) (avx83 v op r' (off + k) (shV k m)) := by
  unfold avx83
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx84_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx84 v op r off m) (avx84 v op r' (off + k) (shV k m)) := by
  unfold avx84
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx85_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx85 v op r off m) (avx85 v op r' (off + k) (shV k m)) := by
  unfold avx85
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx86_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx86 v op r off m) (avx86 v op r' (off + k) (shV k m)) := by
  unfold avx86
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx87_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx87 v op r off m) (avx87 v op r' (off + k) (shV k m)) := by
  unfold avx87
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx88_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx88 v op r off m) (avx88 v op r' (off + k) (shV k m)) := by
  unfold avx88
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx89_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx89 v op r off m) (avx89 v op r' (off + k) (shV k m)) := by
  unfold avx89
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx90_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx90 v op r off m) (avx90 v op r' (off + k) (shV k m)) := by
  unfold avx90
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx91_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx91 v op r off m) (avx91 v op r' (off + k) (shV k m)) := by
  unfold avx91
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx92_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx92 v op r off m) (avx92 v op r' (off + k) (shV k m)) := by
  unfold avx92
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx93_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx93 v op r off m) (avx93 v op r' (off + k) (shV k m)) := by
  unfold avx93
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx94_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx94 v op r off m) (avx94 v op r' (off + k) (shV k m)) := by
  unfold avx94
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx95_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx95 v op r off m) (avx95 v op r' (off + k) (shV k m)) := by
  unfold avx95
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx96_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx96 v op r off m) (avx96 v op r' (off + k) (shV k m)) := by
  unfold avx96
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx97_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx97 v op r off m) (avx97 v op r' (off + k) (shV k m)) := by
  unfold avx97
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx98_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx98 v op r off m) (avx98 v op r' (off + k) (shV k m)) := by
  unfold avx98
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx99_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx99 v op r off m) (avx99 v op r' (off + k) (shV k m)) := by
  unfold avx99
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx100_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx100 v op r off m) (avx100 v op r' (off + k) (shV k m)) := by
  unfold avx100
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx101_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx101 v op r off m) (avx101 v op r' (off + k) (shV k m)) := by
  unfold avx101
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx102_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx102 v op r off m) (avx102 v op r' (off + k) (shV k m)) := by
  unfold avx102
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx103_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx103 v op r off m) (avx103 v op r' (off + k) (shV k m)) := by
  unfold avx103
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx104_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx104 v op r off m) (avx104 v op r' (off + k) (shV k m)) := by
  unfold avx104
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx105_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx105 v op r off m) (avx105 v op r' (off + k) (shV k m)) := by
  unfold avx105
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx106_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx106 v op r off m) (avx106 v op r' (off + k) (shV k m)) := by
  unfold avx106
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx107_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx107 v op r off m) (avx107 v op r' (off + k) (shV k m)) := by
  unfold avx107
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx108_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx108 v op r off m) (avx108 v op r' (off + k) (shV k m)) := by
  unfold avx108
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx109_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx109 v op r off m) (avx109 v op r' (off + k) (shV k m)) := by
  unfold avx109
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem avx110_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avx110 v op r off m) (avx110 v op r' (off + k) (shV k m)) := by
  unfold avx110
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | sh_step h

theorem two0_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : LeS id (two0 p66 rex opW op2 r off pc pos0 pos1 pos2) (two0 p66 rex opW op2 r' (off + k) pc (pos0 + k) (pos1 + k) (pos2 + k)) := by
  unfold two0
  repeat' first
    | sh_step h

theorem two1_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : LeS id (two1 p66 rex opW op2 r off pc pos0 pos1 pos2) (two1 p66 rex opW op2 r' (off + k) pc (pos0 + k) (pos1 + k) (pos2 + k)) := by
  unfold two1
  repeat' first
    | sh_step h

theorem two2_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : LeS id (two2 p66 rex opW op2 r off pc pos0 pos1 pos2) (two2 p66 rex opW op2 r' (off + k) pc (pos0 + k) (pos1 + k) (pos2 + k)) := by
  unfold two2
  repeat' first
    | with_reducible exact decodeModRM_sh h _ _ _
    | with_reducible_and_instances refine LeS.bind (decodeModRM_sh h _ _ _) (fun _ ↦ ?_)
    | sh_step h

theorem two3_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : LeS id (two3 p66 rex opW op2 r off pc pos0 pos1 pos2) (two3 p66 rex opW op2 r' (off + k) pc (pos0 + k) (pos1 + k) (pos2 + k)) := by
  unfold two3
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | with_reducible exact decodeModRM_sh h _ _ _
    | with_reducible_and_instances refine LeS.bind (decodeModRM_sh h _ _ _) (fun _ ↦ ?_)
    | sh_step h

theorem two4_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : LeS id (two4 p66 rex opW op2 r off pc pos0 pos1 pos2) (two4 p66 rex opW op2 r' (off + k) pc (pos0 + k) (pos1 + k) (pos2 + k)) := by
  unfold two4
  repeat' first
    | with_reducible exact decodeModRM_sh h _ _ _
    | with_reducible_and_instances refine LeS.bind (decodeModRM_sh h _ _ _) (fun _ ↦ ?_)
    | sh_step h

theorem two5_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : LeS id (two5 p66 rex opW op2 r off pc pos0 pos1 pos2) (two5 p66 rex opW op2 r' (off + k) pc (pos0 + k) (pos1 + k) (pos2 + k)) := by
  unfold two5
  repeat' first
    | with_reducible exact readS32_sh h _
    | sh_step h

theorem two6_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : LeS id (two6 p66 rex opW op2 r off pc pos0 pos1 pos2) (two6 p66 rex opW op2 r' (off + k) pc (pos0 + k) (pos1 + k) (pos2 + k)) := by
  unfold two6
  repeat' first
    | with_reducible exact decodeModRM_sh h _ _ _
    | with_reducible_and_instances refine LeS.bind (decodeModRM_sh h _ _ _) (fun _ ↦ ?_)
    | sh_step h

theorem two7_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : LeS id (two7 p66 rex opW op2 r off pc pos0 pos1 pos2) (two7 p66 rex opW op2 r' (off + k) pc (pos0 + k) (pos1 + k) (pos2 + k)) := by
  unfold two7
  repeat' first
    | with_reducible exact decodeModRM_sh h _ _ _
    | with_reducible_and_instances refine LeS.bind (decodeModRM_sh h _ _ _) (fun _ ↦ ?_)
    | sh_step h

theorem two8_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : LeS id (two8 p66 rex opW op2 r off pc pos0 pos1 pos2) (two8 p66 rex opW op2 r' (off + k) pc (pos0 + k) (pos1 + k) (pos2 + k)) := by
  unfold two8
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | with_reducible exact decodeModRM_sh h _ _ _
    | with_reducible_and_instances refine LeS.bind (decodeModRM_sh h _ _ _) (fun _ ↦ ?_)
    | sh_step h

theorem two9_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : LeS id (two9 p66 rex opW op2 r off pc pos0 pos1 pos2) (two9 p66 rex opW op2 r' (off + k) pc (pos0 + k) (pos1 + k) (pos2 + k)) := by
  unfold two9
  repeat' first
    | with_reducible exact decodeModRM_sh h _ _ _
    | with_reducible_and_instances refine LeS.bind (decodeModRM_sh h _ _ _) (fun _ ↦ ?_)
    | sh_step h

theorem two10_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : LeS id (two10 p66 rex opW op2 r off pc pos0 pos1 pos2) (two10 p66 rex opW op2 r' (off + k) pc (pos0 + k) (pos1 + k) (pos2 + k)) := by
  unfold two10
  repeat' first
    | with_reducible exact decodeModRM_sh h _ _ _
    | with_reducible_and_instances refine LeS.bind (decodeModRM_sh h _ _ _) (fun _ ↦ ?_)
    | sh_step h

theorem two11_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : LeS id (two11 p66 rex opW op2 r off pc pos0 pos1 pos2) (two11 p66 rex opW op2 r' (off + k) pc (pos0 + k) (pos1 + k) (pos2 + k)) := by
  unfold two11
  repeat' first
    | with_reducible exact decodeModRM_sh h _ _ _
    | with_reducible_and_instances refine LeS.bind (decodeModRM_sh h _ _ _) (fun _ ↦ ?_)
    | sh_step h

theorem two12_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) : LeS id (two12 p66 rex opW op2 r off pc pos0 pos1 pos2) (two12 p66 rex opW op2 r' (off + k) pc (pos0 + k) (pos1 + k) (pos2 + k)) := by
  unfold two12
  repeat' first
    | sh_step h

theorem one0_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : LeS id (one0 p66 rex opW op r off pc pos1) (one0 p66 rex opW op r' (off + k) pc (pos1 + k)) := by
  unfold one0
  repeat' first
    | with_reducible exact readS8_sh h _
    | with_reducible exact readS32_sh h _
    | with_reducible exact decodeModRM_sh h _ _ _
    | with_reducible_and_instances refine LeS.bind (decodeModRM_sh h _ _ _) (fun _ ↦ ?_)
    | sh_step h

theorem one1_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : LeS id (one1 p66 rex opW op r off pc pos1) (one1 p66 rex opW op r' (off + k) pc (pos1 + k)) := by
  unfold one1
  repeat' first
    | sh_step h

theorem one2_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : LeS id (one2 p66 rex opW op r off pc pos1) (one2 p66 rex opW op r' (off + k) pc (pos1 + k)) := by
  unfold one2
  repeat' first
    | sh_step h

theorem one3_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : LeS id (one3 p66 rex opW op r off pc pos1) (one3 p66 rex opW op r' (off + k) pc (pos1 + k)) := by
  unfold one3
  repeat' first
    | with_reducible exact decodeModRM_sh h _ _ _
    | with_reducible_and_instances refine LeS.bind (decodeModRM_sh h _ _ _) (fun _ ↦ ?_)
    | sh_step h

theorem one4_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : LeS id (one4 p66 rex opW op r off pc pos1) (one4 p66 rex opW op r' (off + k) pc (pos1 + k)) := by
  unfold one4
  repeat' first
    | with_reducible exact decodeModRM_sh h _ _ _
    | with_reducible_and_instances refine LeS.bind (decodeModRM_sh h _ _ _) (fun _ ↦ ?_)
    | sh_step h

theorem one5_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : LeS id (one5 p66 rex opW op r off pc pos1) (one5 p66 rex opW op r' (off + k) pc (pos1 + k)) := by
  unfold one5
  repeat' first
    | with_reducible exact readS8_sh h _
    | with_reducible exact readS32_sh h _
    | sh_step h

theorem one6_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : LeS id (one6 p66 rex opW op r off pc pos1) (one6 p66 rex opW op r' (off + k) pc (pos1 + k)) := by
  unfold one6
  repeat' first
    | with_reducible exact readS8_sh h _
    | with_reducible exact readS32_sh h _
    | with_reducible exact decodeModRM_sh h _ _ _
    | with_reducible_and_instances refine LeS.bind (decodeModRM_sh h _ _ _) (fun _ ↦ ?_)
    | sh_step h

theorem one7_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : LeS id (one7 p66 rex opW op r off pc pos1) (one7 p66 rex opW op r' (off + k) pc (pos1 + k)) := by
  unfold one7
  repeat' first
    | with_reducible exact readS8_sh h _
    | sh_step h

theorem one8_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : LeS id (one8 p66 rex opW op r off pc pos1) (one8 p66 rex opW op r' (off + k) pc (pos1 + k)) := by
  unfold one8
  repeat' first
    | with_reducible exact readS8_sh h _
    | with_reducible exact readS32_sh h _
    | with_reducible exact decodeModRM_sh h _ _ _
    | with_reducible_and_instances refine LeS.bind (decodeModRM_sh h _ _ _) (fun _ ↦ ?_)
    | sh_step h

theorem one9_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : LeS id (one9 p66 rex opW op r off pc pos1) (one9 p66 rex opW op r' (off + k) pc (pos1 + k)) := by
  unfold one9
  repeat' first
    | with_reducible exact decodeModRM_sh h _ _ _
    | with_reducible_and_instances refine LeS.bind (decodeModRM_sh h _ _ _) (fun _ ↦ ?_)
    | sh_step h

theorem one10_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : LeS id (one10 p66 rex opW op r off pc pos1) (one10 p66 rex opW op r' (off + k) pc (pos1 + k)) := by
  unfold one10
  repeat' first
    | with_reducible exact decodeModRM_sh h _ _ _
    | with_reducible_and_instances refine LeS.bind (decodeModRM_sh h _ _ _) (fun _ ↦ ?_)
    | sh_step h

theorem one11_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : LeS id (one11 p66 rex opW op r off pc pos1) (one11 p66 rex opW op r' (off + k) pc (pos1 + k)) := by
  unfold one11
  repeat' first
    | with_reducible exact decodeModRM_sh h _ _ _
    | with_reducible_and_instances refine LeS.bind (decodeModRM_sh h _ _ _) (fun _ ↦ ?_)
    | sh_step h

theorem one12_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : LeS id (one12 p66 rex opW op r off pc pos1) (one12 p66 rex opW op r' (off + k) pc (pos1 + k)) := by
  unfold one12
  repeat' first
    | with_reducible exact decodeModRM_sh h _ _ _
    | with_reducible_and_instances refine LeS.bind (decodeModRM_sh h _ _ _) (fun _ ↦ ?_)
    | sh_step h

theorem one13_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : LeS id (one13 p66 rex opW op r off pc pos1) (one13 p66 rex opW op r' (off + k) pc (pos1 + k)) := by
  unfold one13
  repeat' first
    | with_reducible exact readS8_sh h _
    | with_reducible exact readS32_sh h _
    | sh_step h

theorem one14_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : LeS id (one14 p66 rex opW op r off pc pos1) (one14 p66 rex opW op r' (off + k) pc (pos1 + k)) := by
  unfold one14
  repeat' first
    | with_reducible exact readS8_sh h _
    | sh_step h

theorem one15_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : LeS id (one15 p66 rex opW op r off pc pos1) (one15 p66 rex opW op r' (off + k) pc (pos1 + k)) := by
  unfold one15
  repeat' first
    | with_reducible exact readS32_sh h _
    | with_reducible exact readS64_sh h _
    | sh_step h

theorem one16_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : LeS id (one16 p66 rex opW op r off pc pos1) (one16 p66 rex opW op r' (off + k) pc (pos1 + k)) := by
  unfold one16
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | with_reducible exact decodeModRM_sh h _ _ _
    | with_reducible_and_instances refine LeS.bind (decodeModRM_sh h _ _ _) (fun _ ↦ ?_)
    | sh_step h

theorem one17_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : LeS id (one17 p66 rex opW op r off pc pos1) (one17 p66 rex opW op r' (off + k) pc (pos1 + k)) := by
  unfold one17
  repeat' first
    | sh_step h

theorem one18_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : LeS id (one18 p66 rex opW op r off pc pos1) (one18 p66 rex opW op r' (off + k) pc (pos1 + k)) := by
  unfold one18
  repeat' first
    | with_reducible exact readS8_sh h _
    | with_reducible exact readS32_sh h _
    | with_reducible exact decodeModRM_sh h _ _ _
    | with_reducible_and_instances refine LeS.bind (decodeModRM_sh h _ _ _) (fun _ ↦ ?_)
    | sh_step h

theorem one19_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : LeS id (one19 p66 rex opW op r off pc pos1) (one19 p66 rex opW op r' (off + k) pc (pos1 + k)) := by
  unfold one19
  repeat' first
    | with_reducible exact readS32_sh h _
    | sh_step h

theorem one20_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : LeS id (one20 p66 rex opW op r off pc pos1) (one20 p66 rex opW op r' (off + k) pc (pos1 + k)) := by
  unfold one20
  repeat' first
    | with_reducible exact readS8_sh h _
    | with_reducible exact readS32_sh h _
    | sh_step h

theorem one21_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : LeS id (one21 p66 rex opW op r off pc pos1) (one21 p66 rex opW op r' (off + k) pc (pos1 + k)) := by
  unfold one21
  repeat' first
    | with_reducible exact readS8_sh h _
    | with_reducible exact readS32_sh h _
    | with_reducible exact decodeModRM_sh h _ _ _
    | with_reducible_and_instances refine LeS.bind (decodeModRM_sh h _ _ _) (fun _ ↦ ?_)
    | sh_step h

theorem one22_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : LeS id (one22 p66 rex opW op r off pc pos1) (one22 p66 rex opW op r' (off + k) pc (pos1 + k)) := by
  unfold one22
  repeat' first
    | with_reducible exact decodeModRM_sh h _ _ _
    | with_reducible_and_instances refine LeS.bind (decodeModRM_sh h _ _ _) (fun _ ↦ ?_)
    | sh_step h

theorem one23_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) : LeS id (one23 p66 rex opW op r off pc pos1) (one23 p66 rex opW op r' (off + k) pc (pos1 + k)) := by
  unfold one23
  repeat' first
    | with_reducible exact decodeModRM_sh h _ _ _
    | with_reducible_and_instances refine LeS.bind (decodeModRM_sh h _ _ _) (fun _ ↦ ?_)
    | sh_step h

/-! ## The tables of the sections -/

theorem vexModRM_sh (h : Sh k r r') (v : Vex) (o : Nat) : LeS (shV k) (decodeVexModRM v r o) (decodeVexModRM v r' (o + k)) := by
  unfold decodeVexModRM
  refine LeS.bind (decodeModRM_sh h _ _ _) fun m ↦ ?_
  rw [h.u8]
  repeat' sh_step h

theorem cast_const {α β : Type} {a b : α} (e : a = b) (x : β) : @Eq.rec α a (fun _ _ ↦ β) x b e = x := by subst e; rfl

theorem avxTable_sh (h : Sh k r r') (v : Vex) (op : Nat) (off : Nat) (m : VexModRM) : LeS id (avxTable v op r off m) (avxTable v op r' (off + k) (shV k m)) := by
  unfold avxTable
  delta avxTable.match_1
  simp only [cast_const, dite_eq_ite]
  repeat' refine LeS.ite ?_ ?_
  all_goals first
    | with_reducible exact avx0_sh h _ _ _ _
    | with_reducible exact avx1_sh h _ _ _ _
    | with_reducible exact avx2_sh h _ _ _ _
    | with_reducible exact avx3_sh h _ _ _ _
    | with_reducible exact avx4_sh h _ _ _ _
    | with_reducible exact avx5_sh h _ _ _ _
    | with_reducible exact avx6_sh h _ _ _ _
    | with_reducible exact avx7_sh h _ _ _ _
    | with_reducible exact avx8_sh h _ _ _ _
    | with_reducible exact avx9_sh h _ _ _ _
    | with_reducible exact avx10_sh h _ _ _ _
    | with_reducible exact avx11_sh h _ _ _ _
    | with_reducible exact avx12_sh h _ _ _ _
    | with_reducible exact avx13_sh h _ _ _ _
    | with_reducible exact avx14_sh h _ _ _ _
    | with_reducible exact avx15_sh h _ _ _ _
    | with_reducible exact avx16_sh h _ _ _ _
    | with_reducible exact avx17_sh h _ _ _ _
    | with_reducible exact avx18_sh h _ _ _ _
    | with_reducible exact avx19_sh h _ _ _ _
    | with_reducible exact avx20_sh h _ _ _ _
    | with_reducible exact avx21_sh h _ _ _ _
    | with_reducible exact avx22_sh h _ _ _ _
    | with_reducible exact avx23_sh h _ _ _ _
    | with_reducible exact avx24_sh h _ _ _ _
    | with_reducible exact avx25_sh h _ _ _ _
    | with_reducible exact avx26_sh h _ _ _ _
    | with_reducible exact avx27_sh h _ _ _ _
    | with_reducible exact avx28_sh h _ _ _ _
    | with_reducible exact avx29_sh h _ _ _ _
    | with_reducible exact avx30_sh h _ _ _ _
    | with_reducible exact avx31_sh h _ _ _ _
    | with_reducible exact avx32_sh h _ _ _ _
    | with_reducible exact avx33_sh h _ _ _ _
    | with_reducible exact avx34_sh h _ _ _ _
    | with_reducible exact avx35_sh h _ _ _ _
    | with_reducible exact avx36_sh h _ _ _ _
    | with_reducible exact avx37_sh h _ _ _ _
    | with_reducible exact avx38_sh h _ _ _ _
    | with_reducible exact avx39_sh h _ _ _ _
    | with_reducible exact avx40_sh h _ _ _ _
    | with_reducible exact avx41_sh h _ _ _ _
    | with_reducible exact avx42_sh h _ _ _ _
    | with_reducible exact avx43_sh h _ _ _ _
    | with_reducible exact avx44_sh h _ _ _ _
    | with_reducible exact avx45_sh h _ _ _ _
    | with_reducible exact avx46_sh h _ _ _ _
    | with_reducible exact avx47_sh h _ _ _ _
    | with_reducible exact avx48_sh h _ _ _ _
    | with_reducible exact avx49_sh h _ _ _ _
    | with_reducible exact avx50_sh h _ _ _ _
    | with_reducible exact avx51_sh h _ _ _ _
    | with_reducible exact avx52_sh h _ _ _ _
    | with_reducible exact avx53_sh h _ _ _ _
    | with_reducible exact avx54_sh h _ _ _ _
    | with_reducible exact avx55_sh h _ _ _ _
    | with_reducible exact avx56_sh h _ _ _ _
    | with_reducible exact avx57_sh h _ _ _ _
    | with_reducible exact avx58_sh h _ _ _ _
    | with_reducible exact avx59_sh h _ _ _ _
    | with_reducible exact avx60_sh h _ _ _ _
    | with_reducible exact avx61_sh h _ _ _ _
    | with_reducible exact avx62_sh h _ _ _ _
    | with_reducible exact avx63_sh h _ _ _ _
    | with_reducible exact avx64_sh h _ _ _ _
    | with_reducible exact avx65_sh h _ _ _ _
    | with_reducible exact avx66_sh h _ _ _ _
    | with_reducible exact avx67_sh h _ _ _ _
    | with_reducible exact avx68_sh h _ _ _ _
    | with_reducible exact avx69_sh h _ _ _ _
    | with_reducible exact avx70_sh h _ _ _ _
    | with_reducible exact avx71_sh h _ _ _ _
    | with_reducible exact avx72_sh h _ _ _ _
    | with_reducible exact avx73_sh h _ _ _ _
    | with_reducible exact avx74_sh h _ _ _ _
    | with_reducible exact avx75_sh h _ _ _ _
    | with_reducible exact avx76_sh h _ _ _ _
    | with_reducible exact avx77_sh h _ _ _ _
    | with_reducible exact avx78_sh h _ _ _ _
    | with_reducible exact avx79_sh h _ _ _ _
    | with_reducible exact avx80_sh h _ _ _ _
    | with_reducible exact avx81_sh h _ _ _ _
    | with_reducible exact avx82_sh h _ _ _ _
    | with_reducible exact avx83_sh h _ _ _ _
    | with_reducible exact avx84_sh h _ _ _ _
    | with_reducible exact avx85_sh h _ _ _ _
    | with_reducible exact avx86_sh h _ _ _ _
    | with_reducible exact avx87_sh h _ _ _ _
    | with_reducible exact avx88_sh h _ _ _ _
    | with_reducible exact avx89_sh h _ _ _ _
    | with_reducible exact avx90_sh h _ _ _ _
    | with_reducible exact avx91_sh h _ _ _ _
    | with_reducible exact avx92_sh h _ _ _ _
    | with_reducible exact avx93_sh h _ _ _ _
    | with_reducible exact avx94_sh h _ _ _ _
    | with_reducible exact avx95_sh h _ _ _ _
    | with_reducible exact avx96_sh h _ _ _ _
    | with_reducible exact avx97_sh h _ _ _ _
    | with_reducible exact avx98_sh h _ _ _ _
    | with_reducible exact avx99_sh h _ _ _ _
    | with_reducible exact avx100_sh h _ _ _ _
    | with_reducible exact avx101_sh h _ _ _ _
    | with_reducible exact avx102_sh h _ _ _ _
    | with_reducible exact avx103_sh h _ _ _ _
    | with_reducible exact avx104_sh h _ _ _ _
    | with_reducible exact avx105_sh h _ _ _ _
    | with_reducible exact avx106_sh h _ _ _ _
    | with_reducible exact avx107_sh h _ _ _ _
    | with_reducible exact avx108_sh h _ _ _ _
    | with_reducible exact avx109_sh h _ _ _ _
    | with_reducible exact avx110_sh h _ _ _ _

theorem bmi_sh (h : Sh k r r') (v : Vex) (off pos : Nat) : LeS id (decodeVexBmi v r off pos) (decodeVexBmi v r' (off + k) (pos + k)) := by
  unfold decodeVexBmi
  repeat' first
    | with_reducible exact readImmU8_sh h _
    | with_reducible_and_instances refine LeS.bind (vexModRM_sh h _ _) (fun _ ↦ ?_)
    | sh_step h

theorem avxOp_sh (h : Sh k r r') (v : Vex) (op : Nat) (off pos : Nat) : LeS id (avxOp v op r off pos) (avxOp v op r' (off + k) (pos + k)) := by
  unfold avxOp
  repeat' first
    | with_reducible exact avxTable_sh h _ _ _ _
    | with_reducible_and_instances refine LeS.bind (vexModRM_sh h _ _) (fun _ ↦ ?_)
    | sh_step h

theorem decodeVexAvx_sh (h : Sh k r r') (v : Vex) (off pos : Nat) : LeS id (decodeVexAvx v r off pos) (decodeVexAvx v r' (off + k) (pos + k)) := by
  unfold decodeVexAvx
  repeat' first
    | with_reducible exact avxOp_sh h _ _ _ _
    | sh_step h

theorem twoChain_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (off pc pos0 pos1 pos2 : Nat) :
    LeS id (twoChain p66 rex opW op2 r off pc pos0 pos1 pos2) (twoChain p66 rex opW op2 r' (off + k) pc (pos0 + k) (pos1 + k) (pos2 + k)) := by
  unfold twoChain
  repeat' first
    | with_reducible exact two0_sh h _ _ _ _ _ _ _ _ _
    | with_reducible exact two1_sh h _ _ _ _ _ _ _ _ _
    | with_reducible exact two2_sh h _ _ _ _ _ _ _ _ _
    | with_reducible exact two3_sh h _ _ _ _ _ _ _ _ _
    | with_reducible exact two4_sh h _ _ _ _ _ _ _ _ _
    | with_reducible exact two5_sh h _ _ _ _ _ _ _ _ _
    | with_reducible exact two6_sh h _ _ _ _ _ _ _ _ _
    | with_reducible exact two7_sh h _ _ _ _ _ _ _ _ _
    | with_reducible exact two8_sh h _ _ _ _ _ _ _ _ _
    | with_reducible exact two9_sh h _ _ _ _ _ _ _ _ _
    | with_reducible exact two10_sh h _ _ _ _ _ _ _ _ _
    | with_reducible exact two11_sh h _ _ _ _ _ _ _ _ _
    | with_reducible exact two12_sh h _ _ _ _ _ _ _ _ _
    | with_reducible_and_instances refine LeS.ite ?_ ?_
    | with_reducible_and_instances exact LeS.throw
    | dsimp only

theorem oneChain_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos1 : Nat) :
    LeS id (oneChain p66 rex opW op r off pc pos1) (oneChain p66 rex opW op r' (off + k) pc (pos1 + k)) := by
  unfold oneChain
  repeat' first
    | with_reducible exact one0_sh h _ _ _ _ _ _ _
    | with_reducible exact one1_sh h _ _ _ _ _ _ _
    | with_reducible exact one2_sh h _ _ _ _ _ _ _
    | with_reducible exact one3_sh h _ _ _ _ _ _ _
    | with_reducible exact one4_sh h _ _ _ _ _ _ _
    | with_reducible exact one5_sh h _ _ _ _ _ _ _
    | with_reducible exact one6_sh h _ _ _ _ _ _ _
    | with_reducible exact one7_sh h _ _ _ _ _ _ _
    | with_reducible exact one8_sh h _ _ _ _ _ _ _
    | with_reducible exact one9_sh h _ _ _ _ _ _ _
    | with_reducible exact one10_sh h _ _ _ _ _ _ _
    | with_reducible exact one11_sh h _ _ _ _ _ _ _
    | with_reducible exact one12_sh h _ _ _ _ _ _ _
    | with_reducible exact one13_sh h _ _ _ _ _ _ _
    | with_reducible exact one14_sh h _ _ _ _ _ _ _
    | with_reducible exact one15_sh h _ _ _ _ _ _ _
    | with_reducible exact one16_sh h _ _ _ _ _ _ _
    | with_reducible exact one17_sh h _ _ _ _ _ _ _
    | with_reducible exact one18_sh h _ _ _ _ _ _ _
    | with_reducible exact one19_sh h _ _ _ _ _ _ _
    | with_reducible exact one20_sh h _ _ _ _ _ _ _
    | with_reducible exact one21_sh h _ _ _ _ _ _ _
    | with_reducible exact one22_sh h _ _ _ _ _ _ _
    | with_reducible exact one23_sh h _ _ _ _ _ _ _
    | with_reducible_and_instances refine LeS.ite ?_ ?_
    | with_reducible_and_instances exact LeS.throw
    | dsimp only

theorem opcode_sh (h : Sh k r r') (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (off pc pos0 pos1 : Nat) :
    LeS id (opcode p66 rex opW op r off pc pos0 pos1) (opcode p66 rex opW op r' (off + k) pc (pos0 + k) (pos1 + k)) := by
  unfold opcode
  repeat' first
    | with_reducible exact twoChain_sh h _ _ _ _ _ _ _ _ _
    | with_reducible exact oneChain_sh h _ _ _ _ _ _ _
    | sh_step h

theorem afterRex_sh (h : Sh k r r') (p66 pF3 pF0 : Bool) (rex : Rex) (opW : Width) (off pc pos0 : Nat) :
    LeS id (afterRex p66 pF3 pF0 rex opW r off pc pos0) (afterRex p66 pF3 pF0 rex opW r' (off + k) pc (pos0 + k)) := by
  unfold afterRex
  repeat' first
    | with_reducible exact opcode_sh h _ _ _ _ _ _ _ _
    | with_reducible_and_instances refine LeS.bind (decodeModRM_sh h _ _ _) (fun _ ↦ ?_)
    | sh_step h

theorem parseRex_sh (h : Sh k r r') (o : Nat) : parseRex r' (o + k) = shP k (parseRex r o) := by
  unfold parseRex
  rw [h.u8]
  split
  · dsimp only
    split <;> simp only [shP, add_one_right]
  · rfl

theorem parseVex_sh (h : Sh k r r') (o : Nat) : parseVex r' (o + k) = (parseVex r o).map (shP k) := by
  unfold parseVex
  simp only [add_one_right, add_two_right, add_three_right, h.u8]
  split <;> rfl

theorem afterPrefix_sh (h : Sh k r r') (p66 pF3 pF0 : Bool) (off pc posP : Nat) : LeS id (afterPrefix p66 pF3 pF0 r off pc posP) (afterPrefix p66 pF3 pF0 r' (off + k) pc (posP + k)) := by
  unfold afterPrefix
  simp only [h.u8, parseRex_sh h, parseVex_sh h, beq_right]
  split
  · refine LeS.ite LeS.throwBind (LeS.ite ?_ (LeS.ite LeS.throwBind (LeS.ite LeS.throwBind (afterRex_sh h _ _ _ _ _ _ _ _))))
    cases hv : parseVex r off with
    | none => exact LeS.throwBind
    | some x =>
      simp only [Option.map_some]
      have hB := bmi_sh h x.1 off x.2
      have hA := decodeVexAvx_sh h x.1 off x.2
      cases h1 : decodeVexBmi x.1 r off x.2 with
      | error e => exact LeS.throwBind
      | ok o =>
        rw [hB _ h1]
        cases o with
        | some y => exact LeS.rfl
        | none =>
          simp only [id]
          cases h2 : decodeVexAvx x.1 r off x.2 with
          | error e => exact LeS.throwBind
          | ok o => rw [hA _ h2]; exact LeS.rfl
  · exact LeS.throw

/-! ## The whole decoder -/

/-- `x` is an error only if `y` is one. -/
def Er {α β : Type} (x : Except String α) (y : Except String β) : Prop := (∃ e, x = .error e) → ∃ e, y = .error e

theorem Er.rfl {α : Type} {x : Except String α} : Er x x := id
theorem Er.pure {α β : Type} {a : α} {y : Except String β} : Er (pure a) y := fun ⟨_, h⟩ ↦ by cases h
theorem Er.throw {α β : Type} {e : String} {x : Except String α} : Er x (MonadExcept.throw e : Except String β) := fun _ ↦ ⟨e, _root_.rfl⟩
theorem Er.throwBind {α β γ : Type} {e : String} {x : Except String α} {f : β → Except String γ} : Er x ((MonadExcept.throw e : Except String β) >>= f) := fun _ ↦ ⟨e, _root_.rfl⟩
theorem Er.bind {α β γ δ : Type} (φ : α → γ) {x : Except String α} {x' : Except String γ} {f : α → Except String β} {f' : γ → Except String δ} (h : LeS φ x x') (h' : Er x x')
    (hf : ∀ a, Er (f a) (f' (φ a))) : Er (x >>= f) (x' >>= f') := by
  cases x with
  | error e =>
    obtain ⟨e', h'⟩ := h' ⟨e, _root_.rfl⟩
    exact fun _ ↦ ⟨e', by rw [h']; exact Eq.refl _⟩
  | ok a => rw [h a _root_.rfl]; exact hf a
theorem Er.ite {α β : Type} {c : Prop} [Decidable c] {x y : Except String α} {x' y' : Except String β} (h1 : Er x x') (h2 : Er y y') : Er (if c then x else y) (if c then x' else y') := by
  split
  · exact h1
  · exact h2

theorem readS8_er (h : Sh k r r') (o : Nat) : Er (readS8 r o) (readS8 r' (o + k)) := by
  unfold readS8
  rw [h.u8]
  split
  · exact Er.pure
  · exact Er.throw

theorem readS32_er (h : Sh k r r') (o : Nat) : Er (readS32 r o) (readS32 r' (o + k)) := by
  unfold readS32
  rw [h.u32]
  split
  · exact Er.pure
  · exact Er.throw

theorem decodeModRM_er (h : Sh k r r') (w : Width) (rex : Rex) (o : Nat) : Er (decodeModRM w rex r o) (decodeModRM w rex r' (o + k)) := by
  unfold decodeModRM
  repeat' first
    | with_reducible exact Er.rfl
    | with_reducible_and_instances exact Er.pure
    | with_reducible_and_instances exact Er.throw
    | with_reducible_and_instances exact Er.throwBind
    | with_reducible_and_instances refine Er.ite ?_ ?_
    | dsimp only [id]
    | sh_norm h
    | with_reducible_and_instances refine Er.bind id LeS.rfl Er.rfl (fun _ ↦ ?_)
    | with_reducible_and_instances refine Er.bind (shP k) (readS8_sh h _) (readS8_er h _) (fun _ ↦ ?_)
    | with_reducible_and_instances refine Er.bind (shP k) (readS32_sh h _) (readS32_er h _) (fun _ ↦ ?_)
    | with_reducible_and_instances refine Er.bind (shP k) (LeS.pure (a := (0, _)) rfl) Er.pure (fun _ ↦ ?_)
    | split


theorem nop_sh (h : Sh k r r') (o : Nat) : tryDecodeNop r' (o + k) = tryDecodeNop r o := by
  have hd : ∀ p, (match decodeModRM .W32 {} r' (p + k) with
      | .ok m => if m.regField == 0 then some (m.nextOff - (o + k)) else none
      | .error _ => none) = (match decodeModRM .W32 {} r p with
      | .ok m => if m.regField == 0 then some (m.nextOff - o) else none
      | .error _ => none) := fun p ↦ by
    cases e : decodeModRM .W32 {} r p with
    | error x =>
      obtain ⟨x', e'⟩ := decodeModRM_er h _ _ _ ⟨x, e⟩
      rw [e']
    | ok m =>
      rw [decodeModRM_sh h _ _ _ _ e]
      dsimp only
      rw [Nat.add_sub_add_right]
  unfold tryDecodeNop
  simp only [add_one_right, add_two_right, add_three_right, add_four_right, h.u8]
  repeat' first
    | with_reducible exact Eq.refl _
    | exact hd _
    | split

theorem core_sh (h : Sh k r r') (off pc : Nat) : LeS id (decodeX64InstrCore r off pc) (decodeX64InstrCore r' (off + k) pc) := by
  unfold decodeX64InstrCore
  simp only [add_one_right, add_two_right, h.u8]
  refine LeS.ite LeS.throwBind ?_
  rw [nop_sh h]
  cases tryDecodeNop r off with
  | some n => exact LeS.rfl
  | none =>
    dsimp only
    split <;> exact afterPrefix_sh h _ _ _ _ _ _

/-- **What the decoder accepts, it accepts with `k` more bytes before the window**, with the same instruction and length. -/
public theorem decode_shift (h : Sh k r r') {off pc : Nat} {x : Instr × Nat} (hx : decodeX64Instr r off pc = .ok x) : decodeX64Instr r' (off + k) pc = .ok x := by
  unfold decodeX64Instr ud2Ok at hx ⊢
  refine LeS.bind (φ := id) (ψ := id) (core_sh h off pc) (fun a ↦ ?_) x hx
  exact LeS.ite LeS.throwBind LeS.rfl

/-- The same for the no-operations of an alignment. -/
public theorem nopPadding_shift (h : Sh k r r') (off n : Nat) : checkNopPadding r' (off + k) n = checkNopPadding r off n := by
  have key : ∀ fuel pos rem, checkNopPadding.go r' (pos + k) rem fuel = checkNopPadding.go r pos rem fuel := by
    intro fuel
    induction fuel with
    | zero => exact fun _ _ ↦ rfl
    | succ fuel ih =>
      intro pos rem
      unfold checkNopPadding.go
      rw [nop_sh h]
      split
      · rfl
      · split
        · rw [Nat.add_right_comm, ih]
        · rfl
  unfold checkNopPadding
  rw [key]

/-- The bytes of `s` from `k` on. -/
public theorem sh_of (s : ByteArray) (k : Nat) : Sh k (Rd.of (s.extract k s.size)) (Rd.of s) := by
  have h8 : ∀ i, readU8 s (i + k) = readU8 (s.extract k s.size) i := fun i ↦ by
    have hz : (s.extract k s.size).size = s.size - k := by rw [ByteArray.size_extract, Nat.min_self]
    by_cases hi : i + k < s.size
    · rw [ParseFast.readU8_in hi, ParseFast.readU8_in (by omega)]
      refine congrArg some ?_
      have hj : i < (s.extract k s.size).data.size := by
        have : (s.extract k s.size).data.size = (s.extract k s.size).size := rfl
        omega
      show s.data[i + k] = (s.extract k s.size).data[i]
      simp only [ByteArray.data_extract, Array.getElem_extract, Nat.add_comm]
    · rw [ParseFast.readU8_out hi, ParseFast.readU8_out (by omega)]
  refine ⟨h8, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · show readU16LE s (i + k) = readU16LE _ i
    rw [ParseFast.u16_eq, ParseFast.u16_eq]
    unfold ParseFast.u16Of
    simp only [add_one_right, h8]
  · show readU32LE s (i + k) = readU32LE _ i
    rw [ParseFast.u32_eq, ParseFast.u32_eq]
    unfold ParseFast.u32Of
    simp only [add_one_right, add_two_right, add_three_right, h8]
  · show readU64LE s (i + k) = readU64LE _ i
    rw [ParseFast.u64_eq, ParseFast.u64_eq]
    unfold ParseFast.u64Of
    simp only [add_one_right, add_two_right, add_three_right, add_four_right, Nat.add_right_comm i k 5, Nat.add_right_comm i k 6, Nat.add_right_comm i k 7, h8]

#guard_axioms decode_shift
#guard_axioms nopPadding_shift
#guard_axioms sh_of

end ProverAsm.Runtime.X64.RdDec
