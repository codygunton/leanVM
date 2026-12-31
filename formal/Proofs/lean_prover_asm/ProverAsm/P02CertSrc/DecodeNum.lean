module

public import ProverAsm.P02CertSrc.OldScan
import ProverAsm.Heavy

/-!
# The decoder writes numbers

`decode_num`: each memory operand of a decoded instruction in which the old search looks has a number as its displacement, not a label. So a decoded instruction is never the pinned one with its labels.
The proof goes through the decoder's sections (`Decoder/Gen/X64.lean`), one lemma for each.
-/

namespace ProverAsm.Runtime.X64.RdDec

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 Kraken.X64 ProverAsm.P02CertSrc
open ParseFast (Rd)

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.auxLemma false

/-- The displacement is a number. -/
@[expose] public def IsNum (a : AddrExpr) : Prop := ∃ v, a.disp = .int64 v

/-- Each result has the property `P`. -/
def Post {α : Type} (x : Except String α) (P : α → Prop) : Prop := ∀ v, x = .ok v → P v

theorem Post.pure {α : Type} {P : α → Prop} {a : α} (h : P a) : Post (pure a) P := fun v e ↦ by cases e; exact h
theorem Post.throw {α : Type} {P : α → Prop} {e : String} : Post (MonadExcept.throw e) P := fun v e ↦ by cases e
theorem Post.bind {α β : Type} {x : Except String α} {f : α → Except String β} (Q : α → Prop) {P : β → Prop} (h : Post x Q) (hf : ∀ a, Q a → Post (f a) P) : Post (x >>= f) P := fun v e ↦ by
  cases x with
  | error e' => cases e
  | ok a => exact hf a (h a rfl) v e
theorem Post.any {α : Type} {x : Except String α} : Post x (fun _ ↦ True) := fun _ _ ↦ trivial
theorem Post.throwBind {α β : Type} {e : String} {f : α → Except String β} {P : β → Prop} : Post ((MonadExcept.throw e : Except String α) >>= f) P := fun v e ↦ by cases e
theorem Post.ite {α : Type} {c : Prop} [Decidable c] {x y : Except String α} {P : α → Prop} (h1 : Post x P) (h2 : Post y P) : Post (if c then x else y) P := by
  split
  · exact h1
  · exact h2

/-- The operand of a ModRM byte. -/
def NumM {w : Width} (m : DecodedModRM w) : Prop := ∀ a ∈ rmMem m.rm, IsNum a

/-- The operands of the instruction in which the search looks. -/
def NumI (i : Instr) : Prop := ∀ a, a ∈ slotMems i ∨ a ∈ dataMems i → IsNum a
def NumR (x : Instr × Nat) : Prop := NumI x.1

/-- The same, for a vector instruction. -/
def NumV (m : VexModRM) : Prop := ∀ a, m.rm = .inr a → IsNum a

theorem modRM_num (w : Width) (rex : Rex) (r : Rd) (o : Nat) : Post (decodeModRM w rex r o) NumM := by
  have hn : ∀ (m : AddrExpr) (v : Int64), m.disp = .int64 v → ∀ a ∈ rmMem (RegOrMem.mem (w := w) m), IsNum a := fun m v h a ha ↦ by
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨v, h⟩
  unfold decodeModRM
  repeat' first
    | with_reducible_and_instances exact Post.throw
    | with_reducible_and_instances exact Post.throwBind
    | with_reducible_and_instances refine Post.ite ?_ ?_
    | exact Post.pure (fun a h ↦ absurd h List.not_mem_nil)
    | exact Post.pure (hn _ _ rfl)
    | with_reducible_and_instances refine Post.bind (fun _ ↦ True) Post.any (fun _ _ ↦ ?_)
    | dsimp only
    | split

theorem num_avx {aw : Width} {w : AvxWidth} {o : AvxOperation w} (h : ∀ a ∈ OldElf.avxMemOperands o, IsNum a) : NumI (.avx aw w o) := fun a ha ↦ by
  rcases ha with ha | ha
  · exact absurd ha List.not_mem_nil
  · exact h a (List.mem_reverse.mp ha)

theorem num_alu {w aw : Width} {sel : Nat} {d : RegOrMem w} {s : Operand w} {o : Operation w} (h : mkAluOp sel d s = some o) (hd : ∀ a ∈ rmMem d, IsNum a) (hs : ∀ a ∈ opMem s, IsNum a) :
    NumI (.regular aw w o) := by
  have key : ∀ a, a ∈ opMem s ++ rmMem d → IsNum a := fun a ha ↦ (List.mem_append.mp ha).elim (hs a) (hd a)
  unfold mkAluOp at h
  split at h <;> first
    | cases h
      first
        | exact fun a ha ↦ ha.elim (key a) (key a)
        | exact fun a ha ↦ ha.elim (fun h ↦ absurd h List.not_mem_nil) fun h ↦ absurd h List.not_mem_nil
    | cases h

theorem num_shift {w aw : Width} {sel : Nat} {d : RegOrMem w} {c : ShiftCountExpr} {o : Operation w} (h : mkShiftOp sel d c = some o) : NumI (.regular aw w o) := by
  unfold mkShiftOp at h
  split at h <;> first
    | cases h
      exact fun a ha ↦ ha.elim (fun h ↦ absurd h List.not_mem_nil) fun h ↦ absurd h List.not_mem_nil
    | cases h

theorem gpRm_num (w : Width) (m : VexModRM) (hm : NumV m) : Post (vexGpRm w m) (fun x ↦ ∀ a ∈ rmMem x, IsNum a) := by
  unfold vexGpRm
  split
  · exact Post.bind (fun _ ↦ True) Post.any fun _ _ ↦ Post.pure fun a h ↦ absurd h List.not_mem_nil
  · next a e => exact Post.pure fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact hm _ e

theorem numM_mem {w : Width} {m : DecodedModRM w} {a : AddrExpr} (e : m.rm = .mem a) (h : NumM m) : IsNum a :=
  h a (by rw [e]; exact List.mem_singleton.mpr rfl)

/-- One operand of a concrete instruction. -/
macro "num_mem" h:ident : tactic => `(tactic| first
  | exact absurd $h List.not_mem_nil
  | (have e := List.mem_singleton.mp $h
     subst e
     first
      | exact ‹NumV _› _ rfl
      | exact ‹∀ a ∈ rmMem (RegOrMem.mem _), IsNum a› _ (List.mem_singleton.mpr rfl)
      | exact numM_mem ‹_ = RegOrMem.mem _› ‹_›)
  | exact ‹NumM _› _ $h
  | exact ‹∀ a ∈ rmMem _, IsNum a› _ $h)

/-- The operands of a concrete instruction. -/
macro "num_leaf" : tactic => `(tactic| first
  | (refine num_avx ?_; intro x hx; num_mem hx)
  | (refine num_alu ‹_› ?_ ?_ <;> (intro x hx; num_mem hx))
  | exact num_shift ‹_›
  | (rintro x (hx | hx) <;> first
      | num_mem hx
      | (rcases List.mem_append.mp hx with hx | hx <;> num_mem hx)))

macro "num_sec" : tactic => `(tactic| (
  repeat' first
    | with_reducible_and_instances exact Post.throw
    | with_reducible_and_instances exact Post.throwBind
    | with_reducible_and_instances refine Post.ite ?_ ?_
    | with_reducible_and_instances refine Post.bind NumM (modRM_num _ _ _ _) (fun _ _ ↦ ?_)
    | (with_reducible_and_instances refine Post.bind _ (gpRm_num _ _ ‹_›) ?_
       rintro (_ | _) _)
    | with_reducible_and_instances refine Post.bind (fun _ ↦ True) Post.any (fun _ _ ↦ ?_)
    | (with_reducible_and_instances refine Post.pure ?_
       num_leaf)
    | dsimp only
    | split))

theorem avx0_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx0 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx0 <;>
  num_sec

theorem avx1_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx1 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx1 <;>
  num_sec

theorem avx2_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx2 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx2 <;>
  num_sec

theorem avx3_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx3 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx3 <;>
  num_sec

theorem avx4_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx4 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx4 <;>
  num_sec

theorem avx5_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx5 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx5 <;>
  num_sec

theorem avx6_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx6 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx6 <;>
  num_sec

theorem avx7_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx7 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx7 <;>
  num_sec

theorem avx8_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx8 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx8 <;>
  num_sec

theorem avx9_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx9 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx9 <;>
  num_sec

theorem avx10_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx10 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx10 <;>
  num_sec

theorem avx11_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx11 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx11 <;>
  num_sec

theorem avx12_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx12 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx12 <;>
  num_sec

theorem avx13_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx13 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx13 <;>
  num_sec

theorem avx14_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx14 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx14 <;>
  num_sec

theorem avx15_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx15 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx15 <;>
  num_sec

theorem avx16_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx16 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx16 <;>
  num_sec

theorem avx17_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx17 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx17 <;>
  num_sec

theorem avx18_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx18 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx18 <;>
  num_sec

theorem avx19_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx19 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx19 <;>
  num_sec

theorem avx20_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx20 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx20 <;>
  num_sec

theorem avx21_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx21 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx21 <;>
  num_sec

theorem avx22_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx22 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx22 <;>
  num_sec

theorem avx23_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx23 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx23 <;>
  num_sec

theorem avx24_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx24 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx24 <;>
  num_sec

theorem avx25_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx25 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx25 <;>
  num_sec

theorem avx26_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx26 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx26 <;>
  num_sec

theorem avx27_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx27 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx27 <;>
  num_sec

theorem avx28_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx28 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx28 <;>
  num_sec

theorem avx29_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx29 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx29 <;>
  num_sec

theorem avx30_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx30 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx30 <;>
  num_sec

theorem avx31_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx31 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx31 <;>
  num_sec

theorem avx32_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx32 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx32 <;>
  num_sec

theorem avx33_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx33 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx33 <;>
  num_sec

theorem avx34_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx34 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx34 <;>
  num_sec

theorem avx35_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx35 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx35 <;>
  num_sec

theorem avx36_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx36 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx36 <;>
  num_sec

theorem avx37_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx37 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx37 <;>
  num_sec

theorem avx38_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx38 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx38 <;>
  num_sec

theorem avx39_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx39 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx39 <;>
  num_sec

theorem avx40_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx40 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx40 <;>
  num_sec

theorem avx41_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx41 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx41 <;>
  num_sec

theorem avx42_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx42 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx42 <;>
  num_sec

theorem avx43_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx43 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx43 <;>
  num_sec

theorem avx44_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx44 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx44 <;>
  num_sec

theorem avx45_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx45 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx45 <;>
  num_sec

theorem avx46_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx46 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx46 <;>
  num_sec

theorem avx47_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx47 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx47 <;>
  num_sec

theorem avx48_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx48 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx48 <;>
  num_sec

theorem avx49_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx49 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx49 <;>
  num_sec

theorem avx50_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx50 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx50 <;>
  num_sec

theorem avx51_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx51 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx51 <;>
  num_sec

theorem avx52_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx52 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx52 <;>
  num_sec

theorem avx53_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx53 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx53 <;>
  num_sec

theorem avx54_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx54 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx54 <;>
  num_sec

theorem avx55_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx55 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx55 <;>
  num_sec

theorem avx56_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx56 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx56 <;>
  num_sec

theorem avx57_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx57 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx57 <;>
  num_sec

theorem avx58_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx58 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx58 <;>
  num_sec

theorem avx59_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx59 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx59 <;>
  num_sec

theorem avx60_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx60 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx60 <;>
  num_sec

theorem avx61_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx61 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx61 <;>
  num_sec

theorem avx62_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx62 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx62 <;>
  num_sec

theorem avx63_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx63 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx63 <;>
  num_sec

theorem avx64_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx64 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx64 <;>
  num_sec

theorem avx65_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx65 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx65 <;>
  num_sec

theorem avx66_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx66 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx66 <;>
  num_sec

theorem avx67_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx67 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx67 <;>
  num_sec

theorem avx68_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx68 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx68 <;>
  num_sec

theorem avx69_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx69 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx69 <;>
  num_sec

theorem avx70_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx70 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx70 <;>
  num_sec

theorem avx71_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx71 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx71 <;>
  num_sec

theorem avx72_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx72 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx72 <;>
  num_sec

theorem avx73_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx73 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx73 <;>
  num_sec

theorem avx74_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx74 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx74 <;>
  num_sec

theorem avx75_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx75 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx75 <;>
  num_sec

theorem avx76_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx76 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx76 <;>
  num_sec

theorem avx77_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx77 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx77 <;>
  num_sec

theorem avx78_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx78 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx78 <;>
  num_sec

theorem avx79_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx79 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx79 <;>
  num_sec

theorem avx80_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx80 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx80 <;>
  num_sec

theorem avx81_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx81 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx81 <;>
  num_sec

theorem avx82_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx82 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx82 <;>
  num_sec

theorem avx83_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx83 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx83 <;>
  num_sec

theorem avx84_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx84 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx84 <;>
  num_sec

theorem avx85_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx85 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx85 <;>
  num_sec

theorem avx86_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx86 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx86 <;>
  num_sec

theorem avx87_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx87 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx87 <;>
  num_sec

theorem avx88_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx88 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx88 <;>
  num_sec

theorem avx89_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx89 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx89 <;>
  num_sec

theorem avx90_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx90 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx90 <;>
  num_sec

theorem avx91_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx91 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx91 <;>
  num_sec

theorem avx92_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx92 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx92 <;>
  num_sec

theorem avx93_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx93 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx93 <;>
  num_sec

theorem avx94_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx94 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx94 <;>
  num_sec

theorem avx95_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx95 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx95 <;>
  num_sec

theorem avx96_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx96 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx96 <;>
  num_sec

theorem avx97_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx97 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx97 <;>
  num_sec

theorem avx98_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx98 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx98 <;>
  num_sec

theorem avx99_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx99 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx99 <;>
  num_sec

theorem avx100_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx100 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx100 <;>
  num_sec

theorem avx101_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx101 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx101 <;>
  num_sec

theorem avx102_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx102 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx102 <;>
  num_sec

theorem avx103_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx103 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx103 <;>
  num_sec

theorem avx104_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx104 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx104 <;>
  num_sec

theorem avx105_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx105 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx105 <;>
  num_sec

theorem avx106_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx106 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx106 <;>
  num_sec

theorem avx107_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx107 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx107 <;>
  num_sec

theorem avx108_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx108 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx108 <;>
  num_sec

theorem avx109_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx109 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx109 <;>
  num_sec

theorem avx110_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avx110 v op r off m) NumR := by
  obtain ⟨reg, n | a, nx⟩ := m <;> unfold avx110 <;>
  num_sec

theorem two0_num (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (r : Rd) (off pc pos0 pos1 pos2 : Nat) : Post (two0 p66 rex opW op2 r off pc pos0 pos1 pos2) NumR := by
  unfold two0
  num_sec

theorem two1_num (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (r : Rd) (off pc pos0 pos1 pos2 : Nat) : Post (two1 p66 rex opW op2 r off pc pos0 pos1 pos2) NumR := by
  unfold two1
  num_sec

theorem two2_num (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (r : Rd) (off pc pos0 pos1 pos2 : Nat) : Post (two2 p66 rex opW op2 r off pc pos0 pos1 pos2) NumR := by
  unfold two2
  num_sec

theorem two3_num (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (r : Rd) (off pc pos0 pos1 pos2 : Nat) : Post (two3 p66 rex opW op2 r off pc pos0 pos1 pos2) NumR := by
  unfold two3
  num_sec

theorem two4_num (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (r : Rd) (off pc pos0 pos1 pos2 : Nat) : Post (two4 p66 rex opW op2 r off pc pos0 pos1 pos2) NumR := by
  unfold two4
  num_sec

theorem two5_num (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (r : Rd) (off pc pos0 pos1 pos2 : Nat) : Post (two5 p66 rex opW op2 r off pc pos0 pos1 pos2) NumR := by
  unfold two5
  dsimp only
  split
  · refine Post.bind (fun _ ↦ True) Post.any (fun _ _ ↦ Post.pure fun a ha ↦ ha.elim (fun h ↦ absurd h List.not_mem_nil) fun h ↦ absurd h List.not_mem_nil)
  · exact Post.throw

theorem two6_num (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (r : Rd) (off pc pos0 pos1 pos2 : Nat) : Post (two6 p66 rex opW op2 r off pc pos0 pos1 pos2) NumR := by
  unfold two6
  dsimp only
  split
  · refine Post.bind NumM (modRM_num _ _ _ _) (fun _ _ ↦ Post.pure fun a ha ↦ ha.elim (fun h ↦ absurd h List.not_mem_nil) fun h ↦ absurd h List.not_mem_nil)
  · exact Post.throw

theorem two7_num (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (r : Rd) (off pc pos0 pos1 pos2 : Nat) : Post (two7 p66 rex opW op2 r off pc pos0 pos1 pos2) NumR := by
  unfold two7
  num_sec

theorem two8_num (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (r : Rd) (off pc pos0 pos1 pos2 : Nat) : Post (two8 p66 rex opW op2 r off pc pos0 pos1 pos2) NumR := by
  unfold two8
  num_sec

theorem two9_num (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (r : Rd) (off pc pos0 pos1 pos2 : Nat) : Post (two9 p66 rex opW op2 r off pc pos0 pos1 pos2) NumR := by
  unfold two9
  num_sec

theorem two10_num (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (r : Rd) (off pc pos0 pos1 pos2 : Nat) : Post (two10 p66 rex opW op2 r off pc pos0 pos1 pos2) NumR := by
  unfold two10
  num_sec

theorem two11_num (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (r : Rd) (off pc pos0 pos1 pos2 : Nat) : Post (two11 p66 rex opW op2 r off pc pos0 pos1 pos2) NumR := by
  unfold two11
  num_sec

theorem two12_num (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (r : Rd) (off pc pos0 pos1 pos2 : Nat) : Post (two12 p66 rex opW op2 r off pc pos0 pos1 pos2) NumR := by
  unfold two12
  num_sec

theorem one0_num (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (r : Rd) (off pc pos1 : Nat) : Post (one0 p66 rex opW op r off pc pos1) NumR := by
  unfold one0
  num_sec

theorem one1_num (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (r : Rd) (off pc pos1 : Nat) : Post (one1 p66 rex opW op r off pc pos1) NumR := by
  unfold one1
  num_sec

theorem one2_num (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (r : Rd) (off pc pos1 : Nat) : Post (one2 p66 rex opW op r off pc pos1) NumR := by
  unfold one2
  num_sec

theorem one3_num (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (r : Rd) (off pc pos1 : Nat) : Post (one3 p66 rex opW op r off pc pos1) NumR := by
  unfold one3
  num_sec

theorem one4_num (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (r : Rd) (off pc pos1 : Nat) : Post (one4 p66 rex opW op r off pc pos1) NumR := by
  unfold one4
  num_sec

theorem one5_num (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (r : Rd) (off pc pos1 : Nat) : Post (one5 p66 rex opW op r off pc pos1) NumR := by
  unfold one5
  num_sec

theorem one6_num (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (r : Rd) (off pc pos1 : Nat) : Post (one6 p66 rex opW op r off pc pos1) NumR := by
  unfold one6
  num_sec

theorem one7_num (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (r : Rd) (off pc pos1 : Nat) : Post (one7 p66 rex opW op r off pc pos1) NumR := by
  unfold one7
  num_sec

theorem one8_num (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (r : Rd) (off pc pos1 : Nat) : Post (one8 p66 rex opW op r off pc pos1) NumR := by
  unfold one8
  num_sec

theorem one9_num (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (r : Rd) (off pc pos1 : Nat) : Post (one9 p66 rex opW op r off pc pos1) NumR := by
  unfold one9
  num_sec

theorem one10_num (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (r : Rd) (off pc pos1 : Nat) : Post (one10 p66 rex opW op r off pc pos1) NumR := by
  unfold one10
  num_sec

theorem one11_num (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (r : Rd) (off pc pos1 : Nat) : Post (one11 p66 rex opW op r off pc pos1) NumR := by
  unfold one11
  num_sec

theorem one12_num (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (r : Rd) (off pc pos1 : Nat) : Post (one12 p66 rex opW op r off pc pos1) NumR := by
  unfold one12
  num_sec

theorem one13_num (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (r : Rd) (off pc pos1 : Nat) : Post (one13 p66 rex opW op r off pc pos1) NumR := by
  unfold one13
  num_sec

theorem one14_num (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (r : Rd) (off pc pos1 : Nat) : Post (one14 p66 rex opW op r off pc pos1) NumR := by
  unfold one14
  num_sec

theorem one15_num (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (r : Rd) (off pc pos1 : Nat) : Post (one15 p66 rex opW op r off pc pos1) NumR := by
  unfold one15
  num_sec

theorem one16_num (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (r : Rd) (off pc pos1 : Nat) : Post (one16 p66 rex opW op r off pc pos1) NumR := by
  unfold one16
  num_sec

theorem one17_num (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (r : Rd) (off pc pos1 : Nat) : Post (one17 p66 rex opW op r off pc pos1) NumR := by
  unfold one17
  num_sec

theorem one18_num (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (r : Rd) (off pc pos1 : Nat) : Post (one18 p66 rex opW op r off pc pos1) NumR := by
  unfold one18
  num_sec

theorem one19_num (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (r : Rd) (off pc pos1 : Nat) : Post (one19 p66 rex opW op r off pc pos1) NumR := by
  unfold one19
  num_sec

theorem one20_num (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (r : Rd) (off pc pos1 : Nat) : Post (one20 p66 rex opW op r off pc pos1) NumR := by
  unfold one20
  num_sec

theorem one21_num (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (r : Rd) (off pc pos1 : Nat) : Post (one21 p66 rex opW op r off pc pos1) NumR := by
  unfold one21
  num_sec

theorem one22_num (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (r : Rd) (off pc pos1 : Nat) : Post (one22 p66 rex opW op r off pc pos1) NumR := by
  unfold one22
  num_sec

theorem one23_num (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (r : Rd) (off pc pos1 : Nat) : Post (one23 p66 rex opW op r off pc pos1) NumR := by
  unfold one23
  num_sec

/-! ## The tables of the sections -/

theorem vexModRM_num (v : Vex) (r : Rd) (o : Nat) : Post (decodeVexModRM v r o) NumV := by
  unfold decodeVexModRM
  refine Post.bind NumM (modRM_num _ _ _ _) fun m hm ↦ ?_
  split
  · next a e =>
    refine Post.pure fun b hb ↦ ?_
    cases hb
    exact numM_mem e hm
  · split
    · exact Post.pure fun b hb ↦ by cases hb
    · exact Post.throw

theorem cast_const {α β : Type} {a b : α} (e : a = b) (x : β) : @Eq.rec α a (fun _ _ ↦ β) x b e = x := by subst e; rfl

theorem avxTable_num (v : Vex) (op : Nat) (r : Rd) (off : Nat) (m : VexModRM) (hm : NumV m) : Post (avxTable v op r off m) NumR := by
  unfold avxTable
  delta avxTable.match_1
  simp only [cast_const, dite_eq_ite]
  repeat' refine Post.ite ?_ ?_
  all_goals first
    | with_reducible exact avx0_num _ _ _ _ _ hm
    | with_reducible exact avx1_num _ _ _ _ _ hm
    | with_reducible exact avx2_num _ _ _ _ _ hm
    | with_reducible exact avx3_num _ _ _ _ _ hm
    | with_reducible exact avx4_num _ _ _ _ _ hm
    | with_reducible exact avx5_num _ _ _ _ _ hm
    | with_reducible exact avx6_num _ _ _ _ _ hm
    | with_reducible exact avx7_num _ _ _ _ _ hm
    | with_reducible exact avx8_num _ _ _ _ _ hm
    | with_reducible exact avx9_num _ _ _ _ _ hm
    | with_reducible exact avx10_num _ _ _ _ _ hm
    | with_reducible exact avx11_num _ _ _ _ _ hm
    | with_reducible exact avx12_num _ _ _ _ _ hm
    | with_reducible exact avx13_num _ _ _ _ _ hm
    | with_reducible exact avx14_num _ _ _ _ _ hm
    | with_reducible exact avx15_num _ _ _ _ _ hm
    | with_reducible exact avx16_num _ _ _ _ _ hm
    | with_reducible exact avx17_num _ _ _ _ _ hm
    | with_reducible exact avx18_num _ _ _ _ _ hm
    | with_reducible exact avx19_num _ _ _ _ _ hm
    | with_reducible exact avx20_num _ _ _ _ _ hm
    | with_reducible exact avx21_num _ _ _ _ _ hm
    | with_reducible exact avx22_num _ _ _ _ _ hm
    | with_reducible exact avx23_num _ _ _ _ _ hm
    | with_reducible exact avx24_num _ _ _ _ _ hm
    | with_reducible exact avx25_num _ _ _ _ _ hm
    | with_reducible exact avx26_num _ _ _ _ _ hm
    | with_reducible exact avx27_num _ _ _ _ _ hm
    | with_reducible exact avx28_num _ _ _ _ _ hm
    | with_reducible exact avx29_num _ _ _ _ _ hm
    | with_reducible exact avx30_num _ _ _ _ _ hm
    | with_reducible exact avx31_num _ _ _ _ _ hm
    | with_reducible exact avx32_num _ _ _ _ _ hm
    | with_reducible exact avx33_num _ _ _ _ _ hm
    | with_reducible exact avx34_num _ _ _ _ _ hm
    | with_reducible exact avx35_num _ _ _ _ _ hm
    | with_reducible exact avx36_num _ _ _ _ _ hm
    | with_reducible exact avx37_num _ _ _ _ _ hm
    | with_reducible exact avx38_num _ _ _ _ _ hm
    | with_reducible exact avx39_num _ _ _ _ _ hm
    | with_reducible exact avx40_num _ _ _ _ _ hm
    | with_reducible exact avx41_num _ _ _ _ _ hm
    | with_reducible exact avx42_num _ _ _ _ _ hm
    | with_reducible exact avx43_num _ _ _ _ _ hm
    | with_reducible exact avx44_num _ _ _ _ _ hm
    | with_reducible exact avx45_num _ _ _ _ _ hm
    | with_reducible exact avx46_num _ _ _ _ _ hm
    | with_reducible exact avx47_num _ _ _ _ _ hm
    | with_reducible exact avx48_num _ _ _ _ _ hm
    | with_reducible exact avx49_num _ _ _ _ _ hm
    | with_reducible exact avx50_num _ _ _ _ _ hm
    | with_reducible exact avx51_num _ _ _ _ _ hm
    | with_reducible exact avx52_num _ _ _ _ _ hm
    | with_reducible exact avx53_num _ _ _ _ _ hm
    | with_reducible exact avx54_num _ _ _ _ _ hm
    | with_reducible exact avx55_num _ _ _ _ _ hm
    | with_reducible exact avx56_num _ _ _ _ _ hm
    | with_reducible exact avx57_num _ _ _ _ _ hm
    | with_reducible exact avx58_num _ _ _ _ _ hm
    | with_reducible exact avx59_num _ _ _ _ _ hm
    | with_reducible exact avx60_num _ _ _ _ _ hm
    | with_reducible exact avx61_num _ _ _ _ _ hm
    | with_reducible exact avx62_num _ _ _ _ _ hm
    | with_reducible exact avx63_num _ _ _ _ _ hm
    | with_reducible exact avx64_num _ _ _ _ _ hm
    | with_reducible exact avx65_num _ _ _ _ _ hm
    | with_reducible exact avx66_num _ _ _ _ _ hm
    | with_reducible exact avx67_num _ _ _ _ _ hm
    | with_reducible exact avx68_num _ _ _ _ _ hm
    | with_reducible exact avx69_num _ _ _ _ _ hm
    | with_reducible exact avx70_num _ _ _ _ _ hm
    | with_reducible exact avx71_num _ _ _ _ _ hm
    | with_reducible exact avx72_num _ _ _ _ _ hm
    | with_reducible exact avx73_num _ _ _ _ _ hm
    | with_reducible exact avx74_num _ _ _ _ _ hm
    | with_reducible exact avx75_num _ _ _ _ _ hm
    | with_reducible exact avx76_num _ _ _ _ _ hm
    | with_reducible exact avx77_num _ _ _ _ _ hm
    | with_reducible exact avx78_num _ _ _ _ _ hm
    | with_reducible exact avx79_num _ _ _ _ _ hm
    | with_reducible exact avx80_num _ _ _ _ _ hm
    | with_reducible exact avx81_num _ _ _ _ _ hm
    | with_reducible exact avx82_num _ _ _ _ _ hm
    | with_reducible exact avx83_num _ _ _ _ _ hm
    | with_reducible exact avx84_num _ _ _ _ _ hm
    | with_reducible exact avx85_num _ _ _ _ _ hm
    | with_reducible exact avx86_num _ _ _ _ _ hm
    | with_reducible exact avx87_num _ _ _ _ _ hm
    | with_reducible exact avx88_num _ _ _ _ _ hm
    | with_reducible exact avx89_num _ _ _ _ _ hm
    | with_reducible exact avx90_num _ _ _ _ _ hm
    | with_reducible exact avx91_num _ _ _ _ _ hm
    | with_reducible exact avx92_num _ _ _ _ _ hm
    | with_reducible exact avx93_num _ _ _ _ _ hm
    | with_reducible exact avx94_num _ _ _ _ _ hm
    | with_reducible exact avx95_num _ _ _ _ _ hm
    | with_reducible exact avx96_num _ _ _ _ _ hm
    | with_reducible exact avx97_num _ _ _ _ _ hm
    | with_reducible exact avx98_num _ _ _ _ _ hm
    | with_reducible exact avx99_num _ _ _ _ _ hm
    | with_reducible exact avx100_num _ _ _ _ _ hm
    | with_reducible exact avx101_num _ _ _ _ _ hm
    | with_reducible exact avx102_num _ _ _ _ _ hm
    | with_reducible exact avx103_num _ _ _ _ _ hm
    | with_reducible exact avx104_num _ _ _ _ _ hm
    | with_reducible exact avx105_num _ _ _ _ _ hm
    | with_reducible exact avx106_num _ _ _ _ _ hm
    | with_reducible exact avx107_num _ _ _ _ _ hm
    | with_reducible exact avx108_num _ _ _ _ _ hm
    | with_reducible exact avx109_num _ _ _ _ _ hm
    | with_reducible exact avx110_num _ _ _ _ _ hm

/-- The result of the first table is an instruction or nothing. -/
def NumO : Option (Instr × Nat) → Prop
  | some x => NumR x
  | none => True

theorem bmi_num (v : Vex) (r : Rd) (off pos : Nat) : Post (decodeVexBmi v r off pos) NumO := by
  unfold decodeVexBmi
  have leaf : ∀ {w : Width} {o : Operation w} {n : Nat}, NumI (.regular .W64 w o) → NumO (some (.regular .W64 w o, n)) := fun h ↦ h
  repeat' first
    | with_reducible_and_instances exact Post.throw
    | with_reducible_and_instances exact Post.throwBind
    | exact Post.pure trivial
    | with_reducible_and_instances refine Post.ite ?_ ?_
    | with_reducible_and_instances refine Post.bind NumV (vexModRM_num _ _ _) (fun _ _ ↦ ?_)
    | with_reducible_and_instances refine Post.bind (fun _ ↦ True) Post.any (fun _ _ ↦ ?_)
    | (with_reducible_and_instances refine Post.pure ?_
       refine leaf ?_
       num_leaf)
    | dsimp only
    | split

theorem avxOp_num (v : Vex) (op : Nat) (r : Rd) (off pos : Nat) : Post (avxOp v op r off pos) NumR := by
  unfold avxOp
  repeat' first
    | with_reducible_and_instances exact Post.throw
    | with_reducible_and_instances exact Post.throwBind
    | with_reducible_and_instances refine Post.ite ?_ ?_
    | with_reducible_and_instances refine Post.bind NumV (vexModRM_num _ _ _) (fun _ hm ↦ avxTable_num _ _ _ _ _ hm)
    | (with_reducible_and_instances refine Post.pure ?_
       num_leaf)
    | dsimp only
    | split

theorem decodeVexAvx_num (v : Vex) (r : Rd) (off pos : Nat) : Post (decodeVexAvx v r off pos) NumR := by
  unfold decodeVexAvx
  split
  · exact avxOp_num _ _ _ _ _
  · exact Post.throw

theorem twoChain_num (p66 : Bool) (rex : Rex) (opW : Width) (op2 : Nat) (r : Rd) (off pc pos0 pos1 pos2 : Nat) : Post (twoChain p66 rex opW op2 r off pc pos0 pos1 pos2) NumR := by
  unfold twoChain
  repeat' first
    | with_reducible exact two0_num _ _ _ _ _ _ _ _ _ _
    | with_reducible exact two1_num _ _ _ _ _ _ _ _ _ _
    | with_reducible exact two2_num _ _ _ _ _ _ _ _ _ _
    | with_reducible exact two3_num _ _ _ _ _ _ _ _ _ _
    | with_reducible exact two4_num _ _ _ _ _ _ _ _ _ _
    | with_reducible exact two5_num _ _ _ _ _ _ _ _ _ _
    | with_reducible exact two6_num _ _ _ _ _ _ _ _ _ _
    | with_reducible exact two7_num _ _ _ _ _ _ _ _ _ _
    | with_reducible exact two8_num _ _ _ _ _ _ _ _ _ _
    | with_reducible exact two9_num _ _ _ _ _ _ _ _ _ _
    | with_reducible exact two10_num _ _ _ _ _ _ _ _ _ _
    | with_reducible exact two11_num _ _ _ _ _ _ _ _ _ _
    | with_reducible exact two12_num _ _ _ _ _ _ _ _ _ _
    | with_reducible_and_instances exact Post.throw
    | with_reducible_and_instances refine Post.ite ?_ ?_
    | dsimp only

theorem oneChain_num (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (r : Rd) (off pc pos1 : Nat) : Post (oneChain p66 rex opW op r off pc pos1) NumR := by
  unfold oneChain
  repeat' first
    | with_reducible exact one0_num _ _ _ _ _ _ _ _
    | with_reducible exact one1_num _ _ _ _ _ _ _ _
    | with_reducible exact one2_num _ _ _ _ _ _ _ _
    | with_reducible exact one3_num _ _ _ _ _ _ _ _
    | with_reducible exact one4_num _ _ _ _ _ _ _ _
    | with_reducible exact one5_num _ _ _ _ _ _ _ _
    | with_reducible exact one6_num _ _ _ _ _ _ _ _
    | with_reducible exact one7_num _ _ _ _ _ _ _ _
    | with_reducible exact one8_num _ _ _ _ _ _ _ _
    | with_reducible exact one9_num _ _ _ _ _ _ _ _
    | with_reducible exact one10_num _ _ _ _ _ _ _ _
    | with_reducible exact one11_num _ _ _ _ _ _ _ _
    | with_reducible exact one12_num _ _ _ _ _ _ _ _
    | with_reducible exact one13_num _ _ _ _ _ _ _ _
    | with_reducible exact one14_num _ _ _ _ _ _ _ _
    | with_reducible exact one15_num _ _ _ _ _ _ _ _
    | with_reducible exact one16_num _ _ _ _ _ _ _ _
    | with_reducible exact one17_num _ _ _ _ _ _ _ _
    | with_reducible exact one18_num _ _ _ _ _ _ _ _
    | with_reducible exact one19_num _ _ _ _ _ _ _ _
    | with_reducible exact one20_num _ _ _ _ _ _ _ _
    | with_reducible exact one21_num _ _ _ _ _ _ _ _
    | with_reducible exact one22_num _ _ _ _ _ _ _ _
    | with_reducible exact one23_num _ _ _ _ _ _ _ _
    | with_reducible_and_instances exact Post.throw
    | with_reducible_and_instances refine Post.ite ?_ ?_
    | dsimp only

theorem opcode_num (p66 : Bool) (rex : Rex) (opW : Width) (op : Nat) (r : Rd) (off pc pos0 pos1 : Nat) : Post (opcode p66 rex opW op r off pc pos0 pos1) NumR := by
  unfold opcode
  dsimp only
  refine Post.ite ?_ (oneChain_num _ _ _ _ _ _ _ _)
  split
  · exact twoChain_num _ _ _ _ _ _ _ _ _ _
  · exact Post.throw

theorem afterRex_num (p66 pF3 pF0 : Bool) (rex : Rex) (opW : Width) (r : Rd) (off pc pos0 : Nat) : Post (afterRex p66 pF3 pF0 rex opW r off pc pos0) NumR := by
  unfold afterRex
  repeat' first
    | with_reducible_and_instances exact Post.throw
    | with_reducible_and_instances exact Post.throwBind
    | with_reducible_and_instances exact opcode_num _ _ _ _ _ _ _ _ _
    | with_reducible_and_instances refine Post.ite ?_ ?_
    | with_reducible_and_instances refine Post.bind NumM (modRM_num _ _ _ _) (fun _ _ ↦ ?_)
    | with_reducible_and_instances refine Post.bind (fun _ ↦ True) Post.any (fun _ _ ↦ ?_)
    | (with_reducible_and_instances refine Post.pure ?_
       num_leaf)
    | (with_reducible_and_instances refine Post.pure ?_
       split <;> (try split) <;> num_leaf)
    | dsimp only
    | split

theorem afterPrefix_num (p66 pF3 pF0 : Bool) (r : Rd) (off pc posP : Nat) : Post (afterPrefix p66 pF3 pF0 r off pc posP) NumR := by
  unfold afterPrefix
  dsimp only
  split
  case h_2 => exact Post.throw
  refine Post.ite Post.throwBind (Post.ite ?_ (Post.ite Post.throwBind (Post.ite Post.throwBind (afterRex_num _ _ _ _ _ _ _ _ _))))
  split
  · next v pos _ =>
    split
    · next x e => exact Post.pure (bmi_num _ _ _ _ _ e)
    · split
      · next x e => exact Post.pure (decodeVexAvx_num _ _ _ _ _ e)
      · exact Post.throwBind
    · exact Post.throwBind
  · exact Post.throwBind

theorem core_num (r : Rd) (off pc : Nat) : Post (decodeX64InstrCore r off pc) NumR := by
  unfold decodeX64InstrCore
  dsimp only
  refine Post.ite Post.throwBind ?_
  split
  · refine Post.pure ?_
    num_leaf
  · exact afterPrefix_num _ _ _ _ _ _ _

/-- **A decoded instruction has numbers in the operands that the search looks at.** -/
public theorem decode_num {s : ByteArray} {off pc : Nat} {x : Instr × Nat} (h : NativeRustc.Binary.X64.decodeX64Instr s off pc = .ok x) :
    ∀ a, a ∈ slotMems x.1 ∨ a ∈ dataMems x.1 → IsNum a := by
  rw [decodeX64Instr_eq] at h
  have : Post (decodeX64Instr (Rd.of s) off pc) NumR := by
    unfold decodeX64Instr ud2Ok
    refine Post.bind NumR (core_num _ _ _) fun y hy ↦ ?_
    exact Post.ite Post.throwBind (Post.pure hy)
  exact this x h

#guard_axioms decode_num

end ProverAsm.Runtime.X64.RdDec
