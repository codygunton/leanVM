module

public import ProverAsm.Bus.X64.Sort.DriftB.Walks
public import ProverAsm.Bus.X64.Sort.SmallB.Fn
import ProverAsm.Heavy

/-!
# `drift::sort<&LeafBlock>`: what holds at its cuts

`VIn`: the slice's words from `lo`, `n` of them, are a stable list, a permutation of the first ones, all else of the slice as at first. `RunsF`: the runs on the stack. `DB`: the frame's words that do not change, and the slice.
Each run but the lowest, which is empty, has at least 11 words: so at most 24 are on the stack, and the array's 66 places are enough whatever the depths are.
-/

namespace ProverAsm.Bus.X64.Sort.DriftB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Bus.X64.Sort.Cells ProverAsm.Bus.X64.Sort.SmallB

@[expose] public section

/-- **The slice's part** that the sort works on. -/
structure VIn (N : Nat) (K : BitVec 64 → BitVec 64) (A0 A : Abs) (lo n : Nat) : Prop where
  stb : Stb K (seg A.M .v lo n)
  perm : (seg A.M .v lo n).Perm (seg A0.M .v lo n)
  out : ∀ i < N, i < lo ∨ lo + n ≤ i → A.M (.v i) = A0.M (.v i)

/-- A run of `w / 2` words from `p`: sorted if `w` is odd, and sorted in any case in the eager mode. -/
def RunOk (K : BitVec 64 → BitVec 64) (E : Bool) (A : Abs) (p w : Nat) : Prop := (w % 2 = 1 → Srt K (seg A.M .v p (w / 2))) ∧ (E = true → w % 2 = 1)

/-- **The stack of `s` runs**, the last one ending at word `q` of the part from `lo`. -/
def RunsF (K : BitVec 64 → BitVec 64) (E : Bool) (A : Abs) (lo : Nat) : Nat → Nat → Prop
  | 0, q => q = 0
  | s + 1, q => ∃ w, A.M (.f (208 + 8 * s)) = BitVec.ofNat 64 w ∧ w / 2 ≤ q ∧ (s = 0 ∧ w / 2 = 0 ∨ 1 ≤ s ∧ 11 ≤ w / 2) ∧ RunOk K E A (lo + (q - w / 2)) w ∧ RunsF K E A lo s (q - w / 2)

/-- The cells that no step of the two loops changes. -/
def Fx : Loc → Bool
  | .g => true | .k _ => true | .f4 _ => true | .a => true | .v _ => false | .b _ => false | .f1 _ => false
  | .f o => o == 16 || o == 24 || o == 32 || o == 40 || o == 56 || o == 96 || o == 104 || o == 112 || decide (736 ≤ o)

/-- **What holds all along** after the entry. -/
structure DB [Kraken.Labels] (Z : Ctx) (K : BitVec 64 → BitVec 64) (A0 A : Abs) (lo n g : Nat) : Prop extends VIn Z.N K A0 A lo n where
  rsp : A.r .rsp = Z.fb + 8#64
  hg : A.M .g = (Kraken.label! "memcpy").toBitVec
  k : ∀ p ∈ Z.P, A.M (.k p) = K p
  f16 : A.M (.f 16) = BitVec.ofNat 64 g
  f24 : A.M (.f 24) = Z.v + BitVec.ofNat 64 (8 * lo)
  f32 : A.M (.f 32) = BitVec.ofNat 64 Z.NB
  f40 : A.M (.f 40) = BitVec.ofNat 64 n
  f56 : A.M (.f 56) = Z.b
  f96 : A.M (.f 96) = Z.v + BitVec.ofNat 64 (8 * lo) - 32#64
  f104 : A.M (.f 104) = Z.v + BitVec.ofNat 64 (8 * lo) + 32#64
  f112 : A.M (.f 112) = Z.v + BitVec.ofNat 64 (8 * lo) - 8#64
  sv : ∀ o, 736 ≤ o → o ≤ 784 → o % 8 = 0 → A.M (.f o) = A0.M (.f o)
  fl : A.M (.f4 76) = A0.M (.f4 76)

/-- The next run, of `w / 2` words from word `q` of the part. -/
def NxOk (K : BitVec 64 → BitVec 64) (E : Bool) (A : Abs) (lo n q w : Nat) : Prop := RunOk K E A (lo + q) w ∧ 1 ≤ w / 2 ∧ q + w / 2 ≤ n ∧ (11 ≤ w / 2 ∨ q + w / 2 = n)

/-- The run before word `q` and the stack below it. -/
structure Cur (K : BitVec 64 → BitVec 64) (E : Bool) (A : Abs) (lo n s q c : Nat) : Prop where
  run : RunOk K E A (lo + (q - c / 2)) c
  le : c / 2 ≤ q
  ge : s = 0 ∧ c / 2 = 0 ∨ 1 ≤ s ∧ (11 ≤ c / 2 ∨ 1 ≤ c / 2 ∧ q = n)
  st : RunsF K E A lo s (q - c / 2)

end

public section

variable {N : Nat} {K : BitVec 64 → BitVec 64} {E : Bool} {A0 A B : Abs} {lo n s q c p l : Nat}

/-- **A part sorted in place**: the words from `p`, `l` of them, come in another order. -/
theorem VIn.step (h : VIn N K A0 A lo n) (h1 : lo ≤ p) (h2 : p + l ≤ lo + n) (hN : lo + n ≤ N) (hs : Stb K (seg B.M .v p l)) (hp : (seg B.M .v p l).Perm (seg A.M .v p l)) (ho : ∀ i < N, i < p ∨ p + l ≤ i → B.M (.v i) = A.M (.v i)) : VIn N K A0 B lo n := by
  have sp : ∀ M : Loc → BitVec 64, seg M .v lo n = seg M .v lo (p - lo) ++ (seg M .v p l ++ seg M .v (p + l) (lo + n - (p + l))) := fun M ↦ by
    conv => lhs; rw [show n = (p - lo) + (l + (lo + n - (p + l))) by omega, seg_add, seg_add]
    rw [show lo + (p - lo) = p by omega]
  have e1 : seg B.M .v lo (p - lo) = seg A.M .v lo (p - lo) := seg_congr fun i hi ↦ ho _ (by omega) (by omega)
  have e2 : seg B.M .v (p + l) (lo + n - (p + l)) = seg A.M .v (p + l) (lo + n - (p + l)) := seg_congr fun i hi ↦ ho _ (by omega) (by omega)
  have hA := h.stb
  rw [sp A.M] at hA
  have hpp : (seg B.M .v lo n).Perm (seg A.M .v lo n) := by
    rw [sp A.M, sp B.M, e1, e2]; exact List.Perm.append_left _ (hp.append_right _)
  obtain ⟨a1, a2, -⟩ := List.pairwise_append.mp hA
  obtain ⟨-, a3, -⟩ := List.pairwise_append.mp a2
  refine ⟨?_, hpp.trans h.perm, fun i hi hw ↦ (ho i hi (by omega)).trans (h.out i hi hw)⟩
  rw [sp B.M, e1, e2]
  exact stb_append hA (List.Perm.refl _) (hp.append_right _) a1 (stb_append a2 hp (List.Perm.refl _) hs a3)

theorem VIn.same (h : VIn N K A0 A lo n) (hN : lo + n ≤ N) (ho : ∀ i < N, B.M (.v i) = A.M (.v i)) : VIn N K A0 B lo n := by
  have e : seg B.M .v lo n = seg A.M .v lo n := seg_congr fun i hi ↦ ho _ (by omega)
  exact ⟨by rw [e]; exact h.stb, by rw [e]; exact h.perm, fun i hi hw ↦ (ho i hi).trans (h.out i hi hw)⟩

theorem VIn.sub (h : VIn N K A0 A lo n) (p l : Nat) (h2 : p + l ≤ n) : Stb K (seg A.M .v (lo + p) l) := stb_seg h.stb p l h2

theorem RunOk.congr {w : Nat} (h : RunOk K E A p w) (ho : ∀ i, p ≤ i → i < p + w / 2 → B.M (.v i) = A.M (.v i)) : RunOk K E B p w :=
  ⟨fun hw ↦ by rw [seg_congr (M := A.M) fun i hi ↦ ho _ (by omega) (by omega)]; exact h.1 hw, h.2⟩

theorem RunsF.congr : ∀ {s q : Nat}, RunsF K E A lo s q → (∀ i < s, B.M (.f (208 + 8 * i)) = A.M (.f (208 + 8 * i))) → (∀ i, lo ≤ i → i < lo + q → B.M (.v i) = A.M (.v i)) → RunsF K E B lo s q
  | 0, _, h, _, _ => h
  | s + 1, q, ⟨w, h1, h2, h3, h4, h5⟩, hf, hv =>
    ⟨w, (hf s (Nat.lt_succ_self s)).trans h1, h2, h3, h4.congr fun i h6 h7 ↦ hv i (by omega) (by omega), h5.congr (fun i hi ↦ hf i (by omega)) fun i h6 h7 ↦ hv i h6 (by omega)⟩

/-- Every run but the lowest has 11 words. -/
theorem RunsF.le : ∀ {s q : Nat}, RunsF K E A lo s q → 11 * (s - 1) ≤ q
  | 0, _, _ => by omega
  | s + 1, q, ⟨w, _, h2, h3, _, h5⟩ => by have := h5.le; omega

/-- A run goes on the stack. -/
theorem RunsF.push {w : Nat} (h : RunsF K E A lo s (q - w / 2)) (h2 : w / 2 ≤ q) (h3 : s = 0 ∧ w / 2 = 0 ∨ 1 ≤ s ∧ 11 ≤ w / 2) (h4 : RunOk K E A (lo + (q - w / 2)) w) (hB : B.M (.f (208 + 8 * s)) = BitVec.ofNat 64 w) (hf : ∀ i < s, B.M (.f (208 + 8 * i)) = A.M (.f (208 + 8 * i)))
    (hv : ∀ i, lo ≤ i → i < lo + q → B.M (.v i) = A.M (.v i)) : RunsF K E B lo (s + 1) q :=
  ⟨w, hB, h2, h3, h4.congr fun i h6 h7 ↦ hv i (by omega) (by omega), h.congr hf fun i h6 h7 ↦ hv i h6 (by omega)⟩

section
variable [Kraken.Labels] {Z : Ctx} {g : Nat}

/-- **The fixed part goes on.** -/
theorem DB.step (h : DB Z K A0 A lo n g) (hf : ∀ l, Fx l = true → (∀ o, l = .f o → o ≤ 784 ∧ o % 8 = 0) → (∀ o, l = .f4 o → o = 76) → Z.OkR l 1 → B.M l = A.M l) (hF : DFrame Z) (hr : B.r .rsp = Z.fb + 8#64) (hv : VIn Z.N K A0 B lo n) : DB Z K A0 B lo n g := by
  have w : ∀ o, Fx (.f o) = true → o ≤ 784 → o % 8 = 0 → B.M (.f o) = A.M (.f o) := fun o h1 h2 h3 ↦ hf _ h1 (fun o' e ↦ by cases e; exact ⟨h2, h3⟩) (fun o' e ↦ by cases e) (by
    simp only [Ctx.OkR, hF.F, hF.h1, hF.h2, hF.q]
    simp only [Fx, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    omega)
  exact ⟨hv, hr, (hf .g rfl (by simp) (by simp) rfl).trans h.hg, fun p hp ↦ (hf (.k p) rfl (by simp) (by simp) ⟨rfl, hp⟩).trans (h.k p hp), (w 16 rfl (by decide) rfl).trans h.f16, (w 24 rfl (by decide) rfl).trans h.f24, (w 32 rfl (by decide) rfl).trans h.f32, (w 40 rfl (by decide) rfl).trans h.f40, (w 56 rfl (by decide) rfl).trans h.f56, (w 96 rfl (by decide) rfl).trans h.f96,
    (w 104 rfl (by decide) rfl).trans h.f104, (w 112 rfl (by decide) rfl).trans h.f112, fun o h1 h2 h3 ↦ (w _ (by simp only [Fx, Bool.or_eq_true, decide_eq_true_eq]; exact .inr h1) h2 h3).trans (h.sv o h1 h2 h3),
    (hf (.f4 76) rfl (by simp) (by simp) ⟨rfl, hF.q.symm, by rw [hF.q, hF.F]; decide, .inl (by rw [hF.q, hF.h1]; decide)⟩).trans h.fl⟩

end

end

end ProverAsm.Bus.X64.Sort.DriftB
