module

public import ProverAsm.Layout.FillJob.Keccak.RowFirst
public import ProverAsm.Layout.FillJob.Keccak.RowClmul
public import ProverAsm.Layout.FillJob.Keccak.RowWalksHead

/-!
# `KECCAK`'s rows: the steps of the lookups of `pc`, `fp` and the ten offsets

`head_step`: from lookup `i`'s word, `i < 11`, to a panic or a cut of lookup `i + 1`. `head_mul`: `clmul`'s call in
lookup `i`, `i < 12`.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Contract.Layout.FillJobKeccak (code)

/-- The table at lookup `i`'s cut at `ph`. -/
@[expose] public def phT (i : Nat) (ph : Ph) : List (Nat × Val) := if ph = .G then headG i else headT i

public section
variable [Host] {k : Nat} {J : Job}

omit [Host] in
/-- The checks of lookup `i`'s walks to lookup `i + 1`. -/
theorem head_chk {i : Nat} (hi : i < 11) :
    HeadChk (hG i) i .G ∧ HeadChk (hM i) i .M ∧ HeadChk (hZ i) i .Z := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hd_G0, hd_M0, hd_Z0⟩
  · exact ⟨hd_G1, hd_M1, hd_Z1⟩
  · exact ⟨hd_G2, hd_M2, hd_Z2⟩
  · exact ⟨hd_G3, hd_M3, hd_Z3⟩
  · exact ⟨hd_G4, hd_M4, hd_Z4⟩
  · exact ⟨hd_G5, hd_M5, hd_Z5⟩
  · exact ⟨hd_G6, hd_M6, hd_Z6⟩
  · exact ⟨hd_G7, hd_M7, hd_Z7⟩
  · exact ⟨hd_G8, hd_M8, hd_Z8⟩
  · exact ⟨hd_G9, hd_M9, hd_Z9⟩
  · exact ⟨hd_G10, hd_M10, hd_Z10⟩

omit [Host] in
/-- The checks of lookup `i`'s call of `clmul`. -/
theorem head_cm {i : Nat} (hi : i < 12) : CmChk (hT i) (hM i) (headT i) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [hd_T0, hd_T1, hd_T2, hd_T3, hd_T4, hd_T5, hd_T6, hd_T7, hd_T8, hd_T9, hd_T10, hd_T11]

omit [Host] in
/-- The word's region at the cuts of a load. -/
theorem head_25 : ∀ i < 12, (hG i).rs[25]? = some (28, 8) ∧ (hZ i).rs[25]? = some (28, 8) := by decide +kernel

/-- **From lookup `i`'s word to lookup `i + 1`**, or a panic. -/
theorem head_step (hp : Placed code k) (hJ : Start J) {A : Cut2} {i : Nat} {ph : Ph}
    (h25 : ph = .M ∨ ((ph = .G ∨ ph = .Z) ∧ A.rs[25]? = some (28, 8))) (h : HeadChk A i ph) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A (LkAt J i (phT i ph) noF ph) g st) :
    Eventually (J.tr shape) (fun st' => AtStop st' ∨ ∃ g', g' 50 = g 50 ∧ AtNx J k (hN (i + 1)) noF g' st') st := by
  obtain ⟨lv, hw, hchk⟩ := h
  have hcA : RCut A := by
    simp only [lkChk, Bool.and_eq_true] at hchk
    exact hchk.1.1.1.1.1.1.1.1.1.1
  exact look_step hJ (fun d hd => row_stop hp d hd) hA (h25.imp_right fun h => .inr (.inr h)) (rx := []) hchk
    (fun _ _ _ _ h => absurd h List.not_mem_nil) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    fun hret _ cont => walkK hp hJ hcA.k hA hw hret cont

/-- **`clmul`'s call in lookup `i`.** -/
theorem head_mul {Sc : Nat} (hcl : J.Clmul shape Sc) (hSc : Sc + 8 ≤ J.S) (hp : Placed code k) (hJ : Start J) {i : Nat}
    (hi : i < 12) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 (hT i) (LkAt J i (headT i) noF .T) g st) :
    Eventually (J.tr shape) (fun st' => ∃ g', g' 50 = g 50 ∧
      At2 k J.m0 8 J.Out H0 (hM i) (LkAt J i (headT i) noF .M) g' st') st := by
  obtain ⟨lv, hw, hchk⟩ := head_cm hi
  have hcA : RCut (hT i) := by
    unfold cmChk at hchk
    split at hchk
    · simp only [Bool.and_eq_true] at hchk
      exact hchk.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    · cases hchk
  exact clmul_step hcl hSc hJ hA hchk fun hret _ cont => walkK hp hJ hcA.k hA hw hret cont

end

end ProverAsm.Layout.FillJob.Keccak
