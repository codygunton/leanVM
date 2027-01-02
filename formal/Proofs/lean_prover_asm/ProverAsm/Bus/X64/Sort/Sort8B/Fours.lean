module

public import ProverAsm.Bus.X64.Sort.Cells.Fn
public import ProverAsm.Bus.X64.Sort.Cells.Tac
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure02
public import ProverAsm.Bus.X64.Sort.Cells.Bidi
public meta import ProverAsm.Bus.X64.Sort.Cells.Ev
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure02
import ProverAsm.Heavy

/-!
# `sort8_stable<&LeafBlock>`: the two fours

`fours_walk`: from the entry to directive 111 the two `sort4_stable` have written their results into the eight words of the scratch from `t` on.
-/

namespace ProverAsm.Bus.X64.Sort.Sort8B

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Bus.X64.Sort.Cells
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure02

public section

theorem ite_add' (c : Prop) [Decidable c] (a b x : BitVec 64) : (if c then a else b) + x = if c then a + x else b + x := by split <;> rfl
theorem xor_ite (w : Width) (c : Prop) [Decidable c] (a b x : BitVec 64) : bop .xor w (if c then a else b) x = if c then bop .xor w a x else bop .xor w b x := by split <;> rfl
theorem tr_lt {n : Nat} (h : n < 4) : uop .trunc .W32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  have : ∀ n < 4, uop .trunc .W32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by decide
  exact this n h
theorem mg_lt {n : Nat} (h : n < 4) : bop .merge .W8 (BitVec.ofNat 64 0) (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  have : ∀ n < 4, bop .merge .W8 (BitVec.ofNat 64 0) (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by decide
  exact this n h
theorem tr_02 : uop .trunc .W32 (BitVec.ofNat 64 0 + BitVec.ofNat 64 2) = BitVec.ofNat 64 2 := by decide
theorem tr_12 : uop .trunc .W32 (BitVec.ofNat 64 1 + BitVec.ofNat 64 2) = BitVec.ofNat 64 3 := by decide
theorem xr_0 : bop .xor .W32 (BitVec.ofNat 64 0) (BitVec.ofNat 64 3) = BitVec.ofNat 64 3 := by decide
theorem xr_1 : bop .xor .W32 (BitVec.ofNat 64 1) (BitVec.ofNat 64 3) = BitVec.ofNat 64 2 := by decide

/-- **The indices of `sort4_stable`**, as the code computes them. -/
theorem four_idx (K : BitVec 64 → BitVec 64) (X : Nat → BitVec 64) :
    (if (K (X 1)).toNat < (K (X 0)).toNat then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = BitVec.ofNat 64 (i0 K X) ∧ (if (K (X 1)).toNat < (K (X 0)).toNat then BitVec.ofNat 64 0 else BitVec.ofNat 64 1) = BitVec.ofNat 64 (i1 K X) ∧
    (if (K (X 3)).toNat < (K (X 2)).toNat then BitVec.ofNat 64 3 else BitVec.ofNat 64 2) = BitVec.ofNat 64 (i2 K X) ∧ (if (K (X 3)).toNat < (K (X 2)).toNat then BitVec.ofNat 64 2 else BitVec.ofNat 64 3) = BitVec.ofNat 64 (i3 K X) ∧
    (if (K (X (i2 K X))).toNat < (K (X (i0 K X))).toNat then BitVec.ofNat 64 (i0 K X) else if (K (X (i3 K X))).toNat < (K (X (i1 K X))).toNat then BitVec.ofNat 64 (i2 K X) else BitVec.ofNat 64 (i1 K X)) = BitVec.ofNat 64 (iL K X) ∧
    (if (K (X (i3 K X))).toNat < (K (X (i1 K X))).toNat then BitVec.ofNat 64 (i3 K X) else if (K (X (i2 K X))).toNat < (K (X (i0 K X))).toNat then BitVec.ofNat 64 (i1 K X) else BitVec.ofNat 64 (i2 K X)) = BitVec.ofNat 64 (iR K X) ∧
    uop .trunc .W32 (BitVec.ofNat 64 (i0 K X)) = BitVec.ofNat 64 (i0 K X) ∧ uop .trunc .W32 (BitVec.ofNat 64 (i1 K X)) = BitVec.ofNat 64 (i1 K X) ∧ uop .trunc .W32 (BitVec.ofNat 64 (i2 K X)) = BitVec.ofNat 64 (i2 K X) ∧
    uop .trunc .W32 (BitVec.ofNat 64 (i3 K X)) = BitVec.ofNat 64 (i3 K X) ∧ bop .merge .W8 (BitVec.ofNat 64 0) (BitVec.ofNat 64 (i0 K X)) = BitVec.ofNat 64 (i0 K X) ∧ bop .merge .W8 (BitVec.ofNat 64 0) (BitVec.ofNat 64 (i1 K X)) = BitVec.ofNat 64 (i1 K X) := by
  have a1 := i2_lt (K := K) (X := X)
  have a2 := i3_lt (K := K) (X := X)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, tr_lt (Nat.lt_trans i0_lt (by decide)), tr_lt (Nat.lt_trans i1_lt (by decide)), tr_lt a1.2, tr_lt a2.2, mg_lt (Nat.lt_trans i0_lt (by decide)), mg_lt (Nat.lt_trans i1_lt (by decide))⟩
  · unfold i0; split <;> rfl
  · unfold i1; split <;> rfl
  · unfold i2; split <;> rfl
  · unfold i3; split <;> rfl
  · unfold iL; split
    · rfl
    · split <;> rfl
  · unfold iR; split
    · rfl
    · split <;> rfl

@[expose] def rsA : List Rg := [{ c := 10, al := [(.reg .rsp, 72), ((.bin .sub .W64 (.reg .rsp) (.lit 8)), 64), ((.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)), 56), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)), 48), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 40), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 32), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 24), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 24)), 0)] },
  { c := 8, al := [((.reg .rdx), 0)] },
  { ro := true, al := [((.reg .rdi), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdi) (.lit 8)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 3 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 2 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdi) (.lit 24)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdi) (.lit 16)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 6 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 7 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.un .trunc .W32 (.bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 8 0 8) (.load 9 0 8)) (.lit 1) (.lit 0))) (.lit 2))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 4 0 8) (.load 5 0 8)) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 10 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 11 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.bin .xor .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 8 0 8) (.load 9 0 8)) (.lit 1) (.lit 0))) (.lit 3)) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 4 0 8) (.load 5 0 8))) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 15 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 14 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 17 0 8) (.load 16 0 8)) (.bin .xor .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 8 0 8) (.load 9 0 8)) (.lit 1) (.lit 0))) (.lit 3)) (.un .trunc .W32 (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 12 0 8) (.load 13 0 8)) (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 4 0 8) (.load 5 0 8))) (.lit 1) (.lit 0)))) (.un .trunc .W32 (.bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 8 0 8) (.load 9 0 8)) (.lit 1) (.lit 0))) (.lit 2)))))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 12 0 8) (.load 13 0 8)) (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 4 0 8) (.load 5 0 8)) (.lit 1) (.lit 0)))) (.un .trunc .W32 (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 17 0 8) (.load 16 0 8)) (.un .trunc .W32 (.bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 8 0 8) (.load 9 0 8)) (.lit 1) (.lit 0))) (.lit 2))) (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 4 0 8) (.load 5 0 8))) (.lit 1) (.lit 0))))))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 19 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 18 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdi) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdi) (.lit 40)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 23 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 22 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdi) (.lit 56)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdi) (.lit 48)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 26 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 27 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.un .trunc .W32 (.bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 28 0 8) (.load 29 0 8)) (.lit 1) (.lit 0))) (.lit 2))) (.lit 8))) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 24 0 8) (.load 25 0 8)) (.lit 1) (.lit 0))) (.lit 8))) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 30 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 31 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 24 0 8) (.load 25 0 8))) (.lit 1) (.lit 0))) (.lit 8))) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 34 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.bin .xor .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 28 0 8) (.load 29 0 8)) (.lit 1) (.lit 0))) (.lit 3)) (.lit 8))) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 36 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 37 0 8) (.load 35 0 8)) (.bin .xor .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 28 0 8) (.load 29 0 8)) (.lit 1) (.lit 0))) (.lit 3)) (.un .trunc .W32 (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 32 0 8) (.load 33 0 8)) (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 24 0 8) (.load 25 0 8))) (.lit 1) (.lit 0)))) (.un .trunc .W32 (.bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 28 0 8) (.load 29 0 8)) (.lit 1) (.lit 0))) (.lit 2)))))) (.lit 8))) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 32 0 8) (.load 33 0 8)) (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 24 0 8) (.load 25 0 8)) (.lit 1) (.lit 0)))) (.un .trunc .W32 (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 37 0 8) (.load 35 0 8)) (.un .trunc .W32 (.bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 28 0 8) (.load 29 0 8)) (.lit 1) (.lit 0))) (.lit 2))) (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 24 0 8) (.load 25 0 8))) (.lit 1) (.lit 0))))))) (.lit 8))) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 39 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 38 0 8) (.lit 32)), 0)] }]


sym_walk wA := run code jumpTargets [111] 0 (S0 rsA)

variable [Host] {k : Nat} {Z : Ctx} {A : Abs} {m d : MachineData} {lo t : Nat} {Q : MachineState → Prop}

/-- The regions of the two fours. -/
@[expose] def lsA (K : BitVec 64 → BitVec 64) (X X' : Nat → BitVec 64) (lo t : Nat) : List Loc :=
  [.f 0, .b t, .v (lo + 0), .v (lo + 1), .k (X 1), .k (X 0), .v (lo + 3), .v (lo + 2), .k (X 3), .k (X 2), .v (lo + i2 K X), .v (lo + i0 K X), .k (X (i2 K X)), .k (X (i0 K X)), .v (lo + i3 K X), .v (lo + i1 K X), .k (X (i1 K X)), .k (X (i3 K X)),
    .v (lo + iR K X), .v (lo + iL K X), .k (X (iL K X)), .k (X (iR K X)),
    .v (lo + 4 + 0), .v (lo + 4 + 1), .k (X' 1), .k (X' 0), .v (lo + 4 + 3), .v (lo + 4 + 2), .k (X' 3), .k (X' 2), .v (lo + 4 + i2 K X'), .v (lo + 4 + i0 K X'), .k (X' (i2 K X')), .k (X' (i0 K X')), .v (lo + 4 + i1 K X'), .k (X' (i1 K X')), .v (lo + 4 + i3 K X'), .k (X' (i3 K X')),
    .v (lo + 4 + iR K X'), .v (lo + 4 + iL K X'), .k (X' (iL K X')), .k (X' (iR K X'))]

/-- **After the two fours** (directive 111), from the entry state `A`. -/
structure Fours (A C : Abs) (lo t : Nat) : Prop where
  l0 : C.M (.b (t + 0)) = four (fun p ↦ A.M (.k p)) (fun i ↦ A.M (.v (lo + i))) 0
  l1 : C.M (.b (t + 1)) = four (fun p ↦ A.M (.k p)) (fun i ↦ A.M (.v (lo + i))) 1
  l2 : C.M (.b (t + 2)) = four (fun p ↦ A.M (.k p)) (fun i ↦ A.M (.v (lo + i))) 2
  l3 : C.M (.b (t + 3)) = four (fun p ↦ A.M (.k p)) (fun i ↦ A.M (.v (lo + i))) 3
  r0 : C.M (.b (t + 4)) = four (fun p ↦ A.M (.k p)) (fun i ↦ A.M (.v (lo + 4 + i))) 0
  r1 : C.M (.b (t + 5)) = four (fun p ↦ A.M (.k p)) (fun i ↦ A.M (.v (lo + 4 + i))) 1
  r2 : C.M (.b (t + 6)) = four (fun p ↦ A.M (.k p)) (fun i ↦ A.M (.v (lo + 4 + i))) 2
  r3 : C.M (.b (t + 7)) = four (fun p ↦ A.M (.k p)) (fun i ↦ A.M (.v (lo + 4 + i))) 3
  others : ∀ l, (∀ j < 8, l ≠ .b (t + j)) → (∀ o < 72, l ≠ .f o) → C.M l = A.M l
  dst : C.M (.f 8) = A.r .rsi
  saved : C.M (.f 64) = A.r .rbp ∧ C.M (.f 56) = A.r .r15 ∧ C.M (.f 48) = A.r .r14 ∧ C.M (.f 40) = A.r .r13 ∧ C.M (.f 32) = A.r .r12 ∧ C.M (.f 24) = A.r .rbx
  rsp : C.r .rsp = A.r .rsp - 72#64
  rdx : C.r .rdx = A.r .rdx
  rax : C.r .rax = C.M (.b (t + 0))
  rsi : C.r .rsi = C.M (.b (t + 3))
  r9 : C.r .r9 = C.M (.b (t + 4))
  rcx : C.r .rcx = C.M (.b (t + 7))

theorem fours_walk (hp : Placed code k) (hY : Z.Ok) (hF : Z.F = 80) (h2 : Z.h2 = 0) (hq : Z.q = 80) (hv : lo + 8 ≤ Z.N) (ht : t + 8 ≤ Z.NB) (hP : ∀ i < 8, A.M (.v (lo + i)) ∈ Z.P) (hsp : A.r .rsp = Z.fb + 72#64)
    (hdi : A.r .rdi = Z.v + BitVec.ofNat 64 (8 * lo)) (hdx : A.r .rdx = Z.b + BitVec.ofNat 64 (8 * t)) {st : MachineState} (hR : Rel Z A m st.data) (hpc : st.pc = Host.addrOf (k + 0)) 
    (cont : ∀ C st', Rel Z C m st'.data → st'.pc = Host.addrOf (k + 111) → Fours A C lo t → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hvs := hY.vs
  have hbs := hY.bs
  have a0 := i0_lt (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.v (lo + i)))
  have a1 := i1_lt (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.v (lo + i)))
  have a2 := i2_lt (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.v (lo + i)))
  have a3 := i3_lt (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.v (lo + i)))
  have a4 := iL_lt (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.v (lo + i)))
  have a5 := iR_lt (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.v (lo + i)))
  have b0 := i0_lt (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.v (lo + 4 + i)))
  have b1 := i1_lt (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.v (lo + 4 + i)))
  have b2 := i2_lt (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.v (lo + 4 + i)))
  have b3 := i3_lt (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.v (lo + 4 + i)))
  have b4 := iL_lt (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.v (lo + 4 + i)))
  have b5 := iR_lt (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.v (lo + 4 + i)))
  have hP' : ∀ i < 4, A.M (.v (lo + 4 + i)) ∈ Z.P := fun i hi ↦ by rw [Nat.add_assoc]; exact hP _ (by omega)
  have hP0 : ∀ i < 4, A.M (.v (lo + i)) ∈ Z.P := fun i hi ↦ hP _ (by omega)
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u0, ua, ub⟩ := four_idx (fun p ↦ A.M (.k p)) fun i ↦ A.M (.v (lo + i))
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w0, wa, wb⟩ := four_idx (fun p ↦ A.M (.k p)) fun i ↦ A.M (.v (lo + 4 + i))
  simp only [Nat.add_zero] at u1 u2 w1 w2
  refine go (ri := 0) (A := A.ret (k + 0)) (ls := lsA (fun p ↦ A.M (.k p)) (fun i ↦ A.M (.v (lo + i))) (fun i ↦ A.M (.v (lo + 4 + i))) lo t) hp wA (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
  · simp only [rsA, lsA, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and, or_true, true_or, Nat.lt_add_one, hF, h2, hq]
    refine ⟨by omega, ?_⟩
    and_intros
    all_goals first | omega | exact hP0 _ (by omega) | exact hP' _ (by omega)
  · simp [rsA, lsA, ApAll, ApOne, Loc.Apart]
  · simp only [rsA, lsA, AlAll, AlOne, and_true]
    with_reducible and_intros
    all_goals cells [Abs.ret, ite_add', xor_ite, tr_02, tr_12, xr_0, xr_1, oi_zero, Ctx.addr, hsp, hdi, hdx, u1, u2, u3, u4, u5, u6, u7, u8, u9, u0, ua, ub, w1, w2, w3, w4, w5, w6, w7, w8, w9, w0, wa, wb]
    all_goals (first | with_reducible rfl | (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega))
  · refine ⟨fun st' hR2 _ hs2 ↦ ?_, trivial⟩
    generalize hB : next _ _ _ = B at hR2
    refine cont B st' hR2 hs2 ?_
    have nl : ∀ n, n ≠ 0 → t ≠ t + n := fun n h e ↦ h (by omega)
    constructor
    case others =>
      intro l h1 h2
      have h0 : l ≠ .b t := h1 0 (by decide)
      rw [← hB]; states
      cells [Abs.ret, lsA, Nat.reduceMul, h0, h1, h2, Nat.reduceLT]
    case saved => rw [← hB]; states; cells [Abs.ret, lsA, Nat.reduceMul, Nat.reduceEqDiff, and_self]
    case rsp => rw [← hB]; states; cells [Abs.ret, lsA]; adr
    all_goals rw [← hB]; states; cells [Abs.ret, lsA, Nat.add_left_cancel_iff, Nat.reduceEqDiff, nl, ne_eq, not_false_eq_true]
    all_goals try rfl

end

end ProverAsm.Bus.X64.Sort.Sort8B
