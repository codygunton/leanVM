module

public import ProverAsm.Bus.X64.Sort.Cells.Fn
public import ProverAsm.Bus.X64.Sort.Cells.Adi
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure02
public import ProverAsm.Bus.X64.Sort.Cells.Bidi
public meta import ProverAsm.Bus.X64.Sort.Cells.Ev
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure02
import ProverAsm.Heavy

/-!
# `sort8_stable<&LeafBlock>`: the merge from both ends

`ends_walk`: from directive 111 to the return the two fours in the scratch from `t` on are merged into the destination from `d` on, four words from the front and four from the back. The two ends meet, so the code does not come to the panic.
-/

namespace ProverAsm.Bus.X64.Sort.Sort8B

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Bus.X64.Sort.Cells
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure02

public section

@[expose] def rsB : List Rg := [{ c := 10, al := [(.reg .rsp, 0), ((.bin .add .W64 (.lit 24) (.reg .rsp)), 24), ((.bin .add .W64 (.bin .add .W64 (.lit 24) (.reg .rsp)) (.lit 8)), 32), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 24) (.reg .rsp)) (.lit 8)) (.lit 8)), 40), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 24) (.reg .rsp)) (.lit 8)) (.lit 8)) (.lit 8)), 48), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 24) (.reg .rsp)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 56), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 24) (.reg .rsp)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 64), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 24) (.reg .rsp)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 72)] },
  { c := 8, al := [((.load 0 8 8), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .r9) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rax) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rcx) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rsi) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 2 0 8) (.load 3 0 8)) (.lit 1) (.lit 0))) (.lit 8))) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 2 0 8) (.load 3 0 8))) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 6 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 7 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .add .W64 (.lit 18446744073709551615) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 4 0 8) (.load 5 0 8)) (.lit 1) (.lit 0))) (.lit 8))) (.lit 56)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .sub .W64 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 4 0 8) (.load 5 0 8)) (.lit 1) (.lit 0))) (.lit 8))) (.lit 24)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 10 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 11 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 2 0 8) (.load 3 0 8)) (.lit 1) (.lit 0))) (.lit 8))) (.lit 32)) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 8 0 8) (.load 9 0 8)) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 2 0 8) (.load 3 0 8))) (.lit 1) (.lit 0))) (.lit 8))) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 8 0 8) (.load 9 0 8))) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 14 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 15 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .add .W64 (.lit 18446744073709551615) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 4 0 8) (.load 5 0 8)) (.lit 1) (.lit 0))) (.lit 8))) (.lit 56)) (.bin .mul .W64 (.bin .add .W64 (.lit 18446744073709551615) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 12 0 8) (.load 13 0 8)) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .sub .W64 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 4 0 8) (.load 5 0 8)) (.lit 1) (.lit 0))) (.lit 8))) (.lit 24)) (.bin .mul .W64 (.bin .sub .W64 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 12 0 8) (.load 13 0 8)) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 18 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 19 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 2 0 8) (.load 3 0 8)) (.lit 1) (.lit 0))) (.lit 8))) (.lit 32)) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 8 0 8) (.load 9 0 8)) (.lit 1) (.lit 0))) (.lit 8))) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 16 0 8) (.load 17 0 8)) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 2 0 8) (.load 3 0 8))) (.lit 1) (.lit 0))) (.lit 8))) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 8 0 8) (.load 9 0 8))) (.lit 1) (.lit 0))) (.lit 8))) (.bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 16 0 8) (.load 17 0 8))) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 22 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 23 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .add .W64 (.lit 18446744073709551615) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 4 0 8) (.load 5 0 8)) (.lit 1) (.lit 0))) (.lit 8))) (.lit 56)) (.bin .mul .W64 (.bin .add .W64 (.lit 18446744073709551615) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 12 0 8) (.load 13 0 8)) (.lit 1) (.lit 0))) (.lit 8))) (.bin .mul .W64 (.bin .add .W64 (.lit 18446744073709551615) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 20 0 8) (.load 21 0 8)) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .sub .W64 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 4 0 8) (.load 5 0 8)) (.lit 1) (.lit 0))) (.lit 8))) (.lit 24)) (.bin .mul .W64 (.bin .sub .W64 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 12 0 8) (.load 13 0 8)) (.lit 1) (.lit 0))) (.lit 8))) (.bin .mul .W64 (.bin .sub .W64 (.lit 0) (.ite (.cmp NativeRustcX64.CmpOp.ult .W64 (.load 20 0 8) (.load 21 0 8)) (.lit 1) (.lit 0))) (.lit 8))), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 26 0 8) (.lit 32)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.load 27 0 8) (.lit 32)), 0)] }]

sym_walk wB := run code jumpTargets [] 111 (S0 rsB)

/-- The regions of the merge: `c i` words of the right four are taken from the front after `i` steps, `q i` from the back. -/
@[expose] def lsB (T : Nat → BitVec 64) (c q : Nat → Nat) (d t : Nat) : List Loc :=
  [.f 0, .b d, .k (T 4), .k (T 0), .k (T 7), .k (T 3),
    .b (t + (4 + c 1)), .b (t + (1 - c 1)), .k (T (4 + c 1)), .k (T (1 - c 1)), .b (t + (4 + (3 - q 1))), .b (t + (3 - (1 - q 1))), .k (T (4 + (3 - q 1))), .k (T (3 - (1 - q 1))),
    .b (t + (4 + c 2)), .b (t + (2 - c 2)), .k (T (4 + c 2)), .k (T (2 - c 2)), .b (t + (4 + (3 - q 2))), .b (t + (3 - (2 - q 2))), .k (T (4 + (3 - q 2))), .k (T (3 - (2 - q 2))),
    .b (t + (4 + c 3)), .b (t + (3 - c 3)), .k (T (4 + c 3)), .k (T (3 - c 3)), .b (t + (4 + (3 - q 3))), .b (t + (3 - (3 - q 3))), .k (T (4 + (3 - q 3))), .k (T (3 - (3 - q 3)))]

/-- **At the return**, from the state `A` at directive 111: word `i` of the merge at place `d + i`. -/
structure Ends (Z : Ctx) (K : BitVec 64 → BitVec 64) (T : Nat → BitVec 64) (A D : Abs) (d : Nat) : Prop where
  front : ∀ i < 4, D.M (.b (d + i)) = if KL K T (4 + frR K T 4 i) (i - frR K T 4 i) then T (4 + frR K T 4 i) else T (i - frR K T 4 i)
  back : ∀ i < 4, D.M (.b (d + (7 - i))) = if KL K T (4 + (3 - bkR K T 4 4 i)) (3 - (i - bkR K T 4 4 i)) then T (3 - (i - bkR K T 4 4 i)) else T (4 + (3 - bkR K T 4 4 i))
  others : ∀ l, (∀ j < 8, l ≠ .b (d + j)) → l ≠ .f 16 → D.M l = A.M l
  rsp : D.r .rsp = Z.fb + 80#64
  saved : D.r .rbp = A.M (.f 64) ∧ D.r .r15 = A.M (.f 56) ∧ D.r .r14 = A.M (.f 48) ∧ D.r .r13 = A.M (.f 40) ∧ D.r .r12 = A.M (.f 32) ∧ D.r .rbx = A.M (.f 24)

variable [Host] {k : Nat} {Z : Ctx} {A : Abs} {m : MachineData} {d t : Nat} {Q : MachineState → Prop}

set_option maxHeartbeats 2000000 in
theorem ends_walk (hp : Placed code k) (hY : Z.Ok) (hF : Z.F = 80) (h2 : Z.h2 = 0) (hq : Z.q = 80) (hd : d + 8 ≤ Z.NB) (ht : t + 8 ≤ Z.NB) (hdt : d + 8 ≤ t ∨ t + 8 ≤ d) (hP : ∀ i < 8, A.M (.b (t + i)) ∈ Z.P)
    (hm : frR (fun p ↦ A.M (.k p)) (fun i ↦ A.M (.b (t + i))) 4 4 + bkR (fun p ↦ A.M (.k p)) (fun i ↦ A.M (.b (t + i))) 4 4 4 = 4)
    (hsp : A.r .rsp = Z.fb) (hdx : A.r .rdx = Z.b + BitVec.ofNat 64 (8 * t)) (h8 : A.M (.f 8) = Z.b + BitVec.ofNat 64 (8 * d)) (hax : A.r .rax = A.M (.b (t + 0))) (hsi : A.r .rsi = A.M (.b (t + 3))) (h9 : A.r .r9 = A.M (.b (t + 4))) (hcx : A.r .rcx = A.M (.b (t + 7)))
    {st : MachineState} (hR : Rel Z A m st.data) (hpc : st.pc = Host.addrOf (k + 111))
    (cont : ∀ D st', Rel Z D m st'.data → st'.pc = Int64.ofBitVec (A.M (.f 72)) → Ends Z (fun p ↦ A.M (.k p)) (fun i ↦ A.M (.b (t + i))) A D d → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hvs := hY.vs
  have hbs := hY.bs
  have f0 := frR_flag (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.b (t + i))) 4 0
  have f1 := frR_flag (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.b (t + i))) 4 1
  have f2 := frR_flag (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.b (t + i))) 4 2
  have f3 := frR_flag (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.b (t + i))) 4 3
  have b0 := bkR_flag (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.b (t + i))) 4 4 0
  have b1 := bkR_flag (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.b (t + i))) 4 4 1
  have b2 := bkR_flag (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.b (t + i))) 4 4 2
  have b3 := bkR_flag (K := fun p ↦ A.M (.k p)) (X := fun i ↦ A.M (.b (t + i))) 4 4 3
  have fz : frR (fun p ↦ A.M (.k p)) (fun i ↦ A.M (.b (t + i))) 4 0 = 0 := rfl
  have bz : bkR (fun p ↦ A.M (.k p)) (fun i ↦ A.M (.b (t + i))) 4 4 0 = 0 := rfl
  generalize hc : frR (fun p ↦ A.M (.k p)) (fun i ↦ A.M (.b (t + i))) 4 = c at *
  generalize hq' : bkR (fun p ↦ A.M (.k p)) (fun i ↦ A.M (.b (t + i))) 4 4 = q at *
  simp only [fz, bz, Nat.reduceAdd, Nat.reduceSub, Nat.sub_zero, Nat.add_zero] at f0 f1 f2 f3 b0 b1 b2 b3
  obtain ⟨g0, g0', g0a, g0b⟩ := f0
  obtain ⟨g1, g1', g1a, g1b⟩ := f1
  obtain ⟨g2, g2', g2a, g2b⟩ := f2
  obtain ⟨g3, g3', g3a, g3b⟩ := f3
  obtain ⟨r0, r0', r0a, r0b⟩ := b0
  obtain ⟨r1, r1', r1a, r1b⟩ := b1
  obtain ⟨r2, r2', r2a, r2b⟩ := b2
  obtain ⟨r3, r3', r3a, r3b⟩ := b3
  have m1 := mg_lt (n := c 1) (by omega)
  have m2 := mg_lt (n := c 2 - c 1) (by omega)
  have m3 := mg_lt (n := c 3 - c 2) (by omega)
  have m4 := mg_lt (n := c 4 - c 3) (by omega)
  have n1 := mg_lt (n := 1 - c 1) (by omega)
  have n2 := mg_lt (n := 1 - (c 2 - c 1)) (by omega)
  have n3 := mg_lt (n := 1 - (c 3 - c 2)) (by omega)
  have n4 := mg_lt (n := 1 - (c 4 - c 3)) (by omega)
  have eR : Z.b + BitVec.ofNat 64 (8 * t) + BitVec.ofNat 64 (c 1) * 8#64 + 32#64 + BitVec.ofNat 64 (c 2 - c 1) * 8#64 + BitVec.ofNat 64 (c 3 - c 2) * 8#64 + BitVec.ofNat 64 (c 4 - c 3) * 8#64 =
      8#64 + (Z.b + BitVec.ofNat 64 (8 * t) + (BitVec.ofNat 64 (1 - q 1) - 1#64) * 8#64 + 56#64 + (BitVec.ofNat 64 (1 - (q 2 - q 1)) - 1#64) * 8#64 + (BitVec.ofNat 64 (1 - (q 3 - q 2)) - 1#64) * 8#64 + (BitVec.ofNat 64 (1 - (q 4 - q 3)) - 1#64) * 8#64) := by rw [BitVec.add_comm 8#64]; adi
  have eL : Z.b + BitVec.ofNat 64 (8 * t) + BitVec.ofNat 64 (1 - c 1) * 8#64 + BitVec.ofNat 64 (1 - (c 2 - c 1)) * 8#64 + BitVec.ofNat 64 (1 - (c 3 - c 2)) * 8#64 + BitVec.ofNat 64 (1 - (c 4 - c 3)) * 8#64 =
      Z.b + BitVec.ofNat 64 (8 * t) + (0#64 - BitVec.ofNat 64 (1 - q 1)) * 8#64 + 24#64 + (0#64 - BitVec.ofNat 64 (1 - (q 2 - q 1))) * 8#64 + (0#64 - BitVec.ofNat 64 (1 - (q 3 - q 2))) * 8#64 + (0#64 - BitVec.ofNat 64 (1 - (q 4 - q 3))) * 8#64 + 8#64 := by adi
  refine go (ri := 0) (A := A.ret (k + 0)) (ls := lsB (fun i ↦ A.M (.b (t + i))) c q d t) hp wB (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
  · simp only [rsB, lsB, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and, or_true, true_or, Nat.lt_add_one, hF, h2, hq]
    refine ⟨by omega, ?_⟩
    and_intros
    all_goals first | omega | exact hP _ (by omega)
  · simp only [rsB, lsB, ApAll, ApOne, Loc.Apart, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, and_true, true_and]
    and_intros
    all_goals omega
  · simp only [rsB, lsB, AlAll, AlOne, and_true]
    with_reducible and_intros
    all_goals cells [Abs.ret, oi_zero, Ctx.addr, hsp, hdx, h8, hax, hsi, h9, hcx, g0, g0', g1, g1', g2, g2', g3, g3', r0, r0', r1, r1', r2, r2', r3, r3', m1, m2, m3, m4, n1, n2, n3, n4]
    all_goals first | with_reducible rfl | adi | (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega)
  · refine ⟨fun st' hR2 hc2 hs2 ↦ ?_, fun st' hR2 hc2 hs2 ↦ ?_, fun st' hR2 hc2 hs2 ↦ ?_, fun st' hR2 hc2 hs2 ↦ ?_, trivial⟩
    all_goals cells [Abs.ret, lsB, hdx, g0, g0', g1, g1', g2, g2', g3, g3', r0, r0', r1, r1', r2, r2', r3, r3', m1, m2, m3, m4, n1, n2, n3, n4, eR, eL] at hc2
    · exact absurd trivial hc2.2
    · exact absurd trivial hc2.2
    · rw [flag_none] at hc2; exact absurd hc2 (by decide)
    · generalize hB : next _ _ _ = B at hR2
      cells [Abs.ret, lsB, Nat.reduceMul] at hs2
      have nl : ∀ n, n ≠ 0 → d ≠ d + n := fun n h e ↦ h (by omega)
      refine cont B st' hR2 hs2 ?_
      constructor
      case others =>
        intro l h1 h2
        have h0 : l ≠ .b d := h1 0 (by decide)
        rw [← hB]; states
        cells [Abs.ret, lsB, h0, h1, h2, Nat.reduceLT, Nat.reduceMul]
      case saved => rw [← hB]; states; cells [Abs.ret, lsB, Nat.reduceMul, Nat.reduceEqDiff, and_self]
      case rsp => rw [← hB]; states; cells [Abs.ret, lsB, hsp]; adr
      all_goals
        intro i hi
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
      all_goals
        rw [← hB]; states
        cells [Abs.ret, hc, hq', lsB, Nat.add_left_cancel_iff, Nat.reduceEqDiff, Nat.reduceSub, nl, ne_eq, not_false_eq_true, KL, fz, bz, Nat.reduceAdd, Nat.sub_zero, hax, hsi, h9, hcx]

end

end ProverAsm.Bus.X64.Sort.Sort8B
