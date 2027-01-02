module

public import ProverAsm.Bus.X64.Sort.DriftB.Scan
public meta import ProverAsm.Bus.X64.Sort.Cells.Ev
public meta import ProverAsm.Bus.X64.Sort.DriftB.Walks
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure04
import ProverAsm.Heavy

/-!
# `drift::sort<&LeafBlock>`: a run in the words as they are
-/

namespace ProverAsm.Bus.X64.Sort.DriftB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Bus.X64.Sort.Cells ProverAsm.Bus.X64.Sort.SmallB
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure04

@[expose] public section

/-- The reverse by eight words: a block of eight words from the front, one from the back. -/
def rsV : List Rg := [{ c := 8, al := [(.reg .r8, 32), (.bin .add .W64 (.reg .r8) (.lit 18446744073709551584), 0)] },
  { c := 8, al := [(.bin .add .W64 (.reg .r9) (.bin .mul .W64 (.reg .r10) (.lit 8)), 32), (.bin .add .W64 (.bin .add .W64 (.reg .r9) (.bin .mul .W64 (.reg .r10) (.lit 8))) (.lit 18446744073709551584), 0)] }]
/-- The reverse word by word. -/
def rsW : List Rg := [{ al := [(.bin .add .W64 (.reg .r10) (.bin .mul .W64 (.reg .rsi) (.lit 8)), 0)] }, { al := [(.reg .rdx, 0)] }]

end

public section

sym_walk w101 := run code jumpTargets [150, 165, 219, 134] 101 (S0 rs2)
sym_walk w150 := run code jumpTargets [150, 177] 150 (S0 rsSc)
sym_walk w165 := run code jumpTargets [165, 177] 165 (S0 rsSc)
sym_walk w177 := run code jumpTargets [73, 219, 134, 202] 177 (S0 rsL)
sym_walk w202 := run code jumpTargets [202, 219, 134] 202 (S0 (rsL ++ rsV))
sym_walk w134 := run code jumpTargets [134, 219] 134 (S0 rsW)

/-- The registers that the scans leave alone. -/
@[expose] def keepS : List Reg64 := [.rsp, .rbx, .r11, .r14, .r9, .r13, .r8, .rcx, .rdx]
/-- The registers that the reverse leaves alone. -/
@[expose] def keepV : List Reg64 := [.rsp, .rbx, .r11, .r14, .r13, .rax]

variable [Host] {rt : Runtime} {k S Sc : Nat} {Z : Ctx} {K : BitVec 64 → BitVec 64} {E : Bool} {A0 A B D : Abs} {m : MachineData} {R : BitVec 64} {lo n g s q c l p r : Nat} {Q : MachineState → Prop}

set_option maxHeartbeats 1000000 in
/-- **The ascending words** (150). -/
theorem scan_up (hp : Placed code k) (hY : Z.Ok) (hF : DFrame Z) (hN : p + r ≤ Z.N) (r1 : r ≤ 256) (hP : ∀ i < r, A.M (.v (p + i)) ∈ Z.P) (hK : ∀ x ∈ Z.P, A.M (.k x) = K x) (hsp : A.r .rsp = Z.fb + 8#64) (f8 : A.M (.f 8) = Z.v + BitVec.ofNat 64 (8 * p)) (h8 : A.r .r8 = BitVec.ofNat 64 r)
    (cont : ∀ l B st', 2 ≤ l → l ≤ r → (∀ j, j + 1 < l → (K (A.M (.v (p + j)))).toNat ≤ (K (A.M (.v (p + (j + 1))))).toNat) → (∀ x, B.M x = A.M x) → (∀ x ∈ keepS, B.r x = A.r x) → B.r .rax = BitVec.ofNat 64 l → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 177) → Eventually (step1 Host.exe) Q st') :
    ∀ u i B st, u = r - i → 2 ≤ i → i < r → (∀ j, j + 1 < i → (K (A.M (.v (p + j)))).toNat ≤ (K (A.M (.v (p + (j + 1))))).toNat) → (∀ x, B.M x = A.M x) → (∀ x ∈ keepS, B.r x = A.r x) → B.r .rax = BitVec.ofNat 64 i → B.r .rsi = K (A.M (.v (p + (i - 1)))) → Rel Z B m st.data →
      st.pc = Host.addrOf (k + 150) → Eventually (step1 Host.exe) Q st := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
  intro i B st hu i2 ir hc hM hr hax hsi hR hpc
  have hvs := hY.vs
  have bsp := (hr .rsp (by simp [keepS])).trans hsp
  have b8 := (hr .r8 (by simp [keepS])).trans h8
  have kx := hK _ (hP i ir)
  refine go (ri := 0) (A := B.ret (k + 0)) (ls := [.f 0, .f4 76, .f 80, .v (p + i), .k (A.M (.v (p + i)))]) hp w150 (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
  · simp only [rsSc, rsL, List.cons_append, List.nil_append, OkAll, Ctx.OkR, Loc.sz, Loc.wr, hF.F, hF.h1, hF.h2, hF.q, and_true, true_and]
    and_intros <;> first | exact hP i ir | omega | trivial | (left; trivial) | (right; trivial)
  · simp [rsSc, rsL, ApAll, ApOne, Loc.Apart]
  · simp only [rsSc, rsL, List.cons_append, List.nil_append, AlAll, AlOne, and_true]
    with_reducible and_intros
    all_goals cells [Abs.ret, Ctx.addr, bsp, hM, f8, hax, oi_zero]
    all_goals first | with_reducible rfl | adi
  · refine ⟨?_, ?_, ?_, trivial⟩
    all_goals
      intro st' hR2 hc2 hs2
      cells [Abs.ret, hM, kx, hsi, hax, b8] at hc2
      generalize hB : Cells.next _ _ _ = C at hR2
      have cM : ∀ x, C.M x = A.M x := fun x ↦ by rw [← hB]; states; cells [Abs.ret]; exact hM x
      have cr : ∀ x ∈ keepS, C.r x = A.r x := fun x hx ↦ by rw [← hr x hx, ← hB]; simp only [keepS, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])
    · exact cont i C st' i2 (by omega) hc cM cr (by rw [← hB]; states; cells [Abs.ret, hax]) hR2 hs2
    all_goals
      rw [show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from (BitVec.ofNat_add i 1).symm, ofN_inj (by omega) (by omega)] at hc2
      have hc' : ∀ j, j + 1 < i + 1 → (K (A.M (.v (p + j)))).toNat ≤ (K (A.M (.v (p + (j + 1))))).toNat := fun j hj ↦ by
        by_cases e : j + 1 < i
        · exact hc j e
        · obtain rfl : j = i - 1 := by omega
          rw [show i - 1 + 1 = i by omega]; omega
    · refine ih _ (by omega) (i + 1) C st' rfl (by omega) (by omega) hc' cM cr (by rw [← hB]; states; cells [Abs.ret, hax]; adr) ?_ hR2 hs2
      rw [← hB]; states; cells [Abs.ret, hM, kx, Nat.add_sub_cancel]
    · exact cont (i + 1) C st' (by omega) (by omega) hc' cM cr (by rw [← hB]; states; cells [Abs.ret, b8]; congr 1; omega) hR2 hs2

set_option maxHeartbeats 1000000 in
/-- **The descending words** (165). -/
theorem scan_down (hp : Placed code k) (hY : Z.Ok) (hF : DFrame Z) (hN : p + r ≤ Z.N) (r1 : r ≤ 256) (hP : ∀ i < r, A.M (.v (p + i)) ∈ Z.P) (hK : ∀ x ∈ Z.P, A.M (.k x) = K x) (hsp : A.r .rsp = Z.fb + 8#64) (f8 : A.M (.f 8) = Z.v + BitVec.ofNat 64 (8 * p)) (h8 : A.r .r8 = BitVec.ofNat 64 r)
    (cont : ∀ l B st', 2 ≤ l → l ≤ r → (∀ j, j + 1 < l → (K (A.M (.v (p + (j + 1))))).toNat < (K (A.M (.v (p + j)))).toNat) → (∀ x, B.M x = A.M x) → (∀ x ∈ keepS, B.r x = A.r x) → B.r .rax = BitVec.ofNat 64 l → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 177) → Eventually (step1 Host.exe) Q st') :
    ∀ u i B st, u = r - i → 2 ≤ i → i < r → (∀ j, j + 1 < i → (K (A.M (.v (p + (j + 1))))).toNat < (K (A.M (.v (p + j)))).toNat) → (∀ x, B.M x = A.M x) → (∀ x ∈ keepS, B.r x = A.r x) → B.r .rax = BitVec.ofNat 64 i → B.r .rsi = K (A.M (.v (p + (i - 1)))) → Rel Z B m st.data →
      st.pc = Host.addrOf (k + 165) → Eventually (step1 Host.exe) Q st := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
  intro i B st hu i2 ir hc hM hr hax hsi hR hpc
  have hvs := hY.vs
  have bsp := (hr .rsp (by simp [keepS])).trans hsp
  have b8 := (hr .r8 (by simp [keepS])).trans h8
  have kx := hK _ (hP i ir)
  refine go (ri := 0) (A := B.ret (k + 0)) (ls := [.f 0, .f4 76, .f 80, .v (p + i), .k (A.M (.v (p + i)))]) hp w165 (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
  · simp only [rsSc, rsL, List.cons_append, List.nil_append, OkAll, Ctx.OkR, Loc.sz, Loc.wr, hF.F, hF.h1, hF.h2, hF.q, and_true, true_and]
    and_intros <;> first | exact hP i ir | omega | trivial | (left; trivial) | (right; trivial)
  · simp [rsSc, rsL, ApAll, ApOne, Loc.Apart]
  · simp only [rsSc, rsL, List.cons_append, List.nil_append, AlAll, AlOne, and_true]
    with_reducible and_intros
    all_goals cells [Abs.ret, Ctx.addr, bsp, hM, f8, hax, oi_zero]
    all_goals first | with_reducible rfl | adi
  · refine ⟨?_, ?_, ?_, trivial⟩
    all_goals
      intro st' hR2 hc2 hs2
      cells [Abs.ret, hM, kx, hsi, hax, b8] at hc2
      generalize hB : Cells.next _ _ _ = C at hR2
      have cM : ∀ x, C.M x = A.M x := fun x ↦ by rw [← hB]; states; cells [Abs.ret]; exact hM x
      have cr : ∀ x ∈ keepS, C.r x = A.r x := fun x hx ↦ by rw [← hr x hx, ← hB]; simp only [keepS, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])
    · exact cont i C st' i2 (by omega) hc cM cr (by rw [← hB]; states; cells [Abs.ret, hax]) hR2 hs2
    all_goals
      rw [show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from (BitVec.ofNat_add i 1).symm, ofN_inj (by omega) (by omega)] at hc2
      have hc' : ∀ j, j + 1 < i + 1 → (K (A.M (.v (p + (j + 1))))).toNat < (K (A.M (.v (p + j)))).toNat := fun j hj ↦ by
        by_cases e : j + 1 < i
        · exact hc j e
        · obtain rfl : j = i - 1 := by omega
          rw [show i - 1 + 1 = i by omega]; omega
    · refine ih _ (by omega) (i + 1) C st' rfl (by omega) (by omega) hc' cM cr (by rw [← hB]; states; cells [Abs.ret, hax]; adr) ?_ hR2 hs2
      rw [← hB]; states; cells [Abs.ret, hM, kx, Nat.add_sub_cancel]
    · exact cont (i + 1) C st' (by omega) (by omega) hc' cM cr (by rw [← hB]; states; cells [Abs.ret, b8]; congr 1; omega) hR2 hs2

/-- **After `i` turns of the reverse**: the first `i` and the last `i` of the `l` words from `p` are in place. -/
structure Rv (A B : Abs) (p l i : Nat) : Prop where
  v : ∀ j < l, B.M (.v (p + j)) = if j < i ∨ l - i ≤ j then A.M (.v (p + (l - 1 - j))) else A.M (.v (p + j))
  o : ∀ x, (∀ j < l, x ≠ .v (p + j)) → B.M x = A.M x

set_option maxHeartbeats 1000000 in
/-- **The reverse, word by word** (134). -/
theorem rev1 (hp : Placed code k) (hY : Z.Ok) (hN : p + l ≤ Z.N) (l1 : l ≤ 256) (c9 : BitVec 64) (cont : ∀ B st', Rv A B p l (l / 2) → (∀ x ∈ keepV, B.r x = A.r x) → B.r .r9 = c9 → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 219) → Eventually (step1 Host.exe) Q st') :
    ∀ u i B st, u = l / 2 - i → i < l / 2 → Rv A B p l i → (∀ x ∈ keepV, B.r x = A.r x) → B.r .r9 = c9 → B.r .rsi = BitVec.ofNat 64 i → B.r .rcx = BitVec.ofNat 64 (l / 2) → B.r .rdx = Z.v + BitVec.ofNat 64 (8 * (p + (l - 1 - i))) → B.r .r10 = Z.v + BitVec.ofNat 64 (8 * p) → Rel Z B m st.data →
      st.pc = Host.addrOf (k + 134) → Eventually (step1 Host.exe) Q st := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
  intro i B st hu hi h hr h9 hsi hcx hdx h10 hR hpc
  have hvs := hY.vs
  refine go (ri := 0) (A := B.ret (k + 0)) (ls := [.v (p + i), .v (p + (l - 1 - i))]) hp w134 (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
  · simp only [rsW, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and, or_true, Nat.lt_add_one]; omega
  · simp [rsW, ApAll, ApOne, Loc.Apart]; omega
  · simp only [rsW, AlAll, AlOne, and_true]
    cells [Abs.ret, Ctx.addr, hsi, hdx, h10, oi_zero]
    adi
  · refine ⟨?_, ?_, trivial⟩
    all_goals
      intro st' hR2 hc2 hs2
      cells [Abs.ret, hsi, hcx] at hc2
      rw [show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from (BitVec.ofNat_add i 1).symm, ofN_inj (by omega) (by omega)] at hc2
      generalize hB : Cells.next _ _ _ = C at hR2
      have cM : ∀ x, C.M x = if x = .v (p + (l - 1 - i)) then B.M (.v (p + i)) else if x = .v (p + i) then B.M (.v (p + (l - 1 - i))) else B.M x := fun x ↦ by rw [← hB]; states; cells [Abs.ret]
      have cr : ∀ x ∈ keepV, C.r x = A.r x := fun x hx ↦ by rw [← hr x hx, ← hB]; simp only [keepV, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])
      have c9' : C.r .r9 = c9 := by rw [← hB]; states; cells [Abs.ret]; exact h9
      have g : Rv A C p l (i + 1) := by
        refine ⟨fun j hj ↦ ?_, fun x hx ↦ ?_⟩
        · rw [cM]
          simp only [Loc.v.injEq, Nat.add_left_cancel_iff]
          by_cases e1 : j = l - 1 - i
          · rw [ite_eq_left e1, h.v i (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; congr 3; omega
          · rw [ite_eq_right e1]
            by_cases e2 : j = i
            · rw [ite_eq_left e2, h.v _ (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; congr 3; omega
            · rw [ite_eq_right e2, h.v j hj]
              by_cases e3 : j < i ∨ l - i ≤ j
              · rw [ite_eq_left e3, ite_eq_left (by omega)]
              · rw [ite_eq_right e3, ite_eq_right (by omega)]
        · rw [cM, ite_eq_right (hx _ (by omega)), ite_eq_right (hx _ (by omega))]; exact h.o x hx
    · exact ih _ (by omega) (i + 1) C st' rfl (by omega) g cr c9' (by rw [← hB]; states; cells [Abs.ret, hsi]; adr) (by rw [← hB]; states; cells [Abs.ret, hcx]) (by rw [← hB]; states; cells [Abs.ret, hdx]; adi) (by rw [← hB]; states; cells [Abs.ret, h10]) hR2 hs2
    · have e : i + 1 = l / 2 := by omega
      exact cont C st' (e ▸ g) cr c9' hR2 hs2

omit [Host] in
/-- **Eight words at once.** -/
theorem Rv.swap8 {C : Abs} {i : Nat} (h : Rv A B p l i) (hi : i + 8 + (i + 8) ≤ l)
    (cM : ∀ x, C.M x = if x = .v (p + (l - 8 - i) + 3) then B.M (.v (p + i + 4)) else if x = .v (p + (l - 8 - i) + 2) then B.M (.v (p + i + 5)) else if x = .v (p + (l - 8 - i) + 1) then B.M (.v (p + i + 6)) else if x = .v (p + (l - 8 - i) + 0) then B.M (.v (p + i + 7)) else if x = .v (p + (l - 8 - i) + 7) then B.M (.v (p + i + 0)) else if x = .v (p + (l - 8 - i) + 6) then B.M (.v (p + i + 1)) else if x = .v (p + (l - 8 - i) + 5) then B.M (.v (p + i + 2)) else if x = .v (p + (l - 8 - i) + 4) then B.M (.v (p + i + 3)) else if x = .v (p + i + 7) then B.M (.v (p + (l - 8 - i) + 0)) else if x = .v (p + i + 6) then B.M (.v (p + (l - 8 - i) + 1)) else if x = .v (p + i + 5) then B.M (.v (p + (l - 8 - i) + 2)) else if x = .v (p + i + 4) then B.M (.v (p + (l - 8 - i) + 3)) else if x = .v (p + i + 3) then B.M (.v (p + (l - 8 - i) + 4)) else if x = .v (p + i + 2) then B.M (.v (p + (l - 8 - i) + 5)) else if x = .v (p + i + 1) then B.M (.v (p + (l - 8 - i) + 6)) else if x = .v (p + i + 0) then B.M (.v (p + (l - 8 - i) + 7)) else B.M x) : Rv A C p l (i + 8) := by
  have n1 : ∀ a b, a < 8 → b < 8 → ¬ p + (l - 8 - i) + a = p + i + b := fun a b h1 h2 ↦ by omega
  have n2 : ∀ a b, a < 8 → b < 8 → ¬ p + i + a = p + (l - 8 - i) + b := fun a b h1 h2 ↦ by omega
  have cB : ∀ t < 8, C.M (.v (p + (l - 8 - i) + t)) = B.M (.v (p + i + (7 - t))) := fun t ht ↦ by
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [cM]; simp only [Loc.v.injEq, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ↓reduceIte, Nat.reduceSub]
  have cF : ∀ t < 8, C.M (.v (p + i + t)) = B.M (.v (p + (l - 8 - i) + (7 - t))) := fun t ht ↦ by
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [cM]; simp only [Loc.v.injEq, n2, Nat.reduceLT, Nat.zero_lt_succ, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ↓reduceIte, Nat.reduceSub]
  have cO : ∀ x, (∀ t < 8, x ≠ .v (p + (l - 8 - i) + t)) → (∀ t < 8, x ≠ .v (p + i + t)) → C.M x = B.M x := fun x h1 h2 ↦ by
    rw [cM]; simp only [h1, h2, Nat.reduceLT, Nat.zero_lt_succ, ↓reduceIte]
  refine ⟨fun j hj ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases e1 : j < i + 8 ∧ i ≤ j
    · have := cF (j - i) (by omega)
      rw [show p + i + (j - i) = p + j by omega, show p + (l - 8 - i) + (7 - (j - i)) = p + (l - 1 - j) by omega, h.v _ (by omega), ite_eq_right (by omega)] at this
      rw [this, ite_eq_left (by omega)]
    · by_cases e2 : l - 8 - i ≤ j ∧ j < l - i
      · have := cB (j - (l - 8 - i)) (by omega)
        rw [show p + (l - 8 - i) + (j - (l - 8 - i)) = p + j by omega, show p + i + (7 - (j - (l - 8 - i))) = p + (l - 1 - j) by omega, h.v _ (by omega), ite_eq_right (by omega)] at this
        rw [this, ite_eq_left (by omega)]
      · rw [cO _ (fun t ht ↦ by simp only [ne_eq, Loc.v.injEq]; omega) (fun t ht ↦ by simp only [ne_eq, Loc.v.injEq]; omega), h.v j hj]
        by_cases e3 : j < i ∨ l - i ≤ j
        · rw [ite_eq_left e3, ite_eq_left (by omega)]
        · rw [ite_eq_right e3, ite_eq_right (by omega)]
  · have ne : ∀ y, p ≤ y → y < p + l → x ≠ .v y := fun y h1 h2 e ↦ hx (y - p) (by omega) (by rw [e]; congr 1; omega)
    rw [cO x (fun t ht ↦ ne _ (by omega) (by omega)) fun t ht ↦ ne _ (by omega) (by omega)]; exact h.o x hx

set_option maxHeartbeats 4000000 in
/-- **The reverse by eight words** (202), then word by word. -/
theorem rev8 (hp : Placed code k) (hY : Z.Ok) (hF : DFrame Z) (hN : p + l ≤ Z.N) (l1 : l ≤ 256) (c9 : BitVec 64) (hsp : A.r .rsp = Z.fb + 8#64) (f8 : A.M (.f 8) = Z.v + BitVec.ofNat 64 (8 * p))
    (cont : ∀ B st', Rv A B p l (l / 2) → (∀ x ∈ keepV, B.r x = A.r x) → B.r .r9 = c9 → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 219) → Eventually (step1 Host.exe) Q st') :
    ∀ u i B st, u = l / 2 - i → i % 8 = 0 → i + 8 ≤ 8 * (l / 2 / 8) → Rv A B p l i → (∀ x ∈ keepV, B.r x = A.r x) → B.r .r15 = c9 → B.r .rsi = BitVec.ofNat 64 (8 * (l / 2 / 8)) → B.r .rcx = BitVec.ofNat 64 (l / 2) → B.r .rdi = BitVec.ofInt 64 (-(8 * (l / 2 / 8) : Nat)) → B.r .r10 = BitVec.ofInt 64 (-(i : Int)) →
      B.r .r8 = Z.v + BitVec.ofNat 64 (8 * (p + i)) + 32#64 → B.r .r9 = Z.v + BitVec.ofNat 64 (8 * (p + l)) - 32#64 → B.r .rdx = Z.v + BitVec.ofNat 64 (8 * (p + l)) → Rel Z B m st.data → st.pc = Host.addrOf (k + 202) → Eventually (step1 Host.exe) Q st := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
  intro i B st hu i8 hi h hr h15 hsi hcx hdi h10 h8 h9 hdx hR hpc
  have hvs := hY.vs
  have bsp := (hr .rsp (by simp [keepV])).trans hsp
  have bf : ∀ o, B.M (.f o) = A.M (.f o) := fun o ↦ h.o _ (by simp)
  refine go (ri := 0) (A := B.ret (k + 0)) (ls := [.f 0, .f4 76, .f 80, .v (p + i), .v (p + (l - 8 - i))]) hp w202 (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
  · simp only [rsV, rsL, List.cons_append, List.nil_append, OkAll, Ctx.OkR, Loc.sz, Loc.wr, hF.F, hF.h1, hF.h2, hF.q, and_true, true_and]
    and_intros <;> first | omega | trivial | (left; trivial) | (right; trivial)
  · simp [rsV, rsL, ApAll, ApOne, Loc.Apart]; omega
  · simp only [rsV, rsL, List.cons_append, List.nil_append, AlAll, AlOne, and_true]
    with_reducible and_intros
    all_goals cells [Abs.ret, Ctx.addr, bsp, h8, h9, h10, oi_zero, sub_32]
    all_goals adi
  · refine ⟨?_, ?_, ?_, trivial⟩
    all_goals
      intro st' hR2 hc2 hs2
      cells [Abs.ret, hsi, hcx, hdi, h10] at hc2
      generalize hB : Cells.next _ _ _ = C at hR2
      have cr : ∀ x ∈ keepV, C.r x = A.r x := fun x hx ↦ by rw [← hr x hx, ← hB]; simp only [keepV, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])
      have g : Rv A C p l (i + 8) := h.swap8 (by omega) fun x ↦ by rw [← hB]; states; cells [Abs.ret, Nat.reduceMul]
      have toI : (BitVec.ofInt 64 (-((8 * (l / 2 / 8) : Nat) : Int)) = BitVec.ofInt 64 (-(i : Int)) - 8#64) ↔ i + 8 = 8 * (l / 2 / 8) := by
        rw [oN, oI_sub]
        constructor
        · intro e
          have := congrArg BitVec.toNat e
          rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt] at this
          omega
        · intro e; congr 1; omega
      rw [toI] at hc2
    · refine ih _ (by omega) (i + 8) C st' rfl (by omega) (by omega) g cr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hR2 hs2
      all_goals rw [← hB]; states; cells [Abs.ret, hsi, hcx, hdi, h10, h8, h9, hdx]
      · exact h15
      · rw [oN, oI_sub]; congr 1; omega
      · rw [BitVec.add_comm 64#64]; adi
    · rw [ofN_inj (by omega) (by omega)] at hc2
      rw [hc2.2] at g
      refine rev1 hp hY hN l1 c9 cont _ (8 * (l / 2 / 8)) C st' rfl (by omega) g cr ?_ ?_ ?_ ?_ ?_ hR2 hs2
      all_goals rw [← hB]; states; cells [Abs.ret, hsi, hcx, hdx, bf, f8]
      · exact h15
      · adi
    · rw [ofN_inj (by omega) (by omega)] at hc2
      rw [hc2.2, ← hc2.1] at g
      exact cont C st' g cr (by rw [← hB]; states; cells [Abs.ret]; exact h15) hR2 hs2

omit [Host] in
private theorem chain_le {f : Nat → Nat} (h : ∀ j, j + 1 < l → f j ≤ f (j + 1)) : ∀ b a, a ≤ b → b < l → f a ≤ f b
  | 0, a, h1, _ => by rw [show a = 0 by omega]; exact Nat.le_refl _
  | b + 1, a, h1, h2 => by
    rcases Nat.lt_or_ge a (b + 1) with h3 | h3
    · exact Nat.le_trans (chain_le h b a (by omega) (by omega)) (h b h2)
    · rw [show a = b + 1 by omega]; exact Nat.le_refl _

omit [Host] in
private theorem chain_lt {f : Nat → Nat} (h : ∀ j, j + 1 < l → f (j + 1) < f j) : ∀ b a, a < b → b < l → f b < f a
  | 0, a, h1, _ => by omega
  | b + 1, a, h1, h2 => by
    have h4 := h b h2
    rcases Nat.lt_or_ge a b with h3 | h3
    · have := chain_lt h b a h3 (by omega); omega
    · rw [show a = b by omega]; exact h4

omit [Host] in
/-- Words with ascending keys are sorted. -/
theorem srt_up (hst : Stb K (seg A.M .v p l)) (h : ∀ j, j + 1 < l → (K (A.M (.v (p + j)))).toNat ≤ (K (A.M (.v (p + (j + 1))))).toNat) : Srt K (seg A.M .v p l) := by
  rw [Srt, List.pairwise_iff_getElem]
  intro a b ha hb hab
  have h1 := List.pairwise_iff_getElem.mp hst a b ha hb hab
  rw [seg_get, seg_get] at h1 ⊢
  rw [seg_length] at hb
  have := chain_le (f := fun j ↦ (K (A.M (.v (p + j)))).toNat) h b a (by omega) hb
  unfold Cells.Ord at h1
  unfold Lt'
  omega

omit [Host] in
/-- Words with descending keys, reversed, are sorted. -/
theorem Rv.srt (g : Rv A B p l (l / 2)) (h : ∀ j, j + 1 < l → (K (A.M (.v (p + (j + 1))))).toNat < (K (A.M (.v (p + j)))).toNat) : Srt K (seg B.M .v p l) ∧ (seg B.M .v p l).Perm (seg A.M .v p l) := by
  have e : ∀ j < l, B.M (.v (p + j)) = A.M (.v (p + (l - 1 - j))) := fun j hj ↦ by
    rw [g.v j hj]
    by_cases c : j < l / 2 ∨ l - l / 2 ≤ j
    · rw [ite_eq_left c]
    · rw [ite_eq_right c]; congr 3; omega
  have e2 : seg B.M .v p l = (seg A.M .v p l).reverse := by
    refine seg_eq (by rw [List.length_reverse, seg_length]) fun j hj ↦ ?_
    rw [List.length_reverse, seg_length] at hj
    rw [List.getElem_reverse, seg_get, seg_length]
    exact e j hj
  refine ⟨?_, by rw [e2]; exact List.reverse_perm _⟩
  rw [Srt, List.pairwise_iff_getElem]
  intro a b ha hb hab
  rw [seg_get, seg_get]
  rw [seg_length] at hb
  rw [e a (by omega), e b hb]
  exact .inl (chain_lt (f := fun j ↦ (K (A.M (.v (p + j)))).toNat) h (l - 1 - a) (l - 1 - b) (by omega) (by omega))

set_option maxHeartbeats 4000000 in
/-- **A run of `l` words found** (177). -/
theorem found (e : Env0 rt k S Sc Z R m E lo n g) (hE : cop .eq .W8 (Sym.bytesOf (A0.M (.f4 76)) 0 1) 0#64 = !E) (hP : ∀ i < n, A0.M (.v (lo + i)) ∈ Z.P) (w : Go k Z K E A0 m lo n g q Q) (h : SC Z K E A0 A lo n g s q c) (h8 : A.r .r8 = BitVec.ofNat 64 (n - q))
    (l2 : 2 ≤ l) (ln : l ≤ n - q) (hax : A.r .rax = BitVec.ofNat 64 l) (hcx : A.r .rcx = K (A.M (.v (lo + q + 1)))) (hdx : A.r .rdx = K (A.M (.v (lo + q))))
    (hup : ¬(K (A.M (.v (lo + q + 1)))).toNat < (K (A.M (.v (lo + q)))).toNat → ∀ j, j + 1 < l → (K (A.M (.v (lo + q + j)))).toNat ≤ (K (A.M (.v (lo + q + (j + 1))))).toNat)
    (hdn : (K (A.M (.v (lo + q + 1)))).toNat < (K (A.M (.v (lo + q)))).toNat → ∀ j, j + 1 < l → (K (A.M (.v (lo + q + (j + 1))))).toNat < (K (A.M (.v (lo + q + j)))).toNat)
    {st : MachineState} (hR : Rel Z A m st.data) (hpc : st.pc = Host.addrOf (k + 177)) : Eventually (step1 Host.exe) Q st := by
  have hF := e.hF; have hN := e.hN; have hn := e.hn; have lt := h.lt; have g1 := e.g11; have g2 := e.g64
  have hY := e.hb.base.ok
  have hvs := hY.vs
  have sl : bop .shr .W64 (BitVec.ofNat 64 l) 1#64 = BitVec.ofNat 64 (l / 2) := shr_nat (j := 1) (by omega) (by decide)
  have a8 : BitVec.ofNat 64 (l / 2) &&& BitVec.ofNat 64 18446744073709551608 = BitVec.ofNat 64 (8 * (l / 2 / 8)) := and_neg (l / 2) 3 (by decide)
  -- the reverse, done
  have rev : (K (A.M (.v (lo + q + 1)))).toNat < (K (A.M (.v (lo + q)))).toNat → ∀ B, B.M = A.M → (∀ x ∈ keepV, B.r x = A.r x) → 11 ≤ l → ∀ C st', Rv B C (lo + q) l (l / 2) → (∀ x ∈ keepV, C.r x = B.r x) → C.r .r9 = A.r .r9 → Rel Z C m st'.data →
      st'.pc = Host.addrOf (k + 219) → Eventually (step1 Host.exe) Q st' := by
    intro hd B bM br l11 C st' gg cr c9 hR2 hpc2
    obtain ⟨s1, s2⟩ := gg.srt (K := K) (by rw [bM]; exact hdn hd)
    have co : ∀ x, (∀ i, x ≠ .v i) → C.M x = A.M x := fun x hx ↦ by rw [← bM]; exact gg.o x fun j _ ↦ hx _
    have cv : ∀ i < Z.N, i < lo + q ∨ lo + q + l ≤ i → C.M (.v i) = A.M (.v i) := fun i _ h2 ↦ by rw [← bM]; exact gg.o _ fun j _ ↦ by simp only [ne_eq, Loc.v.injEq]; omega
    have rr : ∀ r ∈ [Reg64.rsp, .rbx, .r11, .r14, .r9, .r13], C.r r = A.r r := fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact c9 | exact (cr _ (by simp [keepV])).trans (br _ (by simp [keepV]))
    have h' : SC Z K E A0 C lo n g s q c := { h.toSS.of hF hn (fun l _ h2 _ _ ↦ co l h2) rr (h.toVIn.step (by omega) (by omega) hN s1.stb (by rw [← bM]; exact s2) cv) fun i hi ↦ cv i (by omega) (.inl hi) with
      lt := h.lt, f8 := (co _ (by simp)).trans h.f8 }
    exact sorted_run e hP w h' (l := l) (by omega) (by omega) (.inl l11) s1 ((cr _ (by simp [keepV])).trans ((br _ (by simp [keepV])).trans hax)) hR2 hpc2
  refine go (ri := 0) (A := A.ret (k + 0)) (ls := [.f 0, .f4 76, .f 80]) e.hp w177 (by decide +kernel) hY rfl (hR.ret _) hpc (rsL_ok hF) rsL_ap (rsL_al (A := A.ret (k + 0)) h.rsp) ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals
    intro st' hR2 hc2 hs2
    cells [Abs.ret, h.f16, hax, hcx, hdx, sl, BitVec.toNat_ofNat] at hc2
    generalize hB : Cells.next _ _ _ = B at hR2
    have bM : B.M = A.M := funext fun l ↦ by rw [← hB]; states; cells [Abs.ret]
    have bV : ∀ x ∈ keepV, B.r x = A.r x := fun x hx ↦ by rw [← hB]; simp only [keepV, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])
  · have h' : SC Z K E A0 B lo n g s q c := { h.toSS.of hF hn (fun l _ _ _ _ ↦ by rw [bM]) (fun r hr ↦ by rw [← hB]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])) (h.toVIn.same hN fun i _ ↦ by rw [bM]) fun i _ ↦ by rw [bM] with
      lt := h.lt, f8 := by rw [bM]; exact h.f8 }
    exact short_run e hE hP w h' (by rw [← hB]; states; cells [Abs.ret, h8]) hR2 hs2
  · have h' : SC Z K E A0 B lo n g s q c := { h.toSS.of hF hn (fun l _ _ _ _ ↦ by rw [bM]) (fun r hr ↦ by rw [← hB]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])) (h.toVIn.same hN fun i _ ↦ by rw [bM]) fun i _ ↦ by rw [bM] with
      lt := h.lt, f8 := by rw [bM]; exact h.f8 }
    refine sorted_run e hP w h' (l := l) (by omega) (by omega) (by omega) (by rw [bM]; exact srt_up (h.sub q l (by omega)) (hup hc2.1)) ((bV _ (by simp [keepV])).trans hax) hR2 hs2
  · rw [ofN_inj (by omega) (by decide)] at hc2; omega
  · have l0 : l / 2 ≠ 0 := by omega
    refine rev1 (A := B) (p := lo + q) (l := l) e.hp hY (by omega) (by omega) (A.r .r9) (fun C st3 g1 g2 g3 ↦ rev (by omega) B bM bV (by omega) C st3 g1 g2 g3) _ 0 B st' rfl (by omega) ⟨fun j hj ↦ by rw [ite_eq_right (by omega)], fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl) ?_ ?_ ?_ ?_ ?_ hR2 hs2
    all_goals rw [← hB]; states; cells [Abs.ret, hax, sl, h.f8]
    rw [Nat.sub_zero]; adi
  · refine rev8 (A := B) (p := lo + q) (l := l) e.hp hY hF (by omega) (by omega) (A.r .r9) ((bV _ (by simp [keepV])).trans h.rsp) (by rw [bM]; exact h.f8) (fun C st3 g1 g2 g3 ↦ rev (by omega) B bM bV (by omega) C st3 g1 g2 g3) _ 0 B st' rfl rfl (by omega)
      ⟨fun j hj ↦ by rw [ite_eq_right (by omega)], fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hR2 hs2
    all_goals rw [← hB]; states; cells [Abs.ret, hax, sl, a8, h.f8, h.f96, h.f104, h.r13]
    · rw [oN, oI_neg]
    · rfl
    all_goals adi

set_option maxHeartbeats 2000000 in
/-- **A long enough part** (101): its first words are a run. -/
theorem find_run (e : Env0 rt k S Sc Z R m E lo n g) (hE : cop .eq .W8 (Sym.bytesOf (A0.M (.f4 76)) 0 1) 0#64 = !E) (hP : ∀ i < n, A0.M (.v (lo + i)) ∈ Z.P) (w : Go k Z K E A0 m lo n g q Q) (h : SC Z K E A0 A lo n g s q c) (h8 : A.r .r8 = BitVec.ofNat 64 (n - q)) (hg : g ≤ n - q)
    {st : MachineState} (hR : Rel Z A m st.data) (hpc : st.pc = Host.addrOf (k + 101)) : Eventually (step1 Host.exe) Q st := by
  have hF := e.hF; have hN := e.hN; have hn := e.hn; have lt := h.lt; have g1 := e.g11; have g2 := e.g64
  have hY := e.hb.base.ok
  have p0 : A.M (.v (lo + q)) ∈ Z.P := h.toDB.inP hP q lt
  have p1 : A.M (.v (lo + q + 1)) ∈ Z.P := h.toDB.inP hP (q + 1) (by omega)
  have k0 := h.k _ p0
  have k1 := h.k _ p1
  refine go (ri := 0) (A := A.ret (k + 0)) (ls := [.f 0, .f4 76, .f 80, .v (lo + q), .v (lo + q + 1), .k (A.M (.v (lo + q))), .k (A.M (.v (lo + q + 1)))]) e.hp w101 (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
  · simp only [rs2, rsL, List.cons_append, List.nil_append, OkAll, Ctx.OkR, Loc.sz, Loc.wr, hF.F, hF.h1, hF.h2, hF.q, and_true, true_and]
    and_intros <;> first | exact p0 | exact p1 | omega | trivial | (left; trivial) | (right; trivial)
  · simp [rs2, rsL, ApAll, ApOne, Loc.Apart]
  · simp only [rs2, rsL, List.cons_append, List.nil_append, AlAll, AlOne, and_true]
    with_reducible and_intros
    all_goals cells [Abs.ret, Ctx.addr, h.rsp, h.f8, oi_zero]
    all_goals first | with_reducible rfl | adi
  · refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
    all_goals
      intro st' hR2 hc2 hs2
      cells [Abs.ret, h8, k0, k1, BitVec.toNat_ofNat] at hc2
      try rw [ofN_inj (by omega) (by decide)] at hc2
    · omega
    · generalize hB : Cells.next _ _ _ = B at hR2
      have bM : ∀ l, B.M l = A.M l := fun l ↦ by rw [← hB]; states; cells [Abs.ret]
      have h' : SC Z K E A0 B lo n g s q c := { h.toSS.of hF hn (fun l _ _ _ _ ↦ bM l) (fun r hr ↦ by rw [← hB]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])) (h.toVIn.same hN fun i _ ↦ bM _) fun i _ ↦ bM _ with
        lt := h.lt, f8 := (bM _).trans h.f8 }
      have b8 : B.r .r8 = BitVec.ofNat 64 (n - q) := by rw [← hB]; states; cells [Abs.ret, h8]
      have bcx : B.r .rcx = K (B.M (.v (lo + q + 1))) := by rw [bM, ← hB]; states; cells [Abs.ret, k1]
      have bdx : B.r .rdx = K (B.M (.v (lo + q))) := by rw [bM, ← hB]; states; cells [Abs.ret, k0]
      have bsi : B.r .rsi = K (B.M (.v (lo + q + (2 - 1)))) := by rw [bM, ← hB]; states; cells [Abs.ret, k1]
      refine scan_up (A := B) (p := lo + q) (r := n - q) (K := K) e.hp hY hF (by omega) (by omega) (fun i hi ↦ by rw [Nat.add_assoc]; exact h'.toDB.inP hP _ (by omega)) h'.k h'.rsp h'.f8 b8 (fun l C st3 l2 lr hc cM cr cax hR3 hpc3 ↦ ?_) _ 2 B st' rfl (Nat.le_refl _) (by omega)
        (fun j hj ↦ by obtain rfl : j = 0 := by omega
                       rw [bM, bM]; have := hc2.2.1; simp only [Nat.add_zero, Nat.zero_add]; omega) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (by rw [← hB]; states; cells [Abs.ret]) bsi hR2 hs2
      have h2 : SC Z K E A0 C lo n g s q c := { h'.toSS.of hF hn (fun l _ _ _ _ ↦ cM l) (fun r hr ↦ cr r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [keepS])) (h'.toVIn.same hN fun i _ ↦ cM _) fun i _ ↦ cM _ with
        lt := h.lt, f8 := (cM _).trans h'.f8 }
      refine found e hE hP w h2 ((cr _ (by simp [keepS])).trans b8) l2 lr cax (by rw [cM]; exact (cr _ (by simp [keepS])).trans bcx) (by rw [cM]; exact (cr _ (by simp [keepS])).trans bdx) ?_ ?_ hR3 hpc3
      · intro _ j hj; rw [cM, cM]; exact hc j hj
      · intro hlt; rw [cM, cM, bM, bM] at hlt; exact absurd hlt hc2.2.1
    · generalize hB : Cells.next _ _ _ = B at hR2
      have bM : ∀ l, B.M l = A.M l := fun l ↦ by rw [← hB]; states; cells [Abs.ret]
      have h' : SC Z K E A0 B lo n g s q c := { h.toSS.of hF hn (fun l _ _ _ _ ↦ bM l) (fun r hr ↦ by rw [← hB]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])) (h.toVIn.same hN fun i _ ↦ bM _) fun i _ ↦ bM _ with
        lt := h.lt, f8 := (bM _).trans h.f8 }
      have b8 : B.r .r8 = BitVec.ofNat 64 (n - q) := by rw [← hB]; states; cells [Abs.ret, h8]
      have bcx : B.r .rcx = K (B.M (.v (lo + q + 1))) := by rw [bM, ← hB]; states; cells [Abs.ret, k1]
      have bdx : B.r .rdx = K (B.M (.v (lo + q))) := by rw [bM, ← hB]; states; cells [Abs.ret, k0]
      have bsi : B.r .rsi = K (B.M (.v (lo + q + (2 - 1)))) := by rw [bM, ← hB]; states; cells [Abs.ret, k1]
      refine scan_down (A := B) (p := lo + q) (r := n - q) (K := K) e.hp hY hF (by omega) (by omega) (fun i hi ↦ by rw [Nat.add_assoc]; exact h'.toDB.inP hP _ (by omega)) h'.k h'.rsp h'.f8 b8 (fun l C st3 l2 lr hc cM cr cax hR3 hpc3 ↦ ?_) _ 2 B st' rfl (Nat.le_refl _) (by omega)
        (fun j hj ↦ by obtain rfl : j = 0 := by omega
                       rw [bM, bM]; have := hc2.2.1; simp only [Nat.add_zero, Nat.zero_add]; omega) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (by rw [← hB]; states; cells [Abs.ret]) bsi hR2 hs2
      have h2 : SC Z K E A0 C lo n g s q c := { h'.toSS.of hF hn (fun l _ _ _ _ ↦ cM l) (fun r hr ↦ cr r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [keepS])) (h'.toVIn.same hN fun i _ ↦ cM _) fun i _ ↦ cM _ with
        lt := h.lt, f8 := (cM _).trans h'.f8 }
      refine found e hE hP w h2 ((cr _ (by simp [keepS])).trans b8) l2 lr cax (by rw [cM]; exact (cr _ (by simp [keepS])).trans bcx) (by rw [cM]; exact (cr _ (by simp [keepS])).trans bdx) ?_ ?_ hR3 hpc3
      · intro hlt; rw [cM, cM, bM, bM] at hlt; exact absurd hc2.2.1 hlt
      · intro _ j hj; rw [cM, cM]; exact hc j hj
    · omega
    · omega

end

end ProverAsm.Bus.X64.Sort.DriftB
