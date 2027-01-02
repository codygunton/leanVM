module

public import ProverAsm.Bus.X64.Sort.Cells.Fn
public import ProverAsm.Bus.X64.Sort.Cells.Adi
public import ProverAsm.Bus.X64.Sort.Cells.Bidi
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure05
public meta import ProverAsm.Bus.X64.Sort.Cells.Ev
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure05
import ProverAsm.Heavy

/-!
# `quicksort<&LeafBlock>`, its small sort: the merge of the two halves

The loop (directives 645 to 678) merges the two sorted halves of the scratch into the slice, one word from the front and one from the back at each turn. `MgO`: after `i` turns. `both_loop`: to the end of the loop.
-/

namespace ProverAsm.Bus.X64.Sort.SmallB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Bus.X64.Sort.Cells
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure05

public section

@[expose] def rsM : List Rg := [{ ro := true, al := [(.reg .rax, 0)] }, { ro := true, al := [(.reg .rsi, 0)] }, { ro := true, al := [(.reg .rdx, 0)] }, { ro := true, al := [(.reg .rcx, 0)] }, { al := [(.reg .rdi, 0)] }, { c := 13, al := [(.reg .rsp, 8)] },
  { ro := true, al := [(.bin .add .W64 (.load 0 0 8) (.lit 32), 0)] }, { ro := true, al := [(.bin .add .W64 (.load 1 0 8) (.lit 32), 0)] }, { ro := true, al := [(.bin .add .W64 (.load 2 0 8) (.lit 32), 0)] }, { ro := true, al := [(.bin .add .W64 (.load 3 0 8) (.lit 32), 0)] },
  { al := [(.bin .add .W64 (.load 5 16 8) (.bin .mul .W64 (.reg .r9) (.lit 8)), 0)] }]

sym_walk wM := run code jumpTargets [645, 678] 645 (S0 rsM)

/-- The registers that the merge leaves alone. -/
@[expose] def keepM : List Reg64 := [.rsp, .rbx, .r14]

/-- **After `i` turns** of the merge of the scratch's words `0` to `h` and `h` to `h + h'` into the slice from word `lo` on, from the state `A0`. -/
structure MgO (Z : Ctx) (K : BitVec 64 → BitVec 64) (T : Nat → BitVec 64) (A0 A : Abs) (lo h h' i : Nat) : Prop where
  hi : i ≤ h
  rax : A.r .rax = Z.b + BitVec.ofInt 64 (8 * (h + frR K T h i : Nat))
  rsi : A.r .rsi = Z.b + BitVec.ofInt 64 (8 * (i - frR K T h i : Nat))
  rdx : A.r .rdx = Z.b + BitVec.ofInt 64 (8 * ((h + h' - bkR K T h h' i : Nat) - 1))
  rcx : A.r .rcx = Z.b + BitVec.ofInt 64 (8 * ((h - (i - bkR K T h h' i) : Nat) - 1))
  rdi : A.r .rdi = Z.v + BitVec.ofNat 64 (8 * (lo + i))
  r9 : A.r .r9 = BitVec.ofInt 64 (-(i : Int))
  front : ∀ t < i, A.M (.v (lo + t)) = if KL K T (h + frR K T h t) (t - frR K T h t) then T (h + frR K T h t) else T (t - frR K T h t)
  back : ∀ t < i, A.M (.v (lo + (h + h' - 1 - t))) = if KL K T (h + (h' - 1 - bkR K T h h' t)) (h - 1 - (t - bkR K T h h' t)) then T (h - 1 - (t - bkR K T h h' t)) else T (h + (h' - 1 - bkR K T h h' t))
  others : ∀ l, (∀ t < h + h', l ≠ .v (lo + t)) → A.M l = A0.M l
  regs : ∀ r ∈ keepM, A.r r = A0.r r

variable [Host] {k : Nat} {Z : Ctx} {A0 : Abs} {m : MachineData} {lo h h' : Nat} {Q : MachineState → Prop}

set_option maxHeartbeats 2000000 in
theorem both_loop (hp : Placed code k) (hY : Z.Ok) (hF : Z.F = 104) (hh2 : Z.h2 = 0) (hq : 104 ≤ Z.q) (hhh : h ≤ h') (hv : lo + h + h' ≤ Z.N) (hb : h + h' ≤ Z.NB) (hP : ∀ i < h + h', A0.M (.b i) ∈ Z.P) (hsp : A0.r .rsp = Z.fb + 8#64)
    (hm : A0.M (.f 8) = BitVec.ofInt 64 (-(h : Int))) (hl : A0.M (.f 16) = Z.v + BitVec.ofNat 64 (8 * (lo + (h + h' - 1))))
    (cont : ∀ A st, MgO Z (fun p ↦ A0.M (.k p)) (fun i ↦ A0.M (.b i)) A0 A lo h h' h → Rel Z A m st.data → st.pc = Host.addrOf (k + 678) → Eventually (step1 Host.exe) Q st) :
    ∀ u i A st, u = h - i → i < h → MgO Z (fun p ↦ A0.M (.k p)) (fun i ↦ A0.M (.b i)) A0 A lo h h' i → Rel Z A m st.data → st.pc = Host.addrOf (k + 645) → Eventually (step1 Host.exe) Q st := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
  intro i A st hu hi g hR hpc
  have hvs := hY.vs
  have hbs := hY.bs
  have f1 := frR_flag (K := fun p ↦ A0.M (.k p)) (X := fun i ↦ A0.M (.b i)) h i
  have b1 := bkR_flag (K := fun p ↦ A0.M (.k p)) (X := fun i ↦ A0.M (.b i)) h h' i
  have cle := frR_le (K := fun p ↦ A0.M (.k p)) (X := fun i ↦ A0.M (.b i)) h i
  have qle := bkR_le (K := fun p ↦ A0.M (.k p)) (X := fun i ↦ A0.M (.b i)) h h' i
  have ga := g.rax; have gs := g.rsi; have gd := g.rdx; have gc := g.rcx
  have nxf := g.front; have nxb := g.back
  generalize hc : frR (fun p ↦ A0.M (.k p)) (fun i ↦ A0.M (.b i)) h i = c at f1 cle ga gs
  generalize hqq : bkR (fun p ↦ A0.M (.k p)) (fun i ↦ A0.M (.b i)) h h' i = q at b1 qle gd gc
  generalize hc' : frR (fun p ↦ A0.M (.k p)) (fun i ↦ A0.M (.b i)) h (i + 1) = c' at f1
  generalize hq' : bkR (fun p ↦ A0.M (.k p)) (fun i ↦ A0.M (.b i)) h h' (i + 1) = q' at b1
  obtain ⟨g0, g0', g0a, g0b⟩ := f1
  obtain ⟨r0, r0', r0a, r0b⟩ := b1
  have ab : ∀ j, A.M (.b j) = A0.M (.b j) := fun j ↦ g.others _ (by simp)
  have ak : ∀ p, A.M (.k p) = A0.M (.k p) := fun j ↦ g.others _ (by simp)
  have a8 := (g.others (.f 8) (by simp)).trans hm
  have a16 := (g.others (.f 16) (by simp)).trans hl
  have asp := (g.regs .rsp (by simp [keepM])).trans hsp
  have adi' := g.rdi; have a9 := g.r9
  have m1 := mg_lt (n := c' - c) (by omega)
  have m2 := mg_lt (n := 1 - (c' - c)) (by omega)
  refine go (ri := 0) (A := A.ret (k + 0)) (ls := [.b (h + c), .b (i - c), .b (h + (h' - 1 - q)), .b (h - 1 - (i - q)), .v (lo + i), .f 0, .k (A0.M (.b (h + c))), .k (A0.M (.b (i - c))), .k (A0.M (.b (h + (h' - 1 - q)))), .k (A0.M (.b (h - 1 - (i - q)))), .v (lo + (h + h' - 1 - i))])
    hp wM (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
  · simp only [rsM, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and, or_true, true_or, Nat.lt_add_one, hF, hh2]
    and_intros
    all_goals first | omega | exact hP _ (by omega)
  · simp only [rsM, ApAll, ApOne, Loc.Apart, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, and_true, true_and]
    and_intros
    all_goals omega
  · simp only [rsM, AlAll, AlOne, and_true]
    with_reducible and_intros
    all_goals cells [Abs.ret, oi_zero, Ctx.addr, asp, ga, gs, gd, gc, adi', a9, ab, a16]
    all_goals first | with_reducible rfl | adi | adr
  · refine ⟨fun st' hR2 hc2 hs2 ↦ ?_, fun st' hR2 hc2 hs2 ↦ ?_, trivial⟩
    all_goals
      generalize hB : Cells.next _ _ _ = B at hR2
      cells [Abs.ret, a9, a8] at hc2
      have up : MgO Z (fun p ↦ A0.M (.k p)) (fun i ↦ A0.M (.b i)) A0 B lo h h' (i + 1) := by
        constructor
        case hi => omega
        case rax => rw [hc', ← hB]; states; cells [Abs.ret, ab, ak, g0, g0', m1, m2, ga]; adi
        case rsi => rw [hc', ← hB]; states; cells [Abs.ret, ab, ak, g0, g0', m1, m2, gs]; adi
        case rdx => rw [hq', ← hB]; states; cells [Abs.ret, ab, ak, r0, r0', gd]; adi
        case rcx => rw [hq', ← hB]; states; cells [Abs.ret, ab, ak, r0, r0', gc]; adi
        case rdi => rw [← hB]; states; cells [Abs.ret, adi']; adr
        case r9 => rw [← hB]; states; cells [Abs.ret, a9]; rw [oN, oI_sub]; congr 1; omega
        case front =>
          intro t ht
          rw [← hB]; states; cells [Abs.ret, ab, ak]
          rw [ite_eq_right (by omega)]
          by_cases e : t = i
          · subst e; rw [ite_eq_left rfl, hc]
          · rw [ite_eq_right (by omega)]; exact nxf t (by omega)
        case back =>
          intro t ht
          rw [← hB]; states; cells [Abs.ret, ab, ak]
          by_cases e : t = i
          · subst e; rw [ite_eq_left rfl, hqq]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact nxb t (by omega)
        case others =>
          intro l hl
          rw [← hB]; states; cells [Abs.ret]
          rw [ite_eq_right (hl _ (by omega)), ite_eq_right (hl _ (by omega))]; exact g.others l hl
        case regs => intro r hr; rw [← g.regs r hr, ← hB]; simp only [keepM, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (states; cells [Abs.ret])
      have toI : (BitVec.ofInt 64 (-(h : Int)) = BitVec.ofInt 64 (-(i : Int)) - 1#64) ↔ i + 1 = h := by
        rw [oN, oI_sub]
        constructor
        · intro e
          have := congrArg BitVec.toNat e
          rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt] at this
          omega
        · intro e; congr 1; omega
      rw [toI] at hc2
    all_goals first
      | exact cont B st' (hc2 ▸ up) hR2 hs2
      | exact ih _ (by omega) (i + 1) B st' rfl (by omega) up hR2 hs2

end

#guard_axioms both_loop

end ProverAsm.Bus.X64.Sort.SmallB
