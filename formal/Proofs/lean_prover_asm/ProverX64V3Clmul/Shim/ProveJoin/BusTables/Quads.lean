module

public import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Ones
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Walks
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The sum of two forms' coefficients: four elements a turn, and the whole sum's loops

- `bytesN_eval`, `fours_eval`, `bytes4_eval`: the numbers that the code makes of the number of elements.
- `rest`: from the directive before the elements one by one to the end of the sum.
- `quads`: from a turn of four to the end.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit

set_option linter.unusedSectionVars false
set_option Elab.async false

public section

theorem add_nat (x y : Nat) : BinOp.add.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x + y) := by rw [bv_add64, ← BitVec.ofNat_add]

theorem mul_nat (x y : Nat) : BinOp.mul.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x * y) := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 _ * BitVec.setWidth 64 _) = _
  simp only [BitVec.setWidth_eq, BitVec.ofNat_mul]

theorem shl3_nat (x : Nat) : BinOp.shl.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (x * 8) := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 (BitVec.ofNat 64 x) <<< 3) = _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 3 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul]

theorem and_fours {x : Nat} (h : x < 2 ^ 62) : x &&& 2 ^ 2 * (2 ^ 60 - 1) = 2 ^ 2 * (x / 2 ^ 2) := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h2 : 2 ≤ i
  · rw [Nat.sub_add_cancel h2]
    by_cases h3 : i - 2 < 60
    · simp [h2, h3]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp
  · simp [h2]

theorem and4_nat {x : Nat} (h : x < 2 ^ 62) : BinOp.and.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 4611686018427387900) = BitVec.ofNat 64 (4 * (x / 4)) := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 (BitVec.ofNat 64 x) &&& BitVec.setWidth 64 _) = _
  simp only [BitVec.setWidth_eq]
  have e := and_fours h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 4 * (x / 4) < 2 ^ 64 by omega)]
  exact e

/-- `bzhi` by a count whose low byte is 61. -/
theorem bzhi_nat (x : BitVec 64) : BinOp.bzhi.apply .W64 x (BitVec.ofNat 64 2305843009213693757) = BitVec.ofNat 64 (x.toNat % 2 ^ 61) := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 (BitVec.setWidth 61 (BitVec.setWidth 64 x))) = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have := x.isLt
  omega

theorem less1_nat {n : Nat} (h0 : 0 < n) (h : n < 2 ^ 61) : BinOp.bzhi.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 2305843009213693951)) (BitVec.ofNat 64 2305843009213693757) = BitVec.ofNat 64 (n - 1) := by
  rw [bzhi_nat, add_nat, BitVec.toNat_ofNat]
  exact congrArg (BitVec.ofNat 64) (show (n + 2305843009213693951) % 2 ^ 64 % 2 ^ 61 = n - 1 by omega)

theorem less1_eval [Kraken.Labels] {E : Env} {n : Nat} (hv : E.vars 32 = BitVec.ofNat 64 n) (h0 : 0 < n) (h : n < 2 ^ 61) : less1.eval E = BitVec.ofNat 64 (n - 1) := by
  show BinOp.bzhi.apply .W64 (BinOp.add.apply .W64 (E.vars 32) _) _ = _
  rw [hv]
  exact less1_nat h0 h

theorem fours_eval [Kraken.Labels] {E : Env} {n : Nat} (hv : E.vars 32 = BitVec.ofNat 64 n) (h0 : 0 < n) (h : n < 2 ^ 61) : fours.eval E = BitVec.ofNat 64 (4 * (n / 4)) := by
  show BinOp.and.apply .W64 (BinOp.add.apply .W64 (less1.eval E) (BitVec.ofNat 64 1)) _ = _
  rw [less1_eval hv h0 h, add_nat, Nat.sub_add_cancel h0]
  exact and4_nat (by omega)

theorem bytes4_eval [Kraken.Labels] {E : Env} {n : Nat} (hv : E.vars 32 = BitVec.ofNat 64 n) (h0 : 0 < n) (h : n < 2 ^ 61) : bytes4.eval E = BitVec.ofNat 64 (24 * (4 * (n / 4))) := by
  show BinOp.add.apply .W64 (BinOp.mul.apply .W64 (fours.eval E) (BitVec.ofNat 64 8)) (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 (fours.eval E) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
  rw [fours_eval hv h0 h, mul_nat, mul_nat, add_nat]
  congr 1
  omega

theorem bytesN_eval [Kraken.Labels] {E : Env} {n : Nat} (hv : E.vars 27 = BitVec.ofNat 64 n) : bytesN.eval E = BitVec.ofNat 64 (24 * n) := by
  show BinOp.add.apply .W64 (BinOp.shl.apply .W64 (E.vars 27) (BitVec.ofNat 64 3)) (BinOp.mul.apply .W64 (BinOp.shl.apply .W64 (E.vars 27) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2)) = _
  rw [hv, shl3_nat, mul_nat, add_nat]
  congr 1
  omega

theorem allOf_assoc {α : Type} {P : α → Prop} {l1 l2 l3 : List α} (h : AllOf P ((l1 ++ l2) ++ l3)) : AllOf P (l1 ++ (l2 ++ l3)) := List.append_assoc l1 l2 l3 ▸ h

theorem nat_eq {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : BitVec.ofNat 64 x = BitVec.ofNat 64 y ↔ x = y := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem limb_zero (p : BitVec 64) (e : Nat) : p + BitVec.ofNat 64 (24 * e) = limbAt p e 0 := rfl

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k : Nat} {s0 st : MachineState} {R : MachineState → Prop}
  {c : Car} {b : Bool} {a : BitVec 64} {x y : Nat → Nat → BitVec 64} {n m : Nat} {d0 : DataMem} {za zb : Nat}

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- The state after code that writes only its stack. -/
theorem Adding.still (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data) (B : Bufs own a c.buf za zb n) (A : Adding S m0 c b a x y n d0 m st.data)
    {st' : MachineData} (hc : c.In b st') (hf : FrSame m0 [] st.data.dmem st'.dmem) (ho : ∀ q, ¬ scratchRet m0 S q → st'.dmem.get? q = st.data.dmem.get? q) : Adding S m0 c b a x y n d0 m st' := by
  have ha := B.ha
  have hb := B.hb
  obtain ⟨-, wa, -, -, -, -⟩ := own_live h B.fst
  obtain ⟨-, wb, -, -, -, -⟩ := own_live h B.snd
  have sub : ∀ {p : BitVec 64} {z : Nat}, NoWrap p z → 24 * n ≤ z → ∀ e < n, ∀ j < 3, ∀ i < 8, InRange p z (limbAt p e j + BitVec.ofNat 64 i) := fun {p z} hw hz e he j hj i hi ↦ by
    have hw' : p.toNat + z ≤ 2 ^ 64 := hw
    refine (inRange_iff hw).mpr ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
    omega
  exact ⟨hc, fun e he j hj ↦ (A.done e he j hj).of_agree fun i hi ↦ ho _ (h.own_stk H B.fst (sub wa ha e he j hj i hi)), fun e he j hj ↦ (A.new e he j hj).of_agree fun i hi ↦ ho _ (h.own_stk H B.snd (sub wb hb e he j hj i hi)),
    (A.frame.trans hf).mono rfl, fun q h1 h2 ↦ (ho q h1).trans (A.same q h1 h2)⟩

variable (hpl : Placed peCode k) (B : Bufs own a c.buf za zb n)
  (cont : ∀ st', st'.pc = Host.addrOf (k + at2 b 5069 5210) → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st'.data → Adding S m0 c b a x y n d0 n st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st')
include hpl B cont

/-- **The last elements**, from the `m`-th. -/
theorem rest (hm : m + 1 ≤ n) (hpc : st.pc = Host.addrOf (k + at2 b 5050 5191)) (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data) (A : Adding S m0 c b a x y n d0 m st.data) (hs : Reaches s0 st)
    (r1 : reg st.data .rax = a) (r2 : reg st.data .rcx = BitVec.ofNat 64 n) (r3 : reg st.data .rdx = limbAt c.buf m 0) (r4 : reg st.data .rsi = limbAt a m 0) : Eventually (step1 Host.exe) R st := by
  refine go H hpl h (okRest b) (c.ghosts 0 a 0 0 0 0 (BitVec.ofNat 64 n) (limbAt c.buf m 0) (limbAt a m 0) 0 0) 0 (by cases b <;> decide) rfl hpc (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil
    (.inl rfl) hs (A.car.regs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨r1, r2, r3, r4, trivial⟩) trivial rfl trivial trivial (A.car.vec ⟨rfl, rfl⟩) ⟨trivial, trivial⟩ (by cases b <;> decide) ⟨fun st1 G hk ↦ ?_, trivial⟩
  have ok := Car.In.of ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ G.regs G.vregs
  have A1 := A.still H h B ok.1 G.frame fun q hq ↦ G.off q hq fun _ hp ↦ absurd hp List.not_mem_nil
  obtain ⟨g1, g2, g3, g4, -⟩ := ok.2
  refine ones H hpl B cont (n - m) m (by omega) hm st1 G.pc hk A1 G.reach (g1.trans ?_) (g2.trans ?_) (g3.trans ?_) g4
  · refine (bv_add64 _ _).trans ?_
    rw [bytesN_eval (n := n) (by rfl), BitVec.add_comm]
    exact limb_zero a n
  · refine (bv_add64 _ _).trans ?_
    rw [bytesN_eval (n := n) (by rfl)]
    exact limb_zero c.buf n
  · refine (bv_add64 _ _).trans ((BitVec.add_comm _ _).trans ?_)
    exact limb_add c.buf m 1

/-- **Four elements a turn**, from the `m`-th to the last, `f` turns. -/
theorem quads (hn : n < 2 ^ 60) : ∀ (f m : Nat), 4 * (n / 4) = m + 4 * f → 0 < f → ∀ st : MachineState, st.pc = Host.addrOf (k + at2 b 5035 5176) → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data →
    Adding S m0 c b a x y n d0 m st.data → Reaches s0 st → reg st.data .rax = a → reg st.data .r9 = BitVec.ofNat 64 (24 * m) → reg st.data .r10 = BitVec.ofNat 64 (4 * f) → reg st.data .r8 = BitVec.ofNat 64 (4 * (n / 4)) →
    reg st.data .rdi = BitVec.ofNat 64 n → reg st.data .rcx = BitVec.ofNat 64 n → reg st.data .rdx = limbAt c.buf (4 * (n / 4)) 0 → reg st.data .rsi = limbAt a (4 * (n / 4)) 0 → Eventually (step1 Host.exe) R st
  | 0, _, _, h0, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h0 (Nat.lt_irrefl 0)
  | f + 1, m, hN, _, st, hpc, h, A, hs, r1, r2, r3, r4, r5, r6, r7, r8 => by
    have hm : m + 4 ≤ n := by omega
    obtain ⟨hseen, hap, hin⟩ := windows H h B (u := 4) (by omega) hm
    have e4 : BinOp.add.apply .W64 (BitVec.ofNat 64 18446744073709551612) (BitVec.ofNat 64 (4 * (f + 1))) = BitVec.ofNat 64 (4 * f) := by
      rw [add_nat, show 18446744073709551612 + 4 * (f + 1) = 4 * f + 2 ^ 64 by omega]
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod_right])
    refine go H hpl h (okQuad b) (c.ghosts 0 a (BitVec.ofNat 64 (24 * m)) (BitVec.ofNat 64 (4 * (f + 1))) (BitVec.ofNat 64 (4 * (n / 4))) (BitVec.ofNat 64 n) (BitVec.ofNat 64 n) (limbAt c.buf (4 * (n / 4)) 0) (limbAt a (4 * (n / 4)) 0)
      (limbAt a m 0) (limbAt c.buf m 0)) 96 (by cases b <;> decide) rfl hpc hseen
      (List.pairwise_cons.mpr ⟨fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact hap, List.pairwise_singleton _ _⟩)
      (.inr ⟨_, rfl, le_rfl, fun q hq ↦ ⟨_, B.fst, (hin q hq).1⟩⟩) hs
      (A.car.regs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨r1, r2, r3, r4, r5, r6, r7, r8, trivial⟩) trivial rfl trivial
      ⟨(bv_add64 _ _).trans (BitVec.add_zero _).symm, (bv_add64 _ _).trans (BitVec.add_zero _).symm, trivial⟩
      (A.car.vec ⟨rfl, rfl⟩) ⟨trivial, trivial, trivial, trivial⟩ (by cases b <;> decide) ⟨fun st1 G hk ↦ ?_, fun st1 G hk ↦ ?_, fun st1 G hk ↦ ?_, trivial⟩
    · have ok := Car.In.of ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (l := [(.rax, .var 22), (.rcx, .var 27), (.rdx, .var 28), (.rsi, .var 29), (.r9, ad (.lit 96) (.var 23)), (.r10, ad (.lit 18446744073709551612) (.var 24)), (.r8, .var 25), (.rdi, .var 26)])
        (allOf_assoc (l1 := carR b) (l2 := [(.rax, .var 22), (.rcx, .var 27), (.rdx, .var 28), (.rsi, .var 29)]) G.regs) G.vregs
      have A1 := A.leaf H h B (u := 4) (by omega) hm G rfl rfl rfl ok.1 rfl rfl
      have e : f ≠ 0 := fun e ↦ absurd ((notE_iff G.conds.1).mpr (e4.trans (by rw [e]; rfl))) (by decide)
      obtain ⟨g1, g6, g7, g8, g2, g3, g4, g5, -⟩ := ok.2
      refine quads hn f (m + 4) (by omega) (by omega) st1 G.pc hk A1 G.reach g1 (g2.trans ?_) (g3.trans e4) g4 g5 g6 g7 g8
      exact (add_nat 96 (24 * m)).trans (by rw [show 96 + 24 * m = 24 * (m + 4) by omega])
    · have ok := Car.In.of ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (l := []) (by rw [List.append_nil]; exact G.regs) G.vregs
      have A1 := A.leaf H h B (u := 4) (by omega) hm G rfl rfl rfl ok.1 rfl rfl
      have e : n = 4 * (n / 4) := (nat_eq (by omega) (by omega)).mp ((isE_iff G.conds.1).mp rfl)
      have e' : f = 0 := by
        have := (nat_eq (x := 4 * f) (y := 0) (by omega) (by omega)).mp (e4.symm.trans ((notE_iff G.conds.2.1).mp rfl))
        omega
      exact cont st1 G.pc hk ((show m + 4 = n by omega) ▸ A1) G.reach
    · have ok := Car.In.of ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ G.regs G.vregs
      have A1 := A.leaf H h B (u := 4) (by omega) hm G rfl rfl rfl ok.1 rfl rfl
      have e : n ≠ 4 * (n / 4) := fun e ↦ absurd ((isE_iff G.conds.1).mpr ((nat_eq (by omega) (by omega)).mpr e)) (by decide)
      have e' : f = 0 := by
        have := (nat_eq (x := 4 * f) (y := 0) (by omega) (by omega)).mp (e4.symm.trans ((notE_iff G.conds.2.1).mp rfl))
        omega
      obtain ⟨g1, g6, g7, g8, -⟩ := ok.2
      have e2 : 4 * (n / 4) = m + 4 := by omega
      exact rest H hpl B cont (m := m + 4) (by omega) G.pc hk A1 G.reach g1 g6 (g7.trans (by rw [← e2]; rfl)) (g8.trans (by rw [← e2]; rfl))

#guard_axioms rest
#guard_axioms quads

end

end

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
