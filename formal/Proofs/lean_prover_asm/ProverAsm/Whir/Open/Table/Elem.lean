module

public import ProverAsm.Whir.Open.Table.Bits
import all ProverAsm.Whir.Open.Table.RowWalks
import ProverAsm.Whir.Open.Claims.NewPattern
import ProverAsm.Whir.Open.Claims.Scale
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Whir.Open.Target.Transpose
import ProverAsm.Whir.X64.FoldRows.Out
import ProverAsm.Whir.X64.Ring.Phi
import ProverAsm.Heavy

/-!
# The ring's elements of a row (x86-64)

`elem_step`: element `w` of the ring, from directive 3748 back to it, or to 3688 after the last one. `elem_sum`: its three words, at 3740.
-/

namespace ProverAsm.Whir.Open.Table

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen ProverAsm.Whir.Open.RingTerms
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open ProverAsm.Whir.Open.Claims (tab_now zero64 go_reg go_word go_word' eqN ultN range_ex off_inj)
open ProverAsm.Field.Lanes
open ProverAsm.Whir.X64.FoldRows (xor64 clmul64 clmulhi64 add64 shr64 cl ch xo zS nibS shr60)
open ProverAsm.Whir.X64.Ring (redS redS_eval shuf_nib tabVecOk)
open ProverAsm.Whir.Open.Target (Lanes vec_two align_ok bits_all ctz_off blsr_eval not_eq_test eq_test')
open ProverAsm.Bus.X64 (wordAt_of_usizeAt usizeAt_of_wordAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] openClaims openPowers equalBlocks openBasis openLanes

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m m' : MachineData} {k : Nat}
  {lines : Nat → BitVec 64 × Nat} {own x : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {tp q lp : BitVec 64}
  {ws ws' : List (Nat × Nat)} {l u w : Nat} {A : Cut2} {g : Nat → BitVec 64} {lf : Leaf}

local notation "AtElem'" => AtElem rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own tp q lp

theorem leafU : BitLeaf tU.S0 := by constructor <;> decide +kernel
theorem leafV : BitLeaf tV.S0 := by constructor <;> decide +kernel
theorem leafW : BitLeaf tW.S0 := by constructor <;> decide +kernel
theorem leafD0 : HeadLeaf 0 tD0.S0 := by constructor <;> decide +kernel
theorem leafD1 : HeadLeaf 1 tD1.S0 := by constructor <;> decide +kernel
theorem leafD2 : HeadLeaf 2 tD2.S0 := by constructor <;> decide +kernel

theorem walkD0 : run code jr cutr 3748 (pD 0).S = some [⟨[(.cmp .eq .W64 (.bin .and .W64 (rW 0 0) (rW 0 0)) (.lit 0), true)], tD0.S0, .at 3798⟩, ⟨[(.cmp .eq .W64 (.bin .and .W64 (rW 0 0) (rW 0 0)) (.lit 0), false)], tD0.S0, .at 3790⟩] := tD0
theorem walkD1 : run code jr cutr 3748 (pD 1).S = some [⟨[(.cmp .eq .W64 (.bin .and .W64 (rW 1 0) (rW 1 0)) (.lit 0), true)], tD1.S0, .at 3798⟩, ⟨[(.cmp .eq .W64 (.bin .and .W64 (rW 1 0) (rW 1 0)) (.lit 0), false)], tD1.S0, .at 3790⟩] := tD1
theorem walkD2 : run code jr cutr 3748 (pD 2).S = some [⟨[(.cmp .eq .W64 (.bin .and .W64 (rW 2 0) (rW 2 0)) (.lit 0), true)], tD2.S0, .at 3798⟩, ⟨[(.cmp .eq .W64 (.bin .and .W64 (rW 2 0) (rW 2 0)) (.lit 0), false)], tD2.S0, .at 3790⟩] := tD2
theorem walkF : run code jr cutr 3812 pF.S = some [⟨[(.cmp .eq .W64 rX (zS rHi), true)], tF.S0, .at 3740⟩, ⟨[(.cmp .eq .W64 rX (zS rHi), false)], tF.S1, .at 3832⟩] := tF

section
attribute [local irreducible] rW

/-- **The product's first two words**, from directive 3748 to 3790 or 3798. -/
theorem elem_head (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) {j : Nat} {L : SState} (hw : run code jr cutr 3748 (pD j).S = some [⟨[(.cmp .eq .W64 (.bin .and .W64 (rW j 0) (rW j 0)) (.lit 0), true)], L, .at 3798⟩, ⟨[(.cmp .eq .W64 (.bin .and .W64 (rW j 0) (rW j 0)) (.lit 0), false)], L, .at 3790⟩])
    (hL : HeadLeaf j L) (hw192 : w < 192) (hj : w / 64 = j) (h : AtElem' l w st.data) (hpc : st.pc = Host.addrOf (k + 3748)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ AtElem' l w z.data ∧ High (prods (coordinateBasis w) (ringFactor a l) (lw0 (coordinateBasis w * ringFactor a l)) (lw1 (coordinateBasis w * ringFactor a l))) z.data ∧ Acc z.data 0 ∧
      ((lw0 (coordinateBasis w * ringFactor a l) = 0 ∧ z.pc = Host.addrOf (k + 3798)) ∨ (lw0 (coordinateBasis w * ringFactor a l) ≠ 0 ∧ z.pc = Host.addrOf (k + 3790) ∧ reg z.data .r10 = lw0 (coordinateBasis w * ringFactor a l)))) st := by
  have hF : openFrame = 18056 := rfl
  have R := h.rows
  have B := R.built
  obtain ⟨t1, t2, t3, t4, -⟩ := tab_now E B.mid.kept
  obtain ⟨n0, x0, y0, u0, u0a, u0b⟩ := R.mm0
  obtain ⟨n1, x1, y1, u1, u1a, u1b⟩ := h.mm1
  obtain ⟨n2, x2, y2, u2, u2a, u2b⟩ := h.mm2
  obtain ⟨n3, x3, y3, u3, u3a, u3b⟩ := h.mm3
  let g := ghosts m0 openFrame [addrOf ".LCPI648_0", BitVec.ofNat 64 (24 * w), BitVec.ofNat 64 w, off tp (24 * (rowLen a * l + a.rest.length)), BitVec.ofNat 64 l, off e.1 24, BitVec.ofNat 64 tab0, BitVec.ofNat 64 tab1, lw0 (ringFactor a l), lw1 (ringFactor a l), lw2 (ringFactor a l)]
  have hrs : (pD j).regions g = frameReg m0 openFrame 0 :: [(addrOf ".LCPI648_0", 16)] := rfl
  obtain ⟨p0, p1⟩ := product_words (env := (pD j).envAt k g st.data) (s := ringFactor a l) hw192 hj rfl rfl rfl rfl rfl rfl
  obtain ⟨x0', x1', x2', -, x02, x12⟩ := elt_words (env := (pD j).envAt k g st.data) hw192 hj rfl
  have v := fun n ↦ (show (Sym.var n).eval ((pD j).envAt k g st.data) = g n from rfl)
  have xe := fun a b : Sym ↦ (show (xo a b).eval ((pD j).envAt k g st.data) = _ from xor64 _ _)
  have le := fun a b : Sym ↦ (show (cl a b).eval ((pD j).envAt k g st.data) = _ from clmul64 _ _)
  have he := fun a b : Sym ↦ (show (ch a b).eval ((pD j).envAt k g st.data) = _ from clmulhi64 _ _)
  have hst : ∀ z cs stp, (⟨cs, L, stp⟩ : Leaf).Holds ((pD j).envAt k g st.data) k z → LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own [] (pD j) g ⟨cs, L, stp⟩ st.data z.data →
      AtElem rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own tp q lp l w z.data ∧ High (prods (coordinateBasis w) (ringFactor a l) (lw0 (coordinateBasis w * ringFactor a l)) (lw1 (coordinateBasis w * ringFactor a l))) z.data ∧ Acc z.data 0 ∧ reg z.data .r10 = lw0 (coordinateBasis w * ringFactor a l) := fun z cs stp hl hK ↦ by
    exact ⟨⟨R.stay hK [(0, 648, 672)] hL.rsp hL.wr rfl (by decide +kernel) rfl (fun _ h ↦ h) (go_reg hl .r12 _ hL.r12 rfl) (two_mm hl .mm0 _ _ hL.mm0 rfl rfl), go_reg hl .rax _ hL.rax rfl, go_reg hl .rcx _ hL.rcx rfl, go_reg hl .rdi _ hL.rdi rfl,
        go_reg hl .r8 _ hL.r8 rfl, go_reg hl .r11 _ hL.r11 rfl, go_reg hl .rbp _ hL.rbp h.rbp, go_reg hl .r15 _ hL.r15 h.r15, two_mm hl .mm1 _ _ hL.mm1 rfl rfl, two_mm hl .mm2 _ _ hL.mm2 rfl (xe _ _), two_mm hl .mm3 _ _ hL.mm3 (xe _ _) (xe _ _)⟩,
      ⟨two_mm hl .mm4 _ _ hL.mm4 x02 x12, two_mm hl .mm5 _ _ hL.mm5 ((le _ _).trans (by rw [x0']; rfl)) ((he _ _).trans (by rw [x0']; rfl)), two_mm hl .mm6 _ _ hL.mm6 ((le _ _).trans (by rw [x1']; rfl)) ((he _ _).trans (by rw [x1']; rfl)), two_mm hl .mm7 _ _ hL.mm7 p0 p1⟩,
      ⟨go_reg hl .rdx _ hL.rdx rfl, go_reg hl .r9 _ hL.r9 rfl, go_reg hl .r14 _ hL.r14 rfl⟩, go_reg hl .r10 _ hL.r10 p0⟩
  have t1' : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 ((rW j 0).eval ((pD j).envAt k g st.data)) ((rW j 0).eval ((pD j).envAt k g st.data))) (BitVec.ofNat 64 0) = decide (lw0 (coordinateBasis w * ringFactor a l) = 0) := by rw [p0, zero64]
  have hsh : BinOp.shr.apply .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 6) = BitVec.ofNat 64 j := by
    rw [shrW _ (by decide)]
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_ushiftRight, natW (by omega), natW (by omega), Nat.shiftRight_eq_div_pow]
    exact hj
  have hali : BinOp.add.apply .W64 ((frameReg m0 openFrame 0).1 + BitVec.ofInt 64 8) (BinOp.mul.apply .W64 (BinOp.shr.apply .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 8)) = (frameReg m0 openFrame 0).1 + BitVec.ofInt 64 (8 + 8 * (j : Int)) := by
    rw [hsh, mulW, ← BitVec.ofNat_mul, addW, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, show (8 + 8 * (j : Int)) = ((8 + j * 8 : Nat) : Int) by omega, BitVec.ofInt_natCast]
  have hal : (BinOp.and.apply .W64 ((frameReg m0 openFrame 0).1 + BitVec.ofInt 64 648) (BitVec.ofNat 64 15)).toNat < 1 := by
    have := Target.al_ok E.home E.stack (o := 640) (by decide) (by omega)
    rw [← frame_slot (n := 0)] at this
    show (NativeRustcX64.Sym.ext .W64 (NativeRustcX64.Sym.low .W64 _ &&& NativeRustcX64.Sym.low .W64 _)).toNat < 1
    rw [ext64', low64', low64']
    exact this
  refine built_go (N := 0) (A := pD j) E B [] (fun _ hb ↦ (nomatch hb)) hw hrs ⟨t1, trivial⟩ (List.pairwise_singleton _ _) hpc rfl ⟨h.rax, h.rcx, h.rdi, h.r8, h.r11, R.r12, trivial⟩ ⟨t3, t4, trivial⟩ ⟨rfl, trivial⟩ ⟨hali, trivial⟩
    ⟨vec_two u0 u0a.symm u0b.symm, vec_two u1 u1a.symm u1b.symm, vec_two u2 u2a.symm ((xe _ _).trans u2b.symm), vec_two u3 ((xe _ _).trans u3a.symm) ((xe _ _).trans u3b.symm), trivial⟩ ⟨hal, align_ok t2, trivial⟩ ⟨trivial, trivial, trivial⟩ hr
    ⟨fun z hl hz hK ↦ ?_, fun z hl hz hK ↦ ?_, trivial⟩
  · obtain ⟨z1, z2, z3, -⟩ := hst z _ _ hl hK
    exact .done _ ⟨hz, z1, z2, z3, .inl ⟨of_decide_eq_true (t1'.symm.trans hl.2.1.1), hl.2.2⟩⟩
  · obtain ⟨z1, z2, z3, z4⟩ := hst z _ _ hl hK
    exact .done _ ⟨hz, z1, z2, z3, .inr ⟨of_decide_eq_false (t1'.symm.trans hl.2.1.1), hl.2.2, z4⟩⟩

end

section
attribute [local irreducible] rX rHi

/-- **The second word**, from directive 3798 to 3804 or 3812. -/
theorem elem_mid (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) {b s c : LeanVM.Parameters.E} {v7 v7' : BitVec 64} (h : AtElem' l w st.data) (hp : High (prods b s v7 v7') st.data) (ha : Acc st.data c) (hpc : st.pc = Host.addrOf (k + 3798)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ AtElem' l w z.data ∧ High (prods b s (BitVec.ofNat 64 tab0) (BitVec.ofNat 64 tab1)) z.data ∧ Acc z.data c ∧ ((v7' = 0 ∧ z.pc = Host.addrOf (k + 3812)) ∨ (v7' ≠ 0 ∧ z.pc = Host.addrOf (k + 3804) ∧ reg z.data .r10 = v7'))) st := by
  have R := h.rows
  have B := R.built
  obtain ⟨t1, t2, t3, t4, -⟩ := tab_now E B.mid.kept
  obtain ⟨n0, x0, y0, u0, u0a, u0b⟩ := R.mm0
  obtain ⟨n1, x1, y1, u1, u1a, u1b⟩ := h.mm1
  obtain ⟨n2, x2, y2, u2, u2a, u2b⟩ := h.mm2
  obtain ⟨n3, x3, y3, u3, u3a, u3b⟩ := h.mm3
  obtain ⟨n4, x4, y4, u4, u4a, u4b⟩ := hp.mm4
  obtain ⟨n5, x5, y5, u5, u5a, u5b⟩ := hp.mm5
  obtain ⟨n6, x6, y6, u6, u6a, u6b⟩ := hp.mm6
  obtain ⟨n7, x7, y7, u7, u7a, u7b⟩ := hp.mm7
  let g := ghosts m0 openFrame [addrOf ".LCPI648_0", BitVec.ofNat 64 tab0, BitVec.ofNat 64 tab1, v7, v7', x0.eval n0, y0.eval n0, x1.eval n1, y1.eval n1, x2.eval n2, y2.eval n2, x3.eval n3, y3.eval n3, x4.eval n4, y4.eval n4, x5.eval n5, y5.eval n5, x6.eval n6, y6.eval n6]
  have hrs : pE.regions g = frameReg m0 openFrame 0 :: [(addrOf ".LCPI648_0", 16)] := rfl
  have hst : ∀ z cs stp, (⟨cs, tE.S0, stp⟩ : Leaf).Holds (pE.envAt k g st.data) k z → LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own [] pE g ⟨cs, tE.S0, stp⟩ st.data z.data →
      AtElem' l w z.data ∧ High (prods b s (BitVec.ofNat 64 tab0) (BitVec.ofNat 64 tab1)) z.data ∧ Acc z.data c ∧ reg z.data .r10 = v7' := fun z cs stp hl hK ↦ by
    have kr := fun (r : Reg64) (h : tE.S0.reg r = some (.reg r)) ↦ go_reg hl r (.reg r) h rfl
    exact ⟨⟨R.stay hK [] (by dsimp only; decide +kernel) (by dsimp only; decide +kernel) rfl (by decide +kernel) rfl (fun _ h ↦ h) ((kr .r12 (by decide +kernel)).trans R.r12) (two_mm hl .mm0 (.var 23) (.var 24) (by dsimp only; decide +kernel) u0a u0b),
        (kr .rax (by decide +kernel)).trans h.rax, (kr .rcx (by decide +kernel)).trans h.rcx, (kr .rdi (by decide +kernel)).trans h.rdi, (kr .r8 (by decide +kernel)).trans h.r8, (kr .r11 (by decide +kernel)).trans h.r11, (kr .rbp (by decide +kernel)).trans h.rbp, (kr .r15 (by decide +kernel)).trans h.r15,
        two_mm hl .mm1 (.var 25) (.var 26) (by dsimp only; decide +kernel) u1a u1b, two_mm hl .mm2 (.var 27) (.var 28) (by dsimp only; decide +kernel) u2a u2b, two_mm hl .mm3 (.var 29) (.var 30) (by dsimp only; decide +kernel) u3a u3b⟩,
      ⟨two_mm hl .mm4 (.var 31) (.var 32) (by dsimp only; decide +kernel) u4a u4b, two_mm hl .mm5 (.var 33) (.var 34) (by dsimp only; decide +kernel) u5a u5b, two_mm hl .mm6 (.var 35) (.var 36) (by dsimp only; decide +kernel) u6a u6b, two_mm hl .mm7 (.var 19) (.var 20) (by dsimp only; decide +kernel) rfl rfl⟩,
      ⟨(kr .rdx (by decide +kernel)).trans ha.rdx, (kr .r9 (by decide +kernel)).trans ha.r9, (kr .r14 (by decide +kernel)).trans ha.r14⟩, go_reg hl .r10 (.var 22) (by dsimp only; decide +kernel) rfl⟩
  refine built_go (N := 0) E B [] (fun _ hb ↦ (nomatch hb)) tE hrs ⟨t1, trivial⟩ (List.pairwise_singleton _ _) hpc rfl trivial ⟨t3, t4, trivial⟩ ⟨rfl, trivial⟩ trivial
    ⟨vec_two u7 u7a.symm u7b.symm, vec_two u0 rfl rfl, vec_two u1 rfl rfl, vec_two u2 rfl rfl, vec_two u3 rfl rfl, vec_two u4 rfl rfl, vec_two u5 rfl rfl, vec_two u6 rfl rfl, trivial⟩ ⟨align_ok t2, trivial⟩ ⟨trivial, trivial, trivial⟩ hr
    ⟨fun z hl hz hK ↦ ?_, fun z hl hz hK ↦ ?_, trivial⟩
  · obtain ⟨z1, z2, z3, -⟩ := hst z _ _ hl hK
    exact .done _ ⟨hz, z1, z2, z3, .inl ⟨of_decide_eq_true ((zero64 v7').symm.trans hl.2.1.1), hl.2.2⟩⟩
  · obtain ⟨z1, z2, z3, z4⟩ := hst z _ _ hl hK
    exact .done _ ⟨hz, z1, z2, z3, .inr ⟨of_decide_eq_false ((zero64 v7').symm.trans hl.2.1.1), hl.2.2, z4⟩⟩

omit [Host] in
theorem two_syms {v : Option (List Sym)} (h : v.map List.length = some 2) : ∃ x y, v = some [x, y] := by
  obtain ⟨ls, rfl, h2⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp h2
  exact ⟨x, y, rfl⟩

/-- **The third word**, from directive 3812 to 3832 or 3740. -/
theorem elem_third (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) {b c : LeanVM.Parameters.E} (h : AtElem' l w st.data) (hp : High (prods b (ringFactor a l) (BitVec.ofNat 64 tab0) (BitVec.ofNat 64 tab1)) st.data) (ha : Acc st.data c) (hpc : st.pc = Host.addrOf (k + 3812)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ AtElem' l w z.data ∧ (∃ V, High V z.data) ∧ Acc z.data c ∧
      ((lw2 (b * ringFactor a l) = 0 ∧ z.pc = Host.addrOf (k + 3740)) ∨ (lw2 (b * ringFactor a l) ≠ 0 ∧ z.pc = Host.addrOf (k + 3832) ∧ reg z.data .r10 = lw2 (b * ringFactor a l)))) st := by
  have R := h.rows
  have B := R.built
  obtain ⟨n0, x0, y0, u0, u0a, u0b⟩ := R.mm0
  obtain ⟨n1, x1, y1, u1, u1a, u1b⟩ := h.mm1
  obtain ⟨n2, x2, y2, u2, u2a, u2b⟩ := h.mm2
  obtain ⟨n3, x3, y3, u3, u3a, u3b⟩ := h.mm3
  obtain ⟨n4, x4, y4, u4, u4a, u4b⟩ := hp.mm4
  obtain ⟨n5, x5, y5, u5, u5a, u5b⟩ := hp.mm5
  obtain ⟨n6, x6, y6, u6, u6a, u6b⟩ := hp.mm6
  obtain ⟨n7, x7, y7, u7, u7a, u7b⟩ := hp.mm7
  let g := ghosts m0 openFrame [a.stackVec, x3.eval n3, y3.eval n3, x4.eval n4, y4.eval n4, x5.eval n5, y5.eval n5, x6.eval n6, y6.eval n6, BitVec.ofNat 64 tab0, BitVec.ofNat 64 tab1, x0.eval n0, y0.eval n0, x1.eval n1, y1.eval n1, x2.eval n2, y2.eval n2]
  have hrs : pF.regions g = frameReg m0 openFrame 16 :: [] := rfl
  have p2 := product_third (env := pF.envAt k g st.data) (b := b) (s := ringFactor a l) u3a u4a u5a u5b u6a u6b rfl rfl
  have hst : ∀ L : SState, (L = tF.S0 ∨ L = tF.S1) → ∀ z cs stp, (⟨cs, L, stp⟩ : Leaf).Holds (pF.envAt k g st.data) k z → LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own [] pF g ⟨cs, L, stp⟩ st.data z.data →
      AtElem' l w z.data ∧ (∃ V, High V z.data) ∧ Acc z.data c := fun L hL z cs stp hl hK ↦ by
    have kr := fun (r : Reg64) (h0 : tF.S0.reg r = some (.reg r)) (h1 : tF.S1.reg r = some (.reg r)) ↦ go_reg hl r (.reg r) (hL.elim (fun e ↦ e ▸ h0) fun e ↦ e ▸ h1) rfl
    have kv := fun (r : RegMm) (i j : Nat) (h0 : tF.S0.vreg r = some [.var i, .var j]) (h1 : tF.S1.vreg r = some [.var i, .var j]) ↦ hL.elim (fun e : L = tF.S0 ↦ (show L.vreg r = _ from e ▸ h0)) fun e ↦ e ▸ h1
    have hsp : L.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)) := hL.elim (fun e ↦ e ▸ (by decide +kernel)) fun e ↦ e ▸ (by decide +kernel)
    have hwr : writesWithin L [] = true := hL.elim (fun e ↦ e ▸ (by decide +kernel)) fun e ↦ e ▸ (by decide +kernel)
    have h15 : L.reg .r15 = some (.var 18) := hL.elim (fun e ↦ e ▸ (by decide +kernel)) fun e ↦ e ▸ (by decide +kernel)
    have hv := fun (r : RegMm) (h0 : (tF.S0.vreg r).map List.length = some 2) (h1 : (tF.S1.vreg r).map List.length = some 2) ↦ two_syms (hL.elim (fun e : L = tF.S0 ↦ (show (L.vreg r).map List.length = some 2 from e ▸ h0)) fun e ↦ e ▸ h1)
    obtain ⟨x4', y4', h4⟩ := hv .mm4 (by decide +kernel) (by decide +kernel)
    obtain ⟨x5', y5', h5⟩ := hv .mm5 (by decide +kernel) (by decide +kernel)
    exact ⟨⟨R.stay hK [] hsp hwr rfl (by decide +kernel) rfl (fun _ h ↦ h) ((kr .r12 (by decide +kernel) (by decide +kernel)).trans R.r12) (two_mm hl .mm0 _ _ (kv .mm0 29 30 (by decide +kernel) (by decide +kernel)) u0a u0b),
        (kr .rax (by decide +kernel) (by decide +kernel)).trans h.rax, (kr .rcx (by decide +kernel) (by decide +kernel)).trans h.rcx, (kr .rdi (by decide +kernel) (by decide +kernel)).trans h.rdi, (kr .r8 (by decide +kernel) (by decide +kernel)).trans h.r8,
        (kr .r11 (by decide +kernel) (by decide +kernel)).trans h.r11, (kr .rbp (by decide +kernel) (by decide +kernel)).trans h.rbp, go_reg hl .r15 _ h15 rfl,
        two_mm hl .mm1 _ _ (kv .mm1 31 32 (by decide +kernel) (by decide +kernel)) u1a u1b, two_mm hl .mm2 _ _ (kv .mm2 33 34 (by decide +kernel) (by decide +kernel)) u2a u2b, two_mm hl .mm3 _ _ (kv .mm3 19 20 (by decide +kernel) (by decide +kernel)) u3a u3b⟩,
      ⟨fun | 0 => (x4'.eval _, y4'.eval _) | 1 => (x5'.eval _, y5'.eval _) | 2 => (x6.eval n6, y6.eval n6) | 3 => (BitVec.ofNat 64 tab0, BitVec.ofNat 64 tab1), two_mm hl .mm4 _ _ h4 rfl rfl, two_mm hl .mm5 _ _ h5 rfl rfl, two_mm hl .mm6 _ _ (kv .mm6 25 26 (by decide +kernel) (by decide +kernel)) rfl rfl, two_mm hl .mm7 _ _ (kv .mm7 27 28 (by decide +kernel) (by decide +kernel)) rfl rfl⟩,
      ⟨(kr .rdx (by decide +kernel) (by decide +kernel)).trans ha.rdx, (kr .r9 (by decide +kernel) (by decide +kernel)).trans ha.r9, (kr .r14 (by decide +kernel) (by decide +kernel)).trans ha.r14⟩⟩
  have t1 : CmpOp.eq.apply .W64 (rX.eval (pF.envAt k g st.data)) ((zS rHi).eval (pF.envAt k g st.data)) = decide (lw2 (b * ringFactor a l) = 0) := by
    rw [eqW, ← p2]
    exact decide_eq_decide.mpr ⟨fun h ↦ by rw [h, BitVec.xor_self]; rfl, fun h ↦ by simpa [BitVec.xor_assoc] using congrArg (· ^^^ (zS rHi).eval (pF.envAt k g st.data)) h⟩
  refine built_go (A := pF) E B [] (fun _ hb ↦ (nomatch hb)) walkF hrs trivial .nil hpc rfl trivial ⟨word_in (n := 16) (B.late (o := 16) (v := a.stackVec.toNat) (by simp [openLate])) rfl, trivial⟩ trivial trivial
    ⟨vec_two u3 rfl rfl, vec_two u4 rfl rfl, vec_two u5 rfl rfl, vec_two u6 rfl rfl, vec_two u7 u7a.symm u7b.symm, vec_two u0 rfl rfl, vec_two u1 rfl rfl, vec_two u2 rfl rfl, trivial⟩ trivial ⟨trivial, trivial, trivial⟩ hr
    ⟨fun z hl hz hK ↦ ?_, fun z hl hz hK ↦ ?_, trivial⟩
  · obtain ⟨z1, z2, z3⟩ := hst _ (.inl rfl) z _ _ hl hK
    exact .done _ ⟨hz, z1, z2, z3, .inl ⟨of_decide_eq_true (t1.symm.trans hl.2.1.1), hl.2.2⟩⟩
  · obtain ⟨z1, z2, z3⟩ := hst _ (.inr rfl) z _ _ hl hK
    exact .done _ ⟨hz, z1, z2, z3, .inr ⟨of_decide_eq_false (t1.symm.trans hl.2.1.1), hl.2.2, go_reg hl .r10 (xo rX (zS rHi)) (by decide +kernel) ((xor64 _ _).trans p2)⟩⟩

end

local notation "product" => coordinateBasis w * ringFactor a l

/-- **The three words of element `w`**, from directive 3748 to 3740. -/
theorem elem_sum (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hw : w < 192) (h : AtElem' l w st.data) (hpc : st.pc = Host.addrOf (k + 3748)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 3740) ∧ AtElem' l w z.data ∧ Acc z.data ((openRing a).apply (coordinateBasis w * ringFactor a l))) st := by
  have h1 : Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ AtElem' l w z.data ∧ High (prods (coordinateBasis w) (ringFactor a l) (lw0 product) (lw1 product)) z.data ∧ Acc z.data 0 ∧
      ((lw0 product = 0 ∧ z.pc = Host.addrOf (k + 3798)) ∨ (lw0 product ≠ 0 ∧ z.pc = Host.addrOf (k + 3790) ∧ reg z.data .r10 = lw0 product))) st := by
    have : w / 64 = 0 ∨ w / 64 = 1 ∨ w / 64 = 2 := by omega
    rcases this with hj | hj | hj
    · exact elem_head E walkD0 leafD0 hw hj h hpc hr
    · exact elem_head E walkD1 leafD1 hw hj h hpc hr
    · exact elem_head E walkD2 leafD2 hw hj h hpc hr
  rw [apply_words]
  refine h1.bind fun z ⟨hz, z1, z2, z3, z4⟩ ↦ ?_
  have h2 : Eventually (step1 Host.exe) (fun y ↦ Reaches s0 y ∧ y.pc = Host.addrOf (k + 3798) ∧ AtElem' l w y.data ∧ High (prods (coordinateBasis w) (ringFactor a l) (lw0 product) (lw1 product)) y.data ∧ Acc y.data (0 + bitSum (openRing a).weights 0 (lw0 product))) z := by
    rcases z4 with ⟨h0, hp⟩ | ⟨h0, hp, h10⟩
    · exact .done _ ⟨hz, hp, z1, z2, by rw [h0, bitSum_zero, add_zero]; exact z3⟩
    · exact bits_done E tU leafU rfl rfl (by decide) (by decide) h0 z1 z2 z3 h10 hp hz
  refine h2.bind fun y ⟨hy, hp, y1, y2, y3⟩ ↦ (elem_mid E y1 y2 y3 hp hy).bind fun z ⟨hz, z1, z2, z3, z4⟩ ↦ ?_
  rw [zero_add] at z3
  have h3 : Eventually (step1 Host.exe) (fun y ↦ Reaches s0 y ∧ y.pc = Host.addrOf (k + 3812) ∧ AtElem' l w y.data ∧ High (prods (coordinateBasis w) (ringFactor a l) (BitVec.ofNat 64 tab0) (BitVec.ofNat 64 tab1)) y.data ∧
      Acc y.data (bitSum (openRing a).weights 0 (lw0 product) + bitSum (openRing a).weights 64 (lw1 product))) z := by
    rcases z4 with ⟨h0, hp⟩ | ⟨h0, hp, h10⟩
    · exact .done _ ⟨hz, hp, z1, z2, by rw [h0, bitSum_zero, add_zero]; exact z3⟩
    · exact bits_done E tV leafV rfl rfl (by decide) (by decide) h0 z1 z2 z3 h10 hp hz
  refine h3.bind fun y ⟨hy, hp, y1, y2, y3⟩ ↦ (elem_third E y1 y2 y3 hp hy).bind fun z ⟨hz, z1, ⟨V, z2⟩, z3, z4⟩ ↦ ?_
  rcases z4 with ⟨h0, hp⟩ | ⟨h0, hp, h10⟩
  · exact .done _ ⟨hz, hp, z1, by rw [h0, bitSum_zero, add_zero]; exact z3⟩
  · exact (bits_done E tW leafW rfl rfl (by decide) (by decide) h0 z1 z2 z3 h10 hp hz).mono fun u ⟨u1, u2, u3, _, u5⟩ ↦ ⟨u1, u2, u3, u5⟩

/-- **One element of the ring is stored**, from directive 3748 back to it, or to 3688. -/
theorem elem_step (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (hl : l < 64) (hw : w < 192) (h : AtElem' l w st.data) (hpc : st.pc = Host.addrOf (k + 3748)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ AtElem' l (w + 1) z.data ∧ ((w + 1 = 192 ∧ z.pc = Host.addrOf (k + 3688)) ∨ (w + 1 < 192 ∧ z.pc = Host.addrOf (k + 3748)))) st := by
  refine (elem_sum E hw h hpc hr).bind fun y ⟨hy, hpy, h, ha⟩ ↦ ?_
  have b1 := (Blocks.stack_facts E.pre).1
  have hm : maxStackedClaims = 512 := rfl
  have hrl : rowLen a = a.rest.length + 192 := rfl
  have hpl := row_place (a := a) hl
  have hval := table_ring b1 hl hw
  generalize (openRing a).apply (coordinateBasis w * ringFactor a l) = v at ha hval
  have R := h.rows
  have hu : rowLen a * l + a.rest.length + w < cellCount a := by omega
  obtain ⟨C1, hto, -⟩ := cell_seen E R hu
  obtain ⟨n0, x0, y0, u0, u0a, u0b⟩ := R.mm0
  obtain ⟨n1, x1, y1, u1, u1a, u1b⟩ := h.mm1
  obtain ⟨n2, x2, y2, u2, u2a, u2b⟩ := h.mm2
  obtain ⟨n3, x3, y3, u3, u3a, u3b⟩ := h.mm3
  let g := ghosts m0 openFrame [off tp (24 * (rowLen a * l + a.rest.length + w)), BitVec.ofNat 64 (24 * w), BitVec.ofNat 64 w, off tp (24 * (rowLen a * l + a.rest.length)), lw0 v, lw1 v, lw2 v, x0.eval n0, y0.eval n0, x1.eval n1, y1.eval n1, x2.eval n2, y2.eval n2, x3.eval n3, y3.eval n3]
  have hrs : pG.regions g = frameReg m0 openFrame 16 :: [(off tp (24 * (rowLen a * l + a.rest.length + w)), 24)] := rfl
  have e24 : BinOp.add.apply .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 (24 * w)) = BitVec.ofNat 64 (24 * (w + 1)) := by rw [addW, ← BitVec.ofNat_add]; exact congrArg _ (by omega)
  have hst : ∀ z cs stp, (⟨cs, tG.S0, stp⟩ : Leaf).Holds (pG.envAt k g y.data) k z → LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own [(tp, 24 * cellCount a)] pG g ⟨cs, tG.S0, stp⟩ y.data z.data → AtElem' l (w + 1) z.data := fun z cs stp hl hK ↦ by
    have k0 := go_word' hl (r := 1) (o := 0) rfl (.var 22) (by dsimp only; decide +kernel) (x := lw0 v) rfl
    have k1 := go_word' hl (r := 1) (o := 8) rfl (.var 23) (by dsimp only; decide +kernel) (x := lw1 v) rfl
    have k2 := go_word' hl (r := 1) (o := 16) rfl (.var 24) (by dsimp only; decide +kernel) (x := lw2 v) rfl
    have hnew : EAt z.data.dmem (off tp (24 * (rowLen a * l + a.rest.length + w))) v := ProverAsm.Whir.X64.FoldRows.eAt_of_limbs fun j ↦ by
      match j with
      | 0 => exact usizeAt_of_wordAt k0 (BitVec.isLt _)
      | 1 => exact usizeAt_of_wordAt k1 (BitVec.isLt _)
      | 2 => exact usizeAt_of_wordAt k2 (BitVec.isLt _)
    have kr := fun (r : Reg64) (h : tG.S0.reg r = some (.reg r)) ↦ go_reg hl r (.reg r) h rfl
    exact ⟨R.put E hu hK 1 (by decide) rfl (by dsimp only; decide +kernel) (by dsimp only; decide +kernel) rfl (hval ▸ hnew) ((kr .r12 (by decide +kernel)).trans R.r12) (two_mm hl .mm0 (.var 25) (.var 26) (by dsimp only; decide +kernel) u0a u0b),
      go_reg hl .rax (.bin .add .W64 (.lit 24) (.var 19)) (by dsimp only; decide +kernel) e24, go_reg hl .rcx (.bin .add .W64 (.var 20) (.lit 1)) (by dsimp only; decide +kernel) ((addW _ _).trans (BitVec.ofNat_add _ _).symm),
      go_reg hl .rdi (.var 21) (by dsimp only; decide +kernel) rfl, (kr .r8 (by decide +kernel)).trans h.r8, (kr .r11 (by decide +kernel)).trans h.r11, (kr .rbp (by decide +kernel)).trans h.rbp, (kr .r15 (by decide +kernel)).trans h.r15,
      two_mm hl .mm1 (.var 27) (.var 28) (by dsimp only; decide +kernel) u1a u1b, two_mm hl .mm2 (.var 29) (.var 30) (by dsimp only; decide +kernel) u2a u2b, two_mm hl .mm3 (.var 31) (.var 32) (by dsimp only; decide +kernel) u3a u3b⟩
  have t1 : CmpOp.eq.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 (24 * w))) (BitVec.ofNat 64 4608) = decide (w + 1 = 192) := by
    rw [e24, eqN (by omega) (by decide)]
    exact decide_eq_decide.mpr (by omega)
  refine built_go E R.built [(tp, 24 * cellCount a)] (fun b hb ↦ List.mem_singleton.mp hb ▸ hto) tG hrs ⟨C1, trivial⟩ (List.pairwise_singleton _ _) hpy rfl ⟨h.rax, h.rcx, h.rdi, ha.rdx, ha.r9, ha.r14, trivial⟩ trivial trivial ⟨?_, trivial⟩
    ⟨vec_two u0 rfl rfl, vec_two u1 rfl rfl, vec_two u2 rfl rfl, vec_two u3 rfl rfl, trivial⟩ trivial ⟨trivial, trivial, trivial⟩ hy
    ⟨fun z hl hz hK ↦ .done _ ⟨hz, hst z _ _ hl hK, .inl ⟨of_decide_eq_true (t1.symm.trans hl.2.1.1), hl.2.2⟩⟩, fun z hl hz hK ↦ .done _ ⟨hz, hst z _ _ hl hK, .inr ⟨?_, hl.2.2⟩⟩, trivial⟩
  · show BinOp.add.apply .W64 (off tp (24 * (rowLen a * l + a.rest.length))) (BitVec.ofNat 64 (24 * w)) = off tp (24 * (rowLen a * l + a.rest.length + w)) + BitVec.ofInt 64 0
    rw [int0, addW, Nat.mul_add _ _ w, ← off_off]
  · have := of_decide_eq_false (t1.symm.trans hl.2.1.1)
    omega

/-- **All 192 elements of the ring in row `l`**, from directive 3748 to 3688. -/
theorem elems_done (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (hl : l < 64) (h : AtElem' l 0 st.data) (hpc : st.pc = Host.addrOf (k + 3748)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 3688) ∧ AtElem' l 192 z.data) st := by
  have loop : ∀ n w, 192 - w = n → w < 192 → ∀ y, Reaches s0 y → y.pc = Host.addrOf (k + 3748) → AtElem' l w y.data → Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 3688) ∧ AtElem' l 192 z.data) y := fun n ↦ by
    induction n with
    | zero => exact fun w h1 h2 ↦ absurd h1 (by omega)
    | succ n ih =>
      intro w h1 h2 y hy hpy h
      refine (elem_step E hn hl h2 h hpy hy).bind fun z ⟨hz, h', hx⟩ ↦ ?_
      rcases hx with ⟨he, hpz⟩ | ⟨hlt, hpz⟩
      · exact .done _ ⟨hz, hpz, he ▸ h'⟩
      · exact ih (w + 1) (by omega) hlt z hz hpz h'
  exact loop _ 0 rfl (by decide) st hr hpc h

end

#guard_axioms elem_sum
#guard_axioms elems_done

end ProverAsm.Whir.Open.Table
