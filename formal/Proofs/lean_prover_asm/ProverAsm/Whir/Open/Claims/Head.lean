module

public import ProverAsm.Whir.Open.Claims.Kit
import all ProverAsm.Whir.Open.Claims.Walks
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Heavy

/-!
# The claims' loop: from directive 2532 to the first claim, and from one claim to the next (x86-64)

`claims_enter`: without a claim besides the ring's the code is at 2986 (`AtClaims`), else at 2584 with no claim in. `claims_next`: from 2582 to the next claim or to 2986.
-/

namespace ProverAsm.Whir.Open.Claims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] claimsAfter openClaims openPowers equalBlocks

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m : MachineData} {k i : Nat}
  {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState}

/-- Two claims' places are different. -/
theorem claimPtr_ne (hn : a.rest.length + 1 ≤ maxStackedClaims) (hi : i < a.rest.length) : claimPtr a i ≠ claimPtr a a.rest.length := fun h ↦ by
  have hm : maxStackedClaims = 512 := rfl
  have := congrArg (fun x : BitVec 64 ↦ (x - a.claims).toNat) h
  simp only [claimPtr, off, BitVec.add_comm a.claims, BitVec.add_sub_cancel] at this
  rw [natW (by omega), natW (by omega)] at this
  omega

/-- `32 * x` is a size, as the code tests it. -/
theorem size_ok (env : Env) {x : Nat} (hx : x < 31) (h : env.vars 18 = BitVec.ofNat 64 x) : (SBool.not (.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.lit 9223372036854775800) (.ite (.and (.not (.cmp .ult .W64 (.bin .shl .W64 (.var 18) (.lit 5)) (.lit 9223372036854775800)))
      (.not (.cmp .eq .W64 (.bin .shl .W64 (.var 18) (.lit 5)) (.lit 9223372036854775800)))) (.lit 1) (.lit 0))) (.bin .merge .W8 (.bin .shr .W64 (.var 18) (.lit 59))
        (.ite (.not (.cmp .eq .W64 (.bin .shr .W64 (.var 18) (.lit 59)) (.lit 0))) (.lit 1) (.lit 0)))) (.lit 0))).eval env = false := by
  simp only [SBool.eval, Sym.eval, h]
  clear h
  revert x
  decide

/-- **The loop is done.** -/
theorem at_claims (h : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [] (loopTerms a a.rest.length) (claimsAfter a a.rest.length).2.1.toList (varWords a ++ (midWords a pw).drop 2) m)
    (r15 : reg m .r15 = a.stackVec) (rdi : WordAt m.dmem (ofr m0 5256) 8 (reg m .rdi).toNat) (rax : (reg m .rax).toNat = (claimsAfter a a.rest.length).1.size) (rbp : (reg m .rbp).toNat = openLane a - lowVarsMax) :
    AtClaims rt S σ T pool wp tb cell sc a m0 σ' own m lines e pt pw ct cw := by
  have e1 : loopTerms a a.rest.length = claimsTerms a := by unfold loopTerms claimsTerms; rw [claimsAfter_all]
  rw [e1] at h
  rw [claimsAfter_all] at h rax
  exact ⟨mid_of_built h rfl rfl, h.terms, h.lanes, r15, rdi, rax, rbp⟩

/-- **From directive 2532** to 2986, or to the first claim at 2584. -/
theorem claims_enter (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (h : AtEmpty rt S σ T pool wp tb cell sc a m0 σ' own st.data lines e pt pw ct cw)
    (hpc : st.pc = Host.addrOf (k + 2532)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ ((z.pc = Host.addrOf (k + 2986) ∧ AtClaims rt S σ T pool wp tb cell sc a m0 σ' own z.data lines e pt pw ct cw) ∨
      (z.pc = Host.addrOf (k + 2584) ∧ 0 < a.rest.length ∧ AtClaim rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own 0 z.data))) st := by
  obtain ⟨b1, b2, -⟩ := Blocks.stack_facts E.pre
  have hm : maxStackedClaims = 512 := rfl
  have hlane : openLane a = a.μ - 6 := rfl
  have B : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [] (loopTerms a 0) (claimsAfter a 0).2.1.toList (varWords a ++ midWords a pw) st.data := by
    rw [loop_zero, claimsAfter_zero]
    exact built_of_mid h.mid rfl rfl h.terms h.lanes
  let g := ghosts m0 openFrame [BitVec.ofNat 64 a.μ, BitVec.ofNat 64 (openLane a), a.stackVec, BitVec.ofNat 64 a.rest.length, a.claims]
  have hrs : tH.regions g = frameReg m0 openFrame 16 :: [] := rfl
  have rg : ∀ {r : Reg64} {n : Nat}, (reg st.data r).toNat = n → reg st.data r = BitVec.ofNat 64 n := fun h ↦ by rw [← h, ofW]
  have z21 : CmpOp.eq.apply .W64 (BitVec.ofNat 64 a.rest.length) (BitVec.ofNat 64 0) = decide (a.rest.length = 0) := eqN (by omega) (by decide)
  have s10 : ∀ {x : Nat}, 10 ≤ x → x ≤ 30 → BinOp.sub.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 10) = BitVec.ofNat 64 (x - 10) := fun h1 h2 ↦ Blocks.sub_num h1 (by omega)
  have sl5 : ∀ {x : Nat}, x ≤ 30 → BinOp.shl.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * x) := fun hx ↦ by
    rw [shlW _ (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, natW (by omega), natW (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) wH hrs trivial .nil hpc rfl
    ⟨rg h.rcx, rg h.rdx, rg h.rsi, rg h.rbx, h.r15, trivial⟩ ⟨word_in (n := 16) (B.late (o := 18064) (v := a.rest.length) (by simp [openLate])) (natW (by omega)), word_in (n := 16) (B.word (o := 128) (v := a.claims.toNat) (by simp [midWords])) rfl, trivial⟩
    trivial trivial trivial trivial ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hr ⟨fun z hl hz hK ↦ ?_, fun z hl _ _ ↦ ?_, fun z hl _ _ ↦ ?_, fun z hl _ _ ↦ ?_, fun z hl hz hK ↦ ?_, trivial⟩
  · have h0 : a.rest.length = 0 := of_decide_eq_true (z21.symm.trans hl.2.1.1)
    refine .done _ ⟨hz, .inl ⟨hl.2.2, at_claims (by rw [h0]; exact B.leaf hK (fun _ hb ↦ (nomatch hb)) [] (by decide +kernel) (by decide +kernel) (by exact fun _ h ↦ (nomatch h)) (by decide +kernel) rfl (by
      intro w hw; simp only [List.mem_append] at hw ⊢; exact hw.imp_right List.mem_of_mem_drop)) ?_ ?_ ?_ ?_⟩⟩
    · exact go_reg hl .r15 (.var 20) (by decide +kernel) rfl
    · rw [go_reg hl .rdi (.lit 8) (by decide +kernel) rfl]
      obtain ⟨-, k2, -⟩ := hK (o := 8) (f' := openFrame) [] (by decide +kernel) (by omega) (by decide +kernel) (fun _ h ↦ (nomatch h))
      exact k2.word (by decide +kernel) (by decide) h.buf
    · rw [go_reg hl .rax (.lit 0) (by decide +kernel) rfl, h0, claimsAfter_zero]; rfl
    · rw [go_reg hl .rbp (.bin .sub .W64 (.var 19) (.lit 10)) (by decide +kernel) (s10 (x := openLane a) (by omega) (by omega)), natW (by omega)]; rfl
  · -- `32 * μ` is a size.
    exfalso
    have hc := hl.2.1.1
    exact absurd (hc.symm.trans (size_ok _ (by omega) rfl)) (by decide)
  · exfalso
    have hc : CmpOp.ult.apply .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 10) = true := hl.2.1.1
    rw [ultW, natW (by omega), natW (by decide), decide_eq_true_iff] at hc
    omega
  · exfalso
    have hc : CmpOp.ult.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 10)) (BinOp.sub.apply .W64 (BitVec.ofNat 64 (openLane a)) (BitVec.ofNat 64 10)) = true := hl.2.1.1
    rw [s10 (by omega) b2, s10 (by omega) (by omega), ultW, natW (by omega), natW (by omega), decide_eq_true_iff] at hc
    omega
  · have h0 : a.rest.length ≠ 0 := by
      have hc : CmpOp.eq.apply .W64 (BitVec.ofNat 64 a.rest.length) (BitVec.ofNat 64 0) = false := hl.2.1.2.2.2.1
      exact of_decide_eq_false (z21.symm.trans hc)
    have hB := B.leaf (more' := (144, pw.1.toNat + 24) :: varWords a ++ (midWords a pw).drop 2) hK (fun _ hb ↦ (nomatch hb)) [(0, 32, 40), (0, 64, 72), (0, 160, 168), (0, 96, 104), (0, 72, 80), (0, 176, 184)] (by decide +kernel) (by decide +kernel)
      (frame_writes (by decide +kernel)) (by decide +kernel) rfl (by
        intro w hw
        simp only [midWords, varWords, List.mem_append, List.mem_cons, List.drop_succ_cons, List.drop_zero] at hw ⊢
        tauto)
    have w24 := go_word hrs hl 24 (.bin .shl .W64 (.var 18) (.lit 5)) (n := 32 * a.μ) (by decide +kernel) ((congrArg _ (sl5 b2)).trans (natW (by omega)))
    have w152 := go_word hrs hl 152 (.bin .shl .W64 (.var 19) (.lit 5)) (n := 32 * openLane a) (by decide +kernel) ((congrArg _ (sl5 (by omega))).trans (natW (by omega)))
    have w56 := go_word hrs hl 56 (.lit 320) (n := 320) (by decide +kernel) rfl
    have w64 := go_word hrs hl 64 (.bin .sub .W64 (.var 19) (.lit 10)) (n := openLane a - 10) (by decide +kernel) ((congrArg _ (s10 (x := openLane a) (by omega) (by omega))).trans (natW (by omega)))
    have w88 := go_word hrs hl 88 (.bin .sub .W64 (.bin .sub .W64 (.var 18) (.lit 10)) (.bin .sub .W64 (.var 19) (.lit 10))) (n := 6) (by decide +kernel) (by
      show (BinOp.sub.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 10)) (BinOp.sub.apply .W64 (BitVec.ofNat 64 (openLane a)) (BitVec.ofNat 64 10))).toNat = 6
      rw [s10 (by omega) b2, s10 (by omega) (by omega), Blocks.sub_num (by omega) (by omega), natW (by omega)]
      omega)
    have w168 := go_word hrs hl 168 (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 21) (.lit 56))) (n := (claimPtr a a.rest.length).toNat) (by decide +kernel) (by
      show (BinOp.add.apply .W64 a.claims (BinOp.mul.apply .W64 (BitVec.ofNat 64 a.rest.length) (BitVec.ofNat 64 56))).toNat = _
      rw [addW, mulW, claimPtr, off, Nat.mul_comm 56, BitVec.ofNat_mul])
    refine .done _ ⟨hz, .inr ⟨hl.2.2, by omega, ⟨(((((hB.add w24).add w168).add w64).add w88).add w152).add w56 |>.sub fun w hw ↦ ?_, ?_, ?_, ?_⟩⟩⟩
    · simp only [loopWords, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      tauto
    · exact go_reg hl .r12 (.lit 0) (by decide +kernel) rfl
    · exact go_reg hl .r14 (.var 22) (by decide +kernel) (by show a.claims = off a.claims (56 * 0); rw [Nat.mul_zero, off_zero])
    · exact go_reg hl .r15 (.var 20) (by decide +kernel) rfl

/-- **From directive 2582**: the next claim, or the end of the loop. -/
theorem claims_next (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (hi : i < a.rest.length)
    (h : AtClaim rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own (i + 1) st.data) (hpc : st.pc = Host.addrOf (k + 2582)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ ((z.pc = Host.addrOf (k + 2986) ∧ AtClaims rt S σ T pool wp tb cell sc a m0 σ' own z.data lines e pt pw ct cw) ∨
      (z.pc = Host.addrOf (k + 2584) ∧ i + 1 < a.rest.length ∧ AtClaim rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own (i + 1) z.data))) st := by
  have hm : maxStackedClaims = 512 := rfl
  obtain ⟨b1, b2, -⟩ := Blocks.stack_facts E.pre
  have hlane : openLane a = a.μ - 6 := rfl
  have B := h.built
  obtain ⟨gp, hv⟩ := B.terms.1
  have w1 := ProverAsm.Bus.X64.wordAt_of_usizeAt hv.2.1
  have w2 := ProverAsm.Bus.X64.wordAt_of_usizeAt hv.2.2.1
  rw [ofr_off] at w1 w2
  have hsz := (after_sizes (a := a) (i := i + 1) b1 (by omega)).gamma
  have hgl : (loopTerms a (i + 1)).gamma.toList.length = (claimsAfter a (i + 1)).1.size := Array.length_toList
  rw [hgl] at w2
  have hb : (claimsAfter a (i + 1)).1.size < 2 ^ 64 := w2.2 ▸ wordOf_lt_pow _ _ 8
  let g := ghosts m0 openFrame [claimPtr a (i + 1), BitVec.ofNat 64 (i + 1), a.stackVec, claimPtr a a.rest.length, gp, BitVec.ofNat 64 (claimsAfter a (i + 1)).1.size, BitVec.ofNat 64 (openLane a - 10)]
  have hrs : tR.regions g = frameReg m0 openFrame 16 :: [] := rfl
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) wR hrs trivial .nil hpc rfl ⟨h.r14, h.r12, h.r15, trivial⟩
    ⟨word_in (n := 16) (B.word (o := 168) (v := (claimPtr a a.rest.length).toNat) (by simp [loopWords])) rfl, word_in (n := 16) (o := 5256) w1 rfl, word_in (n := 16) (o := 5264) w2 (natW hb), word_in (n := 16) (B.word (o := 64) (v := openLane a - 10) (by simp [loopWords])) (natW (by omega)), trivial⟩
    trivial trivial trivial trivial ⟨trivial, trivial, trivial⟩ hr ⟨fun z hl hz hK ↦ ?_, fun z hl hz hK ↦ ?_, trivial⟩
  · have h0 : claimPtr a (i + 1) = claimPtr a a.rest.length := of_decide_eq_true ((eqW _ _).symm.trans hl.2.1.1)
    have hlast : i + 1 = a.rest.length := by
      by_contra hx
      exact claimPtr_ne hn (show i + 1 < a.rest.length by omega) h0
    refine .done _ ⟨hz, .inl ⟨hl.2.2, at_claims ?_ ?_ ?_ ?_ ?_⟩⟩
    · rw [← hlast]
      refine B.leaf hK (fun _ hb ↦ (nomatch hb)) [] (by decide +kernel) (by decide +kernel) (fun _ h ↦ (nomatch h)) (by decide +kernel) rfl fun w hw ↦ ?_
      simp only [loopWords, List.mem_append, List.mem_cons] at hw ⊢
      tauto
    · exact go_reg hl .r15 (.var 20) (by decide +kernel) rfl
    · rw [go_reg hl .rdi (.var 22) (by decide +kernel) rfl]
      exact go_word hrs hl 5256 (.var 22) (by decide +kernel) rfl
    · rw [go_reg hl .rax (.var 23) (by decide +kernel) rfl, ← hlast]
      exact natW hb
    · rw [go_reg hl .rbp (.var 24) (by decide +kernel) rfl]
      exact natW (by omega)
  · have h0 : claimPtr a (i + 1) ≠ claimPtr a a.rest.length := of_decide_eq_false ((eqW _ _).symm.trans hl.2.1.1)
    refine .done _ ⟨hz, .inr ⟨hl.2.2, Nat.lt_of_le_of_ne hi fun hx ↦ h0 (congrArg (claimPtr a) hx), ⟨B.leaf hK (fun _ hb ↦ (nomatch hb)) [] (by decide +kernel) (by decide +kernel) (fun _ h ↦ (nomatch h)) (by decide +kernel) rfl (fun _ h ↦ h),
      go_reg hl .r12 (.var 19) (by decide +kernel) rfl, go_reg hl .r14 (.var 18) (by decide +kernel) rfl, go_reg hl .r15 (.var 20) (by decide +kernel) rfl⟩⟩⟩

end

#guard_axioms claims_enter
#guard_axioms claims_next

end ProverAsm.Whir.Open.Claims
