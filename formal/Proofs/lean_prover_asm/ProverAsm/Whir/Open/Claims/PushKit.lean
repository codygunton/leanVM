module

public import ProverAsm.Whir.Open.Claims.Done
public import ProverAsm.Whir.Open.Claims.Turn
public import ProverAsm.Whir.Open.Calls.Grow
public import ProverX64V3Clmul.Execute.LibSpecs
public import Bridge.ProverX64V3Clmul.Code.Runtime.GrowOneVerifier
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow2
import all ProverX64V3Clmul.Execute.ExecOnce.LoopGrow
import ProverAsm.Heavy

/-!
# One more claim in a `Vec` of them: what the steps share (x86-64)

- `usize_grow`: the contract of the copy of `grow_one` for `usize` that the opening calls.
- `go_same`: bytes of a region that a walk does not write.
- `Built.claims_nodup`: the blocks of the patterns' buffer and of one pattern's claims are two of the body's.
- `Swaps.grown`: the blocks after one of the terms' `Vec`s grew. `Swaps.still`: where none changed.
-/

namespace ProverAsm.Whir.Open.Claims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverAsm.Runtime.X64.FinishGrow ProverAsm.Runtime.X64.GrowOne
open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverX64V3Clmul.Execute (LibSpecs)
open ProverX64V3Clmul.Execute.ExecOnce (usizeWE usizeWP)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] claimsAfter openClaims openPowers equalBlocks

public section

variable [Host] {rt : Runtime} {S S0 Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m m' : MachineData} {k kf i j : Nat}
  {lines : Nat → BitVec 64 × Nat} {own own' x x' old new : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st st' : MachineState} {q : BitVec 64}
  {Te : Model.Whir.StackOpen.Terms} {F : List E} {more more' L : List (Nat × Nat)} {A : Cut2} {g : Nat → BitVec 64} {lf : Leaf}

/-- **`RawVec<usize>::grow_one`**, from its code, the code of the verifier's `finish_grow` and the C library's contracts. -/
theorem usize_grow (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.GrowOneVerifier.code k) (hf : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code kf) (hL : LibSpecs rt S0) (hS : S0 + 128 ≤ S) :
    GrowOneAbortFor ProverX64V3Clmul.Runtime.GrowOneVerifier.entryLabel 8 8 rt S :=
  ProverX64V3Clmul.Runtime.grow_one_abort hp rfl (usizeWE.trans (rfl : _ = some [callLeaf verifierFgSym 8 (some 8) 16])) (usizeWP.trans rfl) (fg_spec_verifier hf hL.malloc hL.realloc (Nat.le_refl _)) (by omega) (by decide) (by decide)
    (by decide) (by decide)

omit [Host] in
/-- Two places at one address have one offset. -/
theorem off_inj {q : BitVec 64} {i j : Nat} (h : q + BitVec.ofNat 64 i = q + BitVec.ofNat 64 j) (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) : i = j := by
  have := congrArg (fun x : BitVec 64 ↦ (x - q).toNat) h
  simp only [BitVec.add_comm q, BitVec.add_sub_cancel] at this
  rwa [natW hi, natW hj] at this

/-- **Bytes of a region that the walk does not write.** -/
theorem go_same (hl : lf.Holds (A.envAt k g st.data) k st') {r o t n : Nat} {b : BitVec 64} (hb : (A.regions g)[r]? = some (b, n)) (ho : o + t ≤ n)
    (h : ((List.range t).all fun i ↦ (findWrite r (o + i) lf.S.mem).isNone) = true) : Eqs st.data.dmem st'.data.dmem (off b o) t := fun i hi ↦ by
  have h1 := Option.isNone_iff_eq_none.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, hl.1.mem r b n hb (o + i) (by omega)]
  unfold memByte
  rw [h1]
  rfl

/-- **The two blocks of a push to pattern `j`'s claims**, among all of the body's. -/
theorem _root_.ProverAsm.Whir.Open.Built.claims_nodup (B : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more m) (hv : VecOfAt m.dmem (ofr m0 5296) q 120 8 (PatternAt m.dmem) Te.patterns)
    (hj : j < Te.patterns.length) : (x ++ (vecBlock m.dmem (ofr m0 5296) 120 ++ vecBlock m.dmem (off (off q (120 * j)) 24) 8)).Nodup ∧
      ∀ b ∈ x ++ (vecBlock m.dmem (ofr m0 5296) 120 ++ vecBlock m.dmem (off (off q (120 * j)) 24) 8), b ∈ own := by
  have ho := claims_perm m.dmem (ofr m0 5296) hj
  rw [hv.base j rfl] at ho
  have hnd := (((patterns_perm m.dmem (ofr m0 5248) _ Te.rings.length).append_right (vecBlock m.dmem (ofr m0 11864) 24)).append_left x).nodup_iff.mp B.busy_nodup
  rw [ofr_off, List.append_assoc] at hnd
  have hnd := ((((ho.trans (perm_swap _ _ _)).append_right _).append_left x).nodup_iff).mp hnd
  refine ⟨hnd.sublist ?_, fun b hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ B.mid.held b (List.mem_append_left _ hb)) fun hb ↦ (B.pats b (ho.mem_iff.mpr ?_)).1⟩
  · simp only [← List.append_assoc]
    exact ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
  · rcases List.mem_append.mp hb with hb | hb
    · exact List.mem_append_right _ (List.mem_append_left _ hb)
    · exact List.mem_append_left _ hb

/-- No block goes or comes. -/
theorem _root_.ProverAsm.Whir.Open.Swaps.still (hn : (x ++ old).Nodup) (hh : ∀ b ∈ x ++ old, b ∈ own) : Swaps own own x x old old := ⟨fun _ hb _ ↦ hb, hh, hn, fun _ hb ↦ .inl hb⟩

/-- **The block `new` comes for `old`**, beside the blocks `keep` that stay. -/
theorem _root_.ProverAsm.Whir.Open.Swaps.grown {keep : List (BitVec 64 × Nat)} {b' : BitVec 64 × Nat} (hn : (x ++ (keep ++ old)).Nodup) (hh : ∀ b ∈ x ++ (keep ++ old), b ∈ own) (hf : b' ∉ own ∨ b' ∈ old) :
    Swaps own (swapped own old [b']) x x (keep ++ old) (keep ++ [b']) := by
  rw [← List.append_assoc] at hn
  have h1 := List.nodup_append.mp hn
  have hk : ∀ b ∈ x ++ keep, b ∈ own ∧ b ∉ old := fun b hb ↦ ⟨hh b (by rw [← List.append_assoc]; exact List.mem_append_left _ hb), fun hx ↦ h1.2.2 b hb b hx rfl⟩
  refine ⟨fun b hb hx ↦ mem_swapped.mpr (.inr ⟨hb, fun h ↦ hx (List.mem_append_right _ (List.mem_append_right _ h))⟩), fun b hb ↦ ?_, ?_, fun b hb ↦ ?_⟩
  · rw [← List.append_assoc] at hb
    exact mem_swapped.mpr ((List.mem_append.mp hb).symm.imp_right (hk b))
  · rw [← List.append_assoc]
    refine List.nodup_append.mpr ⟨h1.1, List.nodup_singleton _, fun b hb c hc he ↦ ?_⟩
    rw [List.mem_singleton.mp hc] at he
    subst he
    exact hf.elim (fun h ↦ h (hk b hb).1) (hk b hb).2
  · rw [← List.append_assoc] at hb ⊢
    rcases List.mem_append.mp hb with hb | hb
    · exact .inl (List.mem_append_left _ hb)
    · rw [List.mem_singleton.mp hb]
      exact hf.symm.imp_left (List.mem_append_right _)

end

#guard_axioms usize_grow
#guard_axioms Built.claims_nodup
#guard_axioms Swaps.grown

end ProverAsm.Whir.Open.Claims
