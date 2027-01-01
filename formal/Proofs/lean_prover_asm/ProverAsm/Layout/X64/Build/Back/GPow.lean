module

public import ProverAsm.Layout.X64.Build.Back.Facts
public import ProverAsm.Layout.X64.Build.S3.PadRun
public import ProverX64V3Clmul.Pool.GPowers.SeedModel
public import ProverX64V3Clmul.Mle.EqEval.Facts

/-!
# `g_powers`' buffer is the model's `gPowers span` (x86-64)

- `span_eq`: ghost 26, `g_powers`' length, is the model's `span`.
- `gpow_words`, `gpow_ks`: the buffer's words from `BaseE`'s.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Pool.GPowers (gWord mulByG_eq_fieldE)
open ProverAsm.FieldE (kOf kOf_mulByG)
open ProverAsm.Model.Witness.Columns (gPowers)
open LeanVM.Parameters (K g)

set_option Elab.async false

public section

/-- `gWord j` is `g^j`. -/
theorem kOf_gWord : ∀ j, kOf (gWord j) = LeanVM.Parameters.g ^ j
  | 0 => rfl
  | j + 1 => by
    rw [gWord, mulByG_eq_fieldE, kOf_mulByG, kOf_gWord j, pow_succ]
    rfl

/-- The word of `g^j` is `gWord j`. -/
theorem kWord_gPow (j : Nat) : kWord (LeanVM.Parameters.g ^ j) = gWord j := by
  rw [← kOf_gWord]
  rfl

theorem gPowers_getD {n i : Nat} (hi : i < n) : (gPowers n).getD i 0 = LeanVM.Parameters.g ^ i := by
  simp [gPowers, Array.getD_eq_getD_getElem?, hi]

section
variable [Host] {rt₀ rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb it : BitVec
    64}
    {sc : Scratches}
    {a : BuildArgs} {cd : Nat}
  {m0 d : MachineData} {g : Nat → BitVec 64}

/-- **`g_powers`' length is the model's `span`.** -/
theorem span_eq (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hB : PB cd it m0 g d) :
    (g 26).toNat = a.run.span := by
  rw [hB.2.2.2.2.1 26 (by decide) (by decide)]
  exact nS_span h

/-- **`g_powers`' words** are the model's. -/
theorem gpow_words (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hB : BaseE (threadsOf cold T)
    cd a tb it m0 g
    d)
    {i : Nat} (hi : i < a.run.span) :
    WordAt d.dmem (g 22 + BitVec.ofNat 64 (8 * i)) 8 (kWord ((gPowers a.run.span).getD i 0)).toNat := by
  rw [gPowers_getD hi, kWord_gPow]
  exact hB.gpow i (by unfold nOf; rw [span_eq h hB.base]; exact hi)

/-- **`g_powers`' buffer** is the model's `gPowers`, from the start's ghosts (`PB`) and its words (`Done`). -/
theorem gpow_ks_of (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hB : PB cd it m0 g d)
    (hD : Done g d (nOf g)) (hn : NoWrap (g 22) (8 * (g 26).toNat)) : KsAt d.dmem (g 22) (gPowers a.run.span).toList := by
  have hs := span_eq h hB
  have e : (gPowers a.run.span).toList = ((List.range a.run.span).map gWord).map kOf := by
    apply List.ext_getElem
    · simp [gPowers]
    · intro i h1 h2
      simp [gPowers, kOf_gWord]
  rw [e]
  refine ProverAsm.Commit.X64.Standard.ksAt_of_words (by simpa [← hs] using hn) fun i hi ↦ ?_
  have hi : i < a.run.span := by simpa using hi
  intro j hj
  have hw := hD i (by unfold nOf; rw [hs]; exact hi)
  rw [hw.byte hj, ← ProverAsm.Commit.X64.Keep.byteOf_digit]
  simp [List.getD_eq_getElem?_getD, hi]

/-- **`g_powers`' buffer** is the model's `gPowers`. -/
theorem gpow_ks (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hB : BaseE (threadsOf cold T) cd
    a tb it m0 g d)
    (hn : NoWrap (g 22) (8 * (g 26).toNat)) : KsAt d.dmem (g 22) (gPowers a.run.span).toList :=
  gpow_ks_of h hB.base hB.gpow hn

end

end

#guard_axioms span_eq
#guard_axioms gpow_ks_of
#guard_axioms gpow_ks

end ProverAsm.Layout.X64.Build.Back
