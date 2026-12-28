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
variable [Kraken.Labels]

/-- `cmova`'s larger of two. -/
theorem bigger_eval (E : Env) (x y : Sym) :
    ((Sym.ite (.and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))) x y).eval E).toNat = max
    (x.eval E).toNat (y.eval E).toNat := by
  show (if (!CmpOp.apply .ult .W64 (x.eval E) (y.eval E) && !CmpOp.apply .eq .W64 (x.eval E) (y.eval E)) = true then
      x.eval E else y.eval E).toNat = _
  simp only [CmpOp.apply, low_W64, BitVec.ult]
  by_cases h1 : (x.eval E).toNat < (y.eval E).toNat
  · simp [h1]
    omega
  · by_cases h2 : x.eval E = y.eval E
    · simp [h2]
    · have : (x.eval E).toNat ≠ (y.eval E).toNat := fun h ↦ h2 (BitVec.eq_of_toNat_eq h)
      simp [h1, h2]
      omega

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tb it : BitVec 64} {sc : Scratches}
    {a : BuildArgs} {cd : Nat}
  {m0 d : MachineData} {g : Nat → BitVec 64}

/-- **`g_powers`' length is the model's `span`.** -/
theorem span_eq (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hB : PB cd it m0 g d) :
    (g 26).toNat = a.run.span := by
  obtain ⟨⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, e6⟩, -, e8⟩, ⟨pb, ⟨cap, -, -, p3, -⟩, -⟩, -⟩ := h.args
  have hin : frameWord m0 112 = wordOf m0.dmem (off (reg m0 .r12) 16) 8 := h.2.2.2.2.2.1
  have w : ∀ {o v : Nat}, UsizeAt m0.dmem (off (proveBuildLoc.exec m0) o) v →
      (Sym.load 1 o 8).eval (c0.envAt cd (startG it m0) m0) = BitVec.ofNat 64 v := fun hv ↦
    ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (ProverAsm.Bus.X64.wordAt_of_usizeAt hv)
  have v21 : (Sym.var 21).eval (c0.envAt cd (startG it m0) m0) = BitVec.ofNat 64 a.prog.size := by
    show word m0.dmem (frameAt m0 112) = _
    have h1 : wordOf m0.dmem (frameAt m0 112) 8 = a.prog.size := hin.trans (ProverAsm.Bus.X64.wordAt_of_usizeAt p3).2
    have h2 : WordAt m0.dmem (frameAt m0 112) 8 a.prog.size := by
      refine ⟨fun i hi ↦ ?_, h1⟩
      rw [frameAt, off, add_ofNat_add]
      exact h.frame.2.2.1 _ (by omega)
    exact ProverAsm.Bus.X64.word_of_usizeAt (ProverAsm.Bus.X64.usizeAt_of_wordAt h2 p3.1)
  have w6 := w (o := 272) (v := a.counts) (by
    have := e6
    rw [off, off, add_ofNat_add] at this
    exact this)
  have w8 := w (o := 288) e8
  rw [hB.2.2.2.2.1 26 (by decide) (by decide), show sv ProverAsm.Layout.X64.Build.σ0 26 = nS from rfl, nS, bigger_eval,
      maxPS, bigger_eval, w6, w8,
    v21,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt e6.1, Nat.mod_eq_of_lt e8.1,
        Nat.mod_eq_of_lt p3.1]
  show max a.counts (max a.prog.size a.memUsed) = max (max a.memUsed a.prog.size) a.counts
  omega

/-- **`g_powers`' words** are the model's. -/
theorem gpow_words (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hB : BaseE T cd a tb it m0 g d)
    {i : Nat} (hi : i < a.run.span) :
    WordAt d.dmem (g 22 + BitVec.ofNat 64 (8 * i)) 8 (kWord ((gPowers a.run.span).getD i 0)).toNat := by
  rw [gPowers_getD hi, kWord_gPow]
  exact hB.gpow i (by unfold nOf; rw [span_eq h hB.base]; exact hi)

/-- **`g_powers`' buffer** is the model's `gPowers`. -/
theorem gpow_ks (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hB : BaseE T cd a tb it m0 g d)
    (hn : NoWrap (g 22) (8 * (g 26).toNat)) : KsAt d.dmem (g 22) (gPowers a.run.span).toList := by
  have hs := span_eq h hB.base
  have e : (gPowers a.run.span).toList = ((List.range a.run.span).map gWord).map kOf := by
    apply List.ext_getElem
    · simp [gPowers]
    · intro i h1 h2
      simp [gPowers, kOf_gWord]
  rw [e]
  refine ProverAsm.Commit.X64.Standard.ksAt_of_words (by simpa [← hs] using hn) fun i hi ↦ ?_
  have hi : i < a.run.span := by simpa using hi
  intro j hj
  have hw := hB.gpow i (by unfold nOf; rw [hs]; exact hi)
  rw [hw.byte hj, ← ProverAsm.Commit.X64.Keep.byteOf_digit]
  simp [List.getD_eq_getElem?_getD, hi]

end

end

#guard_axioms span_eq
#guard_axioms gpow_ks

end ProverAsm.Layout.X64.Build.Back
