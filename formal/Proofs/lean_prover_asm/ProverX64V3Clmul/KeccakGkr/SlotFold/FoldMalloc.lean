module

public import ProverX64V3Clmul.KeccakGkr.SlotFold.FoldCall
public meta import ProverX64V3Clmul.KeccakGkr.SlotFold.FoldExec

/-!
# `slot_sumcheck`'s `fold`: the allocation and the first entry stored

- `edgeF`: from `f1C`, `malloc(1536)` (the capacity `64`), to `mC`.
- `edgeM`: from `mC`, `handle_error` for the null pointer, else the block (`bC`).
- `edgeB`: from `bC`, the first entry stored, the `Vec` `(64, ptr, 1)`, the iterator copied to
  `232`, to the loop's head (`hC`).
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotFold.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt spillWord)
open ProverX64V3Clmul.KeccakGkr.SlotFold (FoldPre Area item pairAt FmAt NextPre NextPost NextSpec
  nextTable)

set_option Elab.async false

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {T cp : BitVec 64}
  {tab : List E} {c : E} {m0 : MachineData}

omit [Host] in
/-- The words `f1R` knows: `f1C`'s, or the literal ones. -/
theorem f1R_words : ∀ w ∈ f1R.words, w ∈ f1C.words ∨
    w ∈ [(⟨0, 168, 8, .lit 1⟩ : Write), ⟨0, 80, 8, .lit 1⟩, ⟨0, 88, 8, .lit 64⟩, ⟨0, 96, 8, .lit 0⟩] := by
  decide

/-- **From `f1C` to `malloc`'s return**: the walk on `f1R`, the front nonzero, `malloc(1536)`. -/
theorem edgeF (hpre : FoldPre rt S σ T cp tab c m0) (hp : Placed KeccakGkr.SlotSumcheckClosure0.code k)
    (hmal : MallocSpec rt S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 400 (Out S σ m0) (HB σ m0) f1C (PF rt S σ m0 T cp tab c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k m0 400 (Out S σ m0) (HB σ m0) mC (PM rt S σ m0 T cp tab c) g' st') st := by
  obtain ⟨h1, htag, hdf, hrun⟩ := hA.p
  have hn := hpre.nums
  have hP : 1 ≤ tab.length / 128 := by have := hpre.pairs; omega
  -- The literal words.
  have hR : At2 k m0 400 (Out S σ m0) (HB σ m0) f1R (PF rt S σ m0 T cp tab c) g st := by
    refine At2.refine hA fun w hw ↦ ?_
    rcases f1R_words w hw with h | h
    · exact .inl h
    · right
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact lit_word hA (j := 27) (by decide) htag
      · exact lit_word hA (j := 26) (by decide) h1.it.start
      · exact lit_word hA (j := 28) (by decide) h1.it.stop
      · exact lit_word hA (j := 29) (by decide) h1.it.back
  let E := f1R.envAt k g st.data
  have hreg : E.regions = [(Fb m0, 408), (reg m0 .rdi, 24), (gotAddr "malloc", 8)] := by
    have := regions_base (A := f1R.toCut) (l := []) rfl hA.fixed h1.labs
    simpa using (show E.regions = f1R.toCut.regions g from rfl).trans this
  have hr0 : E.regions[0]? = some (Fb m0, 408) := by rw [hreg]; rfl
  have hb0 : E.base 0 = Fb m0 := Env.base_eq hr0
  have hv : E.vars = g := rfl
  have hfront : g 25 ≠ 0 := by rw [h1.it.front]; exact pair_ne hpre (by omega)
  refine At2.walk hp hR wF ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st1 ⟨-, ⟨hc, -⟩, -⟩
    exfalso
    have hc' : (SBool.cmp .eq .W64 (.var 25) (.lit 0)).eval E = true := hc
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hv, beq_iff_eq] at hc'
    exact hfront hc'
  rintro st1 ⟨hm, -, hpc⟩
  obtain ⟨hcall, hcov, hrsp, hrdi, hrbx, hw⟩ := ok_f
  have hrsp1 : rspOf st1.data = Fb m0 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrdi1 : (reg st1.data .rdi).toNat = 1536 := by
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [hm.regs .rdi _ hrdi]; rfl
  have hrun1 : Run rt S σ m0 [] st1.data :=
    Run.step hpre hrun (hm.kept_ro hR.wf) (hm.sameOutside_within hR.wf hw) fun p hp ↦
      .inl (.inl (inLim0_scratch hn hreg (by simp [lim0]) hp))
  obtain ⟨σc, hf1, -⟩ := hrun1
  have hdf1 : st1.data.df = false := hm.df.trans hdf
  have hPc : RtPre rt S σc st1.data ∧ st1.data.df = false :=
    ⟨RtPre.at_frame (j := 400) hpre.rt hf1 (fun _ h ↦ h.elim) hrsp1, hdf1⟩
  refine Eventually.mono (At2.call hR hm hpc (hmal σc) hPc rfl hcall
    (Rc := fun a ↦ σc.own a ∨ scratch st1.data S a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    fun st2 ⟨⟨σ2, hal⟩, hdf2⟩ ↦ ?_) fun _ h ↦ ⟨_, h⟩
  have hpost := hal.1
  rw [hrdi1] at hal
  let g' := gC σM [(.rax, 19)] [] E st2.data
  have hkeep : ∀ j, j ≠ 19 → j ≠ 20 → g' j = g j := fun j h1 h2 ↦ by
    have hl : [(20, regOf wF.S1 .rbx)].lookup j = none :=
      ProverX64V3Clmul.Field.Powers.lookup_none fun q hq he ↦ h2 (by
        simp only [List.mem_singleton] at hq; subst hq; exact he.symm)
    simp [g', gC, Ne.symm h1, sv, σM, hl]
    rfl
  have g19 : g' 19 = reg st2.data .rax := by simp [g', gC]
  have g20 : g' 20 = 64#64 := by
    show gC σM [(.rax, 19)] [] E st2.data 20 = _
    simp only [gC, List.find?_cons, List.find?_nil]
    simp [σM, sv, regOf, hrbx, Sym.eval]
  have hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, ¬ Out S σ m0 (b + BitVec.ofNat 64 i) := fun r b n hb ↦
    hR.outer r b n hb (by simp [f1R, f1C])
  refine ⟨rtEff hpre hreg hf1 hrsp1 hpost (X := fun _ ↦ False) (clim := []) (fun _ h ↦ h.elim)
      (fun _ h ↦ h.elim) hout, (fun q hq ↦ by cases hq), fresh2_none (Nat.le_of_eq rfl),
    (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq), (fun a h ↦ ?_), ?_⟩
  · rcases h with h | h
    · exact .inl (covered_all (gC_gok _ _ _ _ _) hcov h)
    · exact .inr (.inl h)
  -- `PM` after the call.
  have hP1 : P1 T cp tab c g' := by
    obtain ⟨l, ⟨i1, i2, i3, i4⟩, ⟨e1, e2, e3⟩, c1, c2, c3, cu, la, cr⟩ := h1
    exact ⟨by rw [hkeep 18 (by decide) (by decide)]; exact l,
      ⟨by rw [hkeep 25 (by decide) (by decide)]; exact i1,
        by rw [hkeep 26 (by decide) (by decide)]; exact i2,
        by rw [hkeep 28 (by decide) (by decide)]; exact i3,
        by rw [hkeep 29 (by decide) (by decide)]; exact i4⟩,
      ⟨by rw [hkeep 30 (by decide) (by decide)]; exact e1,
        by rw [hkeep 31 (by decide) (by decide)]; exact e2,
        by rw [hkeep 32 (by decide) (by decide)]; exact e3⟩,
      by rw [hkeep 33 (by decide) (by decide)]; exact c1,
      by rw [hkeep 34 (by decide) (by decide)]; exact c2,
      by rw [hkeep 35 (by decide) (by decide)]; exact c3,
      by rw [hkeep 36 (by decide) (by decide)]; exact cu,
      by rw [hkeep 37 (by decide) (by decide)]; exact la,
      by rw [hkeep 38 (by decide) (by decide)]; exact cr⟩
  refine ⟨hP1, hdf2, g20, ?_⟩
  show (g' 19 = 0 ∧ _) ∨ (g' 19 ≠ 0 ∧ _)
  rw [g19]
  rcases hal.2 with ⟨h0, hl⟩ | ⟨hne, hh, -, hl⟩
  · exact .inl ⟨h0, Run.ofRt hpre hf1 hrsp1 hpost (fun _ h ↦ h.elim) fun _ h ↦ by cases h⟩
  · refine .inr ⟨hne, Run.ofRt hpre hf1 hrsp1 hpost (fun _ h ↦ h.elim) fun b hb ↦ ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    refine ⟨by rw [hl]; exact List.mem_cons_self, fun p hp ↦ ?_⟩
    rw [inRange_eq hp]
    rcases (hh.2.2 _ hp).1 with h | h | h
    · rcases hf1.2.2.2.2.1 _ h with h' | h' | h'
      · exact .inl h'
      · exact .inr h'
      · exact h'.elim
    · exact .inr (isNone_of_kept hf1.1 h)
    · exact h.elim

end

end ProverX64V3Clmul.KeccakGkr.SlotFold.Fold
