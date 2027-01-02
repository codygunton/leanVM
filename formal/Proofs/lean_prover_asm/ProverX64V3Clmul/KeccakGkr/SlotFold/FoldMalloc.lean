module

public import ProverX64V3Clmul.KeccakGkr.SlotFold.FoldCall
public meta import ProverX64V3Clmul.KeccakGkr.SlotFold.FoldExec

/-!
# `slot_sumcheck`'s `fold`: the allocation and the first entry stored

- `edgeF`: from `f1C`, `malloc(1536)` (the capacity `64`), to `mC`.
- `edgeM`: from `mC`, a stop at `handle_error` for the null pointer, else the block (`bC`).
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
    {Sr : Nat} (hmal : MallocSpec rt Sr) (hSr : Sr ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k S σ m0 f1C (PF rt S σ m0 T cp tab c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', AtF k S σ m0 mC (PM rt S σ m0 T cp tab c) g' st') st := by
  obtain ⟨h1, htag, hdf, hrun⟩ := hA.p
  have hn := hpre.nums
  have hP : 1 ≤ tab.length / 128 := by have := hpre.pairs; omega
  -- The literal words.
  have hR : AtF k S σ m0 f1R (PF rt S σ m0 T cp tab c) g st := by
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
  have hreg : E.regions = [(Fb m0, 408), (reg m0 .rdi, 24), (gotAddr "malloc", 8)] := base_regs rfl hA.fixed h1.labs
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
  have hrsp1 : rspOf st1.data = Fb m0 := frame_rsp hm hb0 hrsp
  have hrdi1 : (reg st1.data .rdi).toNat = 1536 := by
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [hm.regs .rdi _ hrdi]; rfl
  have hrun1 : Run rt S σ m0 [] st1.data :=
    Run.step hpre hrun (hm.kept_ro hR.wf) (hm.sameOutside_within hR.wf hw) fun p hp ↦
      .inl (.inl (inLim0_scratch hn hreg (by simp [lim0]) hp))
  obtain ⟨σc, hf1, -, hnew, -⟩ := hrun1
  have hdf1 : st1.data.df = false := hm.df.trans hdf
  have hPc : RtPre rt Sr σc st1.data ∧ 0 < (reg st1.data .rdi).toNat ∧ CallRule st1.data :=
    ⟨RtPre.mono (RtPre.at_frame (j := 400) hpre.rt hf1.frame (fun _ h ↦ h.elim) hrsp1) hSr, by rw [hrdi1]; decide,
      hpre.rule.sub hrsp1 (by decide) hdf1⟩
  refine Eventually.mono (At2.call hR hm hpc (hmal σc) hPc rfl hcall
    (Rc := fun a ↦ σc.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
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
  refine ⟨rtEff hpre hreg hf1 hrsp1 hSr hpost (X := fun _ ↦ False) (clim := []) (fun _ h ↦ h.elim)
      (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) hout, (fun q hq ↦ by cases hq), fresh2_none (Nat.le_of_eq rfl),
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
  have hhole := hal.2.2
  rcases hal.2.1 with ⟨h0, hl, href⟩ | ⟨hne, hh, hal', hl⟩
  · exact .inl ⟨h0, href, Run.ofRt hpre hSr hf1 hrsp1 hpost (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (fun _ h ↦ by cases h)
      (fun b _ _ hb ↦ by rw [hl]; exact hb) hhole (fun b hb ↦ hnew b (by rwa [hl] at hb)) fun _ h ↦ by cases h⟩
  · have hal8 : (reg st2.data .rax).toNat % 8 = 0 := hal' 3 (by decide) (by decide)
    refine .inr ⟨hne, Run.ofRt hpre hSr hf1 hrsp1 hpost (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (fun b hb ↦ ?_)
      (fun b _ _ hb ↦ by rw [hl]; exact List.mem_cons_of_mem _ hb) hhole
      (fun b hb ↦ by
        rw [hl] at hb
        rcases List.mem_cons.mp hb with h | h
        · exact .inr (by rw [h]; exact List.mem_singleton_self _)
        · exact .inl ((hnew b h).resolve_right (by simp))) fun b hb ↦ by rw [List.mem_singleton] at hb; subst hb; exact hal8⟩
    rw [List.mem_singleton] at hb
    subst hb
    refine ⟨by rw [hl]; exact List.mem_cons_self, fun p hp ↦ ?_⟩
    rw [inRange_eq hp]
    rcases (hh.2.2 _ hp).1 with h | h | h
    · rcases hf1.frame.2.2.2.2.1 _ h with h' | h' | h'
      · exact .inl h'
      · exact .inr h'
      · exact h'.elim
    · exact (hf1.frame.none_at h).elim (fun h ↦ h.elim .inl False.elim) .inr
    · exact h.elim

/-- **From `mC`**: the block (`bC`), or `handle_error` with the alignment `8` after a refused allocation. -/
theorem edgeM (hpre : FoldPre rt S σ T cp tab c m0) (hp : Placed KeccakGkr.SlotSumcheckClosure0.code k)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtF k S σ m0 mC (PM rt S σ m0 T cp tab c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', AtF k S σ m0 bC (PB rt S σ m0 T cp tab c) g' st') ∨ AllocAbort st') st := by
  obtain ⟨h1, hdf, h20, hrun⟩ := hA.p
  have hv : (mC.envAt k g st.data).vars = g := rfl
  refine At2.walk hp hA wM ⟨trivial, rfl, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st1 ⟨hm, ⟨hc, -⟩, hpc⟩
    have hne : g 19 ≠ 0 := fun h0 ↦ by
      have hc' : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 19) (.var 19)) (.lit 0)).not.eval (mC.envAt k g st.data) = true := hc
      simp only [SBool.eval, Sym.eval, hv, h0] at hc'
      revert hc'; decide
    replace hrun := (hrun.resolve_left fun h ↦ hne h.1).2
    obtain ⟨hok, hcov, hmem⟩ := ok_m
    have hw : writesWithin wM.S0 [] = true := by simp [writesWithin, hmem]
    have hrun1 : Run rt S σ m0 [(g 19, 1536)] st1.data :=
      Run.step hpre hrun (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hw) fun p ⟨q, hq, _⟩ ↦ by cases hq
    have hg : gOf [] (mC.envAt k g st.data) = g := funext fun j ↦ rfl
    refine .done _ (.inl ⟨gOf [] (mC.envAt k g st.data), At2.nextF (B := bC) (k0 := 18) (σ := []) (p := 3) (lim := []) hA hm
      (show st1.pc = Host.addrOf (k + bC.i) from hpc) hok ?_ ?_ (fun q hq ↦ by cases hq) (fun a h ↦ ?_) ?_⟩)
    · rw [hg]
      exact fresh3 hpre (j := 19) (sz := 1536) rfl rfl hA.fixed h1.labs hrun1 (List.mem_singleton_self _) (o := 0)
        (Nat.le_of_eq (Nat.zero_add _)) (by simp) (by decide)
    · intro q hq
      rw [show bC.aliases = [(.var 19, 3, 0)] from rfl, List.mem_singleton] at hq
      subst hq
      rw [hg, Env.base_eq (b := g 19) (n := 1536) (by rw [base_regs3 (j := 19) (sz := 1536) rfl hA.fixed h1.labs]; rfl)]
      exact (BitVec.add_zero _).symm
    · rcases h with h | h
      · exact .inl (covered_all (fun _ _ ↦ rfl) hcov h)
      · exact .inr h
    · rw [hg]
      exact ⟨h1, hm.df.trans hdf, h20, hne, hrun1⟩
  · rintro st1 ⟨hm, ⟨hc, -⟩, hpc⟩
    have h0 : g 19 = 0 := by
      by_contra hne
      have hc' : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 19) (.var 19)) (.lit 0)).not.eval (mC.envAt k g st.data) = false := hc
      simp only [SBool.eval, Sym.eval, hv, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, Bool.not_eq_false', beq_iff_eq] at hc'
      exact hne hc'
    refine .done _ (.inr (AllocAbort.of_raw hpc.1 ?_ (hrun.resolve_right fun h ↦ h.1 h0).2.1))
    rw [show reg st1.data .rdi = 8#64 from hm.regs .rdi (.lit 8) ok_m_rdi]
    decide

/-- **From `bC` to the loop's head**: the first entry stored, the `Vec` `(64, ptr, 1)`, the iterator moved to `232`. -/
theorem edgeB (hpre : FoldPre rt S σ T cp tab c m0) (hp : Placed KeccakGkr.SlotSumcheckClosure0.code k)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtF k S σ m0 bC (PB rt S σ m0 T cp tab c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtF k S σ m0 hC (PH rt S σ m0 T cp tab c 1) g' st') st := by
  obtain ⟨h1, hdf, h20, hne, hrun⟩ := hA.p
  have hn := hpre.nums
  have hP : 1 ≤ tab.length / 128 := by have := hpre.pairs; omega
  let E := bC.envAt k g st.data
  have hv : E.vars = g := rfl
  have hreg : E.regions = [(Fb m0, 408), (reg m0 .rdi, 24), (gotAddr "malloc", 8), (g 19, 1536)] :=
    base_regs3 (j := 19) (sz := 1536) rfl hA.fixed h1.labs
  have hr0 : E.regions[0]? = some (Fb m0, 408) := by rw [hreg]; rfl
  have hr3 : E.regions[3]? = some (g 19, 1536) := by rw [hreg]; rfl
  refine At2.walk hp hA wB ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  obtain ⟨hok, hcov, hcov', hmem⟩ := ok_b
  have hw : writesWithin wB.S0 (lim0 ++ [(3, 0, 24)]) = true := by
    simp only [edgeOkF, Bool.and_eq_true] at hok; exact hok.1.1.2
  have hblk : ∀ p, InLim E [(3, 0, 24)] p → InRange (g 19) 1536 p := fun p ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ by
    rw [List.mem_singleton] at hq
    subst hq
    rw [hr3] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rw [inRange_num rfl (Nat.le_of_lt (hrun.block (List.mem_singleton_self _)).2.1)]
    simp only at h1 h2 ⊢
    omega
  have hrun1 : Run rt S σ m0 [(g 19, 1536)] st1.data := by
    refine Run.step hpre hrun (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hw) fun p hp ↦ ?_
    rcases inLim_append.mp hp with hp | hp
    · exact .inl (inLim_W hn (l := [(g 19, 1536)]) hreg (by simp [lim0]) hp)
    · exact .inr ⟨_, List.mem_singleton_self _, hblk p hp⟩
  have hborn := (hrun.block (List.mem_singleton_self _)).2.2.2
  have hfw : ∀ (o : Nat) (v : Sym), (∀ i < 8, findWrite 0 (o + i) wB.S0.mem = some (v, i)) →
      o + 8 ≤ 408 → WordAt st1.data.dmem (Fb m0 + BitVec.ofNat 64 o) 8 (v.eval E).toNat :=
    fun o v hf ho ↦ frame_word hm hr0 ho hf
  have hbw : ∀ (o : Nat) (v : Sym), (∀ i < 8, findWrite 3 (o + i) wB.S0.mem = some (v, i)) →
      o + 8 ≤ 1536 → WordAt st1.data.dmem (g 19 + BitVec.ofNat 64 o) 8 (v.eval E).toNat :=
    fun o v hf ho ↦ ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf (hm.bytesAt_write hr3 ho hf)
  refine .done _ ⟨gOf σB E, At2.nextF (B := hC) (k0 := 18) (σ := σB) (p := 3) (lim := lim0 ++ [(3, 0, 24)]) hA hm
    (show st1.pc = Host.addrOf (k + hC.i) from hpc) hok (fresh2_none (Nat.le_of_eq rfl)) (fun q hq ↦ by cases hq)
    (fun q hq ↦ by cases hq) (fun a h ↦ ?_) ?_⟩
  · rcases h with h | h
    · rcases inLim_append.mp h with h | h
      · exact .inl (covered_all (fun _ _ ↦ rfl) hcov h)
      · rcases inLim_append.mp h with h | h
        · exact .inl (covered_all (fun _ _ ↦ rfl) hcov' h)
        · have := hblk a h
          rw [inRange_eq this]
          exact .inr (hborn _ this)
    · exact .inr h
  · have hk : ∀ j, j ≠ 21 → j ≠ 22 → j ≠ 23 → gOf σB E j = g j := fun j h1 h2 h3 ↦ by
      have hl : σB.lookup j = none := ProverX64V3Clmul.Field.Powers.lookup_none fun q hq he ↦ by
        simp only [σB, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact h1 he.symm
        · exact h2 he.symm
        · exact h3 he.symm
      simp [gOf, sv, hl]
      rfl
    have g19 := hk 19 (by decide) (by decide) (by decide)
    have g20 := hk 20 (by decide) (by decide) (by decide)
    refine ⟨⟨(hk 18 (by decide) (by decide) (by decide)).trans h1.labs, hm.df.trans hdf, Nat.le_refl _, by unfold N; omega,
      rfl, rfl, rfl, by rw [g20, h20]; decide, by rw [g19]; exact hne, ?_, fun i hi ↦ ?_⟩, ?_⟩
    · rw [g19, g20, h20]; exact hrun1
    · obtain rfl : i = 0 := by omega
      have b0 := hbw 0 (.var 30) (by rw [hmem]; decide) (by decide)
      have b1 := hbw 8 (.var 31) (by rw [hmem]; decide) (by decide)
      have b2 := hbw 16 (.var 32) (by rw [hmem]; decide) (by decide)
      simp only [Sym.eval, hv, h1.ent.c0, h1.ent.c1, h1.ent.c2] at b0 b1 b2
      rw [g19]
      simp only [Nat.mul_zero, BitVec.add_zero] at b0 ⊢
      exact ⟨b0, b1, b2⟩
    · have e : ∀ o, itA m0 + BitVec.ofNat 64 o = Fb m0 + BitVec.ofNat 64 (232 + o) := fun o ↦ add_add _ _ _
      have w0 := hfw 232 (.var 25) (by rw [hmem]; decide) (by decide)
      have w8 := hfw 240 (.var 33) (by rw [hmem]; decide) (by decide)
      have w16 := hfw 248 (.var 34) (by rw [hmem]; decide) (by decide)
      have w24 := hfw 256 (.var 35) (by rw [hmem]; decide) (by decide)
      have w32 := hfw 264 (.lit 1) (by rw [hmem]; decide) (by decide)
      have w40 := hfw 272 (.lit 64) (by rw [hmem]; decide) (by decide)
      have w48 := hfw 280 (.lit 0) (by rw [hmem]; decide) (by decide)
      have w96 := hfw 328 (.var 36) (by rw [hmem]; decide) (by decide)
      have w104 := hfw 336 (.var 37) (by rw [hmem]; decide) (by decide)
      have w112 := hfw 344 (.var 38) (by rw [hmem]; decide) (by decide)
      simp only [Sym.eval, hv, h1.it.front, h1.c0, h1.c1, h1.c2, h1.cur, h1.last, h1.cref] at w0 w8 w16 w24 w32 w40 w48 w96 w104 w112
      refine ⟨by simpa using w0, fun _ ↦ ⟨?_, ?_, ?_⟩, fun _ ↦ ?_, fun _ ↦ ?_, ?_, ?_, ?_, ?_⟩
      · rw [e 8]; exact w8
      · rw [e 8, add_add _ _ 8]; exact w16
      · rw [e 8, add_add _ _ 16]; exact w24
      · rw [e 32]; exact w32
      · rw [e 40]; exact w40
      · rw [e 48]; exact w48
      · rw [e 96]; exact w96
      · rw [e 104]; exact w104
      · rw [e 112]; exact w112

end

end ProverX64V3Clmul.KeccakGkr.SlotFold.Fold
