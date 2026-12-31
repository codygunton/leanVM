module

public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Outer
public import ProverAsm.Runtime.LibcWitness.Steps

/-!
# `Round::add`: the terms, the weight, the products and the return (x86-64)

`stepCb` (`660` to `1011`): the accumulators' words combined (`2592(%rsp)` on, the model's sums), `to_poly(eq)` in the
vector registers. `stepMl` (`1011` to the return): `AddPost`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.FieldE ProverX64V3Clmul.KeccakGkr.RoundAdd
open ProverAsm.Model.KeccakGkr.Power ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.Trace (eval_load lt_of_wordAt get?_of_unwritten)

@[expose] public section

/-- **At `1011`**: the eight sums of `quad_sums`, six words each, and the weight `w` in the registers. -/
structure AtMl [Host] (k S : Nat) (A : Args) (F : PowerField) (a c : ℕ → ℕ) (t : Fin 4 → ℕ → ℕ) (w : Limbs) (m0 : MachineData)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1011)
  base : Base (S + 4816) A F m0 st.data
  rax : reg st.data .rax = 0#64
  rsi : reg st.data .rsi = A.sp
  qs : ∀ m : Fin 8, ∀ q < 6, WordAt st.data.dmem (addBase m0 + BitVec.ofNat 64 (2592 + 48 * m + 8 * q)) 8 (qsRuns F a c t 25 m q)
  v0 : ∀ j < 8, lane64 (st.data.zmms.get512 .mm0) j = if j = 0 then w 0 else if j = 1 then w 1 else 0
  v1 : ∀ j < 8, lane64 (st.data.zmms.get512 .mm1) j = if j < 2 then w 1 else 0
  v2 : ∀ j < 8, lane64 (st.data.zmms.get512 .mm2) j = if j = 0 then w 2 else 0
  v3 : ∀ j < 8, lane64 (st.data.zmms.get512 .mm3) j = 0

end

public section
variable [Host] {k S : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop} {A : Args}
  {F : PowerField} {tb : ℕ → ℕ → Limbs} {a c : ℕ → ℕ} {t : Fin 4 → ℕ → ℕ} {sums : Fin 8 → ℕ → ℕ} {eq : F192}
  {m0 : MachineData}

omit [Host] in
/-- The combined words are the model's. -/
theorem combW_eq {fb : BitVec 64} {d : DataMem} {n : ℕ} {acc : ℕ → ℕ → Ymm} (h : Accs F a c t n acc fb d) (m : Fin 8) :
    ∀ q < 6, (combW (acc m) q).toNat = qsRuns F a c t n m q := by
  refine wordsAt_X_inj (words_toNat 6 _) (h.ws m) ?_
  rw [← h.p m, ← wordsPoly_combW, wordsPoly_eq_wordsAt]

omit [Host] in
theorem cbW_eval [Kraken.Labels] {env : Env} {acc : ℕ → ℕ → Ymm} {fb : BitVec 64} (hb : env.base 0 = fb) {m : ℕ}
    (h : ∀ tt < 5, ∀ w : Fin 4, WordAt env.mem0 (fb + BitVec.ofNat 64 (accOff m tt w)) 8 (acc m tt w).toNat) {q : ℕ} (hq : q < 6) :
    (cbW m q).eval env = combW (acc m) q := by
  have hl : ∀ tt < 5, ∀ w : Fin 4, env.load 0 (accOff m tt w) 8 = acc m tt w := fun tt htt w ↦
    load64 (r := 0) (by rw [hb]; exact h tt htt w)
  have h1 : ∀ tt < 5, (xorS (.load 0 (accOff m tt 0) 8) (.load 0 (accOff m tt 2) 8)).eval env = acc m tt 0 ^^^ acc m tt 2 := fun tt htt ↦ by
    show env.load 0 (accOff m tt 0) 8 ^^^ env.load 0 (accOff m tt 2) 8 = _
    rw [← hl tt htt 0, ← hl tt htt 2]; rfl
  have h2 : ∀ tt < 5, (xorS (.load 0 (accOff m tt 1) 8) (.load 0 (accOff m tt 3) 8)).eval env = acc m tt 1 ^^^ acc m tt 3 := fun tt htt ↦ by
    show env.load 0 (accOff m tt 1) 8 ^^^ env.load 0 (accOff m tt 3) 8 = _
    rw [← hl tt htt 1, ← hl tt htt 3]; rfl
  show Sym.eval env _ ^^^ Sym.eval env _ = _
  unfold combW
  congr 1
  · split_ifs with hk
    · exact h1 q hk
    · rfl
  · split_ifs with hk
    · exact h2 (q - 1) (by omega)
    · rfl

theorem stepCb (hp : Placed code k) (hl : Lift tr Rd Wr) (P : AP Rd Wr S A F tb a c t sums eq m0) {acc : ℕ → ℕ → Ymm}
    {st : MachineState} (h : AtCb k S A F a c t m0 acc st) {R : MachineState → Prop}
    (cont : ∀ st', AtMl k S A F a c t (PowerBasis.toPoly tb eq) m0 st' → Eventually tr R st') : Eventually tr R st := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := P.geo
  have hB := h.base
  have hs := hB.toSince
  obtain ⟨f1, f2, f3⟩ := P.frame hs
  have hfp : (A.fp, 96) ∈ A.reads := by simp [Args.reads]
  have htp : (A.tbp, 147456) ∈ A.reads := by simp [Args.reads]
  have hep : (A.ep, 24) ∈ A.reads := by simp [Args.reads]
  let rs : List (BitVec 64 × Nat) := [(A.fp, 96), (A.tbp, 147456), (A.ep, 24)]
  have hrs : ∀ r ∈ rs, RReg Rd st.data (addBase m0, 4736) r := by
    intro r hr
    simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact P.rreg hs hfp (by simp only; omega) (by simp only; omega)
    · exact P.rreg hs htp (by simp only; omega) (by simp only; omega)
    · exact P.rreg hs hep (by simp only; omega) (by simp only; omega)
  let env : Env := fE st.data (addBase m0, 4736) rs [1, 2, 3]
  have hro : ∀ j < rs.length, j + 1 ∈ [1, 2, 3] := fun j hj ↦ by
    have : j < 3 := hj
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hwf : env.WFRo := fE_wf f1 f2 hrs hro
  have hin : EnvIn Rd Wr env := fE_in f3 hrs hro
  have hw3 : ∀ q < 3, WordAt st.data.dmem (A.ep + BitVec.ofNat 64 (8 * q)) 8 (toLimbs eq q).toNat := fun q hq ↦ by
    refine P.word hs hep (by simp only; omega) ?_
    obtain ⟨e0, e1, e2⟩ := P.eq
    have cv : ∀ {a x : BitVec 64}, KeccakF.WordAt m0.dmem a x → WordAt m0.dmem a 8 x.toNat := fun h ↦ ProverX64V3Clmul.Trace.wordAt_of_bytesAt h
    interval_cases q
    · have := cv e0
      rwa [show A.ep = A.ep + BitVec.ofNat 64 (8 * 0) from (BitVec.add_zero _).symm] at this
    · exact cv e1
    · exact cv e2
  have hv : ∀ q < 3, env.load 3 (8 * q) 8 = toLimbs eq q := fun q hq ↦ load64 (r := 3) (hw3 q hq)
  have htab : ∀ kk < 24, ∀ b < 256, ∀ q < 3, env.load 2 (6144 * kk + 24 * b + 8 * q) 8 = tb kk b q := fun kk hk b hb q hq ↦ by
    have := P.ftb.2 (768 * kk + 3 * b + q) (by omega)
    beta_reduce at this
    rw [show 8 * (768 * kk + 3 * b + q) = 6144 * kk + 24 * b + 8 * q by omega, show (768 * kk + 3 * b + q) / 768 = kk by omega,
      show (768 * kk + 3 * b + q) % 768 / 3 = b by omega, show (768 * kk + 3 * b + q) % 3 = q by omega] at this
    exact load64 (r := 2) (P.word hs htp (by simp only; omega) this)
  have hkn : ∀ {r o : Nat} {v : Sym} {x : Nat} {T : SState}, WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 8 x → (v.eval env).toNat = x →
      Match env T st.data → Match env (T.withKnownBytes r o 8 v) st.data := fun {r o v x T} hw hx hT ↦
    hT.withKnownBytes fun i hi ↦ by
      have hb := WordAt.byte hw hi
      rw [addr_add] at hb
      rw [hb, Sym.byteOf, hx, Nat.pow_mul]
  have hm : Match env cbS st.data := by
    have h0 : Match env (initRo [1, 2, 3] [frameLocals, 96, 147456, 24] [(.rsp, .ptr 0 0)] [] [alignFact 0 32, alignFact 0 16]) st.data := by
      refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hs.rsp.trans (BitVec.add_zero _).symm, trivial⟩ trivial
        ⟨align_eval (p := 5) (by decide) (show (addBase m0).toNat % 32 = 0 from g3),
          align_eval (p := 4) (by decide) (show (addBase m0).toNat % 16 = 0 by omega), trivial⟩ trivial
    have key : ∀ (l : List Nat), (∀ j ∈ l, j < 24) → ∀ {T : SState}, Match env T st.data →
        Match env (l.foldl (fun S j ↦ S.withBound (ebI j) 766) T) st.data := by
      intro l
      induction l with
      | nil => exact fun _ _ h ↦ h
      | cons j l ih => exact fun hj T hT ↦ ih (fun x hx ↦ hj x (List.mem_cons_of_mem _ hx)) (hT.withBound (ebI_lt hv (hj j List.mem_cons_self)))
    have h1 := key (List.range 24) (fun j hj ↦ List.mem_range.mp hj) h0
    refine hkn (x := 24) (P.word hs hfp (o := 16) (Nat.le_of_ble_eq_true rfl) P.f16) rfl (hkn (x := A.tbp.toNat) (P.word hs hfp (o := 8) (Nat.le_of_ble_eq_true rfl) P.f8) ?_
      (hkn (x := A.ep.toNat) (hB.fw (32, A.ep) (by simp [fwords])) ?_ (hkn (x := A.fp.toNat) (hB.fw (24, A.fp) (by simp [fwords])) ?_ h1))) <;>
      exact congrArg BitVec.toNat (BitVec.add_zero _)
  refine walkR hp hl okCb_run hwf hin (fun lf h ↦ ?_) h.pc hm fun lf st1 hok hm' _ hstop ↦ cont st1 ?_
  · simp only [okCb, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1.1.1.1.1.1.1.1]; trivial
  simp only [okCb, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, l0⟩, l1⟩, l2⟩, l3⟩, o6⟩ := hok
  rw [o1] at hstop
  have hr0 : env.regions[0]? = some (addBase m0, 4736) := rfl
  have hreg := fun {r v} (hl : List.lookup r _ = some v) ↦ reg_at hm' o4 hl
  have hsame := fE_same hm' hwf o2 o6
  have hB1 : Base (S + 4816) A F m0 st1.data := P.step hB (hm'.kept_ro hwf)
    (fun p hp ↦ hsame p fun ⟨o, ho, he, ab, hab, h1⟩ ↦ hp ⟨o, ho, he, by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl <;> (unfold Fix; simp only at h1; omega)⟩)
    ((hreg (r := .rsp) rfl).trans ((BitVec.add_zero _).trans hs.rsp.symm)) (keep_get hm' o3 (by simp)) hm'.df
  have hE := ebS_val hv htab
  refine ⟨hstop, hB1, (hreg (r := .rax) rfl).trans rfl, (hreg (r := .rsi) rfl).trans (load64 (r := 0) (hB.fw (40, A.sp) (by simp [fwords]))),
    fun m q hq ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have := xorAt_word hm' hr0 (o := 2592 + 48 * m + 8 * q) (by have := m.isLt; omega)
      (List.all_eq_true.mp (List.all_eq_true.mp o5 m (List.mem_range.mpr m.isLt)) q (List.mem_range.mpr hq))
    rwa [cbW_eval (acc := acc) rfl (h.accs.w m m.isLt) hq, combW_eq h.accs m q hq] at this
  · rw [lanes_get hm' l0 hj]
    interval_cases j
    · exact hE 0 (by decide)
    · exact hE 1 (by decide)
    all_goals rfl
  · rw [lanes_get hm' l1 hj]
    interval_cases j
    · exact hE 1 (by decide)
    · exact hE 1 (by decide)
    all_goals rfl
  · rw [lanes_get hm' l2 hj]
    interval_cases j
    · exact hE 2 (by decide)
    all_goals rfl
  · rw [lanes_get hm' l3 hj]
    interval_cases j <;> rfl

theorem stepMl (hp : Placed code k) (hl : Lift tr Rd Wr) (P : AP Rd Wr S A F tb a c t sums eq m0)
    {st : MachineState} (h : AtMl k S A F a c t (PowerBasis.toPoly tb eq) m0 st) :
    Eventually tr (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ AddPost S A F tb a c t sums eq m0 st'.data) st := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := P.geo
  have hB := h.base
  have hs := hB.toSince
  obtain ⟨f1, f2, f3⟩ := P.frame hs
  have h48 : (rspOf m0 - 48#64).toNat = (rspOf m0).toNat - 48 := by bv_omega
  have b0 : ∀ i < 56, (rspOf m0 - 48#64 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 48 + i := fun i hi ↦ by
    rw [toNat_add_ofNat _ _ (by omega), h48]
  have hsp : (A.sp, 576) ∈ (A.sp, 576) :: A.reads := List.mem_cons_self
  have hoff := P.offStk hsp
  simp only at hoff
  have hsN : NoWrap A.sp 576 := P.sums.1
  have hsM : Mapped m0.dmem A.sp 576 := by have := P.sums.mapped (s := 0) (len := 576) (by decide) (by decide); rwa [show A.sp + BitVec.ofNat 64 0 = A.sp from BitVec.add_zero _] at this
  have hbyte : ∀ i < 56, ((st.data.dmem.get? (rspOf m0 - 48#64 + BitVec.ofNat 64 i)).isSome) ∧ Rd (rspOf m0 - 48#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    have := P.stkByte (q := rspOf m0 - 48#64 + BitVec.ofNat 64 i) (by rw [b0 i hi]; omega) (by rw [b0 i hi]; omega)
    exact ⟨hs.kept _ this.1, this.2.1⟩
  have hn48 : NoWrap (rspOf m0 - 48#64) 56 := by unfold NoWrap; omega
  let w := PowerBasis.toPoly tb eq
  let env : Env := { Env.ofMachine st.data [(addBase m0, frameLocals), (A.sp, 576), (rspOf m0 - 48#64, 56)] w with roRegions := [0, 2] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨f1, f2⟩, ⟨fun i hi ↦ hs.kept _ (hsM i hi), hsN⟩, ⟨fun i hi ↦ (hbyte i hi).1, hn48⟩, trivial⟩ ?_
    intro r r' b b' n n' hro hne h1 h2
    have hr : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    obtain rfl : r = 1 := by
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
      · exact absurd (by simp [env]) hro
      · rfl
      · exact absurd (by simp [env]) hro
    cases h1
    rcases (by omega : r' = 0 ∨ r' = 2) with rfl | rfl <;> cases h2 <;> (unfold Apart; try simp only [frameLocals]) <;> omega
  have hin : EnvIn Rd Wr env := EnvIn.of ⟨roIn (ro := [0, 2]) (by simp) fun i hi ↦ (f3 i hi).1,
    rwIn (ro := [0, 2]) fun i hi ↦ ⟨P.hRd _ hsp _ (NativeRustcX64.Sym.Cfg.inRange_base_add hi), P.hWr _ (NativeRustcX64.Sym.Cfg.inRange_base_add hi)⟩,
    roIn (ro := [0, 2]) (by simp) fun i hi ↦ (hbyte i hi).2, trivial⟩
  have hm : Match env mlS st.data := by
    have h0 : Match env (initRo [0, 2] [frameLocals, 576, 56] [(.rsp, .ptr 0 0), (.rsi, .ptr 1 0), (.rax, .lit 0), (.rbp, .ptr 2 40)]) st.data := by
      refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨hs.rsp.trans (BitVec.add_zero _).symm, h.rsi.trans (BitVec.add_zero _).symm, h.rax, ?_, trivial⟩
        trivial trivial trivial
      show reg st.data .rbp = rspOf m0 - 48#64 + BitVec.ofInt 64 40
      rw [hs.rbp, show BitVec.ofInt 64 40 = 40#64 from rfl]
      bv_omega
    refine { h0 with vregs := fun r ls hls ↦ ?_ }
    have hv : ∀ {r : RegMm} {ls : List Sym}, (∀ j < 8, lane64 (st.data.zmms.get512 r) j = (vlaneAt ls j).eval env) →
        VecOk env ls (st.data.zmms.get512 r) := fun h j hj ↦ h j (by have : 64 * j < 512 := hj; omega)
    have hmem := NativeRustcX64.Sym.Cfg.vlookup_mem hls
    simp only [mlS, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hv fun j hj ↦ by rw [h.v0 j hj]; interval_cases j <;> rfl
    · exact hv fun j hj ↦ by rw [h.v1 j hj]; interval_cases j <;> rfl
    · exact hv fun j hj ↦ by rw [h.v2 j hj]; interval_cases j <;> rfl
    · exact hv fun j hj ↦ by rw [h.v3 j hj]; interval_cases j <;> rfl
  refine walkR hp hl okMl_run hwf hin (fun lf h ↦ ?_) h.pc hm fun lf st1 hok hm' _ hstop ↦ .done _ ?_
  · simp only [okMl, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1.1]; trivial
  simp only [okMl, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := hok
  rw [o1] at hstop
  have hreg := fun {r v} (hl : List.lookup r _ = some v) ↦ reg_at hm' o3 hl
  have hr1 : env.regions[1]? = some (A.sp, 576) := rfl
  have hout : ∀ p, ¬ InRange A.sp 576 p → st1.data.dmem.get? p = st.data.dmem.get? p := fun p hp ↦
    get?_of_unwritten hm' hwf o2 fun r hr b sz hb hin ↦ by
      rw [List.mem_singleton] at hr; subst hr; cases hb; exact hp hin
  have hpush : ∀ q ∈ pushL, env.load 2 q.2 8 = reg m0 q.1 := fun q hq ↦ load64 (r := 2) (hs.push q hq)
  have hret : retOf m0 = Int64.ofBitVec (env.load 2 48 8) := by
    have he : rspOf m0 - 48#64 + BitVec.ofNat 64 48 = rspOf m0 := BitVec.sub_add_cancel _ _
    have hw0 : WordAt st.data.dmem (rspOf m0 - 48#64 + BitVec.ofNat 64 48) 8 (wordOf m0.dmem (rspOf m0) 8) := by
      rw [he]
      refine WordAt.of_agree (d := m0.dmem) ⟨fun i hi ↦ (P.stkByte ?_ ?_).1, rfl⟩ fun i hi ↦ hs.same _ ?_ <;>
        (rw [toNat_add_ofNat _ _ (by omega)]; omega)
    refine ProverAsm.Runtime.LibcWitness.retOf_word ⟨fun i hi ↦ (P.stkByte ?_ ?_).1, (load_nat (r := 2) hw0).symm⟩ <;>
      (rw [toNat_add_ofNat _ _ (by omega)]; omega)
  have hsv : ∀ q ∈ pushL, reg st1.data q.1 = reg m0 q.1 := fun q hq ↦ by
    refine Eq.trans ?_ (hpush q hq)
    simp only [pushL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hreg (r := .rbx) rfl
    · exact hreg (r := .r12) rfl
    · exact hreg (r := .r13) rfl
    · exact hreg (r := .r14) rfl
    · exact hreg (r := .r15) rfl
    · exact hreg (r := .rbp) rfl
  have hsumw : ∀ m : Fin 8, ∀ q < 9, WordAt st.data.dmem (A.sp + BitVec.ofNat 64 (72 * m + 8 * q)) 8 (sums m q) := fun m q hq ↦ by
    have hm8 := m.isLt
    have := P.sums.2 (9 * m + q) (by omega)
    rw [show 8 * (9 * m.val + q) = 72 * m + 8 * q by omega] at this
    have e1 : (⟨(9 * m.val + q) / 9 % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = m := Fin.ext (by show (9 * m.val + q) / 9 % 8 = m.val; omega)
    simp only [e1, show (9 * m.val + q) % 9 = q by omega] at this
    refine this.of_agree fun i hi ↦ hs.same _ ?_
    unfold NoWrap at hsN
    rw [addr_add, toNat_add_ofNat _ _ (by omega)]; omega
  refine ⟨hstop.trans hret.symm, ?_, ⟨hsN, fun n hn ↦ ?_⟩, fun p hp ↦ ?_, ⟨fun r hr ↦ ?_, fun p hp ↦ hm'.kept_ro hwf p (hs.kept p hp)⟩, hm'.df.trans hs.df⟩
  · refine (hreg (r := .rsp) rfl).trans ?_
    show rspOf m0 - 48#64 + BitVec.ofInt 64 56 = _
    rw [show BitVec.ofInt 64 56 = 56#64 from rfl]
    bv_omega
  · have hm8 : n / 9 < 8 := by omega
    have := xorAt_word hm' hr1 (o := 72 * (n / 9) + 8 * (n % 9)) (by omega)
      (List.all_eq_true.mp (List.all_eq_true.mp o4 (n / 9) (List.mem_range.mpr hm8)) (n % 9) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
    rw [show 72 * (n / 9) + 8 * (n % 9) = 8 * n by omega] at this
    have e1 : (⟨n / 9 % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = ⟨n / 9, hm8⟩ := Fin.ext (Nat.mod_eq_of_lt hm8)
    show WordAt _ _ _ (addQuadWords F tb a c t sums eq ⟨n / 9 % 8, Nat.mod_lt _ (by decide)⟩ (n % 9))
    rw [e1]
    have hv : ((mlW (n / 9) (n % 9)).eval env).toNat = addQuadWords F tb a c t sums eq ⟨n / 9, hm8⟩ (n % 9) := by
      rw [mlW, eval_mlOut (q' := fun q ↦ env.load 0 (2592 + 48 * (n / 9) + 8 * q) 8) (w' := w) (s' := fun q ↦ env.load 1 (72 * (n / 9) + 8 * q) 8)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) rfl]
      exact mlVal_toNat (fun q hq ↦ load_nat (r := 0) (h.qs ⟨n / 9, hm8⟩ q hq)) (fun _ _ ↦ rfl)
        (fun q hq ↦ load_nat (r := 1) (hsumw ⟨n / 9, hm8⟩ q hq)) _ (Nat.mod_lt _ (by decide))
    rwa [hv] at this
  · rw [hout p fun h ↦ hp (.inl h)]
    refine hs.same p fun h ↦ hp (.inr ?_)
    rw [KeccakGkr.scratch_iff (by rw [addF]; exact g1), addF]
    exact h
  · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact hsv (.rbx, 0) (by simp [pushL])
    · exact hsv (.rbp, 40) (by simp [pushL])
    · exact hsv (.r12, 8) (by simp [pushL])
    · exact hsv (.r13, 16) (by simp [pushL])
    · exact hsv (.r14, 24) (by simp [pushL])
    · exact hsv (.r15, 32) (by simp [pushL])

end

end ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
