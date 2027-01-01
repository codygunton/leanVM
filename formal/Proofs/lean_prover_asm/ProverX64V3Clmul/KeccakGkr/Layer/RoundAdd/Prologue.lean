module

public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Kit
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.HeadLoop

/-!
# `Round::add`: the prologue, the sources' checks, `memset` (x86-64)

`stepEn` (`0` to `12`), `stepSr` (`12` to `232`, `memset` included), `stepBc` (`232` to `257`): the outer loop's first
arrival, `Base` and the accumulators zero.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.FieldE ProverX64V3Clmul.KeccakGkr.RoundAdd
open ProverAsm.Model.KeccakGkr.Power ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift MemsetR memset_leaf)
open ProverX64V3Clmul.Runtime (keepsOff wroteAt keepsOff_none wroteAt_get)
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten eval_load lt_of_wordAt)

@[expose] public section

/-- At `12`: the arguments in their registers. -/
structure AtEn [Host] (k S : Nat) (A : Args) (m0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 12)
  since : Since (S + 4816) m0 st.data
  rdi : reg st.data .rdi = A.rd
  rsi : reg st.data .rsi = A.sp
  rdx : reg st.data .rdx = A.rows
  rcx : reg st.data .rcx = A.ep

/-- At `232`, after `memset`. -/
structure AtBc [Host] (k S : Nat) (A : Args) (m0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 232)
  since : Since (S + 4816) m0 st.data
  rbx : reg st.data .rbx = A.fp
  r12 : reg st.data .r12 = 0#64
  r14 : reg st.data .r14 = A.wp
  r15 : reg st.data .r15 = A.rows
  cw : WordAt st.data.dmem (addBase m0 + BitVec.ofNat 64 96) 8 A.cp.toNat
  ew : WordAt st.data.dmem (addBase m0 + BitVec.ofNat 64 32) 8 A.ep.toNat
  sw : WordAt st.data.dmem (addBase m0 + BitVec.ofNat 64 40) 8 A.sp.toNat
  srcs : ∀ i < 50, WordAt st.data.dmem (addBase m0 + BitVec.ofNat 64 (656 + 8 * i)) 8 (srcStack.getD i 0)
  zero : ∀ j < 1280, st.data.dmem.get? (addBase m0 + BitVec.ofNat 64 (1216 + j)) = some 0

/-- At `257` the first time. -/
structure AtFst [Host] (k S : Nat) (A : Args) (F : PowerField) (m0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 257)
  base : Base (S + 4816) A F m0 st.data
  rax : reg st.data .rax = 25#64
  rcx : reg st.data .rcx = 0#64
  r12 : reg st.data .r12 = 0#64
  zero : ∀ j < 1280, st.data.dmem.get? (addBase m0 + BitVec.ofNat 64 (1216 + j)) = some 0

end

public section
variable [Host] {k S : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop} {A : Args}
  {F : PowerField} {tb : ℕ → ℕ → Limbs} {a c : ℕ → ℕ} {t : Fin 4 → ℕ → ℕ} {sums : Fin 8 → ℕ → ℕ} {eq : F192}
  {m0 : MachineData}

theorem stepEn (hp : Placed code k) (hl : Lift tr Rd Wr) (P : AP Rd Wr S A F tb a c t sums eq m0) {R : MachineState → Prop}
    (cont : ∀ st, AtEn k S A m0 st → Eventually tr R st) : Eventually tr R ⟨m0, Host.addrOf (k + 0)⟩ := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := P.geo
  have h48 : (rspOf m0 - 48#64).toNat = (rspOf m0).toNat - 48 := by bv_omega
  have hB : (addBase m0 - 8#64).toNat = (addBase m0).toNat - 8 := by bv_omega
  have b0 : ∀ i < 56, (rspOf m0 - 48#64 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 48 + i := fun i hi ↦ by
    rw [toNat_add_ofNat _ _ (by omega), h48]
  have b1 : ∀ i < 4744, (addBase m0 - 8#64 + BitVec.ofNat 64 i).toNat = (addBase m0).toNat - 8 + i := fun i hi ↦ by
    rw [toNat_add_ofNat _ _ (by omega), hB]
  have hn0 : NoWrap (rspOf m0 - 48#64) 56 := by unfold NoWrap; omega
  have hn1 : NoWrap (addBase m0 - 8#64) 4744 := by unfold NoWrap; omega
  let env : Env := { Env.ofMachine m0 [(rspOf m0 - 48#64, 56), (addBase m0 - 8#64, 4744)] with roRegions := [] }
  have hap : (addBase m0).toNat - 8 + 4744 ≤ (rspOf m0).toNat - 48 := by omega
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨fun i hi ↦ (P.stkByte (by rw [b0 i hi]; omega) (by rw [b0 i hi]; omega)).1, hn0⟩,
      ⟨fun i hi ↦ (P.stkByte (by rw [b1 i hi]; omega) (by rw [b1 i hi]; omega)).1, hn1⟩, trivial⟩ ?_
    intro r r' b b' n n' _ hne h1 h2
    have hr : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    rcases (by omega : r = 0 ∧ r' = 1 ∨ r = 1 ∧ r' = 0) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases h1 <;> cases h2 <;>
      (unfold Apart; omega)
  have hin : EnvIn Rd Wr env := EnvIn.of ⟨rwIn (ro := []) fun i hi ↦ (P.stkByte (by rw [b0 i hi]; omega) (by rw [b0 i hi]; omega)).2,
    rwIn (ro := []) fun i hi ↦ (P.stkByte (by rw [b1 i hi]; omega) (by rw [b1 i hi]; omega)).2, trivial⟩
  have hfr : enFr.eval env = addBase m0 - 8#64 + BitVec.ofInt 64 680 := by
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 (rspOf m0 - 48#64 + BitVec.ofInt 64 0) (BitVec.ofNat 64 maskS))
      (BitVec.ofNat 64 4064) = _
    rw [sub64, and64, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, show BitVec.ofInt 64 680 = 680#64 from rfl]
    unfold addBase
    bv_omega
  have hm : Match env enS m0 := by
    refine match_ofMachine_ro (ro := []) ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨hfr, trivial⟩
    show rspOf m0 = rspOf m0 - 48#64 + BitVec.ofInt 64 48
    rw [show BitVec.ofInt 64 48 = 48#64 from rfl, BitVec.sub_add_cancel]
  refine walkR hp hl okEn_run hwf hin (fun lf h ↦ ?_) rfl hm fun lf st' h hm' _ hs ↦ cont st' ?_
  · simp only [okEn, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1.1.1.1]; trivial
  simp only [okEn, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  rw [h1] at hs
  have hr0 : env.regions[0]? = some (rspOf m0 - 48#64, 56) := rfl
  have hpu := fun p hp hN ↦ put_word hm' hr0 h6 (p := p) hp hN
  refine ⟨hs, ⟨fun p hp ↦ ?_, hm'.kept_ro hwf, ?_, ?_, hm'.df.trans P.df, fun q hq ↦ ?_⟩, ?_, ?_, ?_, ?_⟩
  · by_cases hin0 : InRange (rspOf m0 - 48#64) 56 p
    · obtain ⟨j, hj, rfl⟩ := Skip.eq_add_of_inRange hin0
      rw [b0 j hj] at hp
      have := hm'.mem 0 _ _ hr0 j hj
      unfold memByte at this
      rwa [keepsOff_none h5 hj fun ab hab h ↦ by
        rw [List.mem_singleton] at hab; subst hab; simp only at h; omega] at this
    · refine get?_of_unwritten hm' hwf h2 fun r hr b sz hb hin ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> cases hb
      · exact hin0 hin
      · obtain ⟨j, hj, rfl⟩ := Skip.eq_add_of_inRange hin
        rw [b1 j hj] at hp
        omega
  · refine (reg_at hm' h4 (r := .rsp) rfl).trans ?_
    show BinOp.apply .sub .W64 (enFr.eval env) (BitVec.ofNat 64 672) = _
    rw [sub64, hfr, show BitVec.ofInt 64 680 = 680#64 from rfl]
    bv_omega
  · refine (reg_at hm' h4 (r := .rbp) rfl).trans ?_
    show rspOf m0 - 48#64 + BitVec.ofInt 64 40 = _
    rw [show BitVec.ofInt 64 40 = 40#64 from rfl]
    bv_omega
  · simp only [pushL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpu (0, .reg .rbx) (by simp) (by decide)
    · exact hpu (8, .reg .r12) (by simp) (by decide)
    · exact hpu (16, .reg .r13) (by simp) (by decide)
    · exact hpu (24, .reg .r14) (by simp) (by decide)
    · exact hpu (32, .reg .r15) (by simp) (by decide)
    · exact hpu (40, .reg .rbp) (by simp) (by decide)
  · exact (keep_get hm' h3 (by simp)).trans P.rdi
  · exact (keep_get hm' h3 (by simp)).trans P.rsi
  · exact (keep_get hm' h3 (by simp)).trans P.rdx
  · exact (keep_get hm' h3 (by simp)).trans P.rcx

/-- The regions read before `memset`. -/
@[expose] def srRs [Kraken.Labels] (A : Args) : List (BitVec 64 × Nat) :=
  (A.rd, 80) :: (A.rows, 64) :: ((List.range 12).map fun i ↦ (addrOf (srcLabels.getD i ""), 32)) ++ [(gotAddr "memset", 8)]

omit [Host] in
theorem srRs_src [Kraken.Labels] {i : Nat} (hi : i < 12) : (srRs A)[2 + i]? = some (addrOf (srcLabels.getD i ""), 32) := by
  interval_cases i <;> rfl

theorem stepSr (hp : Placed code k) (hl : Lift tr Rd Wr) (hset : MemsetR tr Rd Wr S) (P : AP Rd Wr S A F tb a c t sums eq m0)
    {st : MachineState} (h : AtEn k S A m0 st) {R : MachineState → Prop}
    (cont : ∀ st, AtBc k S A m0 st → Eventually tr R st) : Eventually tr R st := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := P.geo
  have hs := h.since
  have hB : (addBase m0 - 8#64).toNat = (addBase m0).toNat - 8 := by bv_omega
  have b1 : ∀ i < 4744, (addBase m0 - 8#64 + BitVec.ofNat 64 i).toNat = (addBase m0).toNat - 8 + i := fun i hi ↦ by
    rw [toNat_add_ofNat _ _ (by omega), hB]
  have hbyte : ∀ q : BitVec 64, (rspOf m0).toNat - (S + 4816) ≤ q.toNat → q.toNat < (rspOf m0).toNat + 8 →
      (st.data.dmem.get? q).isSome ∧ Rd q ∧ Wr q := fun q h1 h2 ↦ ⟨hs.kept q (P.stkByte h1 h2).1, (P.stkByte h1 h2).2⟩
  have hgg := P.got.1 "memset" (by simp)
  have hgs : ∀ i < 8, st.data.dmem.get? (gotAddr "memset" + BitVec.ofNat 64 i) = m0.dmem.get? (gotAddr "memset" + BitVec.ofNat 64 i) :=
    fun i hi ↦ hs.same _ (by
      obtain ⟨-, hn, ha, -⟩ := hgg
      unfold NoWrap at hn
      unfold Apart at ha
      rw [addF, KeccakGkr.toNat_sub_of_le g1] at ha
      rw [toNat_add_ofNat _ _ (by omega)]
      omega)
  have hgot : RReg Rd st.data (addBase m0 - 8#64, 4744) (gotAddr "memset", 8) := by
    obtain ⟨-, hn, ha, -⟩ := hgg
    refine ⟨fun i hi ↦ hs.kept _ (P.got.mapped (by simp) i hi), hn, ?_, fun i hi ↦ P.hGot _ (NativeRustcX64.Sym.Cfg.inRange_base_add hi)⟩
    unfold Apart at ha ⊢
    rw [addF, KeccakGkr.toNat_sub_of_le g1] at ha
    simp only [hB]
    omega
  have hrr : ∀ r ∈ A.reads, RReg Rd st.data (addBase m0 - 8#64, 4744) r := fun r hr ↦
    P.rreg hs hr (by simp only [hB]; omega) (by simp only [hB]; omega)
  have hrs : ∀ r ∈ srRs A, RReg Rd st.data (addBase m0 - 8#64, 4744) r := by
    intro r hr
    simp only [srRs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | hr) | rfl
    · exact hrr _ (by simp [Args.reads])
    · exact hrr _ (by simp [Args.reads])
    · exact hrr _ (List.mem_append_left _ hr)
    · exact hgot
  let env : Env := fE st.data (addBase m0 - 8#64, 4744) (srRs A) (List.range' 1 15) (Host.addrOf (k + 232)).toBitVec
  have hro : ∀ j < (srRs A).length, j + 1 ∈ List.range' 1 15 := fun j hj ↦
    List.mem_range'_1.mpr ⟨by omega, by have : j < 15 := hj; omega⟩
  have hwf : env.WFRo := fE_wf (fun i hi ↦ (hbyte _ (by rw [b1 i hi]; omega) (by rw [b1 i hi]; omega)).1) (by unfold NoWrap; simp only [hB]; omega) hrs hro
  have hin : EnvIn Rd Wr env := fE_in (fun i hi ↦ (hbyte _ (by rw [b1 i hi]; omega) (by rw [b1 i hi]; omega)).2) hrs hro
  have hbs : ∀ i < 12, env.base (3 + i) = addrOf (srcLabels.getD i "") := fun i hi ↦ by
    refine Env.base_eq (n := 32) ?_
    show ((addBase m0 - 8#64, 4744) :: srRs A)[3 + i]? = _
    rw [show 3 + i = (2 + i) + 1 by omega, List.getElem?_cons_succ]
    exact srRs_src hi
  have hsrc : ∀ i < 12, WordsAt st.data.dmem (addrOf (srcLabels.getD i "")) 4 fun w ↦ (srcWords.getD i []).getD w 0 := fun i hi ↦
    P.words hs (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)) (P.src i hi).2
  have hrd : (A.rd, 80) ∈ A.reads := by simp [Args.reads]
  have hrw : (A.rows, 64) ∈ A.reads := by simp [Args.reads]
  have w40 := P.word hs hrd (o := 40) (Nat.le_of_ble_eq_true rfl) P.w40
  have w64 := P.word hs hrd (o := 64) (Nat.le_of_ble_eq_true rfl) P.w64
  have w72 := P.word hs hrd (o := 72) (Nat.le_of_ble_eq_true rfl) P.w72
  have w56 := P.word hs hrd (o := 56) (Nat.le_of_ble_eq_true rfl) P.w56
  have w32 := P.word hs hrd (o := 32) (Nat.le_of_ble_eq_true rfl) P.w32
  have wrow : ∀ i : Fin 4, WordAt st.data.dmem (A.rows + BitVec.ofNat 64 (16 * i.val + 8)) 8 4800 := fun i ↦
    P.word hs hrw (by simp only; omega) (P.rows i).2.1
  have hm1 : Match env (initRo (List.range' 1 15) ([4744, 80, 64] ++ List.replicate 12 32 ++ [8])
      [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rdx, .ptr 2 0)]
      ((List.range 12).map fun i ↦ (srcLabels.getD i "", 3 + i)) ((List.range 12).map fun i ↦ alignFact (3 + i) 32)
      [(.label ("memset" ++ "@GOTPCREL"), 15, 0)]) st.data := by
    refine match_ofMachine_ro (regionsOk_map ((addBase m0 - 8#64, 4744) :: srRs A)) ⟨?_, ?_, ?_, trivial⟩ ?_ ?_ ⟨?_, trivial⟩
    · show rspOf st.data = addBase m0 - 8#64 + BitVec.ofInt 64 8
      rw [hs.rsp, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
    · exact h.rdi.trans (BitVec.add_zero _).symm
    · exact h.rdx.trans (BitVec.add_zero _).symm
    · exact allOf_map_range fun i hi ↦ hbs i hi
    · exact allOf_map_range fun i hi ↦ align_eval (p := 5) (by decide) (by
        have := (P.src i hi).1
        exact (congrArg (fun x ↦ x.toNat % 32) (hbs i hi)).trans this)
    · exact (BitVec.add_zero _).symm
  have hm : Match env srS st.data := by
    have h2 : Match env _ st.data := hm1.withKnownBytes (r := 15) (off := 0) (n := 8) (v := .label "memset") fun i hi ↦ by
      rw [Nat.zero_add]
      exact (hgs i hi).trans (P.got.byte (by simp) hi)
    have h3 := match_withW (r := 1) (ws := rdLens) h2 fun w hw ↦ by
      simp only [rdLens, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact w40
      · exact w64
    have h4 := match_withW (r := 2) (ws := rowLens) h3 fun w hw ↦ by
      simp only [rowLens, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact wrow 0
      · exact wrow 1
      · exact wrow 2
      · exact wrow 3
    have key : ∀ (l : List Nat), (∀ i ∈ l, i < 12) → ∀ {T : SState}, Match env T st.data →
        Match env (l.foldl (fun T i ↦ withW (3 + i) (srcKnown i) T) T) st.data := by
      intro l
      induction l with
      | nil => exact fun _ _ h ↦ h
      | cons i l ih =>
        intro hi T hT
        refine ih (fun x hx ↦ hi x (List.mem_cons_of_mem _ hx)) (match_withW hT fun w hw ↦ ?_)
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
        have hi' := hi i List.mem_cons_self
        rw [hbs i hi']
        exact (hsrc i hi').2 j (List.mem_range.mp hj)
    exact key _ (fun i hi ↦ List.mem_range.mp hi) h4
  refine walkR hp hl okSr_run hwf hin (fun lf h ↦ ?_) h.pc hm fun lf st1 hok hm' _ hstop ↦ ?_
  · simp only [okSr, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1.1.1]; rfl
  simp only [okSr, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩ := hok
  rw [o1] at hstop
  have hr0 : env.regions[0]? = some (addBase m0 - 8#64, 4744) := rfl
  have hreg := fun {r v} (hl : List.lookup r _ = some v) ↦ reg_at hm' o4 hl
  have hpu := fun p hp hN ↦ put_word hm' hr0 o5 (p := p) hp hN
  have hk1 := hm'.kept_ro hwf
  have hout : ∀ p, ¬ InRange (addBase m0 - 8#64) 4744 p → st1.data.dmem.get? p = st.data.dmem.get? p := fun p hp ↦
    get?_of_unwritten hm' hwf o2 fun r hr b sz hb hin ↦ by
      rw [List.mem_singleton] at hr; subst hr; cases hb; exact hp hin
  have hrsp1 : rspOf st1.data = addBase m0 - 8#64 := (hreg (r := .rsp) rfl).trans (BitVec.add_zero _)
  refine memset_leaf (B := addBase m0 - 8#64) (o := 1224) (len := 1280) hset hstop hrsp1
    ((hreg (r := .rdi) rfl).trans (by show addBase m0 - 8#64 + BitVec.ofInt 64 1224 = _; rw [show BitVec.ofInt 64 1224 = BitVec.ofNat 64 1224 by decide]))
    (by rw [hreg (r := .rdx) rfl]; rfl) (by rw [hreg (r := .rsi) rfl]; rfl) (by decide) (by omega) (by omega)
    (fun i hi ↦ hk1 _ (hbyte _ ?_ ?_).1) (.of (by rw [hrsp1, hB]; omega) (hm'.df.trans hs.df)) (fun q h1 h2 ↦ (hbyte q (by omega) (by omega)).2)
    fun st2 hpc2 hrsp2 hz2 hsm2 hsv2 hk2 hdf2 ↦ cont st2 ?_
  · have e : (addBase m0 - 8#64 - BitVec.ofNat 64 S).toNat = (addBase m0).toNat - 8 - S := by
      rw [KeccakGkr.toNat_sub_of_le (by omega), hB]
    rw [toNat_add_ofNat _ _ (by omega), e]; omega
  · have e : (addBase m0 - 8#64 - BitVec.ofNat 64 S).toNat = (addBase m0).toNat - 8 - S := by
      rw [KeccakGkr.toNat_sub_of_le (by omega), hB]
    rw [toNat_add_ofNat _ _ (by omega), e]; omega
  have hback : ∀ o : Nat, addBase m0 - 8#64 + BitVec.ofNat 64 (8 + o) = addBase m0 + BitVec.ofNat 64 o := fun o ↦ by
    rw [← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have hw2 : ∀ {o : Nat} {v : Sym} {x : Nat}, (8 + o, v) ∈ (0, Sym.retAddr) :: (104, .load 1 56 8) :: (40, .reg .rcx) :: (48, .reg .rsi) ::
      ((List.range 50).map fun i ↦ (664 + 8 * i, Sym.lit (srcStack.getD i 0))) → o + 8 ≤ 1216 → (v.eval env).toNat = x →
      WordAt st2.data.dmem (addBase m0 + BitVec.ofNat 64 o) 8 x := fun {o v x} hv ho hx ↦ by
    have := hpu (8 + o, v) hv (by simp only; omega)
    rw [hback] at this
    subst hx
    refine this.of_agree fun i hi ↦ hsm2 _ ?_ ?_ <;>
      (rw [addr_add, toNat_add_ofNat _ _ (by omega), hB]; omega)
  refine ⟨hpc2, ⟨fun p hp ↦ ?_, fun p hp ↦ hk2 p (hk1 p (hs.kept p hp)), ?_, ?_, hdf2, fun q hq ↦ ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · rw [hsm2 p (by rw [hB]; omega) (by rw [hB]; omega), hout p fun hin ↦ ?_, hs.same p hp]
    obtain ⟨j, hj, rfl⟩ := Skip.eq_add_of_inRange hin
    rw [b1 j hj] at hp
    omega
  · rw [hrsp2, BitVec.sub_add_cancel]
  · exact (hsv2 .rbp rfl).trans ((keep_get hm' o3 (by simp)).trans hs.rbp)
  · have hq2 : q.2 ≤ 40 := by
      simp only [pushL, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h48 : (rspOf m0 - 48#64).toNat = (rspOf m0).toNat - 48 := by bv_omega
    have hx : ∀ i < 8, (rspOf m0 - 48#64 + BitVec.ofNat 64 q.2 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 48 + (q.2 + i) :=
      fun i hi ↦ by rw [addr_add, toNat_add_ofNat _ _ (by omega), h48]
    refine (hs.push q hq).of_agree fun i hi ↦ ?_
    rw [hsm2 _ (by rw [hx i hi, hB]; omega) (by rw [hx i hi, hB]; omega)]
    refine hout _ fun hin ↦ ?_
    obtain ⟨j, hj, he⟩ := Skip.eq_add_of_inRange hin
    have := congrArg BitVec.toNat he
    rw [hx i hi, b1 j hj] at this
    omega
  · exact (hsv2 .rbx rfl).trans ((hreg (r := .rbx) rfl).trans (load64 (r := 1) w72))
  · exact (hsv2 .r12 rfl).trans ((hreg (r := .r12) rfl).trans rfl)
  · exact (hsv2 .r14 rfl).trans ((hreg (r := .r14) rfl).trans (load64 (r := 1) w32))
  · exact (hsv2 .r15 rfl).trans ((hreg (r := .r15) rfl).trans (BitVec.add_zero _))
  · exact hw2 (o := 96) (v := .load 1 56 8) (by simp) (by decide) (congrArg BitVec.toNat (load64 (r := 1) w56))
  · exact hw2 (o := 32) (v := .reg .rcx) (by simp) (by decide) (congrArg BitVec.toNat h.rcx)
  · exact hw2 (o := 40) (v := .reg .rsi) (by simp) (by decide) (congrArg BitVec.toNat h.rsi)
  · refine hw2 (o := 656 + 8 * i) (v := .lit (srcStack.getD i 0)) ?_ (by omega) ?_
    · rw [show 8 + (656 + 8 * i) = 664 + 8 * i by omega]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))))
    · show (BitVec.ofNat 64 (srcStack.getD i 0)).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      exact (by decide : ∀ i < 50, srcStack.getD i 0 < 2 ^ 64) i hi
  · have := hz2 j hj
    rwa [show 1224 + j = 8 + (1216 + j) by omega, hback] at this

theorem stepBc (hp : Placed code k) (hl : Lift tr Rd Wr) (P : AP Rd Wr S A F tb a c t sums eq m0)
    {st : MachineState} (h : AtBc k S A m0 st) {R : MachineState → Prop}
    (cont : ∀ st, AtFst k S A F m0 st → Eventually tr R st) : Eventually tr R st := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := P.geo
  have hs := h.since
  obtain ⟨f1, f2, f3⟩ := P.frame hs
  have b1 : ∀ i < 4736, (addBase m0 + BitVec.ofNat 64 i).toNat = (addBase m0).toNat + i := fun i hi ↦
    toNat_add_ofNat _ _ (by omega)
  have hfp : (A.fp, 96) ∈ A.reads := by simp [Args.reads]
  have hrw : (A.rows, 64) ∈ A.reads := by simp [Args.reads]
  let rs : List (BitVec 64 × Nat) := [(A.fp, 96), (A.rows, 64)]
  have hrs : ∀ r ∈ rs, RReg Rd st.data (addBase m0, 4736) r := by
    intro r hr
    simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact P.rreg hs hfp (by simp only; omega) (by simp only; omega)
    · exact P.rreg hs hrw (by simp only; omega) (by simp only; omega)
  let env : Env := fE st.data (addBase m0, 4736) rs [1, 2]
  have hro : ∀ j < rs.length, j + 1 ∈ [1, 2] := fun j hj ↦ by
    have : j < 2 := hj
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hwf : env.WFRo := fE_wf f1 f2 hrs hro
  have hin : EnvIn Rd Wr env := fE_in f3 hrs hro
  have hm : Match env bcS0 st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ trivial
      ⟨align_eval (p := 5) (by decide) (show (addBase m0).toNat % 32 = 0 from g3), trivial⟩ trivial
    · exact hs.rsp.trans (BitVec.add_zero _).symm
    · exact h.rbx.trans (BitVec.add_zero _).symm
    · exact h.r15.trans (BitVec.add_zero _).symm
  refine walkR hp hl okBc_run hwf hin (fun lf h ↦ ?_) h.pc hm fun lf st1 hok hm' _ hstop ↦ cont st1 ?_
  · simp only [okBc, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1.1.1.1]; trivial
  simp only [okBc, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩ := hok
  rw [o1] at hstop
  have hr0 : env.regions[0]? = some (addBase m0, 4736) := rfl
  have hreg := fun {r v} (hl : List.lookup r _ = some v) ↦ reg_at hm' o4 hl
  have hpu := fun p hp hN ↦ put_word hm' hr0 o5 (p := p) hp hN
  have hsame := fE_same hm' hwf o2 o6
  have hoff : ∀ o < 4736, (∀ ab ∈ [(24, 32), (48, 96), (104, 112), (4192, 4320)], ¬ (ab.1 ≤ o ∧ o < ab.2)) →
      st1.data.dmem.get? (addBase m0 + BitVec.ofNat 64 o) = st.data.dmem.get? (addBase m0 + BitVec.ofNat 64 o) := fun o ho hn ↦
    hsame _ fun ⟨o', ho', he, ab, hab, h1⟩ ↦ by
      have := congrArg BitVec.toNat he
      rw [b1 o ho, b1 o' ho'] at this
      obtain rfl : o = o' := by omega
      exact hn ab hab h1
  have hwk : ∀ {o v : Nat}, o + 8 ≤ 4736 → (∀ j < 8, ∀ ab ∈ [(24, 32), (48, 96), (104, 112), (4192, 4320)], ¬ (ab.1 ≤ o + j ∧ o + j < ab.2)) →
      WordAt st.data.dmem (addBase m0 + BitVec.ofNat 64 o) 8 v → WordAt st1.data.dmem (addBase m0 + BitVec.ofNat 64 o) 8 v :=
    fun ho hn hw ↦ hw.of_agree fun i hi ↦ by rw [addr_add]; exact hoff _ (by omega) (hn i hi)
  have hbc : ∀ {o r : Nat} {v : Nat}, o + 8 ≤ 96 → WordAt m0.dmem (A.fp + BitVec.ofNat 64 o) 8 v →
      ((Sym.load 1 o 8).eval env).toNat = v := fun ho hw ↦ load_nat (r := 1) (P.word hs hfp ho hw)
  have hrow : ∀ i : Fin 4, (Sym.load 2 (16 * i.val) 8).eval env = A.tp i := fun i ↦
    load64 (r := 2) (P.word hs hrw (by simp only; omega) (P.rows i).1)
  refine ⟨hstop, ⟨⟨fun p hp ↦ (hsame p fun ⟨o, ho, he, _⟩ ↦ ?_).trans (hs.same p hp), fun p hp ↦ hm'.kept_ro hwf p (hs.kept p hp),
    (hreg (r := .rsp) rfl).trans (BitVec.add_zero _), (keep_get hm' o3 (by simp)).trans hs.rbp, hm'.df.trans hs.df, fun q hq ↦ ?_⟩,
    fun p hp ↦ ?_, fun i hi ↦ ?_, fun q hq ↦ ?_, fun kk hk q hq ↦ ?_⟩, (hreg (r := .rax) rfl).trans rfl, (hreg (r := .rcx) rfl).trans rfl,
    (keep_get hm' o3 (by simp)).trans h.r12, fun j hj ↦ ?_⟩
  · subst he; rw [b1 o ho] at hp; omega
  · refine (hs.push q hq).of_agree fun i hi ↦ hsame _ fun ⟨o, ho, he, _⟩ ↦ ?_
    have hq2 : q.2 ≤ 40 := by
      simp only [pushL, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h48 : (rspOf m0 - 48#64).toNat = (rspOf m0).toNat - 48 := by bv_omega
    have := congrArg BitVec.toNat he
    rw [addr_add, toNat_add_ofNat _ _ (by omega), b1 o ho, h48] at this
    omega
  · have hput : ∀ {o : Nat} {v : Sym} {x : BitVec 64}, (o, v) ∈ bcWords ++ [(104, .reg .r14), (88, plS (.reg .r14) 38400), (80, plS (.reg .r14) 76800),
        (72, .load 2 0 8), (64, .load 2 16 8), (56, .load 2 32 8), (48, .load 2 48 8), (24, .ptr 1 0)] → o + 8 ≤ 4736 → v.eval env = x →
        WordAt st1.data.dmem (addBase m0 + BitVec.ofNat 64 o) 8 x.toNat := fun {o v x} hv ho hx ↦ by
      subst hx; exact hpu (o, v) hv ho
    have hr14 : (Sym.reg .r14).eval env = A.wp := h.r14
    simp only [fwords, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hput (o := 24) (v := .ptr 1 0) (by simp) (by decide) (BitVec.add_zero _)
    · exact hwk (o := 32) (by decide) (by decide) h.ew
    · exact hwk (o := 40) (by decide) (by decide) h.sw
    · exact hput (o := 48) (v := .load 2 48 8) (by simp) (by decide) (hrow 3)
    · exact hput (o := 56) (v := .load 2 32 8) (by simp) (by decide) (hrow 2)
    · exact hput (o := 64) (v := .load 2 16 8) (by simp) (by decide) (hrow 1)
    · exact hput (o := 72) (v := .load 2 0 8) (by simp) (by decide) (hrow 0)
    · exact hput (o := 80) (v := plS (.reg .r14) 76800) (by simp) (by decide) (by rw [plS_eval, hr14])
    · exact hput (o := 88) (v := plS (.reg .r14) 38400) (by simp) (by decide) (by rw [plS_eval, hr14])
    · exact hwk (o := 96) (by decide) (by decide) h.cw
    · exact hput (o := 104) (v := .reg .r14) (by simp) (by decide) hr14
  · refine hwk (by omega) (fun j hj ab hab ↦ ?_) (h.srcs i hi)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl | rfl | rfl <;> simp only <;> omega
  · have := hpu (4288 + 8 * q, .load 1 88 8) (List.mem_append_left _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hq, by simp⟩))
      (by simp only; omega)
    rwa [hbc (r := 1) (by decide) P.fb2] at this
  · have hv := P.fmd.2 kk hk
    rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, addr_add] at hv
    have hmem : ∀ x ∈ [(4288 + 8 * q, Sym.load 1 88 8), (4256 + 8 * q, .load 1 48 8), (4224 + 8 * q, .load 1 56 8), (4192 + 8 * q, .load 1 64 8)],
        x ∈ bcWords ++ [(104, .reg .r14), (88, plS (.reg .r14) 38400), (80, plS (.reg .r14) 76800),
          (72, .load 2 0 8), (64, .load 2 16 8), (56, .load 2 32 8), (48, .load 2 48 8), (24, .ptr 1 0)] := fun x hx ↦
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hq, hx⟩)
    interval_cases kk
    · have := hpu (4256 + 8 * q, .load 1 48 8) (hmem _ (by simp)) (by simp only; omega)
      rwa [hbc (r := 1) (by decide) hv] at this
    · have := hpu (4224 + 8 * q, .load 1 56 8) (hmem _ (by simp)) (by simp only; omega)
      rwa [hbc (r := 1) (by decide) hv] at this
    · have := hpu (4192 + 8 * q, .load 1 64 8) (hmem _ (by simp)) (by simp only; omega)
      rwa [hbc (r := 1) (by decide) hv] at this
  · rw [hoff _ (by omega) fun ab hab ↦ ?_]
    · exact h.zero j hj
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl | rfl | rfl <;> simp only <;> omega

end

end ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
