module

public import ProverAsm.Bus.X64.TableInputs.Scaled.Load

/-!
# `BusForm::scaled`: the products

`nk_step`: the second call of `malloc`. `pm2_step`, `hd2_step`, `rq2_step`: the loop over the products, each one's two
columns copied, its coefficient times `w`.
-/

namespace ProverAsm.Bus.X64.TableInputs.Scaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.TableInputs ProverAsm.Bus.X64.Sret
open ProverAsm.Model.Bus.Balance (BusForm)
open ProverX64V3Clmul.Bus.BusFormScaled (code)
open ProverAsm.Bus.X64.BalanceCallees.FoldHalves (add64 sub64 mul64 laneOf)
open ProverAsm.Bus.X64.LayoutTables (zero_test)

set_option Elab.async false

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {f : BusForm} {w : E} {cp pp : BitVec 64}
  {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **`malloc(40 k)`.** -/
theorem nk_step (hp : Placed code k) (hmal : MallocSpec rt Sc) (hSc : Sc + fsz ≤ S)
    (C : Ctx rt S fsz 72 σ0 (ros m0 cp pp f) m0) (I : Inp f w cp pp m0)
    (hA : AtS k rt S fsz 72 σ0 m0 nk (bl1 f) (PK f w false) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtS k rt S fsz 72 σ0 m0 pm2
      (fun g ↦ mal (g 26) (40 * f.prods.length) ++ bl1 f g) (P2 f w pp) g' st') st := by
  have hb := bases hA rfl rfl
  obtain ⟨σ, H, -, hV, h22, hz⟩ := id hA.p
  obtain ⟨-, -, l32, -⟩ := form_load (env := nk.envAt k g st.data) C I H rfl hb.g4
  have hk := I.kl
  have h0 : f.prods.length ≠ 0 := fun h ↦ by have := hz.mp h; cases this
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wNk ⟨rfl, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  refine AtS.malloc C hA hm hpc hmal (sz := 40 * f.prods.length) (P' := P2 f w pp)
    (bl' := fun g ↦ mal (g 26) (40 * f.prods.length) ++ bl1 f g) okNk ckNk hSc (fun _ ↦ ⟨?_, by omega⟩)
    fun σ σ2 d2 _ _ _ _ hal hs ↦ ⟨rfl, ?_⟩
  · rw [show reg st'.data .rdi = _ from hm.regs .rdi _ rdiNk]
    exact bytesS_eval (a := 4) h22 (by omega)
  · exact ⟨regs_flat C ⟨hb.g4, hb.g3, hb.g18, hb.g19⟩ rfl rfl rfl, (fun _ hq ↦ nomatch hq), tab_bound hb.g19 I.al,
      hV.congr hs, h22, l32, Nat.pos_of_ne_zero h0, hal⟩

/-- The regions and the aliases of the second loop, product `i` next. -/
theorem tgt2 (C : Ctx rt S fsz 72 σ0 (ros m0 cp pp f) m0) (I : Inp f w cp pp m0) {B : Cut2}
    (hB : B.rs = rs0 ++ [(40, 40), (41, 40)] ∧ B.ro = [2, 3, 4, 5, 6] ∧ B.born = [7] ∧
      B.aliases = [(key 23, 6, 32), (key 26, 7, 32)] ∧ B.bounds = [alignFact 5 16])
    {P : (Nat → BitVec 64) → DataMem → Prop} {d d' : MachineData} {σ : RtState} {i : Nat} (hb : Bases (m0 := m0) g)
    (H : Held rt S 72 σ0 m0 (bl2 f g) σ d') (h : L2 f w pp i g d.dmem) (hP : P g d.dmem) :
    Tgt k S 72 σ0 m0 B g (bl2 f g) P d := by
  obtain ⟨-, -, h23, -, -, hi, h27, -, h40, h41, -⟩ := h
  have hbw : NoWrap (g 26) (40 * f.prods.length) := (H.block_map (b := (g 26, 40 * f.prods.length)) (by
    rw [bl2, bufBlock, ite_eq_right (by omega)]; exact List.mem_append_left _ (List.mem_singleton_self _))).2
  refine ⟨regs_loop C hb hB.1 hB.2.1 hB.2.2.1 (by decide)
    ⟨h40 ▸ noWrap_sub I.ps.1 (by decide) (by omega), h41 ▸ noWrap_sub hbw (by decide) (by omega)⟩ (fun j hj ↦ ?_)
    (fun j hj ↦ ?_), loop_al (o := 32) hB.1 hB.2.2.2.1 ?_ ?_, ?_, hP⟩
  · rw [h40, add_ofNat]; exact rd_ps C (by omega)
  · rw [h41, add_ofNat]; exact in_bl2 (by omega)
  · rw [h23, h27, h40, add_ofNat, Nat.add_comm]
  · rw [h27, h41, add_ofNat, Nat.add_comm]
  · rw [hB.2.2.2.2]
    refine tab_bound ?_ I.al
    rw [← hb.g19]
    exact Env.base_eq (env := B.envAt k g d) (n := 16) (by
      show (B.regions g)[5]? = _; rw [Cut.regions_get, hB.1]; rfl)

/-- **After the second `malloc`**: a failed allocation, or the loop. -/
theorem pm2_step (hp : Placed code k) (C : Ctx rt S fsz 72 σ0 (ros m0 cp pp f) m0) (I : Inp f w cp pp m0)
    (hA : AtS k rt S fsz 72 σ0 m0 pm2 (fun g ↦ mal (g 26) (40 * f.prods.length) ++ bl1 f g) (P2 f w pp) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocStop st' ∨
      ∃ g', AtS k rt S fsz 72 σ0 m0 hd2 (bl2 f) (PH2 f w pp) g' st') st := by
  have hb := bases hA rfl rfl
  obtain ⟨σ, H, -, hV, h22, h23, h0, href, hal⟩ := id hA.p
  have lw := w_load (env := pm2.envAt k g st.data) C I H rfl hb.g3
  have hk := I.kl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPm2 ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inl ⟨.inr ⟨hpc.1, by
      rw [show reg st'.data .rdi = 8 from hm.regs .rdi _ rdiP2]
      decide⟩, href ((zero_test (.var 26) hc.1).mp rfl)⟩), fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have h26 : g 26 ≠ 0 := fun h ↦ absurd ((zero_test (.var 26) hc.1).mpr h) (by decide)
  have hbl : mal (g 26) (40 * f.prods.length) ++ bl1 f g = bl2 f g := by
    rw [mal, ite_eq_right h26, bl2, bufBlock, ite_eq_right (by omega)]
  have hL : L2 f w pp 0 (gOf σH2 (pm2.envAt k g st.data)) st'.data.dmem := by
    refine ⟨hV.congr fun a _ ↦ same_nil hA hm (ww_edge okP2) a, h22, h23, ⟨h26, hal h26⟩, ⟨lw 0, lw 1, lw 2⟩, h0, rfl,
      ?_, ?_, ?_, ?_⟩
    · show (g 22).toNat = _
      rw [h22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
    · show g 23 = _
      rw [h23]; exact (BitVec.add_zero _).symm
    · exact (BitVec.add_zero _).symm
    · exact ⟨by unfold NoWrap; have := (gOf σH2 (pm2.envAt k g st.data) 26).isLt; simp; omega, fun i hi ↦ by simp at hi⟩
  exact .done _ (.inr ⟨_, AtS.edge C hA hm hpc okP2 cks.2.2.2.2.2.2.2.1 hbl.symm fun _ _ H' _ _ ↦ by
    rw [hbl] at H' ⊢
    exact tgt2 C I ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨hb.g4, hb.g3, hb.g18, hb.g19⟩ H' hL ⟨0, hL⟩⟩)

/-- **Product `i`'s coefficient times `w`.** -/
theorem hd2_step (hp : Placed code k) (C : Ctx rt S fsz 72 σ0 (ros m0 cp pp f) m0) (I : Inp f w cp pp m0)
    (hA : AtS k rt S fsz 72 σ0 m0 hd2 (bl2 f) (PH2 f w pp) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', AtS k rt S fsz 72 σ0 m0 rq2 (bl2 f) (PQ2 f w pp) g' st' ∧ g' 28 = g 28) st := by
  have hb := bases hA rfl rfl
  obtain ⟨σ, H, -, i, hL⟩ := id hA.p
  obtain ⟨-, -, -, -, hw, hi, -, -, h40, -⟩ := id hL
  obtain ⟨l0, l8, lx⟩ := p_load (env := hd2.envAt k g st.data) C I H rfl hi h40
  have hred := nets_red netH2 (env := hd2.envAt k g st.data) hw lx
  obtain ⟨b0, b8, -⟩ := I.ps.2 i hi
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wHd2 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hL' := hL.congr (same_nil hA hm (ww_edge okH2))
  have e0 : (gOf (σQ2 wHd2.S0) (hd2.envAt k g st.data) 50).toNat = f.prods[i].1 := by
    show ((laneOf wHd2.S0 .mm4 0).eval (hd2.envAt k g st.data)).toNat = _
    rw [colH2.1]
    show ((hd2.envAt k g st.data).load 6 0 8).toNat = _
    rw [l0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt b0.1]
  have e1 : (gOf (σQ2 wHd2.S0) (hd2.envAt k g st.data) 51).toNat = f.prods[i].2.1 := by
    show ((laneOf wHd2.S0 .mm4 1).eval (hd2.envAt k g st.data)).toNat = _
    rw [colH2.2]
    show ((hd2.envAt k g st.data).load 6 8 8).toNat = _
    rw [l8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt b8.1]
  exact .done _ ⟨_, AtS.edge C hA hm hpc okH2 cks.2.2.2.2.2.2.2.2.1 rfl fun _ _ H' _ _ ↦
    tgt2 C I ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨hb.g4, hb.g3, hb.g18, hb.g19⟩ H' hL' ⟨i, hi, hL', e0, e1, hred⟩, rfl⟩

/-- **Product `i` stored**: the next one, or the buffer is done. -/
theorem rq2_step (hp : Placed code k) (C : Ctx rt S fsz 72 σ0 (ros m0 cp pp f) m0) (I : Inp f w cp pp m0)
    (hA : AtS k rt S fsz 72 σ0 m0 rq2 (bl2 f) (PQ2 f w pp) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', AtS k rt S fsz 72 σ0 m0 hd2 (bl2 f) (PH2 f w pp) g' st' ∧ (g' 28).toNat < (g 28).toNat) ∨
      ∃ g', AtS k rt S fsz 72 σ0 m0 fin (bl2 f) (PF f w) g' st') st := by
  have hb := bases hA rfl rfl
  obtain ⟨σ, H, -, i, hi, hL, h50, h51, hred⟩ := id hA.p
  obtain ⟨hV, h22, h23, h26, hw, -, h27, h28, h40, h41, hps⟩ := id hL
  have hk := I.kl
  have hbw : NoWrap (g 26) (40 * f.prods.length) := (H.block_map (b := (g 26, 40 * f.prods.length)) (by
    rw [bl2, bufBlock, ite_eq_right (by omega)]; exact List.mem_append_left _ (List.mem_singleton_self _))).2
  have hw41 : NoWrap (g 41) 40 := h41 ▸ noWrap_sub hbw (by decide) (by omega)
  have hln : ((psOf f w).take i).length = i := by rw [List.length_take, psOf_length]; omega
  have hr7 : (rq2.envAt k g st.data).regions[7]? = some (g 41, 40) := rfl
  -- a byte of a block outside the slot keeps its value
  have hkeep : ∀ {st' : MachineState} {Sy : SState}, Match (rq2.envAt k g st.data) Sy st'.data →
      writesWithin Sy [(7, 0, 40)] = true → ∀ a, InRegions (bl2 f g) a → ¬ InRange (g 41) 40 a →
      st'.data.dmem.get? a = st.data.dmem.get? a := fun hm hww a ha hn ↦
    hA.kept_blk C cks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hww hm H ha fun r hr b n hbn hin ↦ by
      obtain rfl : r = 7 := List.mem_singleton.mp hr
      rw [show (rq2.regions g)[7]? = some (g 41, 40) from rfl] at hbn
      simp only [Option.some.injEq, Prod.mk.injEq] at hbn
      obtain ⟨rfl, rfl⟩ := hbn
      exact hn hin
  -- the first buffer
  have hV' : ∀ {st' : MachineState} {Sy : SState}, Match (rq2.envAt k g st.data) Sy st'.data →
      writesWithin Sy [(7, 0, 40)] = true → EsAt st'.data.dmem (g 25) (csOf f w) := fun hm hww ↦
    esAt_congr hV.2.2 fun j hj ↦ by
      rw [csOf_length] at hj
      refine hkeep hm hww _ (bl1_bl2 (in_bl1 hj)) fun hin ↦ blk_apart H hj ?_
      obtain ⟨t, ht, e⟩ := exists_of_inRange hin
      rw [e, h41, add_ofNat]
      exact inRange_base (by omega)
  -- one more product in the buffer
  have hnext : ∀ {st' : MachineState} {Sy : SState}, Match (rq2.envAt k g st.data) Sy st'.data →
      writesWithin Sy [(7, 0, 40)] = true → storedW Sy 7 0 [.var 50, .var 51] = true →
      storedW Sy 7 16 (prodW loB) = true → ProdsAt st'.data.dmem (g 26) ((psOf f w).take (i + 1)) :=
    fun {st' Sy} hm hww hs hs' ↦ by
    have hx := es_leaf hm (o := 16) (.inr rfl) hr7 hs' hred hw41 (by decide)
    have u0 := word_leaf hm hr7 hs (j := 0) rfl (by decide)
    have u1 := word_leaf hm hr7 hs (j := 1) rfl (by decide)
    change UsizeAt _ (g 41 + BitVec.ofNat 64 0) (g 50).toNat at u0
    change UsizeAt _ (g 41 + BitVec.ofNat 64 8) (g 51).toNat at u1
    rw [h50, h41, add_ofNat] at u0
    rw [h51, h41, add_ofNat] at u1
    rw [h41, add_ofNat] at hx
    have hold : ProdsAt st'.data.dmem (g 26) ((psOf f w).take i) := prodsAt_congr hps fun j hj ↦ by
      rw [hln] at hj
      refine hkeep hm hww _ (in_bl2 (by omega)) fun hin ↦ ?_
      rw [ProverX64V3Clmul.Runtime.inRange_iff hw41, h41, toNat_off hbw (by omega), toNat_off hbw (by omega)] at hin
      omega
    rw [List.take_add_one, psOf_get hi]
    refine prodsAt_snoc hold ?_ (by rw [hln]; exact u0) (by rw [hln]; exact u1) (by rw [hln]; simpa using hx.2)
    rw [hln]
    unfold NoWrap at hbw ⊢
    omega
  have h1 : 1 ≤ (g 28).toNat := by omega
  have hdec : ∀ {b : Bool}, (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.var 28) (.lit 1)) (.lit 0))).eval
      (rq2.envAt k g st.data) = b → (b = false ↔ (g 28).toNat = 1) := fun h ↦ dec_test (j := 28) h1 h
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRq2 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hne : (g 28).toNat ≠ 1 := fun h ↦ absurd ((hdec hc.1).mpr h) (by decide)
    have e28 : (gOf (σB 40) (rq2.envAt k g st.data) 28).toNat = (g 28).toNat - 1 := by
      show (BinOp.apply .sub .W64 (g 28) (BitVec.ofNat 64 1)).toNat = _
      rw [sub64]
      exact ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le h1
    have hL' : L2 f w pp (i + 1) (gOf (σB 40) (rq2.envAt k g st.data)) st'.data.dmem := by
      refine ⟨⟨hV.1, hV.2.1, hV' hm (ww_edge okB2)⟩, h22, h23, h26, hw, by omega, ?_, by rw [e28]; omega, ?_, ?_,
        hnext hm (ww_edge okB2) stB2.1 stB2.2.1⟩
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 40) (g 27) = _
        rw [add64, h27, ← BitVec.ofNat_add]
        congr 1; omega
      · show BinOp.apply .add .W64 (g 40) (BitVec.ofNat 64 40) = _
        rw [add64, h40, add_ofNat]
        congr 2
      · show BinOp.apply .add .W64 (g 41) (BitVec.ofNat 64 40) = _
        rw [add64, h41, add_ofNat]
        congr 2
    exact .done _ (.inl ⟨_, AtS.edge C hA hm hpc okB2 cks.2.2.2.2.2.2.2.2.2.1 rfl fun _ _ H' _ _ ↦
      tgt2 C I ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨hb.g4, hb.g3, hb.g18, hb.g19⟩ H' hL' ⟨i + 1, hL'⟩, by rw [e28]; omega⟩)
  · have he := (hdec hc.1).mp rfl
    have hx := hnext hm (ww_edge okB2f) stB2.2.2.1 stB2.2.2.2
    rw [List.take_of_length_le (by rw [psOf_length]; omega)] at hx
    exact .done _ (.inr ⟨_, AtS.edge C hA hm hpc okB2f cks.2.2.2.2.2.2.2.2.2.2.1 rfl fun _ _ _ _ _ ↦
      ⟨regs_flat C ⟨hb.g4, hb.g3, hb.g18, hb.g19⟩ rfl rfl rfl, (fun _ hq ↦ nomatch hq), tab_bound hb.g19 I.al,
        ⟨⟨hV.1, hV.2.1, hV' hm (ww_edge okB2f)⟩, h22, h26, hx, fun h0 ↦ absurd h0 (by omega)⟩, hw⟩⟩)

end

end ProverAsm.Bus.X64.TableInputs.Scaled
