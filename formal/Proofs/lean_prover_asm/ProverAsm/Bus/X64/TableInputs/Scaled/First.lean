module

public import ProverAsm.Bus.X64.TableInputs.Scaled.Load

/-!
# `BusForm::scaled`: from the entry through the coefficients

`entry_step`: the first call of `malloc`, or no coefficient. `pm1_step`, `hd1_step`, `rq1_step`: the loop over the
coefficients.
-/

namespace ProverAsm.Bus.X64.TableInputs.Scaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.TableInputs ProverAsm.Bus.X64.Sret
open ProverAsm.Model.Bus.Balance (BusForm)
open ProverX64V3Clmul.Bus.BusFormScaled (code)
open ProverAsm.Bus.X64.BalanceCallees.FoldHalves (add64 sub64 mul64 esAt_snoc)
open ProverAsm.Bus.X64.LayoutTables (zero_test)

set_option Elab.async false

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {f : BusForm} {w : E} {cp pp : BitVec 64}
  {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **`malloc(24 n)`.** -/
theorem entry_mal (hmal : MallocSpec rt Sc) (hSc : Sc + fsz ≤ S) (C : Ctx rt S fsz 72 σ0 (ros m0 cp pp f) m0)
    (I : Inp f w cp pp m0) (hA : AtS k rt S fsz 72 σ0 m0 entry (fun _ ↦ []) (fun _ _ ↦ True) g st) {st' : MachineState}
    (hm : Match (entry.envAt k g st.data) wEntry.S1 st'.data)
    (hpc : Stop.Ok (entry.envAt k g st.data) k st' (.call "malloc" pm1.i)) (h0 : f.coeffs.size ≠ 0) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtS k rt S fsz 72 σ0 m0 pm1
      (fun g ↦ mal (g 25) (24 * f.coeffs.size)) (P1 f cp) g' st') st' := by
  have hb := bases hA rfl rfl
  obtain ⟨σ, H, -⟩ := id hA.p
  obtain ⟨l8, l16, -⟩ := form_load (env := entry.envAt k g st.data) C I H rfl hb.g4
  have hn := I.nl
  refine AtS.malloc C hA hm hpc hmal (sz := 24 * f.coeffs.size) (P' := P1 f cp)
    (bl' := fun g ↦ mal (g 25) (24 * f.coeffs.size)) okE2 ckE2 hSc (fun _ ↦ ⟨?_, by omega⟩)
    fun σ σ2 d2 _ _ _ _ hal _ ↦ ⟨by rw [List.append_nil], ?_⟩
  · rw [show reg st'.data .rdi = _ from hm.regs .rdi _ rdiE]
    exact bytesS_eval (a := 2) l16 (by omega)
  · exact ⟨regs_flat C ⟨hb.g4, hb.g3, hb.g18, hb.g19⟩ rfl rfl rfl, (fun _ hq ↦ nomatch hq), tab_bound hb.g19 I.al,
      l16, l8, Nat.pos_of_ne_zero h0, hal⟩

/-- **From the entry**: no coefficient, or `malloc(24 n)`. -/
theorem entry_step (hp : Placed code k) (hmal : MallocSpec rt Sc) (hSc : Sc + fsz ≤ S)
    (C : Ctx rt S fsz 72 σ0 (ros m0 cp pp f) m0) (I : Inp f w cp pp m0)
    (hA : AtS k rt S fsz 72 σ0 m0 entry (fun _ ↦ []) (fun _ _ ↦ True) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', AtS k rt S fsz 72 σ0 m0 pm1 (fun g ↦ mal (g 25) (24 * f.coeffs.size)) (P1 f cp) g' st') ∨
      (∃ g', AtS k rt S fsz 72 σ0 m0 nk (bl1 f) (PK f w false) g' st') ∨
      ∃ g', AtS k rt S fsz 72 σ0 m0 z2 (bl1 f) (PK f w true) g' st') st := by
  have hb := bases hA rfl rfl
  obtain ⟨σ, H, -⟩ := id hA.p
  obtain ⟨l8, l16, -, l40, -⟩ := form_load (env := entry.envAt k g st.data) C I H rfl hb.g4
  have hn := I.nl
  have hk := I.kl
  have zn : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 2 16 8) (.load 2 16 8)) (.lit 0)).eval
      (entry.envAt k g st.data) = b → (b = true ↔ f.coeffs.size = 0) := fun h ↦
    (zero_test _ h).trans (by
      show (entry.envAt k g st.data).load 2 16 8 = 0 ↔ _
      rw [l16]; exact ofNat_eq_zero (by omega))
  have zk : ∀ {b : Bool}, (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.load 2 40 8) (.load 2 40 8)) (.lit 0))).eval
      (entry.envAt k g st.data) = b → (b = false ↔ f.prods.length = 0) := fun h ↦
    (nz_test _ h).trans (by
      show (entry.envAt k g st.data).load 2 40 8 = 0 ↔ _
      rw [l40]; exact ofNat_eq_zero (by omega))
  -- the facts without a coefficient
  have hz : f.coeffs.size = 0 → ∀ (z : Bool) (d : DataMem), (f.prods.length = 0 ↔ z = true) →
      bl1 f (gOf σ0k (entry.envAt k g st.data)) = [] ∧ PK f w z (gOf σ0k (entry.envAt k g st.data)) d :=
    fun h0 z d hz ↦ by
    have e : csOf f w = [] := List.eq_nil_of_length_eq_zero (by rw [csOf_length, h0])
    refine ⟨by simp [bl1, bufBlock, h0], ⟨l16, ⟨?_, ?_⟩, ?_⟩, l40, hz⟩
    · show BitVec.ofNat 64 8 ≠ 0
      decide
    · show (BitVec.ofNat 64 8).toNat % 8 = 0
      decide
    · rw [e]
      exact ⟨by unfold NoWrap; have := (gOf σ0k (entry.envAt k g st.data) 25).isLt; simp; omega,
        fun i hi ↦ by simp at hi⟩
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h0 := (zn hc.2.1).mp rfl
    have hk0 : f.prods.length ≠ 0 := fun h ↦ absurd ((zk hc.1).mpr h) (by decide)
    obtain ⟨e1, e2⟩ := hz h0 false st'.data.dmem ⟨fun h ↦ absurd h hk0, fun h ↦ by cases h⟩
    exact .done _ (.inr (.inl ⟨_, AtS.edge C hA hm hpc okE0 cks.1 e1 fun _ _ _ _ _ ↦
      ⟨regs_flat C ⟨hb.g4, hb.g3, hb.g18, hb.g19⟩ rfl rfl rfl, (fun _ hq ↦ nomatch hq), tab_bound hb.g19 I.al, e2⟩⟩))
  · have h0 := (zn hc.2.1).mp rfl
    have hk0 := (zk hc.1).mp rfl
    obtain ⟨e1, e2⟩ := hz h0 true st'.data.dmem ⟨fun _ ↦ rfl, fun _ ↦ hk0⟩
    exact .done _ (.inr (.inr ⟨_, AtS.edge C hA hm hpc okE1 cks.2.1 e1 fun _ _ _ _ _ ↦
      ⟨regs_flat C ⟨hb.g4, hb.g3, hb.g18, hb.g19⟩ rfl rfl rfl, (fun _ hq ↦ nomatch hq), tab_bound hb.g19 I.al, e2⟩⟩))
  · have h0 : f.coeffs.size ≠ 0 := fun h ↦ absurd ((zn hc.1).mpr h) (by decide)
    exact (entry_mal hmal hSc C I hA hm hpc h0).mono fun _ h ↦ .inl h

/-- The regions and the aliases of the first loop, coefficient `i` next. -/
theorem tgt1 (C : Ctx rt S fsz 72 σ0 (ros m0 cp pp f) m0) (I : Inp f w cp pp m0) {B : Cut2}
    (hB : B.rs = rs0 ++ [(40, 24), (41, 24)] ∧ B.ro = [2, 3, 4, 5, 6] ∧ B.born = [7] ∧
      B.aliases = [(key 21, 6, 16), (key 25, 7, 16)] ∧ B.bounds = [alignFact 5 16])
    {P : (Nat → BitVec 64) → DataMem → Prop} {d d' : MachineData} {σ : RtState} {i : Nat} (hb : Bases (m0 := m0) g)
    (H : Held rt S 72 σ0 m0 (bl1 f g) σ d') (h : L1 f w cp i g d.dmem) (hP : P g d.dmem) :
    Tgt k S 72 σ0 m0 B g (bl1 f g) P d := by
  obtain ⟨-, h21, -, -, hi, h27, -, h40, h41, -⟩ := h
  have hcw : NoWrap cp (24 * f.coeffs.size) := by have := I.cs.1; rwa [Array.length_toList] at this
  have hbw : NoWrap (g 25) (24 * f.coeffs.size) := (H.block_map (b := (g 25, 24 * f.coeffs.size)) (by
    rw [bl1, bufBlock, ite_eq_right (by omega)]; exact List.mem_singleton_self _)).2
  refine ⟨regs_loop C hb hB.1 hB.2.1 hB.2.2.1 (by decide)
    ⟨h40 ▸ noWrap_sub hcw (by decide) (by omega), h41 ▸ noWrap_sub hbw (by decide) (by omega)⟩ (fun j hj ↦ ?_)
    (fun j hj ↦ ?_), loop_al (o := 16) hB.1 hB.2.2.2.1 ?_ ?_, ?_, hP⟩
  · rw [h40, add_ofNat]; exact rd_cs C (by omega)
  · rw [h41, add_ofNat]; exact in_bl1 (by omega)
  · rw [h21, h27, h40, add_ofNat, Nat.add_comm]
  · rw [h27, h41, add_ofNat, Nat.add_comm]
  · rw [hB.2.2.2.2]
    refine tab_bound ?_ I.al
    rw [← hb.g19]
    exact Env.base_eq (env := B.envAt k g d) (n := 16) (by
      show (B.regions g)[5]? = _; rw [Cut.regions_get, hB.1]; rfl)

/-- **After the first `malloc`**: a failed allocation, or the loop. -/
theorem pm1_step (hp : Placed code k) (C : Ctx rt S fsz 72 σ0 (ros m0 cp pp f) m0) (I : Inp f w cp pp m0)
    (hA : AtS k rt S fsz 72 σ0 m0 pm1 (fun g ↦ mal (g 25) (24 * f.coeffs.size)) (P1 f cp) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocStop st' ∨
      ∃ g', AtS k rt S fsz 72 σ0 m0 hd1 (bl1 f) (PH1 f w cp) g' st') st := by
  have hb := bases hA rfl rfl
  obtain ⟨σ, H, -, h20, h21, h0, href, hal⟩ := id hA.p
  have lw := w_load (env := pm1.envAt k g st.data) C I H rfl hb.g3
  have hn := I.nl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPm1 ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inl ⟨.inr ⟨hpc.1, by
      rw [show reg st'.data .rdi = 8 from hm.regs .rdi _ rdiP1]
      decide⟩, href ((zero_test (.var 25) hc.1).mp rfl)⟩), fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have h25 : g 25 ≠ 0 := fun h ↦ absurd ((zero_test (.var 25) hc.1).mpr h) (by decide)
  have hbl : mal (g 25) (24 * f.coeffs.size) = bl1 f g := by
    rw [mal, ite_eq_right h25, bl1, bufBlock, ite_eq_right (by omega)]
  have hL : L1 f w cp 0 (gOf σH1 (pm1.envAt k g st.data)) st'.data.dmem := by
    refine ⟨h20, h21, ⟨h25, hal h25⟩, ⟨lw 0, lw 1, lw 2⟩, h0, rfl, ?_, ?_, ?_, ?_⟩
    · show (g 20).toNat = _
      rw [h20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
    · show g 21 = _
      rw [h21]; exact (BitVec.add_zero _).symm
    · exact (BitVec.add_zero _).symm
    · exact ⟨by unfold NoWrap; have := (gOf σH1 (pm1.envAt k g st.data) 25).isLt; simp; omega, fun i hi ↦ by simp at hi⟩
  exact .done _ (.inr ⟨_, AtS.edge C hA hm hpc okP1 cks.2.2.1 hbl.symm fun _ _ H' _ _ ↦ by
    rw [hbl] at H' ⊢
    exact tgt1 C I ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨hb.g4, hb.g3, hb.g18, hb.g19⟩ H' hL ⟨0, hL⟩⟩)

/-- **Coefficient `i`'s product.** -/
theorem hd1_step (hp : Placed code k) (C : Ctx rt S fsz 72 σ0 (ros m0 cp pp f) m0) (I : Inp f w cp pp m0)
    (hA : AtS k rt S fsz 72 σ0 m0 hd1 (bl1 f) (PH1 f w cp) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', AtS k rt S fsz 72 σ0 m0 rq1 (bl1 f) (PQ1 f w cp) g' st' ∧ g' 28 = g 28) st := by
  have hb := bases hA rfl rfl
  obtain ⟨σ, H, -, i, hL⟩ := id hA.p
  obtain ⟨-, -, -, hw, hi, -, -, h40, -⟩ := id hL
  have hred := nets_red netH1 (env := hd1.envAt k g st.data) hw (c_load C I H rfl hi h40)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wHd1 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hL' := hL.congr (same_nil hA hm (ww_edge okH1))
  exact .done _ ⟨_, AtS.edge C hA hm hpc okH1 cks.2.2.2.1 rfl fun _ _ H' _ _ ↦
    tgt1 C I ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨hb.g4, hb.g3, hb.g18, hb.g19⟩ H' hL' ⟨i, hi, hL', hred⟩, rfl⟩

/-- **Coefficient `i`'s product stored**: the next one, or the buffer is done. -/
theorem rq1_step (hp : Placed code k) (C : Ctx rt S fsz 72 σ0 (ros m0 cp pp f) m0) (I : Inp f w cp pp m0)
    (hA : AtS k rt S fsz 72 σ0 m0 rq1 (bl1 f) (PQ1 f w cp) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', AtS k rt S fsz 72 σ0 m0 hd1 (bl1 f) (PH1 f w cp) g' st' ∧ (g' 28).toNat < (g 28).toNat) ∨
      (∃ g', AtS k rt S fsz 72 σ0 m0 nk (bl1 f) (PK f w false) g' st') ∨
      ∃ g', AtS k rt S fsz 72 σ0 m0 z2 (bl1 f) (PK f w true) g' st') st := by
  have hb := bases hA rfl rfl
  obtain ⟨σ, H, -, i, hi, hL, hred⟩ := id hA.p
  obtain ⟨h20, h21, h25, hw, -, h27, h28, h40, h41, hes⟩ := id hL
  obtain ⟨-, -, -, l40, -⟩ := form_load (env := rq1.envAt k g st.data) C I H rfl hb.g4
  have hk := I.kl
  have zk : ∀ {b : Bool}, (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.load 2 40 8) (.load 2 40 8)) (.lit 0))).eval
      (rq1.envAt k g st.data) = b → (b = false ↔ f.prods.length = 0) := fun h ↦
    (nz_test _ h).trans (by
      show (rq1.envAt k g st.data).load 2 40 8 = 0 ↔ _
      rw [l40]; exact ofNat_eq_zero (by omega))
  have zk' : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 2 40 8) (.load 2 40 8)) (.lit 0)).eval
      (rq1.envAt k g st.data) = b → (b = true ↔ f.prods.length = 0) := fun h ↦
    (zero_test _ h).trans (by
      show (rq1.envAt k g st.data).load 2 40 8 = 0 ↔ _
      rw [l40]; exact ofNat_eq_zero (by omega))
  have hbw : NoWrap (g 25) (24 * f.coeffs.size) := (H.block_map (b := (g 25, 24 * f.coeffs.size)) (by
    rw [bl1, bufBlock, ite_eq_right (by omega)]; exact List.mem_singleton_self _)).2
  have hw41 : NoWrap (g 41) 24 := h41 ▸ noWrap_sub hbw (by decide) (by omega)
  have hln : ((csOf f w).take i).length = i := by rw [List.length_take, csOf_length]; omega
  have hr7 : (rq1.envAt k g st.data).regions[7]? = some (g 41, 24) := rfl
  -- one more coefficient in the buffer
  have hnext : ∀ {st' : MachineState} {Sy : SState}, Match (rq1.envAt k g st.data) Sy st'.data →
      writesWithin Sy [(7, 0, 24)] = true → storedW Sy 7 0 (prodW loA) = true →
      EsAt st'.data.dmem (g 25) ((csOf f w).take (i + 1)) := fun {st' Sy} hm hww hs ↦ by
    have hx := es_leaf hm (o := 0) (.inl rfl) hr7 hs hred hw41 (by decide)
    rw [show g 41 + BitVec.ofNat 64 0 = g 41 from BitVec.add_zero _, h41] at hx
    have hold : EsAt st'.data.dmem (g 25) ((csOf f w).take i) := esAt_congr hes fun j hj ↦ by
      rw [hln] at hj
      refine hA.kept_blk C cks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hww hm H (in_bl1 (by omega)) fun r hr b n hbn hin ↦ ?_
      obtain rfl : r = 7 := List.mem_singleton.mp hr
      rw [show (rq1.regions g)[7]? = some (g 41, 24) from rfl] at hbn
      simp only [Option.some.injEq, Prod.mk.injEq] at hbn
      obtain ⟨rfl, rfl⟩ := hbn
      rw [ProverX64V3Clmul.Runtime.inRange_iff hw41, h41, toNat_off hbw (by omega), toNat_off hbw (by omega)] at hin
      omega
    rw [List.take_add_one, csOf_get hi]
    refine esAt_snoc hold (by rw [hln]; exact hx) ?_
    rw [hln]
    unfold NoWrap at hbw ⊢
    omega
  have h1 : 1 ≤ (g 28).toNat := by omega
  have hdec : ∀ {b : Bool}, (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.var 28) (.lit 1)) (.lit 0))).eval
      (rq1.envAt k g st.data) = b → (b = false ↔ (g 28).toNat = 1) := fun h ↦ dec_test (j := 28) h1 h
  -- the buffer is done
  have hV : ∀ {st' : MachineState}, (g 28).toNat = 1 → EsAt st'.data.dmem (g 25) ((csOf f w).take (i + 1)) →
      ∀ z, (f.prods.length = 0 ↔ z = true) → PK f w z (gOf σE1 (rq1.envAt k g st.data)) st'.data.dmem :=
    fun {st'} he hx z hz ↦ by
    rw [List.take_of_length_le (by rw [csOf_length]; omega)] at hx
    exact ⟨⟨h20, h25, hx⟩, l40, hz⟩
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRq1 ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hne : (g 28).toNat ≠ 1 := fun h ↦ absurd ((hdec hc.1).mpr h) (by decide)
    have e28 : (gOf (σB 24) (rq1.envAt k g st.data) 28).toNat = (g 28).toNat - 1 := by
      show (BinOp.apply .sub .W64 (g 28) (BitVec.ofNat 64 1)).toNat = _
      rw [sub64]
      exact ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le h1
    have hL' : L1 f w cp (i + 1) (gOf (σB 24) (rq1.envAt k g st.data)) st'.data.dmem := by
      refine ⟨h20, h21, h25, hw, by omega, ?_, by rw [e28]; omega, ?_, ?_, hnext hm (ww_edge okB1) stB1.1⟩
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 27) = _
        rw [add64, h27, ← BitVec.ofNat_add]
        congr 1; omega
      · show BinOp.apply .add .W64 (g 40) (BitVec.ofNat 64 24) = _
        rw [add64, h40, add_ofNat]
        congr 2
      · show BinOp.apply .add .W64 (g 41) (BitVec.ofNat 64 24) = _
        rw [add64, h41, add_ofNat]
        congr 2
    exact .done _ (.inl ⟨_, AtS.edge C hA hm hpc okB1 cks.2.2.2.2.1 rfl fun _ _ H' _ _ ↦
      tgt1 C I ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨hb.g4, hb.g3, hb.g18, hb.g19⟩ H' hL' ⟨i + 1, hL'⟩, by rw [e28]; omega⟩)
  · have he := (hdec hc.2.1).mp rfl
    have hk0 := (zk' hc.1).mp rfl
    exact .done _ (.inr (.inr ⟨_, AtS.edge C hA hm hpc okB1z cks.2.2.2.2.2.1 rfl fun _ _ _ _ _ ↦
      ⟨regs_flat C ⟨hb.g4, hb.g3, hb.g18, hb.g19⟩ rfl rfl rfl, (fun _ hq ↦ nomatch hq), tab_bound hb.g19 I.al,
        hV he (hnext hm (ww_edge okB1z) stB1.2) true ⟨fun _ ↦ rfl, fun _ ↦ hk0⟩⟩⟩))
  · have he := (hdec hc.2.1).mp rfl
    have hk0 : f.prods.length ≠ 0 := fun h ↦ absurd ((zk' hc.1).mpr h) (by decide)
    exact .done _ (.inr (.inl ⟨_, AtS.edge C hA hm hpc okB1k cks.2.2.2.2.2.2.1 rfl fun _ _ _ _ _ ↦
      ⟨regs_flat C ⟨hb.g4, hb.g3, hb.g18, hb.g19⟩ rfl rfl rfl, (fun _ hq ↦ nomatch hq), tab_bound hb.g19 I.al,
        hV he (hnext hm (ww_edge okB1k) stB1.2) false ⟨fun h ↦ absurd h hk0, fun h ↦ by cases h⟩⟩⟩))

end

end ProverAsm.Bus.X64.TableInputs.Scaled
