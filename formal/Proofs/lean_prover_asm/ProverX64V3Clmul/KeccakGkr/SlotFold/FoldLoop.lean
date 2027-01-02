module

public import ProverX64V3Clmul.KeccakGkr.SlotFold.FoldCall
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverAsm.Runtime.X64.ReserveKg
public meta import ProverX64V3Clmul.KeccakGkr.SlotFold.FoldExec

/-!
# `slot_sumcheck`'s `fold`: a round of the loop

- `edgeH`: from the loop's head (`hC`), `next`, to `lC`.
- `edgeS`: from `sC`, the entry stored, to the head with one entry more.
- `toS`: a walk that ends at `sC`, from a cut with room for the entry.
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
  {tab : List E} {c : E} {m0 : MachineData} {L : Nat} {g : Nat → BitVec 64} {st : MachineState}

/-- The number of entries of `fold` is small. -/
theorem N_few (hpre : FoldPre rt S σ T cp tab c m0) : N tab < 2 ^ 56 := by
  have := hpre.few
  unfold N
  omega

/-- The bytes of a stored entry were handed out since the entry. -/
theorem Loop.born {d : MachineData} (h : Loop rt S σ m0 tab c L g d) {i : Nat} (hi : i < (g 20).toNat) :
    ∀ t < 24, Born σ m0 (g 19 + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 t) := fun t ht ↦ by
  rw [add_add]
  exact (h.run.block (List.mem_singleton_self _)).2.2.2 _ (by simp only; omega)

/-- The loop's facts do not change with memory that only the stack and `out` lose. -/
theorem Loop.keep (hpre : FoldPre rt S σ T cp tab c m0) {d d' : MachineData} (h : Loop rt S σ m0 tab c L g d)
    {g' : Nat → BitVec 64} (hg : ∀ j, 18 ≤ j → j ≤ 23 → g' j = g j) (hdf : d'.df = false)
    (hrun : Run rt S σ m0 [(g 19, 24 * (g 20).toNat)] d') {Wk : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem Wk)
    (hW : ∀ p, Wk p → W S m0 p) : Loop rt S σ m0 tab c L g' d' := by
  have h19 := hg 19 (by decide) (by decide)
  have h20 := hg 20 (by decide) (by decide)
  refine ⟨(hg 18 (by decide) (by decide)).trans h.labs, hdf, h.one, h.le, (hg 23 (by decide) (by decide)).trans h.len,
    (hg 21 (by decide) (by decide)).trans h.rbp, (hg 22 (by decide) (by decide)).trans h.r12, by rw [h20]; exact h.cap,
    by rw [h19]; exact h.ne, by rw [h19, h20]; exact hrun, fun i hi ↦ ?_⟩
  rw [h19]
  exact ent_keep hpre (h.ents i hi) (h.born (Nat.lt_of_lt_of_le hi h.cap)) hs hW

/-- **The iterator in the frame** keeps its bytes where a walk or a callee writes elsewhere. -/
theorem fm_keep (hn : Nums S m0 T cp tab) {d d' : MachineData} {P j : Nat} (h : FmAt d.dmem (itA m0) T cp P c j)
    (hs : ∀ p : BitVec 64, (Fb m0).toNat + 232 ≤ p.toNat → p.toNat < (Fb m0).toNat + 352 → d'.dmem.get? p = d.dmem.get? p) :
    FmAt d'.dmem (itA m0) T cp P c j :=
  ProverX64V3Clmul.KeccakGkr.SlotFold.Next.FmAt.of_agree h fun i hi ↦ by
    have e : itA m0 + BitVec.ofNat 64 i = Fb m0 + BitVec.ofNat 64 (232 + i) := add_add _ _ _
    rw [e]
    have := fb_add' hn (o := 232 + i) (by omega)
    exact hs _ (by omega) (by omega)

/-- **From the loop's head**: `next`, then `lC`. -/
theorem edgeH (hpre : FoldPre rt S σ T cp tab c m0) (hp : Placed KeccakGkr.SlotSumcheckClosure0.code k)
    (hnext : NextSpec) (hA : AtF k S σ m0 hC (PH rt S σ m0 T cp tab c L) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtF k S σ m0 lC (PL rt S σ m0 T cp tab c L) g' st') st := by
  obtain ⟨hL, hfm⟩ := hA.p
  have hn := hpre.nums
  have hS := hpre.hS
  let E := hC.envAt k g st.data
  have hreg : E.regions = [(Fb m0, 408), (reg m0 .rdi, 24), (gotAddr "malloc", 8)] := base_regs rfl hA.fixed hL.labs
  have hb0 : E.base 0 = Fb m0 := Env.base_eq (by rw [hreg]; rfl)
  have hv : E.vars = g := rfl
  refine At2.walk hp hA wH ⟨rfl, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  obtain ⟨hcall, hres, hrdi, hrsi, hrsp, hw⟩ := ok_h
  have hrsp1 : rspOf st1.data = Fb m0 := frame_rsp hm hb0 hrsp
  have hrdi1 : reg st1.data .rdi = Fb m0 + BitVec.ofNat 64 200 := frame_reg hm hb0 hrdi
  have hrsi1 : reg st1.data .rsi = Fb m0 + BitVec.ofNat 64 232 := frame_reg hm hb0 hrsi
  have hso1 := hm.sameOutside_within hA.wf hw
  have hrun1 : Run rt S σ m0 [(g 19, 24 * (g 20).toNat)] st1.data :=
    Run.step hpre hL.run (hm.kept_ro hA.wf) hso1 fun p hp ↦ .inl (inLim_W hn (l := []) hreg (by simp) hp)
  have hL1 : Loop rt S σ m0 tab c L g st1.data :=
    hL.keep hpre (fun _ _ _ ↦ rfl) (hm.df.trans hL.df) hrun1 hso1 fun p hp ↦ inLim_W hn (l := []) hreg (by simp) hp
  have hfm1 : FmAt st1.data.dmem (itA m0) T cp (tab.length / 128) c L := fm_keep hn hfm fun p h1 _ ↦ hso1 p fun h ↦ by
    obtain ⟨q, hq, -, h2⟩ := inLim_frame hn (l := []) hreg (by simp) h
    have := fb_eq hn
    rw [List.mem_singleton] at hq
    subst hq
    simp only at h2
    omega
  have hPc : NextPre T cp tab c L st1.data :=
    nextPre_of hpre hrun1 hrsp1 hrdi1 hrsi1 (by decide) (by decide) (by decide) (by decide)
      (by decide) hL.le (by rw [hrsi1]; exact hfm1)
  refine Eventually.mono (At2.call hA hm hpc (hnext T cp tab c L) hPc rfl hcall
    (Rc := scratch st1.data 8) fun st2 hq ↦ ?_) fun _ h ↦ ⟨_, h⟩
  obtain ⟨hsv, hdf2, hso2, hpost⟩ := hq
  have heff := nextEff hpre (B := lC) (g' := gC [] [] resL E st2.data) hreg hrsp1 hrdi1 hrsi1
    (by decide) (by decide) hsv hso2
  refine ⟨heff, (fun q hq ↦ by cases hq), fresh2_none (Nat.le_of_eq rfl), (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
    (fun a h ↦ ?_), ?_⟩
  · rcases h with h | h
    · exact .inl (covered_all (gC_gok _ _ _ _ _) hres h)
    · exact .inr (.inl h)
  have hk : ∀ j, 18 ≤ j → j ≤ 23 → gC [] [] resL E st2.data j = g j := fun j h1 h2 ↦ by
    interval_cases j <;> rfl
  have hrun2 := Run.next hpre hrun1 hrsp1 hrdi1 hrsi1 (by decide) (by decide) hsv hso2
  have hW : ∀ p, (scratch st1.data 8 p ∨ InRange (reg st1.data .rdi) 32 p ∨ InRange (reg st1.data .rsi) 120 p) → W S m0 p := by
    have h1 := fb_eq hn
    have h2 := bot_eq hn
    intro p hp
    refine .inl ?_
    rw [scratch_num hn]
    rcases hp with hp | hp | hp
    · have := scratch8 hn hS hrsp1 hp
      omega
    · rw [hrdi1, inRange_fb' hn (by decide) (by decide)] at hp
      omega
    · rw [hrsi1, inRange_fb' hn (by decide) (by decide)] at hp
      omega
  have hL2 : Loop rt S σ m0 tab c L (gC [] [] resL E st2.data) st2.data :=
    hL1.keep hpre hk (hdf2.trans hL1.df) hrun2 hso2 hW
  have gw : ∀ {j o v : Nat}, resL.find? (fun q ↦ q.2.2 == j) = some (0, o, j) →
      WordAt st2.data.dmem (Fb m0 + BitVec.ofNat 64 o) 8 v → gC [] [] resL E st2.data j = BitVec.ofNat 64 v :=
    fun hj hw ↦ gC_word hb0 rfl hj hw
  refine ⟨hL2, ?_⟩
  by_cases hlt : L < 64 * (tab.length / 128)
  · simp only [hlt, ↓reduceIte] at hpost
    obtain ⟨htag, hent, hit2⟩ := hpost
    rw [hrdi1] at htag hent
    rw [hrsi1] at hit2
    have e1 := hent.1
    have e2 := hent.2.1
    have e3 := hent.2.2
    have e1' : WordAt st2.data.dmem (Fb m0 + BitVec.ofNat 64 208) 8 (ProverAsm.Mle.F192.ofE (item tab c L)).c0.toNat := by
      have := e1; rwa [add_add] at this
    have e2' : WordAt st2.data.dmem (Fb m0 + BitVec.ofNat 64 216) 8 (ProverAsm.Mle.F192.ofE (item tab c L)).c1.toNat := by
      have := e2; rwa [add_add, add_add] at this
    have e3' : WordAt st2.data.dmem (Fb m0 + BitVec.ofNat 64 224) 8 (ProverAsm.Mle.F192.ofE (item tab c L)).c2.toNat := by
      have := e3; rwa [add_add, add_add] at this
    have hfront : WordAt st2.data.dmem (Fb m0 + BitVec.ofNat 64 232) 8 (pairAt T ((L + 1 - 1) / 64)).toNat := by
      have := hit2.front
      rwa [ite_eq_right (by omega)] at this
    have ga : ∀ (x v : Nat), WordAt st2.data.dmem (Fb m0 + BitVec.ofNat 64 232 + BitVec.ofNat 64 x) 8 v →
        WordAt st2.data.dmem (Fb m0 + BitVec.ofNat 64 (232 + x)) 8 v := fun x v h ↦ by rwa [add_add] at h
    refine .inl ⟨hlt, gw rfl htag, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, hit2⟩
    · rw [gw rfl e1', ofNat_toNat']
    · rw [gw rfl e2', ofNat_toNat']
    · rw [gw rfl e3', ofNat_toNat']
    · rw [gw rfl hfront, ofNat_toNat']
    · exact gw rfl (ga 32 _ (hit2.start (by omega)))
    · exact gw rfl (ga 40 _ (hit2.stop (by omega)))
    · exact gw rfl (ga 48 _ hit2.back)
  · simp only [hlt, ↓reduceIte] at hpost
    rw [hrdi1] at hpost
    exact .inr ⟨Nat.le_antisymm hL.le (Nat.le_of_not_lt hlt), gw rfl hpost⟩

/-- `ptr + 24 (len - 1) + 24` is the slot of entry `len`. -/
theorem slot_eq {d : MachineData} (h : Loop rt S σ m0 tab c L g d) :
    g 22 + g 19 = g 19 + BitVec.ofNat 64 (24 * L) - 24#64 ∧ g 22 + g 19 + 24#64 = g 19 + BitVec.ofNat 64 (24 * L) := by
  have h1 := h.one
  have e : BitVec.ofNat 64 (24 * L) = BitVec.ofNat 64 (24 * (L - 1)) + 24#64 := by
    rw [show 24 * L = 24 * (L - 1) + 24 by omega, BitVec.ofNat_add]
  rw [h.r12, e]
  constructor
  · rw [← BitVec.add_assoc, BitVec.add_sub_cancel, BitVec.add_comm]
  · rw [← BitVec.add_assoc, BitVec.add_comm (g 19)]

/-- **To `sC`**: a walk that writes nothing, from a cut `A` over the base regions with entry `L` in hand and room for it. -/
theorem toS (hpre : FoldPre rt S σ T cp tab c m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtF k S σ m0 A P g st) (hPR : PR rt S σ m0 T cp tab c L g st.data) {S' : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S' st1.data) (hpc : st1.pc = Host.addrOf (k + sC.i))
    (hok : edgeOkF 18 σS A sC 3 S' lim0 = true) (hcov : (A.dirty ++ lim0).all (covered σS [] A sC) = true)
    (hmem : S'.mem = []) : ∃ g', AtF k S σ m0 sC (PS rt S σ m0 T cp tab c L) g' st1 := by
  obtain ⟨hL, hlt, hcap, hent, hfm⟩ := hPR
  have hw : writesWithin S' [] = true := by simp [writesWithin, hmem]
  have hso := hm.sameOutside_within hA.wf hw
  have hno : ∀ p, ¬ InLim (A.envAt k g st.data) [] p := fun p ⟨q, hq, _⟩ ↦ by cases hq
  have hrun1 := Run.step hpre hL.run (hm.kept_ro hA.wf) hso fun p hp ↦ absurd hp (hno p)
  have hk : ∀ j, j ≠ 24 → gOf σS (A.envAt k g st.data) j = g j := fun j h ↦ by
    have hl : σS.lookup j = none := ProverX64V3Clmul.Field.Powers.lookup_none fun q hq he ↦ by
      simp only [σS, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact h he.symm
    simp [gOf, sv, hl]
    rfl
  have hs := slot_eq hL
  have h24 : gOf σS (A.envAt k g st.data) 24 = g 19 + BitVec.ofNat 64 (24 * L) := hs.2
  have hL1 : Loop rt S σ m0 tab c L (gOf σS (A.envAt k g st.data)) st1.data :=
    hL.keep hpre (fun j _ h ↦ hk j (by omega)) (hm.df.trans hL.df) hrun1 hso fun p hp ↦ absurd hp (hno p)
  have hfix : Fixed m0 400 (gOf σS (A.envAt k g st.data)) := hA.fixed.of_low fun j hj ↦ hk j (by omega)
  refine ⟨gOf σS (A.envAt k g st.data), At2.nextF (B := sC) (k0 := 18) (σ := σS) (p := 3) (lim := lim0) hA hm hpc hok
    ?_ ?_ (fun q hq ↦ by cases hq) (fun a h ↦ ?_) ?_⟩
  · exact fresh3 hpre (j := 24) (sz := 24) rfl rfl hfix hL1.labs hrun1 (List.mem_singleton_self _) (o := 24 * L)
      (by simp only; omega) h24 (by decide)
  · intro q hq
    rw [show sC.aliases = [(.bin .add .W64 (.var 22) (.var 19), 3, -24)] from rfl, List.mem_singleton] at hq
    subst hq
    rw [Env.base_eq (b := gOf σS (A.envAt k g st.data) 24) (n := 24)
      (by rw [base_regs3 (j := 24) (sz := 24) rfl hfix hL1.labs]; rfl), h24]
    show BinOp.apply .add .W64 (gOf σS (A.envAt k g st.data) 22) (gOf σS (A.envAt k g st.data) 19) = _
    rw [hk 22 (by decide), hk 19 (by decide)]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hs.1, BitVec.sub_eq_add_neg]
    rfl
  · rcases h with h | h
    · exact .inl (covered_all (fun _ _ ↦ rfl) hcov h)
    · exact .inr h
  · refine ⟨⟨hL1, hlt, by rw [hk 20 (by decide)]; exact hcap, ⟨(hk 30 (by decide)).trans hent.c0,
      (hk 31 (by decide)).trans hent.c1, (hk 32 (by decide)).trans hent.c2⟩, ?_⟩, by rw [h24, hk 19 (by decide)]⟩
    exact fm_keep hpre.nums hfm fun p _ _ ↦ hso p (hno p)

/-- **From `sC` to the head**: entry `L` stored, the length `L + 1`. -/
theorem edgeS (hpre : FoldPre rt S σ T cp tab c m0) (hp : Placed KeccakGkr.SlotSumcheckClosure0.code k)
    (hA : AtF k S σ m0 sC (PS rt S σ m0 T cp tab c L) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtF k S σ m0 hC (PH rt S σ m0 T cp tab c (L + 1)) g' st') st := by
  obtain ⟨⟨hL, hlt, hcap, hent, hfm⟩, h24⟩ := hA.p
  have hn := hpre.nums
  let E := sC.envAt k g st.data
  have hv : E.vars = g := rfl
  have hreg : E.regions = [(Fb m0, 408), (reg m0 .rdi, 24), (gotAddr "malloc", 8), (g 24, 24)] :=
    base_regs3 (j := 24) (sz := 24) rfl hA.fixed hL.labs
  have hr3 : E.regions[3]? = some (g 24, 24) := by rw [hreg]; rfl
  obtain ⟨-, hnw, -, hborn⟩ := hL.run.block (List.mem_singleton_self _)
  simp only at hnw hborn
  have h24n : (g 24).toNat = (g 19).toNat + 24 * L := by rw [h24, toNat_add_of_lt (by omega)]
  refine At2.walk hp hA wS ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  obtain ⟨hok, hcov, hcov', hmem, hw⟩ := ok_s
  have hso := hm.sameOutside_within hA.wf hw
  -- The walk writes the length and the slot.
  have hwr : ∀ p, InLim E [(0, 32, 40), (3, 0, 24)] p →
      ((Fb m0).toNat + 32 ≤ p.toNat ∧ p.toNat < (Fb m0).toNat + 40) ∨
        ((g 24).toNat ≤ p.toNat ∧ p.toNat < (g 24).toNat + 24) := fun p ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [hreg] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact .inl ⟨h1, h2⟩
    · rw [hr3] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact .inr ⟨by simpa using h1, h2⟩
  have hslot : ∀ p : BitVec 64, (g 24).toNat ≤ p.toNat → p.toNat < (g 24).toNat + 24 →
      InRange (g 19) (24 * (g 20).toNat) p := fun p h1 h2 ↦ by
    rw [inRange_num rfl (by omega)]
    omega
  have hfbW : ∀ p : BitVec 64, (Fb m0).toNat ≤ p.toNat → p.toNat < (Fb m0).toNat + 400 → W S m0 p := fun p h1 h2 ↦ .inl (by
    have := fb_eq hn
    have := bot_eq hn
    rw [scratch_num hn]
    omega)
  have hrun1 : Run rt S σ m0 [(g 19, 24 * (g 20).toNat)] st1.data :=
    Run.step hpre hL.run (hm.kept_ro hA.wf) hso fun p hp ↦ (hwr p hp).elim
      (fun h ↦ .inl (hfbW p (by omega) (by omega))) fun h ↦ .inr ⟨_, List.mem_singleton_self _, hslot p h.1 h.2⟩
  have hbw : ∀ (o : Nat) (v : Sym), (∀ i < 8, findWrite 3 (o + i) wS.S0.mem = some (v, i)) →
      o + 8 ≤ 24 → WordAt st1.data.dmem (g 24 + BitVec.ofNat 64 o) 8 (v.eval E).toNat :=
    fun o v hf ho ↦ ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf (hm.bytesAt_write hr3 ho hf)
  have hk : ∀ j, j ≠ 21 → j ≠ 22 → j ≠ 23 → gOf σH E j = g j := fun j h1 h2 h3 ↦ by
    have hl : σH.lookup j = none := ProverX64V3Clmul.Field.Powers.lookup_none fun q hq he ↦ by
      simp only [σH, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact h1 he.symm
      · exact h2 he.symm
      · exact h3 he.symm
    simp [gOf, sv, hl]
    rfl
  have g19 := hk 19 (by decide) (by decide) (by decide)
  have g20 := hk 20 (by decide) (by decide) (by decide)
  have h1 := hL.one
  refine .done _ ⟨gOf σH E, At2.nextF (B := hC) (k0 := 18) (σ := σH) (p := 3) (lim := lim0 ++ [(3, 0, 24)]) hA hm
    (show st1.pc = Host.addrOf (k + hC.i) from hpc) hok (fresh2_none (Nat.le_of_eq rfl)) (fun q hq ↦ by cases hq)
    (fun q hq ↦ by cases hq) (fun a h ↦ ?_) ?_⟩
  · rcases h with h | h
    · rcases inLim_append.mp h with h | h
      · exact .inl (covered_all (fun _ _ ↦ rfl) hcov h)
      · rcases inLim_append.mp h with h | h
        · exact .inl (covered_all (fun _ _ ↦ rfl) hcov' h)
        · obtain ⟨q, hq, b, sz, hb, h2, h3⟩ := h
          rw [List.mem_singleton] at hq
          subst hq
          have hb' := hr3.symm.trans hb
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
          have := hslot a (by simpa using h2) h3
          rw [inRange_eq this]
          exact .inr (hborn _ this)
    · exact .inr h
  · refine ⟨⟨(hk 18 (by decide) (by decide) (by decide)).trans hL.labs, hm.df.trans hL.df, by omega, hlt, ?_, ?_, ?_,
      by rw [g20]; exact hcap, by rw [g19]; exact hL.ne, by rw [g19, g20]; exact hrun1, fun i hi ↦ ?_⟩, ?_⟩
    · exact hL.rbp
    · show BinOp.apply .add .W64 (g 21) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hL.rbp, BitVec.ofNat_add_ofNat]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 22) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hL.r12, BitVec.ofNat_add_ofNat]
      congr 1
      omega
    · rw [g19]
      by_cases hiL : i < L
      · refine ProverX64V3Clmul.KeccakGkr.SlotWeights.EAt.of_agree (hL.ents i hiL) fun t ht ↦ hso _ fun hin ↦ ?_
        have hb := hL.born (i := i) (by omega) t ht
        rw [add_add] at hin hb
        have hpn : (g 19 + BitVec.ofNat 64 (24 * i + t)).toNat = (g 19).toNat + (24 * i + t) := toNat_add_of_lt (by omega)
        rcases hwr _ hin with h | h
        · exact W_not_born hpre (hfbW _ (by omega) (by omega)) hb
        · omega
      · obtain rfl : i = L := by omega
        have b0 := hbw 0 (.var 30) (by rw [hmem]; decide) (by decide)
        have b1 := hbw 8 (.var 31) (by rw [hmem]; decide) (by decide)
        have b2 := hbw 16 (.var 32) (by rw [hmem]; decide) (by decide)
        simp only [Sym.eval, hv, hent.c0, hent.c1, hent.c2] at b0 b1 b2
        rw [← h24]
        simp only [BitVec.add_zero] at b0
        exact ⟨b0, b1, b2⟩
    · refine fm_keep hn hfm fun p h2 h3 ↦ hso p fun hin ↦ ?_
      rcases hwr p hin with h | h
      · omega
      · have hr := hslot p h.1 h.2
        refine W_not_born hpre (hfbW p (by omega) (by omega)) ?_
        rw [inRange_eq hr]
        exact hborn _ hr

end

end ProverX64V3Clmul.KeccakGkr.SlotFold.Fold
