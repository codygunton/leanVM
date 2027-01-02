module

public import ProverX64V3Clmul.Runtime.AllocAbortOf
public import ProverX64V3Clmul.KeccakGkr.SlotFold.FoldLoop
public meta import ProverX64V3Clmul.KeccakGkr.SlotFold.FoldExec

/-!
# `slot_sumcheck`'s `fold`: an entry in hand

- `ReserveKgAbort`: `do_reserve_and_handle`'s contract where no size overflows.
- `hint_val`: the lower size hint plus one, the loop's `additional`.
- `grow`: the call of `do_reserve_and_handle` for a full `Vec`, to `rC`, or a stop at a refused allocation.
- `edgeL`: from `lC` with an entry: room (`sC`), or `grow`; `edgeR`: from `rC` to `sC`.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotFold.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.KeccakGkr
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Runtime.X64.Reserve (newCap AtHandleError)
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt spillWord)
open ProverX64V3Clmul.KeccakGkr.SlotFold (FoldPre Area item pairAt FmAt NextPre NextPost NextSpec
  nextTable)

set_option Elab.async false

@[expose] public section

/-- **`do_reserve_and_handle` of `keccak_gkr`** where neither the length nor the layout overflows: it returns grown, or
stops at a refused allocation. -/
def ReserveKgAbort [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ (σ : RtState) (h : VecHdr) (m : MachineData), (ReservePreFor 24 8 false rt S σ h m ∧
      (reg m .rsi).toNat + (reg m .rdx).toNat < 2 ^ 64 ∧
      24 * newCap (reg m .rsi).toNat (reg m .rdx).toNat h.cap.toNat 24 + 8 ≤ 2 ^ 63) →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ReservePostFor 24 8 rt S σ h m st.data) ∨ AllocAbort st) ⟨m, Kraken.label! ProverAsm.Runtime.X64.ReserveKg.reserveSym⟩

end

public section

/-- **`ReserveKgAbort`** of the code and the allocator. -/
theorem reserveKg_of [Host] {k kf : Nat} (hp : Placed ProverX64V3Clmul.Std.AllocGlobal4.code k)
    (hpf : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow4.code kf) {rt : Runtime} {S Sr : Nat} (hmal : MallocSpec rt Sr)
    (hre : ReallocSpec rt Sr) (hS : Sr + 96 ≤ S) : ReserveKgAbort rt S := fun σ h m ⟨hpre, h1, h2⟩ ↦
  (ProverAsm.Runtime.X64.ReserveKg.reserve_kg_alloc hp hpf hmal hre hS σ h m hpre h1 h2).mono fun _ h ↦
    h.imp_right .of_stop

/-- **The loop's `additional`**, for a range from `s`. -/
theorem hint_val [Kraken.Labels] {env : Env} {s : Nat} (h1 : 1 ≤ s) (h2 : s ≤ 64) (h : env.vars 26 = BitVec.ofNat 64 s) :
    hintS.eval env = BitVec.ofNat 64 (65 - s) := by
  simp only [hintS, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, h]
  interval_cases s <;> decide

/-- The length in RSI and in the loop's test. -/
theorem len_val {x : BitVec 64} {L : Nat} (h : x = BitVec.ofNat 64 (L + 1)) :
    BinOp.apply .add .W64 x (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 64 L := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [h, BitVec.ofNat_add, BitVec.add_assoc]
  exact BitVec.add_zero _

/-- Bytes handed out since the entry are apart from bytes that were not. -/
theorem apart_born {σ : RtState} {m0 : MachineData} {a b : BitVec 64} {n n' : Nat} (h0 : 0 < n) (h0' : 0 < n')
    (ha : ∀ i < n, ¬ Born σ m0 (a + BitVec.ofNat 64 i)) (hb : ∀ i < n', Born σ m0 (b + BitVec.ofNat 64 i)) :
    Apart a n b n' := by
  refine Classical.byContradiction fun hap ↦ ?_
  obtain ⟨p, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart h0 h0' hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, he⟩ := addr_of_range h3 h4
  exact ha i hi (by rw [he]; exact hb j hj)

/-- A word moved with its bytes. -/
theorem word_move {d d' : DataMem} {a a' : BitVec 64} {v : Nat} (h : WordAt d a 8 v)
    (he : ∀ i < 8, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : WordAt d' a' 8 v := by
  refine ⟨fun i hi ↦ by rw [he i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [he i (List.mem_range.mp hi)]

/-- An entry moved with its bytes. -/
theorem ent_move {d d' : DataMem} {a a' : BitVec 64} {e : E} (h : EAt d a e)
    (he : ∀ t < 24, d'.get? (a' + BitVec.ofNat 64 t) = d.get? (a + BitVec.ofNat 64 t)) : EAt d' a' e := by
  refine ⟨word_move h.1 fun i hi ↦ he i (by omega), word_move h.2.1 fun i hi ↦ ?_, word_move h.2.2 fun i hi ↦ ?_⟩
  · rw [add_add _ 8, add_add _ 8]; exact he _ (by omega)
  · rw [add_add _ 16, add_add _ 16]; exact he _ (by omega)

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {T cp : BitVec 64}
  {tab : List E} {c : E} {m0 : MachineData} {L : Nat} {g : Nat → BitVec 64} {st : MachineState}

/-- **A byte that a runtime call keeps**: none of the library's or of the call's stack, and not given. -/
theorem rt_same {σc σ2 : RtState} {d1 d2 : MachineData} (hf : RunTo rt S σ m0 σc d1)
    {Sc : Nat} {G Gr : BitVec 64 → Prop} (hpost : RtPostRel rt Sc σc σ2 G Gr d1 d2) {p : BitVec 64} (hb : ¬ Born σ m0 p)
    (hs : ¬ scratch d1 Sc p) (hG : ¬ G p) : d2.dmem.get? p = d1.dmem.get? p := by
  refine hpost.frame p fun h ↦ ?_
  rcases h with h | h | h | h
  · exact (hf.frame.2.2.2.2.1 p h).elim (fun h ↦ hb (.inl h)) fun h ↦ h.elim (fun h ↦ hb (.inr h)) id
  · exact hs h
  · exact hG h
  · exact (hf.frame.none_at h).elim (fun h ↦ h.elim (fun h ↦ hb (.inl h)) id) fun h ↦ hb (.inr h)

/-- **The `Vec` grown**: from a full `Vec` at the call of `do_reserve_and_handle`, to `rC`, or a refused allocation. -/
theorem grow (hpre : FoldPre rt S σ T cp tab c m0) (hres : ReserveKgAbort rt S)
    (hA : AtF k S σ m0 lS (PL rt S σ m0 T cp tab c L) g st) (hlt : L < N tab) (hfull : g 20 = BitVec.ofNat 64 L)
    {S' : SState} {st1 : MachineState} (hm : Match (lS.envAt k g st.data) S' st1.data)
    (hpc : Stop.Ok (lS.envAt k g st.data) k st1 (.call ProverAsm.Runtime.X64.ReserveKg.reserveSym 143))
    (hok : callOk2 [] [] resR lS rC 3 S' lim0 climR [] = true ∧
      (lS.dirty ++ lim0 ++ climR).all (covered [] (exOf [] resR) lS rC) = true ∧
      S'.reg .rdi = some (.ptr 0 16) ∧ S'.reg .rsp = some (.ptr 0 0) ∧
      S'.reg .rsi = some (.bin .add .W64 (.var 21) (.lit 18446744073709551615)) ∧
      writesWithin S' [(0, 0, 8)] = true) (hrdx : 1 ≤ (reg st1.data .rdx).toNat ∧ (reg st1.data .rdx).toNat ≤ 64) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtF k S σ m0 rC (PR rt S σ m0 T cp tab c L) g' st') ∨ AllocAbort st') st1 := by
  obtain ⟨hL, hP⟩ := hA.p
  obtain ⟨-, -, hent, hit, hfm⟩ := hP.resolve_right fun h ↦ by omega
  have hn := hpre.nums
  have hfew := N_few hpre
  have h1L := hL.one
  let E := lS.envAt k g st.data
  have hreg : E.regions = [(Fb m0, 408), (reg m0 .rdi, 24), (gotAddr "malloc", 8)] := base_regs rfl hA.fixed hL.labs
  have hr0 : E.regions[0]? = some (Fb m0, 408) := by rw [hreg]; rfl
  have hb0 : E.base 0 = Fb m0 := Env.base_eq hr0
  have hv : E.vars = g := rfl
  obtain ⟨hcall, hcov, hrdi, hrsp, hrsi, hw⟩ := hok
  have hrsp1 : rspOf st1.data = Fb m0 := frame_rsp hm hb0 hrsp
  have hrdi1 : reg st1.data .rdi = Fb m0 + BitVec.ofNat 64 16 := frame_reg hm hb0 hrdi
  have hcapN : (g 20).toNat = L := by rw [hfull, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrsi1 : (reg st1.data .rsi).toNat = L := by
    show (st1.data.regs.get64 .rsi).toNat = _
    rw [hm.regs .rsi _ hrsi]
    show (BinOp.apply .add .W64 (g 21) (BitVec.ofNat 64 18446744073709551615)).toNat = _
    rw [len_val hL.rbp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hso1 := hm.sameOutside_within hA.wf hw
  have hrun1 : Run rt S σ m0 [(g 19, 24 * (g 20).toNat)] st1.data :=
    Run.step hpre hL.run (hm.kept_ro hA.wf) hso1 fun p hp ↦ .inl (inLim_W hn (l := []) hreg (by simp) hp)
  have hlow : ∀ p : BitVec 64, (Fb m0).toNat + 8 ≤ p.toNat → st1.data.dmem.get? p = st.data.dmem.get? p := fun p h1 ↦
    hso1 p fun h ↦ by
      obtain ⟨q, hq, -, h2⟩ := inLim_frame hn (l := []) hreg (by simp) h
      have := fb_eq hn
      rw [List.mem_singleton] at hq
      subst hq
      simp only at h2
      omega
  have hents1 : ∀ i < L, EAt st1.data.dmem (g 19 + BitVec.ofNat 64 (24 * i)) (item tab c i) := fun i hi ↦
    ent_keep hpre (hL.ents i hi) (hL.born (Nat.lt_of_lt_of_le hi hL.cap)) hso1 fun p hp ↦ inLim_W hn (l := []) hreg (by simp) hp
  obtain ⟨hbmap, hbnw, hb56, hborn⟩ := hrun1.block (List.mem_singleton_self _)
  simp only at hbmap hbnw hb56 hborn
  obtain ⟨σc, hf1, hbl, hnew, -⟩ := hrun1
  have hlive := (hbl _ (List.mem_singleton_self _)).1
  have hdf1 : st1.data.df = false := hm.df.trans hL.df
  -- The header's words.
  have hwk : ∀ (o j : Nat), (⟨0, o, 8, .var j⟩ : Write) ∈ lS.words → 8 ≤ o → o + 8 ≤ 400 →
      WordAt st1.data.dmem (Fb m0 + BitVec.ofNat 64 o) 8 (g j).toNat := fun o j hmem h8 ho ↦ by
    refine WordAt.of_agree (d := st.data.dmem) (ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf fun i hi ↦ ?_) fun i hi ↦ ?_
    · rw [List.length_map, List.length_range] at hi
      have h := hA.m.known _ hmem i hi
      rw [show (lS.envAt k g st.data).base 0 = Fb m0 from hb0] at h
      have h' : st.data.dmem.get? (Fb m0 + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf (g j) i) := h
      rw [add_add, h', List.getElem_map, List.getElem_range]
    · rw [add_add]
      have := fb_add' hn (o := o + i) (by omega)
      exact hlow _ (by omega)
  have w16 := hwk 16 20 (by decide) (by decide) (by decide)
  have w24 := hwk 24 19 (by decide) (by decide) (by decide)
  have hfS : ∀ i < 408, scratchRet m0 (S + 400) (Fb m0 + BitVec.ofNat 64 i) := fun i hi ↦ by
    have := fb_eq hn
    have := bot_eq hn
    rw [scratchRet_num hn, fb_add' hn hi]
    omega
  have h20 : g 20 ≠ 0 := fun h ↦ by rw [h] at hcapN; simp at hcapN; omega
  let hd : VecHdr := ⟨g 20, g 19⟩
  have hblock : hd.block 24 = [(g 19, 24 * (g 20).toNat)] := by
    unfold VecHdr.block
    split
    · exact absurd ‹_› h20
    · rfl
  have hrt1 : RtPre rt S σc st1.data := RtPre.at_frame (j := 400) hpre.rt hf1.frame (fun _ h ↦ h.elim) hrsp1
  have hrange : ∀ p, InRange (Fb m0 + BitVec.ofNat 64 16) 16 p →
      (Fb m0).toNat + 16 ≤ p.toNat ∧ p.toNat < (Fb m0).toNat + 32 := fun p hp ↦ by
    rw [inRange_fb' hn (by decide) (by decide)] at hp
    omega
  have hrangeW : ∀ p, InRange (Fb m0 + BitVec.ofNat 64 16) 16 p → scratchRet m0 (S + 400) p ∧ W S m0 p := fun p hp ↦ by
    have h1 := hrange p hp
    have := fb_eq hn
    have := bot_eq hn
    refine ⟨by rw [scratchRet_num hn]; omega, .inl ?_⟩
    rw [scratch_num hn]
    omega
  have hPc : ReservePreFor 24 8 false rt S σc hd st1.data ∧
      (reg st1.data .rsi).toNat + (reg st1.data .rdx).toNat < 2 ^ 64 ∧
      24 * newCap (reg st1.data .rsi).toNat (reg st1.data .rdx).toNat hd.cap.toNat 24 + 8 ≤ 2 ^ 63 := by
    refine ⟨⟨hpre.rule.sub hrsp1 (by decide) hdf1, hrt1, ⟨by rw [hrdi1]; exact w16, by rw [hrdi1, add_add _ 16 8]; exact w24⟩,
      by rw [hrsi1]; exact hL.cap, ?_, (fun h ↦ by cases h), ?_, ?_, ?_⟩, by omega, ?_⟩
    · rw [hblock]
      intro b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact ⟨hlive, hbmap, Nat.le_of_lt hbnw⟩
    · rw [hblock, hrdi1]
      have hfe := fb_eq hn
      have hbe := bot_eq hn
      have htop := hn.top
      have hstk : (rspOf st1.data - BitVec.ofNat 64 S).toNat + S = (Fb m0).toNat := by
        rw [hrsp1, toNat_sub_of_le (by omega)]; omega
      have h16 := fb_add' hn (o := 16) (by decide)
      refine ⟨?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, stackRegion, NoWrap]
        omega
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          List.Pairwise.nil, and_true, false_implies, implies_true, stackRegion]
        refine ⟨⟨by unfold Apart; omega, apart_born (by decide) (by omega) (fun i hi ↦ ?_) hborn⟩,
          apart_born (by omega) (by omega) (fun i hi ↦ ?_) hborn⟩
        · rw [add_add]
          exact stack_not_born hpre (hfS _ (by omega))
        · refine stack_not_born hpre ?_
          rw [scratchRet_num hn, toNat_add_of_lt (by omega)]
          omega
    · rintro p ⟨r, hr, hin⟩ ho
      rw [List.mem_singleton] at hr
      subst hr
      simp only [hrdi1] at hin
      exact Frame.not_own hpre.rt hf1.frame (fun _ h ↦ h.elim) (hrangeW p hin).1 ho
    · intro l hl i hi hin
      rw [hrdi1] at hin
      exact hpre.rt.2.2.2.2.2 l hl i hi (hrangeW _ hin).1
    · rw [hrsi1, show hd.cap.toNat = L from hcapN]
      have h4 : (if (24 : Nat) = 1 then 8 else 4) = 4 := rfl
      unfold newCap
      rw [h4]
      omega
  refine Eventually.mono (At2.callS hA hm hpc (hres σc hd) hPc rfl hcall
    (Rc := fun a ↦ σc.own a ∨ scratch st1.data S a ∨ InRegions (hd.block 24) a ∨ (st1.data.dmem.get? a).isNone)
    fun st2 hq ↦ ?_) fun _ h ↦ h.imp_left fun h ↦ ⟨_, h⟩
  obtain ⟨σ2, h', hpost, hraw, hcap', h63, hal8, hlive', hby, hlv, hmv, hno, -, hhole, hdf2⟩ := hq
  have hXb : ∀ p, InRegions (hd.block 24) p → Born σ m0 p := fun p ⟨r, hr, hin⟩ ↦ by
    rw [hblock, List.mem_singleton] at hr
    subst hr
    simp only at hin
    rw [inRange_eq hin]
    exact hborn _ hin
  have hlim : ∀ p, InRange (reg st1.data .rdi) 16 p → InLim E climR p := fun p hp ↦ by
    rw [hrdi1] at hp
    have := hrange p hp
    exact ⟨(0, 16, 32), List.mem_singleton_self _, _, _, hr0, this.1, this.2⟩
  have hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, ¬ Out S σ m0 (b + BitVec.ofNat 64 i) := fun r b n hb ↦ hA.outer r b n hb (by simp [lS, lC])
  refine ⟨rtEff hpre hreg hf1 hrsp1 (Nat.le_refl _) hpost hXb (fun p h ↦ h.imp_left (hlim p)) (fun _ h ↦ h) hout,
    (fun q hq ↦ by cases hq), fresh2_none (Nat.le_of_eq rfl), (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
    (fun a h ↦ ?_), ?_⟩
  · rcases h with h | h
    · exact .inl (covered_all (gC_gok _ _ _ _ _) hcov h)
    · exact .inr (.inl h)
  let g' := gC [] [] resR E st2.data
  have hk : ∀ j, j ≠ 19 → j ≠ 20 → g' j = g j := fun j h1 h2 ↦ by
    simp [g', gC, resR, Ne.symm h1, Ne.symm h2, sv]
    rfl
  rw [hrdi1] at hraw
  have g20 : g' 20 = h'.cap := (gC_word hb0 rfl rfl hraw.1).trans (ofNat_toNat' _)
  have g19 : g' 19 = h'.ptr := (gC_word hb0 rfl rfl (by have := hraw.2; rwa [add_add _ 16 8] at this)).trans (ofNat_toNat' _)
  have hcapL : L < h'.cap.toNat := by
    have : (reg st1.data .rsi).toNat + (reg st1.data .rdx).toNat ≤ h'.cap.toNat := hcap'
    omega
  have hblock' : h'.block 24 = [(h'.ptr, 24 * h'.cap.toNat)] := by
    unfold VecHdr.block
    split
    · rename_i h0
      rw [h0] at hcapL
      simp at hcapL
    · rfl
  rw [hblock'] at hlive' hlv hmv
  rw [hblock] at hlv hmv
  have hmem' := (hlive' _ (List.mem_singleton_self _)).1
  have hRG : ∀ p, InRegions (hd.block 24) p → InRange (reg st1.data .rdi) 16 p ∨ InRegions (hd.block 24) p := fun _ h ↦ .inr h
  -- The new block's bytes were handed out since the entry.
  have hborn' : ∀ p, InRange h'.ptr (24 * h'.cap.toNat) p → Born σ m0 p := fun p hp ↦ by
    rcases hmv with he | hH
    · have he' := List.cons.inj he
      obtain ⟨e1, e2⟩ := Prod.mk.inj he'.1
      rw [e1, e2] at hp
      rw [inRange_eq hp]
      exact hborn _ hp
    · rw [inRange_eq hp]
      rcases ((hH _ (List.mem_singleton_self _)).2.2 _ hp).1 with h | h | h
      · exact (hf1.frame.2.2.2.2.1 _ h).elim .inl fun h ↦ h.elim .inr False.elim
      · exact (hf1.frame.none_at h).elim (fun h ↦ h.elim .inl False.elim) .inr
      · exact hXb _ (by rw [hblock]; exact h)
  have hrun2 : Run rt S σ m0 [(h'.ptr, 24 * h'.cap.toNat)] st2.data := by
    refine Run.ofRt hpre (Nat.le_refl _) hf1 hrsp1 hpost hRG (fun p hp ↦ ?_) (fun b hb ↦ ?_) (fun b hb h0 hbc ↦ ?_) hhole
      (fun b hb ↦ ?_) fun b hb ↦ by rw [List.mem_singleton] at hb; subst hb; exact hal8
    · rcases hp with hp | hp
      · refine .inr ⟨(hrangeW p (by rwa [hrdi1] at hp)).2, hno p ⟨_, List.mem_singleton_self _, hp⟩, ?_⟩
        rw [hrdi1] at hp
        rw [inRange_eq hp]
        by_cases h8 : (p - (Fb m0 + BitVec.ofNat 64 16)).toNat < 8
        · exact hraw.1.1 _ h8
        · have h16 : (p - (Fb m0 + BitVec.ofNat 64 16)).toNat < 16 := hp
          have := hraw.2.1 ((p - (Fb m0 + BitVec.ofNat 64 16)).toNat - 8) (by omega)
          rw [add_add _ 8, show 8 + ((p - (Fb m0 + BitVec.ofNat 64 16)).toNat - 8) = (p - (Fb m0 + BitVec.ofNat 64 16)).toNat
            by omega] at this
          exact this
      · exact .inl (hXb p hp)
    · rw [List.mem_singleton] at hb
      subst hb
      exact ⟨hmem', hborn'⟩
    · rw [hlv]
      refine List.mem_append_right _ ?_
      show b ∈ σc.live.erase (g 19, 24 * (g 20).toNat)
      refine (List.mem_erase_of_ne fun he ↦ ?_).mpr hbc
      have hz := hborn 0 (by omega)
      have hl := hpre.rt.2.2.1
      have he1 : b.1 = g 19 := congrArg Prod.fst he
      rw [← he1] at hz
      exact hz.elim (hl.1 b hb 0 h0) (not_isNone_of_isSome ((hl.2.2 b hb).1 0 h0))
    · rw [hlv] at hb
      have hb' : b ∈ (h'.ptr, 24 * h'.cap.toNat) :: σc.live.erase (g 19, 24 * (g 20).toNat) := hb
      rcases List.mem_cons.mp hb' with h | h
      · exact .inr (by rw [h]; exact List.mem_singleton_self _)
      · have hla := hf1.frame.2.2.1
        have hnd : σc.live.Nodup := by
          refine List.Pairwise.imp_of_mem (fun {x y} hx _ hxy he ↦ ?_) hla.2.1
          subst he
          have := (hla.2.2 x hx).2.2.2.2.1
          unfold Apart at hxy
          omega
        obtain ⟨h1, h2⟩ := hnd.mem_erase_iff.mp h
        exact .inl ((hnew b h2).resolve_right fun h ↦ h1 (List.mem_singleton.mp h))
  have hsc : ∀ p : BitVec 64, (Fb m0).toNat ≤ p.toNat → p.toNat < (Fb m0).toNat + 400 → ¬ scratch st1.data S p := fun p h1 _ hs ↦ by
    have hbe := bot_eq hn
    have hfe := fb_eq hn
    rw [scratch_iff (by rw [hrsp1]; omega), hrsp1] at hs
    omega
  have hfm2 : FmAt st2.data.dmem (itA m0) T cp (tab.length / 128) c (L + 1) := fm_keep hn hfm fun p h1 h2 ↦ by
    have hfe := fb_eq hn
    have hbe := bot_eq hn
    have hnb : ¬ Born σ m0 p := stack_not_born hpre (by rw [scratchRet_num hn]; omega)
    refine (rt_same hf1 hpost hnb (hsc p (by omega) (by omega)) fun h ↦ ?_).trans (hlow p (by omega))
    rcases h with h | h
    · rw [hrdi1] at h
      have := hrange p h
      omega
    · exact hnb (hXb p h)
  have hne' : h'.ptr ≠ 0 := by
    obtain ⟨σ3, hf3, hb3⟩ := hrun2
    exact (hf3.frame.2.2.1.2.2 _ (hb3.1 _ (List.mem_singleton_self _)).1).2.2.1
  show PR rt S σ m0 T cp tab c L g' st2.data
  refine ⟨⟨(hk 18 (by decide) (by decide)).trans hL.labs, hdf2, hL.one, hL.le, (hk 23 (by decide) (by decide)).trans hL.len,
    (hk 21 (by decide) (by decide)).trans hL.rbp, (hk 22 (by decide) (by decide)).trans hL.r12, by rw [g20]; exact Nat.le_of_lt hcapL,
    by rw [g19]; exact hne', by rw [g19, g20]; exact hrun2, fun i hi ↦ ?_⟩, hlt, by rw [g20]; exact hcapL,
    ⟨(hk 30 (by decide) (by decide)).trans hent.c0, (hk 31 (by decide) (by decide)).trans hent.c1,
      (hk 32 (by decide) (by decide)).trans hent.c2⟩, hfm2⟩
  rw [g19]
  refine ent_move (hents1 i hi) fun t ht ↦ ?_
  rw [add_add, add_add]
  have hlenb : 24 * i + t < (NativeRustcX64.bytesOf st1.data.dmem hd.ptr (24 * (reg st1.data .rsi).toNat)).length := by
    simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]
    omega
  rw [hby _ hlenb]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  have hs := hbmap (24 * i + t) (by omega)
  show some ((st1.data.dmem.get? (g 19 + BitVec.ofNat 64 (24 * i + t))).getD 0) = _
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
  rw [hb]
  rfl

omit [Host] in
/-- The words `lS` knows: `lC`'s, or the literal ones. -/
theorem lS_words : ∀ w ∈ lS.words, w ∈ lC.words ∨
    w ∈ [(⟨0, 200, 8, .lit 1⟩ : Write), ⟨0, 272, 8, .lit 64⟩, ⟨0, 280, 8, .lit 0⟩] := by
  decide

/-- **From `lC` with an entry**: to `sC` with room for it, to `rC` after the `Vec` has grown, or a refused allocation. -/
theorem edgeL (hpre : FoldPre rt S σ T cp tab c m0) (hp : Placed KeccakGkr.SlotSumcheckClosure0.code k)
    (hres : ReserveKgAbort rt S) (hlt : L < N tab) (hA : AtF k S σ m0 lC (PL rt S σ m0 T cp tab c L) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtF k S σ m0 sC (PS rt S σ m0 T cp tab c L) g' st') ∨
      (∃ g', AtF k S σ m0 rC (PR rt S σ m0 T cp tab c L) g' st') ∨ AllocAbort st') st := by
  have hPL := hA.p
  obtain ⟨hL, hP⟩ := hPL
  obtain ⟨-, htag, hent, hit, hfm⟩ := hP.resolve_right fun h ↦ by omega
  have hfew := N_few hpre
  have hR : AtF k S σ m0 lS (PL rt S σ m0 T cp tab c L) g st := by
    refine At2.refine hA fun w hw ↦ ?_
    rcases lS_words w hw with h | h
    · exact .inl h
    · right
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact lit_word hA (j := 27) (by decide) htag
      · exact lit_word hA (j := 28) (by decide) hit.stop
      · exact lit_word hA (j := 29) (by decide) hit.back
  let E := lS.envAt k g st.data
  have hv : E.vars = g := rfl
  have hhint : hintS.eval E = BitVec.ofNat 64 (65 - (L % 64 + 1)) := hint_val (by omega) (by omega) hit.start
  have hlen : BinOp.apply .add .W64 (g 21) (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 64 L := len_val hL.rbp
  have hfront : g 25 ≠ 0 := by
    rw [hit.front]
    exact pair_ne hpre (by unfold N at hlt; omega)
  have hg20 : g 20 = BitVec.ofNat 64 (g 20).toNat := (ofNat_toNat' _).symm
  refine At2.walk hp hR wL ⟨trivial, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, ?_, trivial⟩
  · rintro st1 ⟨hm, ⟨hc, -⟩, hpc⟩
    have hc' : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 21) (.lit 18446744073709551615)) (.var 20)).not.eval E = true := hc
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hv, hlen, Bool.not_eq_true', beq_eq_false_iff_ne] at hc'
    have hcap : L < (g 20).toNat := by
      refine Nat.lt_of_le_of_ne hL.cap fun he ↦ hc' ?_
      rw [hg20, ← he]
    obtain ⟨hok, hcov, hmem⟩ := ok_l_s
    exact .done _ (.inl (toS hpre hR ⟨hL, hlt, hcap, hent, hfm⟩ hm hpc hok hcov hmem))
  · rintro st1 ⟨-, ⟨hc, -⟩, -⟩
    have hc' : (SBool.cmp .eq .W64 (.var 25) (.lit 0)).eval E = true := hc
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hv, beq_iff_eq] at hc'
    exact absurd hc' hfront
  · rintro st1 ⟨-, ⟨hc, -⟩, -⟩
    have hc' : (SBool.cmp .eq .W64 hintS (.lit 0)).eval E = true := hc
    simp only [SBool.eval, CmpOp.apply, low_W64, hhint, beq_iff_eq, Sym.eval] at hc'
    have := congrArg BitVec.toNat hc'
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.zero_mod] at this
    omega
  · rintro st1 ⟨hm, ⟨-, -, hc, -⟩, hpc⟩
    have hc' : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 21) (.lit 18446744073709551615)) (.var 20)).not.eval E = false := hc
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hv, hlen, Bool.not_eq_false', beq_iff_eq] at hc'
    have hdx : reg st1.data .rdx = BitVec.ofNat 64 (65 - (L % 64 + 1)) := (hm.regs .rdx _ ok_l_rdx.2.2).trans hhint
    refine (grow hpre hres hR hlt hc'.symm hm hpc (ok_l_r wL.S3 (by simp)) ?_).mono fun _ h ↦ .inr h
    rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

/-- **From `rC`** to `sC`. -/
theorem edgeR (hpre : FoldPre rt S σ T cp tab c m0) (hp : Placed KeccakGkr.SlotSumcheckClosure0.code k)
    (hA : AtF k S σ m0 rC (PR rt S σ m0 T cp tab c L) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtF k S σ m0 sC (PS rt S σ m0 T cp tab c L) g' st') st := by
  refine At2.walk hp hA wR ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  obtain ⟨hok, hcov, hmem⟩ := ok_r
  exact .done _ (toS hpre hA hA.p hm hpc hok hcov hmem)

end

end ProverX64V3Clmul.KeccakGkr.SlotFold.Fold
