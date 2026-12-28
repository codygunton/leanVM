module

public import ProverX64V3Clmul.Hints.Init
public import ProverAsm.Runtime.OnceSlot

/-!
# `TABLE`'s `Once` in the program's own run (x86-64)

In the program's own run no other claim is there: the word is `3` or `0`, and only this run publishes.

- `seqView`: `TABLE` as the run sees it, the word `3` or the table;
- `table_run_seq`: the two moves at the word (`TableRun`), the call from `Once::call`'s contract (`OnceCallSpec`);
- `table_init_spec`: `TableInitSpec` from it.
-/

namespace ProverX64V3Clmul.Hints.Init

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.HintsGPowClosure0 ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverAsm.Statement.TranscriptTier ProverAsm.Model.Hints
open ProverAsm.Statement (AtAllocFailure)

@[expose] public section

/-- **`TABLE` as the program's own run sees it**: not built, the word `3`; or built, and then by this run. -/
def seqView [Kraken.Labels] : TableView where
  unseen d := Mapped d (addrOf tableLabel) tableBytes ∧ WordAt d (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4 3
  seen _ _ := True
  new h := h.blocks babyTable

end

public section

/-- `DlogTableAt` gives `TabAt`. -/
theorem _root_.ProverX64V3Clmul.Hints.TabAt.of_seq [Kraken.Labels] {σ : RtState} {d : DataMem} {tb : Option GPowHdr} (h : DlogTableAt σ d tb)
    (hla : LiveApart σ d) : TabAt seqView σ d tb := by
  obtain ⟨hm, hnw, ho, hg, hw⟩ := h
  refine ⟨⟨hnw, ho, hg⟩, ?_⟩
  cases tb with
  | none => exact ⟨hm, hw⟩
  | some h =>
    obtain ⟨hw, hgp, hgi, hbl, hdj, hco⟩ := hw
    exact ⟨trivial, hm, hw, hgp, hgi, fun b hb ↦ ⟨(hbl b hb).2.1, (hbl b hb).2.2, hla.1 b (hbl b hb).1⟩, hdj, hco⟩

/-- `TabAt` gives `DlogTableAt`, the blocks live. -/
theorem _root_.ProverX64V3Clmul.Hints.TabAt.to_seq [Kraken.Labels] {σ : RtState} {d : DataMem} {h : GPowHdr} (H : TabAt seqView σ d (some h))
    (hl : ∀ b ∈ h.blocks babyTable, b ∈ σ.live) : DlogTableAt σ d (some h) := by
  obtain ⟨⟨hnw, ho, hg⟩, H⟩ := H
  exact ⟨H.map, hnw, ho, hg, H.word, H.gp, H.giant, fun b hb ↦ ⟨hl b hb, (H.blk b hb).1, (H.blk b hb).2.1⟩, H.disj, H.coff⟩

variable [Host] {rt : Runtime} {S : Nat}

theorem hasAll_seq {d : DataMem} {ro : List Nat} {rs : List (BitVec 64 × Nat)} : (seqCfg rt).HasAll d ro rs :=
  fun _ _ _ _ _ _ ↦ ⟨trivial, fun _ ↦ trivial⟩

/-- The read of the word `3`. -/
private theorem seq_load (hC : (seqCfg rt).Ok) {n : Nat} (hk : wordLoad.IsInfixAt Host.prog n) {σ : RtState} {st : MachineState}
    (hpc : st.pc = Host.addrOf n) (htab : TabAt seqView σ st.data.dmem none) {R : MachineState → Prop}
    (cont : ∀ st', WordOut n 3 st st' → st'.data.dmem = st.data.dmem → R st') : Eventually (seqCfg rt).tr R st := by
  obtain ⟨hp, hmap, hw⟩ := id htab
  set env := Env.ofMachine st.data [(addrOf tableLabel, 664)] (fun _ ↦ 0) 0 with henv
  have hwf : env.WF := Env.wf_of ⟨⟨hmap, hp.1⟩, trivial⟩ (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
  have hm : Match env tabS st.data := match_ofMachine ⟨rfl, trivial⟩ trivial ⟨rfl, trivial⟩ trivial trivial
  refine run_blk hC hk qw.run hwf hasAll_seq (fun _ h ↦ by rw [qw_exit] at h; cases h) hpc hm fun st' hm' hpc' hdf ↦ ?_
  rw [qw_exit] at hpc'
  refine .done _ (cont st' ⟨hpc', ?_, fun r hr ↦ hm'.regs _ _ (qw_regs r (mem_allRegs r) hr), hdf⟩ (hm'.dmem_eq hwf qw_mem))
  refine (hm'.regs _ _ qw_rax).trans ?_
  show env.load 0 656 4 = _
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
  exact congrArg _ hw.2

omit [Host] in
private theorem sub_sub_self64 (x y : BitVec 64) : x - (x - y) = y := by
  have h := BitVec.add_sub_cancel y (x - y)
  rwa [BitVec.add_comm, BitVec.sub_add_cancel] at h

/-! The closure's stack, `a` bytes below RSP `r0 - j`. `a` is a variable: with `S + closureFrame` for it, `omega` compares the
stacks by peeling the offsets one by one, past the maximum recursion depth. -/

omit [Host] in
private theorem num_top {r0 j a : Nat} (hT : a + 112 ≤ r0) (hj : j ≤ 112) : r0 - j - a + (a + 8) ≤ r0 + 8 := by omega
omit [Host] in
private theorem num_low {r0 j a : Nat} (hj : j ≤ 112) : r0 - (a + 112) ≤ r0 - j - a := by omega
omit [Host] in
private theorem num_le {r0 j a : Nat} (hT : a + 112 ≤ r0) (hj : j ≤ 112) : a ≤ r0 - j := by omega
omit [Host] in
private theorem num_stk {r0 n : Nat} (hT : n ≤ r0) : r0 - n + (n + 8) ≤ r0 + 8 := by omega

/-- **`Once::call` with `TABLE`'s closure**, the word `3`. -/
private theorem seq_call (honce : OnceCallSpec rt (S + closureFrame)) (hcl : ClosureIn (seqCfg rt) S) {σ : RtState}
    {m : MachineData} (H : OnceSite (seqCfg rt) seqView S σ m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ∃ σ' h, OnceOut (seqCfg rt) seqView S σ σ' h m st.data) ∨ AtAllocFailure st) ⟨m, Kraken.label! onceCallLabel⟩ := by
  have hrt : RtPre rt (onceStack S) σ m := H.rt
  have hcs := H.consts
  have hct := H.off
  obtain ⟨⟨hTnw, hTown, hTgot⟩, hTmap, hw3⟩ := H.tab
  set A := S + closureFrame with hA
  have hN : onceStack S = A + 112 := rfl
  set N := onceStack S with hNdef
  obtain ⟨hT, -, -⟩ := id hrt.1
  have htop := H.top
  set r0 := (rspOf m).toNat with hr0
  set T := addrOf tableLabel with hTdef
  obtain ⟨t, ht⟩ : ∃ t, T.toNat = t := ⟨_, rfl⟩
  have hTnw' : t + 664 ≤ 2 ^ 64 := by rw [← ht]; exact hTnw
  have hstkN : (rspOf m - BitVec.ofNat 64 N).toNat = r0 - N := KeccakGkr.toNat_sub_of_le hT
  have hTap : t + 664 ≤ r0 - N ∨ r0 + 56 ≤ t := by
    have := H.tabOff
    unfold Apart at this
    rw [hstkN, ← hTdef, ht] at this
    simp only [tableBytes] at this
    omega
  have hsr : ∀ p, scratchRet m N p ↔ r0 - N ≤ p.toNat ∧ p.toNat < r0 + 8 := fun p ↦ scratchRet_iff hT (by omega)
  have hsc : ∀ p, scratch m N p ↔ r0 - N ≤ p.toNat ∧ p.toNat < r0 := fun p ↦ scratch_iff hT
  have hf56 : ∀ p, InRange (rspOf m) 56 p ↔ r0 ≤ p.toNat ∧ p.toNat < r0 + 56 := fun p ↦ inRange_num rfl htop
  -- The stack and the caller's frame: `Z`.
  have hZ : ∀ p : BitVec 64, r0 - N ≤ p.toNat → p.toNat < r0 + 56 → ¬ σ.own p ∧ (m.dmem.get? p).isSome := fun p h1 h2 ↦ by
    by_cases h : p.toNat < r0
    · have hs : scratchRet m N p := (hsr p).2 ⟨h1, by omega⟩
      exact ⟨hrt.2.2.2.1 p hs, stackOk_mapped hrt.1 hs⟩
    · have := H.frame p ((hf56 p).2 ⟨by omega, h2⟩)
      exact ⟨this.1, this.2.1⟩
  have hTr : ∀ p, InRange T tableBytes p ↔ t ≤ p.toNat ∧ p.toNat < t + 664 := fun p ↦ inRange_num ht hTnw'
  have hTZ : ∀ p, InRange T tableBytes p → p.toNat < r0 - N ∨ r0 + 56 ≤ p.toNat := fun p hp ↦ by rw [hTr] at hp; omega
  have hTown' : ∀ p, InRange T tableBytes p → ¬ σ.own p := fun p hp ↦ hTown p ⟨_, List.mem_singleton_self _, hp⟩
  have hTmap' : ∀ p, InRange T tableBytes p → (m.dmem.get? p).isSome := fun p hp ↦ hTmap.isSome_of_inRange hp
  have hT656T : ∀ p, InRange T (giantOff + 8) p → InRange T tableBytes p := fun p h ↦ by
    unfold InRange at h ⊢; simp only [giantOff, tableBytes] at h ⊢; omega
  have hword : ∀ p, InRange (T + BitVec.ofNat 64 onceOff) 4 p → InRange T tableBytes p :=
    fun p hp ↦ inRange_sub (o := onceOff) (by decide) hp
  have hwN : (T + BitVec.ofNat 64 onceOff).toNat = t + 656 := by
    rw [toNat_add_of_lt (by rw [ht]; simp only [onceOff]; omega), ht]
  have hWR : ∀ p, InRange (T + BitVec.ofNat 64 onceOff) 4 p ↔ t + 656 ≤ p.toNat ∧ p.toNat < t + 656 + 4 :=
    fun p ↦ inRange_num hwN (by omega)
  have hT656 : ∀ p, InRange T (giantOff + 8) p ↔ t ≤ p.toNat ∧ p.toNat < t + (giantOff + 8) :=
    fun p ↦ inRange_num ht (by simp only [giantOff]; omega)
  have e24 : (rspOf m + 24#64).toNat = r0 + 24 := toNat_add_of_lt (by omega)
  set slot := rspOf m + 32#64 with hslotdef
  have e32 : slot.toNat = r0 + 32 := toNat_add_of_lt (by omega)
  have hslR : ∀ p, InRange slot 8 p ↔ r0 + 32 ≤ p.toNat ∧ p.toNat < r0 + 32 + 8 := fun p ↦ inRange_num e32 (by omega)
  -- The constants: off the stack, the caller's frame and `TABLE`.
  have hconst : ∀ p, ConstByte p → (p.toNat < r0 - N ∨ r0 + 56 ≤ p.toNat) ∧ ¬ InRange T tableBytes p := by
    have key : ∀ (a : BitVec 64) (n : Nat), ConstArea σ m N a n → Apart a n T tableBytes →
        ∀ p, InRange a n p → (p.toNat < r0 - N ∨ r0 + 8 ≤ p.toNat) ∧ ¬ InRange T tableBytes p := by
      rintro a n ⟨hnw, hap, -⟩ hapT p hin
      unfold Apart at hap hapT; unfold NoWrap at hnw
      rw [hstkN] at hap; rw [ht] at hapT
      rw [inRange_num rfl hnw] at hin
      rw [hTr]
      simp only [tableBytes] at hapT
      omega
    intro p hp
    have h1 : (p.toNat < r0 - N ∨ r0 + 8 ≤ p.toNat) ∧ ¬ InRange T tableBytes p := by
      rcases id hp with ⟨l, hl, hin⟩ | hin | hin
      · exact key _ _ (hcs.1 l hl).2.2 (hct.lookups l hl) p hin
      · exact key _ _ hcs.2.2 hct.frob p hin
      · exact key _ _ hcs.2.1.2.1.2 (apart_symm hcs.2.1.2.2) p hin
    refine ⟨?_, h1.2⟩
    have h2 := H.constsOff p hp
    rw [hf56] at h2
    omega
  -- The closure's precondition at its entry `m1`, from `Once::call`'s callback.
  have hpre1 : ∀ m1, OnceCallback rt A σ m m1 → TableClosurePre rt S σ slot m1 := by
    rintro m1 ⟨⟨j, hj, hrsp1⟩, h16', hrdi1, hdf1', hk21, hs21, hrt1⟩
    have hj' : j ≤ 112 := hj
    rw [H.rsi] at hrdi1
    have hr1 : (rspOf m1).toNat = r0 - j := by rw [hrsp1, KeccakGkr.toNat_sub_of_le (by omega)]
    have honceR : ∀ p, onceFrameAt m p → r0 - 112 ≤ p.toNat ∧ p.toNat < r0 := fun p hp ↦ by
      unfold onceFrameAt at hp
      rw [inRange_num (KeccakGkr.toNat_sub_of_le (by simp only [onceFrame]; omega)) (by simp only [onceFrame]; omega)] at hp
      simp only [onceFrame] at hp; omega
    have hag : ∀ p, (p.toNat < r0 - 112 ∨ r0 ≤ p.toNat) → ¬ InRange T tableBytes p → m1.dmem.get? p = m.dmem.get? p :=
      fun p h1 h2 ↦ hs21 p fun h ↦ h.elim (fun h ↦ by have := honceR p h; omega) fun h ↦ h2 (hword p (by rwa [H.rdi] at h))
    have hagF : ∀ p, r0 ≤ p.toNat → p.toNat < r0 + 56 → m1.dmem.get? p = m.dmem.get? p := fun p h1 h2 ↦
      hag p (.inr h1) fun h ↦ by have := hTZ p h; omega
    have hwd1 : WordAt m1.dmem (rspOf m + 24#64) 8 slot.toNat := H.data.of_agree fun i hi ↦ hagF _
      (by rw [toNat_add_of_lt (by rw [e24]; omega), e24]; omega) (by rw [toNat_add_of_lt (by rw [e24]; omega), e24]; omega)
    have hws1 : WordAt m1.dmem slot 8 T.toNat := H.slot.of_agree fun i hi ↦ hagF _
      (by rw [toNat_add_of_lt (by rw [e32]; omega), e32]; omega) (by rw [toNat_add_of_lt (by rw [e32]; omega), e32]; omega)
    have hstk1 : (rspOf m1 - BitVec.ofNat 64 A).toNat = r0 - j - A := by rw [KeccakGkr.toNat_sub_of_le (by rw [hr1]; omega), hr1]
    have hslZ : ∀ p, InRange slot 8 p → ¬ σ.own p := fun p hp ↦ by rw [hslR] at hp; exact (hZ p (by omega) (by omega)).1
    have h8 : r0 - j - A + (A + 8) ≤ r0 + 8 := num_top (by omega) hj'
    refine ⟨hrt1, hdf1', h16', HintsConsts.of_agree hcs (fun p hp ↦ hag p (by have := (hconst p hp).1; omega) (hconst p hp).2) hT
        (by rw [hr1]; exact num_le hT hj') (by rw [hr1]; exact num_low hj') (by rw [hr1]; exact Nat.sub_le _ _), by rw [hrdi1]; exact hwd1, hws1,
      fun p ⟨r, hr, hin⟩ ↦ by rw [List.mem_singleton] at hr; subst hr; exact hslZ p hin,
      fun l hl i hi hin ↦ H.frameGot l hl i hi (by rw [hslR] at hin; rw [hf56]; omega),
      fun i hi ↦ hk21 _ (hTmap i hi), ⟨?_, ?_⟩,
      fun p ⟨r, hr, hin⟩ ↦ by rw [List.mem_singleton] at hr; subst hr; exact hTown' p hin,
      fun l hl i hi hin ↦ hTgot l hl i hi (hT656T _ hin), ?_⟩
    · intro r hr
      simp only [stackRegion, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · unfold NoWrap; rw [hstk1]; exact Nat.le_trans h8 (by omega)
      · unfold NoWrap; rw [hrdi1, e24]; omega
      · unfold NoWrap; rw [e32]; omega
      · exact hTnw
    · have hdN : (reg m1 .rdi).toNat = r0 + 24 := by rw [hrdi1, e24]
      refine .cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_)
        (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        unfold Apart
        rw [show (stackRegion m1 (S + closureFrame)).1.toNat = r0 - j - A from hstk1,
          show (stackRegion m1 (S + closureFrame)).2 = A + 8 from rfl]
        rcases he with rfl | rfl | rfl
        · rw [hdN]; exact .inl (Nat.le_trans h8 (Nat.add_le_add_left (by decide) _))
        · rw [e32]; exact .inl (Nat.le_trans h8 (Nat.add_le_add_left (by decide) _))
        · rw [← hTdef, ht]
          exact hTap.symm.imp (fun h ↦ Nat.le_trans h8 (Nat.le_trans (Nat.add_le_add_left (by decide) _) h))
            fun h ↦ Nat.le_trans h (num_low hj')
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        unfold Apart
        rw [hdN]
        rcases he with rfl | rfl
        · rw [e32]; omega
        · rw [← hTdef, ht]; simp only [tableBytes]; omega
      · rw [List.mem_singleton] at he; subst he
        unfold Apart; rw [e32, ← hTdef, ht]; simp only [tableBytes]; omega
    · -- The constants: apart from the slot and from `TABLE`.
      have hoff : ∀ (a : BitVec 64) (n : Nat), 0 < n → NoWrap a n → (∀ q, InRange a n q → ConstByte q) →
          ∀ r ∈ [(slot, 8), (addrOf tableLabel, giantOff + 8)], Apart a n r.1 r.2 := by
        intro a n hn hnw hc r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact apart_of_notIn (n' := 8) hn (by decide) hnw fun i hi hin ↦ by
            have h1 := (hconst _ (hc _ hin)).1
            rw [toNat_add_of_lt (by rw [e32]; omega), e32] at h1
            omega
        · exact apart_of_notIn (n' := giantOff + 8) hn (by decide) hnw fun i hi hin ↦
            (hconst _ (hc _ hin)).2 (hT656T _ (inRange_off0 hi))
      intro r hr
      exact ⟨fun l hl ↦ hoff _ 16 (by decide) (hcs.1 l hl).2.2.1 (fun q hq ↦ .inl ⟨l, hl, hq⟩) r hr,
        hoff _ 6144 (by decide) hcs.2.2.1 (fun q hq ↦ .inr (.inl hq)) r hr,
        hoff _ 8 (by decide) hcs.2.1.2.1.2.1 (fun q hq ↦ .inr (.inr hq)) r hr⟩
  have hs1 : ∀ m1 j, j ≤ 112 → rspOf m1 = rspOf m - BitVec.ofNat 64 j → ∀ p, scratch m1 A p →
      r0 - j - A ≤ p.toNat ∧ p.toNat < r0 - j := by
    intro m1 j hj hrsp1 p hp
    have hr1 : (rspOf m1).toNat = r0 - j := by rw [hrsp1, KeccakGkr.toNat_sub_of_le (by omega)]
    rwa [scratch_iff (by rw [hr1]; omega), hr1] at hp
  -- The closure's return, as `Once::call` needs it.
  have hret1 : ∀ m1 m2, OnceCallback rt A σ m m1 → TableClosurePost rt S σ slot m1 m2 → OnceReturn σ m m1 m2 := by
    rintro m1 m2 ⟨⟨j, hj, hrsp1⟩, -, -, -, hk21, -, -⟩ ⟨hdfm2, σ', g, hpost, -, -, -, -, -, -, hhk⟩
    have hj' : j ≤ 112 := hj
    have hs := hs1 m1 j hj' hrsp1
    have hr1 : (rspOf m1).toNat = r0 - j := by rw [hrsp1, KeccakGkr.toNat_sub_of_le (by omega)]
    have hjN : (rspOf m - rspOf m1).toNat = j := by
      rw [hrsp1, sub_sub_self64, BitVec.toNat_ofNat]; omega
    refine ⟨⟨hpost.1.1, fun p hp hm ↦ hpost.1.2 p (fun h ↦ h.elim hp id) hm⟩, hdfm2, fun p hp ↦ ?_, hhk⟩
    rw [hjN, inRange_num hr1 (by omega), H.rdi] at hp
    rcases hp with hp | hp
    · obtain ⟨ho, hm⟩ := hZ p (by omega) (by omega)
      refine (Frame.of_post hpost).get_eq ho (fun h ↦ by have := hs p h; omega) (fun h ↦ ?_) (hk21 p hm)
      rcases h with h | h
      · rw [hslR] at h; omega
      · have := hTZ p (hT656T p h); omega
    · have hin := hword p hp
      rw [hWR] at hp
      refine (Frame.of_post hpost).get_eq (hTown' p hin) (fun h ↦ by have := hs p h; have := hTZ p hin; omega) (fun h ↦ ?_)
        (hk21 p (hTmap' p hin))
      rcases h with h | h
      · rw [hslR] at h; have := hTZ p hin; omega
      · rw [hT656] at h; simp only [giantOff] at h; omega
  have hcb : ∀ m', m' = m → SpecOrStopIn AtAllocFailure (Kraken.label! tableClosureLabel) (OnceCallback rt A σ m')
      (fun m1 m2 ↦ OnceReturn σ m' m1 m2 ∧ TableClosurePost rt S σ slot m1 m2) := by
    rintro _ rfl m1 hcb1
    refine (hcl hct.linked σ slot m1 ⟨hpre1 m1 hcb1, fun _ _ _ ↦ ⟨trivial, trivial⟩, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩
      fun _ _ ↦ trivial).mono fun st h ↦ ?_
    exact h.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, hret1 m1 st.data hcb1 h3, h3⟩) fun h ↦
      ⟨ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h, h⟩
  -- `Once::call`.
  have hnwS : NoWrap (rspOf m - BitVec.ofNat 64 (A + onceFrame)) (A + onceFrame + 8) := by
    unfold NoWrap
    rw [show (rspOf m - BitVec.ofNat 64 (A + onceFrame)).toNat = _ from hstkN]
    exact Nat.le_trans (num_stk (show A + onceFrame ≤ r0 from hT)) (by omega)
  have herr : OnceErrnoSlot (A + onceFrame) m := OnceErrnoSlot.of_apart hcs.2.1.2.1.1 hcs.2.1.2.1.2.1 hnwS hcs.2.1.2.1.2.2.1
  have hpreO : OncePre rt A σ (Kraken.label! tableClosureLabel) m := by
    refine ⟨hrt, H.df, H.align, .inl (by rw [H.rdi]; exact hw3), by rw [H.rdi]; unfold NoWrap; rw [hwN]; omega, fun p hp ↦ ?_, ?_,
      by rw [H.rdx]; exact H.vt.1, by rw [H.rdx]; exact H.vt.2, fun p hp ↦ ?_, herr, ?_⟩
    · rw [H.rdi] at hp
      have hin := hword p hp
      exact ⟨hTown' p hin, fun hs ↦ by rw [show scratchRet m (A + onceFrame) p ↔ _ from hsr p] at hs; have := hTZ p hin; omega⟩
    · rw [H.rdi]; exact fun l hl i hi hin ↦ hTgot l hl i hi (hword _ hin)
    · rw [H.rdx] at hp
      refine ⟨fun hs ↦ ?_, fun hw ↦ ?_⟩
      · obtain ⟨hnw, hap, -⟩ := H.vtOff
        unfold Apart at hap; unfold NoWrap at hnw
        rw [hstkN] at hap
        rw [inRange_num rfl hnw] at hp
        rw [show scratchRet m (A + onceFrame) p ↔ _ from hsr p] at hs
        omega
      · rw [H.rdi] at hw
        have hin := hword p hw
        have hap := hct.vtable
        unfold Apart at hap
        rw [← hTdef, ht] at hap
        rw [inRange_num rfl H.vt.2] at hp
        rw [hTr] at hin
        simp only [tableBytes] at hap
        omega
    · have hap : Apart (addrOf tableLabel) tableBytes (gotAddr "__errno_location") 8 := hcs.2.1.2.2
      unfold Apart at hap ⊢
      rw [← hTdef, ht] at hap
      rw [H.rdi, hwN]
      simp only [tableBytes] at hap
      omega
  refine Eventually.mono (honce AtAllocFailure σ (Kraken.label! tableClosureLabel) (fun m' ↦ m' = m)
    (fun _ m1 m2 ↦ TableClosurePost rt S σ slot m1 m2) hcb m ⟨rfl, hpreO⟩) fun st3 h3 ↦ ?_
  rcases h3 with ⟨hpc3, hrsp3, hsv3, hdf3, hpost3, -, hhk3⟩ | hstop
  swap
  · exact .inr hstop.2
  refine .inl ⟨hpc3, hrsp3, ?_⟩
  obtain ⟨m1, m2, ⟨⟨j, hj, hrsp1⟩, -, -, -, hk21, hs21, hrt1⟩, -, ⟨-, σ', g, hpost, -, hbuilt, hnoSlot, hnoT, hswap, hhand, -⟩,
    hk23, hw0, hs23⟩ := hpost3 (by rw [H.rdi]; exact hw3)
  rw [H.rdi] at hw0 hs23
  have hj' : j ≤ 112 := hj
  have hs := hs1 m1 j hj' hrsp1
  have hF12 := Frame.of_post hpost
  have hF21 : Frame rt σ σ (onceFrameAt m) (InRange (T + BitVec.ofNat 64 onceOff) 4) m m1 :=
    ⟨fun p _ ↦ hk21 p, hrt1.2.1, hrt1.2.2.1, fun p hp ↦ hs21 p fun h ↦ hp (h.elim (fun h ↦ .inr (.inl h))
      fun h ↦ .inr (.inr (.inl (by rw [← H.rdi]; exact h)))), fun _ h ↦ .inl h, hrt1.2.2.2.2.1, rfl, rfl⟩
  have hown2 : ∀ p, ¬ σ.own p → (m.dmem.get? p).isSome → ¬ InRange slot 8 p → ¬ InRange T (giantOff + 8) p → ¬ σ'.own p :=
    fun p h1 h2 h3 h4 ho ↦ by
      rcases hF12.2.2.2.2.1 p ho with h | h | h | h
      · exact h1 h
      · exact not_isNone_of_isSome (hk21 p h2) h
      · exact h3 h
      · exact h4 h
  have hoff23 : ∀ p, InRange (T + BitVec.ofNat 64 onceOff) 4 p ∨ scratch m (A + onceFrame) p →
      ¬ σ.own p ∧ (m.dmem.get? p).isSome ∧ ¬ InRange slot 8 p ∧ ¬ InRange T (giantOff + 8) p := by
    rintro p (h | h)
    · have hin := hword p h
      refine ⟨hTown' p hin, hTmap' p hin, fun hs ↦ ?_, fun h' ↦ ?_⟩
      · rw [hslR] at hs; have := hTZ p hin; omega
      · rw [hWR] at h; rw [hT656] at h'; simp only [giantOff] at h'; omega
    · rw [show scratch m (A + onceFrame) p ↔ _ from hsc p] at h
      obtain ⟨ho, hm⟩ := hZ p (by omega) (by omega)
      refine ⟨ho, hm, fun h' ↦ ?_, fun h' ↦ ?_⟩
      · rw [hslR] at h'; omega
      · have := hTZ p (hT656T p h'); omega
  have hno : ∀ p, InRange (T + BitVec.ofNat 64 onceOff) 4 p ∨ scratch m (A + onceFrame) p → ¬ σ'.own p := fun p h ↦
    let ⟨h1, h2, h3, h4⟩ := hoff23 p h; hown2 p h1 h2 h3 h4
  have hF23 : Frame rt σ' σ' (scratch m N) (InRange (T + BitVec.ofNat 64 onceOff) 4) m2 st3.data := by
    refine ⟨fun p _ ↦ hk23 p, rt.inv_frame σ' _ _ hF12.2.1 fun p hp ↦ hs23 p fun h ↦ hno p h hp,
      LiveApart.of_kept hF12.2.2.1 hk23, fun p hp ↦ hs23 p fun h ↦ hp (h.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inl h)),
      fun _ h ↦ .inl h, GotSlots.of_sameOutside hF12.2.2.2.2.2.1 hs23 (fun l hl i hi h ↦ ?_), rfl, rfl⟩
    rcases h with h | h
    · exact hTgot l hl i hi (hword _ h)
    · exact hrt.2.2.2.2.2 l hl i hi (by
        have h' := (hsc _).1 h
        exact (hsr _).2 ⟨h'.1, by omega⟩)
  have hF : Frame rt σ σ' (scratch m N) (fun q ↦ InRange slot 8 q ∨ TableMem (some g) q) m st3.data := by
    refine ((hF21.trans hF12).trans hF23).mono ?_ ?_
    · rintro p ((h | h) | h)
      · unfold onceFrameAt at h
        rw [inRange_num (KeccakGkr.toNat_sub_of_le (by simp only [onceFrame]; omega)) (by simp only [onceFrame]; omega)] at h
        simp only [onceFrame] at h
        rw [hsc]; omega
      · have := hs p h; rw [hsc]; omega
      · exact h
    · rintro p ((h | h | h) | h)
      · exact .inr (.inl (hword p h))
      · exact .inl h
      · exact .inr (.inl (hT656T p h))
      · exact .inr (.inl (hword p h))
  have hfr : ∀ q, InRegions (g.blocks babyTable) q → σ.own q ∨ (m.dmem.get? q).isNone := by
    rintro q ⟨b, hb, hin⟩
    obtain ⟨-, -, hall⟩ := hhand b hb
    have := (hall _ hin).1
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
    exact this.elim .inl fun h ↦ h.elim (fun h ↦ .inr (isNone_of_kept hk21 h)) False.elim
  have hkT : ∀ p, ¬ σ.own p → (m.dmem.get? p).isSome → (st3.data.dmem.get? p).isSome := fun p ho hm ↦
    hk23 p (hpost.1.2 p (fun h ↦ h.elim ho id) (hk21 p hm))
  have hla' := hF.2.2.1
  obtain ⟨hg, hgi, hbl, hdj⟩ := hbuilt
  have hag : ∀ p, InRange T (giantOff + 8) p ∨ InRegions (g.blocks babyTable) p → st3.data.dmem.get? p = m2.dmem.get? p :=
    fun p hp ↦ hs23 p fun h ↦ by
      obtain ⟨h1, h2, -, h4⟩ := hoff23 p h
      exact hp.elim h4 fun hp ↦ (hfr p hp).elim h1 (not_isNone_of_isSome h2)
  refine ⟨σ', g, hdf3, IndexNewProof.rtPost_of_frame hsv3.1 hF (fun _ h ↦ .inl h) (fun p _ ho hm ↦ hkT p ho hm), hnoSlot,
    ⟨⟨hTnw, fun p ⟨r, hr, hin⟩ ↦ ?_, hTgot⟩, trivial, fun i hi ↦ hkT _ (hTown' _ (inRange_off0 hi)) (hTmap i hi), hw0,
      hg.of_agree fun p hp ↦ hag p (hp.imp (fun h ↦ ?_) id),
      WordAt.of_agreeIn (b := T) (N := giantOff + 8) hgi (Nat.le_refl _) fun p hp ↦ hag p (.inl hp),
      fun b hb ↦ ⟨fun i hi ↦ hk23 _ ((hbl b hb).2.1 i hi), (hbl b hb).2.2, hla'.1 b (hbl b hb).1⟩, hdj.1, hdj.2⟩,
    hfr, hswap, fun b hb ↦ ?_, hhk3⟩
  · rw [List.mem_singleton] at hr; subst hr
    by_cases h656 : InRange T (giantOff + 8) p
    · exact hnoT p (InRegions.of_mem (List.mem_singleton_self _) h656)
    · exact hown2 p (hTown' p hin) (hTmap' p hin) (fun hs ↦ by rw [hslR] at hs; have := hTZ p hin; omega) h656
  · exact Nat.lt_of_lt_of_le (show (p - T).toNat < gpowBytes from h) (by decide)
  · obtain ⟨hmap, hnw, hall⟩ := hhand b hb
    refine ⟨fun i hi ↦ hk23 _ (hmap i hi), hnw, fun i hi ↦ ⟨?_, (hall i hi).2.1, fun hs ↦ ?_⟩⟩
    · exact (hfr _ ⟨b, hb, inRange_off0 hi⟩).elim .inl fun h ↦ .inr (.inl h)
    · exact (hfr _ ⟨b, hb, inRange_off0 hi⟩).elim (hrt.2.2.2.1 _ hs) (not_isNone_of_isSome (stackOk_mapped hrt.1 hs))

/-- **The moves at `TABLE`'s `Once` word in the program's own run**, from `Once::call`'s contract. -/
theorem table_run_seq (hC : (seqCfg rt).Ok) (honce : OnceCallSpec rt (S + closureFrame)) : TableRun (seqCfg rt) seqView S where
  new_sub _ _ h := h
  unseen_keep hag h := ⟨mapped_of_agree h.1 fun q hq ↦ hag q (.inl hq), WordAt.of_agreeIn h.2 (by decide) fun q hq ↦ hag q (.inl hq)⟩
  seen_keep _ _ := trivial
  rd _ _ _ := trivial
  load hk hpc _ htab h3 _ := seq_load hC hk hpc htab fun st' hw hd ↦ h3 st' 3 (.inl rfl) hw hd
  call hcl _ _ H _ := seq_call honce (hcl (seqCfg rt) (.seq hC) rfl) H

/-- **`OnceLock::initialize` meets `TableInitSpec`** in the program's own run, from `Once::call`'s contract and the closure's
runs. -/
theorem table_init_spec {k : Nat} (hC : (seqCfg rt).Ok) (hp : Placed code k) (honce : OnceCallSpec rt (S + closureFrame))
    (hcl : ∀ C' : RunCfg, C'.OkW → C'.rt.budget = rt.budget → ClosureIn C' S) : TableInitSpec rt (onceStack S) := by
  rintro σ tb m ⟨hrt, hdf, h16, hcs, htab, hoff, hvt, hvoff, hct⟩
  refine (table_init_run hC hp (table_run_seq hC honce) hcl σ tb m ⟨hrt, hdf, h16, hcs, .of_seq htab hrt.2.2.1, hoff, hvt,
    hvoff, hct, fun _ _ _ ↦ trivial⟩ fun _ _ ↦ trivial).mono fun st h ↦ h.imp_left ?_
  rintro ⟨h1, h2, h3, σ', h, hpost, O⟩
  have hgot : seqView.got tb h = tableNew tb (some h) := by cases tb <;> rfl
  have hsw := O.swap; have hha := O.handed
  rw [hgot] at hsw hha
  refine ⟨h1, h2, h3, σ', h, hpost, O.tab.to_seq fun b hb ↦ (hsw b).2 ?_, O.step, hsw, hha, O.hole⟩
  cases tb with
  | none => exact .inr hb
  | some g =>
    cases O.step rfl
    exact .inl ⟨(htab.2.2.2.2.2.2.2.1 b hb).1, List.not_mem_nil⟩

end

#guard_axioms ProverX64V3Clmul.Hints.Init.table_init_spec

end ProverX64V3Clmul.Hints.Init
