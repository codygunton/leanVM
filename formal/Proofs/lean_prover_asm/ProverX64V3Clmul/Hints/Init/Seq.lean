module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Hints.Init.Out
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
open ProverX64V3Clmul.Runtime (AllocAbort)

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
theorem _root_.ProverX64V3Clmul.Hints.TabAt.to_seq [Kraken.Labels] {V : TableView} {σ : RtState} {d : DataMem} {h : GPowHdr} (H : TabAt V σ d (some h))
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

/-- **`Once::call` with `TABLE`'s closure**, the word `3`. -/
private theorem seq_call (honce : OnceCallSpec rt (S + closureFrame)) (hcl : ClosureIn (seqCfg rt) S) {σ : RtState}
    {m : MachineData} (H : OnceSite (seqCfg rt) seqView S σ m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ∃ σ' h, OnceOut (seqCfg rt) seqView S σ σ' h m st.data) ∨ AllocAbort st) ⟨m, Kraken.label! onceCallLabel⟩ := by
  have hrt : RtPre rt (onceStack S) σ m := H.rt
  have hcs := H.consts
  have hct := H.off
  obtain ⟨⟨hTnw, hTown, hTgot⟩, hTmap, hw3⟩ := H.tab
  set A := S + closureFrame with hA
  have hN : onceStack S = A + 112 := rfl
  set N := onceStack S with hNdef
  obtain ⟨r0, t, hr0, ht, hTnw', hT, htop, hTap, hZ, hconst⟩ := H.geo
  set T := addrOf tableLabel with hTdef
  have hstkN : (rspOf m - BitVec.ofNat 64 N).toNat = r0 - N := by rw [← hr0]; exact KeccakGkr.toNat_sub_of_le (by rw [hr0]; exact hT)
  have hsr : ∀ p, scratchRet m N p ↔ r0 - N ≤ p.toNat ∧ p.toNat < r0 + 8 := fun p ↦ by
    rw [scratchRet_iff (by omega) (by omega), hr0]
  have hsc : ∀ p, scratch m N p ↔ r0 - N ≤ p.toNat ∧ p.toNat < r0 := fun p ↦ by rw [scratch_iff (by omega), hr0]
  have hf56 : ∀ p, InRange (rspOf m) 56 p ↔ r0 ≤ p.toNat ∧ p.toNat < r0 + 56 := fun p ↦ inRange_num hr0 htop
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
  have e24 : (rspOf m + BitVec.ofNat 64 24).toNat = r0 + 24 := by rw [toNat_add_of_lt (by omega), hr0]
  set slot := rspOf m + 32#64 with hslotdef
  have e32 : slot.toNat = r0 + 32 := by
    show (rspOf m + BitVec.ofNat 64 32).toNat = _
    rw [toNat_add_of_lt (by omega), hr0]
  have hslR : ∀ p, InRange slot 8 p ↔ r0 + 32 ≤ p.toNat ∧ p.toNat < r0 + 32 + 8 := fun p ↦ inRange_num e32 (by omega)
  -- The closure's precondition at its entry `m1`, from `Once::call`'s callback.
  have hpre1 : ∀ m1, OnceCallback rt A σ m m1 → TableClosurePre rt S σ slot m1 := by
    rintro m1 ⟨⟨j, hj, hrsp1⟩, h16', hrdi1, hdf1', hk21, hs21, hrt1⟩
    exact H.closure_pre hj hrsp1 h16' hrdi1 hdf1' (fun i hi ↦ hk21 _ (hTmap i hi)) (fun p h1 h2 ↦ hs21 p fun h ↦
      h.elim h1 fun h ↦ h2 (hword p (by rwa [H.rdi] at h))) hrt1 fun _ ↦ H.byte
  have hs1 := fun m1 j ↦ H.closure_scratch (m1 := m1) (j := j) hr0
  -- The closure's return, as `Once::call` needs it.
  have hret1 : ∀ m1 m2, OnceCallback rt A σ m m1 → TableClosurePost rt S σ slot m1 m2 → OnceReturn σ m m1 m2 := by
    rintro m1 m2 ⟨⟨j, hj, hrsp1⟩, -, -, -, hk21, -, -⟩ ⟨hdfm2, σ', g, hpost, -, -, -, -, -, -, hhk⟩
    refine ⟨⟨hpost.1.1, fun p hp hm ↦ hpost.1.2 p (fun h ↦ h.elim hp id) hm⟩, hdfm2, fun p hp ↦ ?_, hhk⟩
    exact H.closure_frame hj hrsp1 (fun _ ↦ H.byte) (fun p h ↦ hk21 p (h.elim (fun h ↦ (hZ p (by omega) (by omega)).2) (hTmap' p))) hpost p
      (by rwa [H.rdi] at hp)
  have hcb : ∀ m', m' = m → SpecOrStopIn AllocAbort (Kraken.label! tableClosureLabel) (OnceCallback rt A σ m')
      (fun m1 m2 ↦ OnceReturn σ m' m1 m2 ∧ TableClosurePost rt S σ slot m1 m2) := by
    rintro _ rfl m1 hcb1
    refine (hcl hct.linked σ slot m1 ⟨hpre1 m1 hcb1, fun _ _ _ ↦ ⟨trivial, trivial⟩, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩
      fun _ _ ↦ trivial).mono fun st h ↦ ?_
    exact h.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, hret1 m1 st.data hcb1 h3, h3⟩) fun h ↦
      ⟨ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h.1, h⟩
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
  refine Eventually.mono (honce AllocAbort σ (Kraken.label! tableClosureLabel) (fun m' ↦ m' = m)
    (fun _ m1 m2 ↦ TableClosurePost rt S σ slot m1 m2) hcb m ⟨rfl, hpreO⟩) fun st3 h3 ↦ ?_
  rcases h3 with ⟨hpc3, hrsp3, hsv3, hdf3, hpost3, -, hhk3⟩ | hstop
  swap
  · exact .inr hstop.2
  refine .inl ⟨hpc3, hrsp3, ?_⟩
  obtain ⟨m1, m2, ⟨⟨j, hj, hrsp1⟩, -, -, -, hk21, hs21, hrt1⟩, -, ⟨-, σ', g, hpost, -, hbuilt, hnoSlot, hnoT, hswap, hhand, -⟩,
    hk23, hw0, hs23⟩ := hpost3 (by rw [H.rdi]; exact hw3)
  rw [H.rdi] at hw0 hs23
  refine ⟨σ', g, H.out hTmap hj hrsp1 hk21 (hs21.mono fun p h ↦ h.imp_right fun h ↦ hword p (by rwa [H.rdi] at h)) ⟨hrt1.2.1, hrt1.2.2.1, hrt1.2.2.2.2.1⟩ hpost hbuilt hnoSlot hnoT
    hswap hhand (fun _ h ↦ h) hsv3.1 hdf3 hk23 hw0 hs23 hhk3 trivial⟩

/-- **The moves at `TABLE`'s `Once` word in the program's own run**, from `Once::call`'s contract. -/
theorem table_run_seq (hC : (seqCfg rt).Ok) (honce : OnceCallSpec rt (S + closureFrame)) : TableRun (seqCfg rt) seqView S where
  new_sub _ _ h := h
  unseen_keep hag h := ⟨mapped_of_agree h.1 fun q hq ↦ hag q (.inl hq), WordAt.of_agreeIn h.2 (by decide) fun q hq ↦ hag q (.inl hq)⟩
  seen_keep _ _ := trivial
  rd _ _ _ _ := trivial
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
