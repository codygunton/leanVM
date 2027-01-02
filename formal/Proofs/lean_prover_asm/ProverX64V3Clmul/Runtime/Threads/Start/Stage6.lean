import ProverX64V3Clmul.Runtime.Threads.Start.Stage5

/-!
# The start's seventh stage: `DTORS`' key to `pthread_setspecific` (threads, a thread's start)

`adv_at87`: after `DTORS`' load (87, `StartAt.at87`, stage `6`, RDI the key, which the view held at that moment),
`key2_run` goes to `lazy_init`'s call (90, `StartAt.at90`, stage `7`) when the key is `0`. Otherwise it goes to
`pthread_setspecific`'s call (29), and the thread calls it and returns to 30 (`StartAt.at30`, stage `8`), or it
runs at `M`. The call asks that the key is live in the library's state where it starts. `StageLib`'s `DtorsKey` gives
that at the moment of the load, the key being nonzero; the thread's steps to the call keep it (`OwnOn`), and the
others keep it while the thread waits there (`DtorsOthers`). So the call is taken with the library's states of `Lg`
in which the key is live (`call_upto_w`'s `Lw`); by its contract it keeps the live blocks and keys (`startKeep`), so
`StageLib` on. The call instruction is a step on the frame that reads the GOT slot
(`got_callOk`). The library's step is `pthread_setspecific`'s contract (`lib_at` with `start_cut` and
`startIn_setspecific`, and `start_atom`). After the call the facts are stated on the view the call returned to
(`SPos.toView`):

- the kept bytes off the stack and off the `errno` word are on the view as at the call (`call_upto`);
- the thread's stack is as the contract returns it (`LibBack`);
- `DTORS` and the count are mapped (`call_upto`'s mapping clause; the count by `count_keep`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Runtime.LibcWitness (inRange_ofNat eq_add_of_inRange)

/-- Two regions are `Apart` when no byte of the second is in the first. -/
theorem apart_of_not {a b : BitVec 64} {n m : Nat} (h0 : 0 < m) (hn0 : 0 < n)
    (h : ∀ j < m, ¬ InRange a n (b + BitVec.ofNat 64 j)) : Apart a n b m := by
  unfold Apart
  refine Classical.byContradiction fun hc ↦ ?_
  rcases Nat.lt_or_ge b.toNat a.toNat with hab | hab
  rotate_left
  · refine h 0 h0 ?_
    unfold InRange
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def]; omega)]
    omega
  · have hs : (a - b).toNat = a.toNat - b.toNat := BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
    refine h (a - b).toNat (by omega) ?_
    rw [add_toNat_sub]
    unfold InRange
    simp [hn0]

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

/-- **A position of the start, rebased onto its view**: the thread stands where the state with the view's memory
stands (`R` reflexive). -/
theorem SPos.toView {r : Run (arch lib Call Spawn)} {i n : Nat} {tb : BitVec 64} {Rd : BitVec 64 → Prop}
    (hR : ∀ d, R d d) {s : MachineState} {m : Nat} (h : SPos r i n tb F Rd R s m) :
    SPos r i n tb F Rd R (view s ((r.s m).view (arch lib Call Spawn) i)) m := by
  obtain ⟨⟨⟨hn, hq, t, ht, htb, hr, hat⟩, hfr, ha⟩, hrd⟩ := h
  exact ⟨⟨⟨hn, hq, t, ht, htb, hr, hat.1, hR _⟩, hfr, ha⟩, hrd⟩

/-- **Stage `6` advances**: after `DTORS`' load, to `lazy_init`'s call (90, stage `7`) when the key is `0`, else
through `pthread_setspecific` back to 30 (stage `8`), or the start runs at `M`, carrying `StageLib`. -/
theorem adv_at87 (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : TextOk lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat} {M : Nat}
    {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop}
    (hL : StartLibs lib Call Spawn rt L.errnoOff B K Lg)
    (hy : StartHyp Call Lg R tp (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWrO L i tb box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp) (htls : StartTlsIn L i tb)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hwa : StartWordsApart L i tb box tp dp p wp np nl num) (htbL : tb = (L.tb i))
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M) (hI : InvOk lib sp Inv)
    (hcnt : CountOn r i F tp o n M) (hnr : StartNoRead r i F L box n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    (hstko : ∀ g q, StkOf L i q → ¬ Call.own g q)
    (hEo : ∀ g q, InRange ((L.tb i) + L.errnoOff) 4 q → ¬ Call.own g q) (hIB : ∀ s, Inv s → BoxLive sp s)
    (hdo : DtorsOthers r i F K n M) (hbo : BoxOthers r i F sp box B n M) :
    AdvanceL r i n tb F (StartRd L i box tp dp p wp np nl num) (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o
      K B M 6 := by
  subst htbL
  intro s m hmM hp hs hL0
  cases hs with
  | @at87 _ _ k hpl common pc rsp rbp rbx r14 r15 df boxW hooks record key count =>
  obtain ⟨hfr, hmf, hnwf⟩ := tFrame common.stack
  have hnw := common.stack.noWrap
  unfold NoWrap at hnw
  have hoffF : ∀ q, KO L i box tp dp p wp np nl num q → ¬ InRange (sp - 80#64) 88 q := fun q hq hf ↦
    hap q hq.2 (hfr q hf)
  have hh0 : (spawnHooksDtpoffLabel, 9) ∈ startTlsWords :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  -- 87: to 29 with a key, to 90 without
  have hIl : ∀ s, TsBox s.pc → Inv s ∧ ¬ lib s.pc := fun s h ↦ ⟨hI.code s h, h.not_lib hlib⟩
  have hu : ThreadStart.TAt k (sp - 80#64) 87 s := ⟨pc, rsp, rbp, hmf⟩
  rcases fr_upto_st hsys hsp hlib hy hG.prog hcnt hown hFW hstk hap hfr (fun _ h ↦ h.code) hIl
      (eventually_keepOk (ThreadStart.key2_run hpl hnwf hu)) hp hmM count with
    hrun | ⟨m1, s1, hm1, hm1M, ⟨hend1, hout1⟩, hp1, hc1, hd1, hst1, hdk1⟩
  · exact .inl hrun
  have hown1 : OwnOn r i K B box n m m1 := ownOn_pure hsys hsp hst1 hdk1
  have hL1 := StageLib.span (j' := 7) (fun s h ↦ hIB s h.1) hdo hbo (by decide) hp.1.1.1 hm1 hm1M hp1.1.1.2.1 hown1
    hst1 hL0
  obtain ⟨j1, hT1⟩ : ∃ j, ThreadStart.TAt k (sp - 80#64) j s1 := hend1.elim (fun h ↦ ⟨_, h.1⟩) (fun h ↦ ⟨_, h.1⟩)
  -- the facts at `s1`: the frame's walk changed nothing off the frame
  have hoff1 : ∀ q, KO L i box tp dp p wp np nl num q → s1.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦
    hout1 q (hoffF q hq)
  have hmap1 : Mapped s1.data.dmem (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8) := fun j hj ↦ by
    by_cases hf : InRange (sp - 80#64) 88 (sp - BitVec.ofNat 64 (startDepth rt) + BitVec.ofNat 64 j)
    · obtain ⟨he, hlt⟩ := eq_add_of_inRange hf
      rw [he]; exact hT1.mapped _ hlt
    · rw [hout1 _ hf]; exact common.stack.mapped j hj
  have hcnt1 : Mapped s1.data.dmem tp 8 := mp_tr common.handle.cnt (by decide) fun q hq ↦
    hout1 q fun hf ↦ hap q (off_tp (in_wide hq (by decide))) (hfr q hf)
  have hD1 : Mapped s1.data.dmem (addrOf dtorsKeyLabel) 8 := mp_tr common.dtors (by decide) fun q hq ↦
    hout1 q fun hf ↦ hap q (off_dtors hq) (hfr q hf)
  have hcommon1 := common_tr hoff1 common htls hmap1 hcnt1 hD1
  have hooks1 : HooksTls s1.data.dmem (L.tb i) :=
    ⟨wa_tr hooks.1 (by decide) fun q hq ↦ hoff1 q (ko_tls (htls _ hh0 q (in_wide hq (by decide)))),
      wa_tr hooks.2 (by decide) fun q hq ↦
        hoff1 q (ko_tls (htls _ hh0 q (in_sub (o := 8) hq (by decide) (by decide))))⟩
  rcases hend1 with ⟨hT29, hne, hsv1, hrdi1, -, hdf1⟩ | ⟨hT90, -, hsv1, hdf1⟩
  rotate_left
  · -- no key: `lazy_init`'s call
    exact .inr (.inr ⟨7, s1, m1, by decide, hm1, hm1M, hp1, StartAt.at90 hpl hcommon1 hT90.pc hT90.rsp hT90.rbp
      (hsv1.1.trans rbx) (hsv1.2.2.2.1.trans r14) (hsv1.2.2.2.2.trans r15) (hdf1.trans df) (box_tr hoff1 boxW)
      hooks1 (record_tr hoff1 record) hc1, hL1⟩)
  -- a key: it is live from the load on
  have hv0 : (reg s.data .rdi).toNat ≠ 0 := fun h ↦ hne (BitVec.eq_of_toNat_eq (by simpa using h))
  -- `DTORS` is set on the view from the load on
  have hd1' := hd1 fun h0 ↦ hv0 (key.2.symm.trans h0.2)
  have hkey : keyOf s1.data = (reg s.data .rdi).toNat % 2 ^ 32 := by
    unfold keyOf; rw [hrdi1, BitVec.toNat_setWidth]
  -- the key is live at the load (`StageLib`), and stays so while the thread's steps and the others keep it
  have hlv : ∀ k', m ≤ k' → k' ≤ M → Lift.Quiet r i F n k' → OwnOn r i K B box n m k' →
      K (r.s k').lib (keyOf s1.data) := fun k' hk hkM hq hown ↦ by
    have h := dtorsKey_span hdo hp.1.1.1 hkM hq hown (hL0.1 (by decide)) (k' - m) (by omega)
    rw [show m + (k' - m) = k' by omega] at h
    rw [hkey]
    exact (h.1 _ hv0 (h.2 _ hv0 key)).1
  -- 29: the call instruction, a step on the frame reading the GOT slot
  have hlm : "pthread_setspecific" ∈ startLabels := by simp [startLabels]
  have hls : "pthread_setspecific" ∈ threadSyms := by simp [threadSyms]
  have hslot := hcommon1.image.1 _ hls
  have hgn := hcommon1.gotNoWrap _ (List.mem_append_left _ hls)
  have hgK : ∀ q, InRange (gotAddr "pthread_setspecific") 8 q → KO L i box tp dp p wp np nl num q := fun q hq ↦
    ko_img (.inl ⟨_, hls, hq⟩)
  have hapG : Apart (sp - 80#64) 88 (gotAddr "pthread_setspecific") 8 :=
    apart_of_not (by decide) (by decide) fun j hj ↦ hoffF _ (hgK _ (inRange_ofNat hj (by decide)))
  have hwc := got_callOk (Ok := TsBox) hpl tsSpec29 callLeaf_sites.2.1 (Nat.le_refl _) hT29.pc hT29.rsp
    hT29.mapped hnwf hslot hslot.1 hgn hapG (ThreadStart.tsOk hpl)
  have hKf : ∀ q, InRange (sp - 80#64) 88 q → StartKeptB L i box tp dp p wp np nl num q := fun q hq ↦
    .inl (hstk q (hfr q hq))
  rcases spos_keep hsys hsp r i n hy.trans hG.prog (F₂ := fun q ↦ F q ∨ ¬ InRange (sp - 80#64) 88 q)
      (fun _ h ↦ .inl h) hy.keep (fun g hg q hq ↦ hy.not_own hg hq) (W := fun _ ↦ False)
      (Lift.eventually_rel (fun _ _ h ↦ h.mono (fun _ h ↦ h) (fun _ h ↦ h)
          (fun q h ↦ .inl (h.elim (hKf q) fun h ↦ (hgK q h).1)) (fun _ h ↦ h))
        (eventually_stepP_ok (W' := fun _ ↦ False) (wl := allAddrs) (Ok := StartPlace lib) hlib hy
          (fun q hq ↦ hq.elim (fun h ↦ h.elim (hKf q) fun h ↦ (hgK q h).1) (hKf q))
          (fun q hq ↦ .inl (hstk q (hfr q hq)))
          (DtorsWhole.apart fun q hq hd ↦ hap q (off_dtors hd) (hfr q hq)) (fun q _ ↦ Site.mem_allAddrs q)
          (fun q hq hin ↦ hq.elim (fun hF ↦ hFW q (.inl (hstk q (hfr q hin))) hF) (· hin))
          (fun _ h ↦ .inr (.inl h.code)) hIl hwc))
      hp1 hm1M Lift.noReadOn_none with
    hrun | ⟨m2, s2, hm2, hm2M, hce, hp2, hq2, -, hst2⟩
  · exact .inl hrun
  have hown2 : OwnOn r i K B box n m1 m2 := ownOn_pure hsys hsp hst2
    (dkept_of hy hG.prog (fun q hq ↦ .inr fun hf ↦ hap q (off_dtors hq) (hfr q hf)) hp1.1.1.1 hm2M hq2 hst2)
  have hL2 := StageLib.span (j' := 8) (fun s h ↦ hIB s h.1) hdo hbo (by decide) hp1.1.1.1 hm2 hm2M hp2.1.1.2.1
    hown2 hst2 hL1
  have hc2 : WordAt ((r.s m2).view (arch lib Call Spawn) i) tp 8 (2 + o m2) := by
    have h := count_keep r i n hcnt (F₂ := fun q ↦ F q ∨ ¬ InRange (sp - 80#64) 88 q)
      (fun q hq ↦ .inr fun hf ↦ hap q (off_tp (in_wide hq (by decide))) (hfr q hf)) hown hp1.1.1.1 2 hc1 (m2 - m1)
      (by omega)
    rw [show m1 + (m2 - m1) = m2 by omega] at h
    exact h hp2.1.1.2.1 hq2
  have hd2 : ¬ WordAt ((r.s m2).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 := by
    have h := dtors_keep r i n hy hG.prog (F₂ := fun q ↦ F q ∨ ¬ InRange (sp - 80#64) 88 q)
      (fun q hq ↦ .inr fun hf ↦ hap q (off_dtors hq) (hfr q hf)) hp1.1.1.1 hd1' (m2 - m1) (by omega)
    rw [show m1 + (m2 - m1) = m2 by omega] at h
    exact h hp2.1.1.2.1 hq2 hst2
  -- the site
  have hsite : SiteOk L i rt (sp - 80#64) 88 8 s1 :=
    { o8 := Nat.le_refl _
      on := by decide
      noWrap := hnwf
      rsp := hT29.rsp
      frame := fun q hq ↦ hstk q (hfr q hq)
      budget := by
        rw [hT29.rsp]; unfold startDepth startFrames at hnw; bv_omega
      stk := fun q hq ↦ hstk q (callStk_reg common.stack hT29.rsp hq)
      stkMapped := fun q hq ↦ by
        obtain ⟨he, hlt⟩ := eq_add_of_inRange (callStk_reg common.stack hT29.rsp hq)
        rw [he]; exact hmap1 _ hlt
      align := by
        rw [hT29.rsp]; have := common.stack.align; unfold startDepth startFrames at hnw; bv_omega
      df := hdf1.trans df }
  -- the library's step: `pthread_setspecific`, from library states in which the key is live
  let Lg' : G → Prop := fun g ↦ Lg g ∧ K g (keyOf s1.data)
  have hyL : StartHyp Call Lg' R tp (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num) :=
    hy.mono_lg fun _ h ↦ h.1
  have hl : lib (Kraken.label! "pthread_setspecific") := hL.startLib _ ⟨_, hlm, rfl⟩
  have hl2 : lib s2.pc := hce.1 ▸ hl
  let F₂ : BitVec 64 → Prop := fun q ↦
    F q ∨ (¬ callStk s1.data rt.budget q ∧ ¬ InRange ((L.tb i) + L.errnoOff) 4 q)
  let W : BitVec 64 → Prop := fun q ↦ StkOf L i q ∨ InRange box 24 q ∨ InRange ((L.tb i) + L.errnoOff) 4 q
  -- at `pthread_setspecific`'s entry, RSP `sp - 80`: a state of the guard
  have hinv2 : Inv s2 := hI.call s2 hl2 (by rw [hce.1]; exact hL.spec_ne_free) (by
    rw [hce.2.2.1, hT29.rsp]; unfold InRange; bv_omega)
  have hcall : ∀ g (s' : MachineState), Lg' g → s'.pc = Kraken.label! "pthread_setspecific" →
      (∀ q, Call.wr (L.tb i) g s' q → libWr rt (fun _ ↦ InRange ((L.tb i) + L.errnoOff) 4) s'.data q) ∧
      (∀ Q, LibCallAt rt Call "pthread_setspecific" noBytes (fun _ ↦ InRange ((L.tb i) + L.errnoOff) 4) noBytes
        (fun m ↦ K g (keyOf m)) (startKeep Call B K g) g s' Q → Call.call (L.tb i) g s' Q) ∧
      (Call.call (L.tb i) g s' (fun _ _ ↦ True) → ∃ g' st', st'.data.fsBase = s'.data.fsBase ∧ ∀ Q, Call.call (L.tb i) g s' Q → Q g' st') :=
    start_cut (Lg := Lg') hL.start hlm
      (fun _ _ _ h ↦ h.elim (fun h ↦ absurd h.1 hL.spec_ne.1) (fun h ↦ h.2))
      fun _ _ _ h ↦ startIn_setspecific h
  have hPre : ∀ g d, Lg' g → R s2.data.dmem d → K g (keyOf (view s2 d).data) := fun g d hg _ ↦ by
    rw [callEnd_key hce d]; exact hg.2
  have hS : Lift.StepAt lib Call Spawn (L.tb i) F₂ R Lg' s2 _ :=
    lib_at (Lg := Lg') (Rl := fun _ ↦ noBytes) (Wl := fun _ _ ↦ InRange ((L.tb i) + L.errnoOff) 4)
      (Rel := fun _ ↦ noBytes) (Pre := fun g m ↦ K g (keyOf m)) (Post := fun g ↦ startKeep Call B K g)
      (Wn := InRange ((L.tb i) + L.errnoOff) 4) hyL hl (hL.start_ne_sys hlm) hcall
      (fun _ _ _ _ _ hpc hsp' ↦ (hL.spawnOff _ _ _ _ _ _ hsp').1 ⟨_, hlm, hpc⟩)
      (fun g hg ↦ hL.ok g hg.1) hstko (fun _ _ _ h ↦ h) (fun _ _ _ _ h ↦ h.2)
      (fun q hq hc ↦ hq.elim (fun hF ↦ hFW q (.inl (hsite.stk q hc)) hF) (fun h ↦ h.1 hc)) hsite hce
      (fun g _ _ _ q hq ↦ hq.elim False.elim (hEo g q)) (fun _ _ _ _ _ h ↦ h)
      (fun q hq he ↦ hq.elim (fun hF ↦ hFW q (.inr (.inr (.inr (.inr (.inr he))))) hF)
        fun h ↦ h.2 he) (fun g _ q hq ↦ hEo g q hq) hPre
  have hA : Lift.AtomAt lib Call (L.tb i) W (StartRd L i box tp dp p wp np nl num) R Lg s2 :=
    start_atom hL.start hlm hy hsite hce hl2 (fun _ _ _ h ↦ absurd h.1 hL.spec_ne.2)
      (fun _ _ _ h ↦ h.elim (fun h ↦ absurd h.1 hL.spec_ne.1) (fun h ↦ .inr (.inr h.2))) fun _ h ↦ .inl h
  have hF₂ : ∀ q, F q → F₂ q := fun _ h ↦ .inl h
  rcases call_upto_w (Lw := fun g ↦ K g (keyOf s1.data)) hsys hsp r i n hy.trans hF₂ hy.keep
      (fun g hg q hq ↦ hy.not_own hg hq) hS hA (place_lib hl2) hinv2
      (fun _ g hg d₁ d₂ d₃ ↦ hy.lib g d₁ d₂ d₃ hg)
      hp2 hm2M (hG.mono hp2.1.1.1 (Nat.le_refl _)) (hnr.mono hp2.1.1.1 (Nat.le_refl _))
      (fun k' hk hkM hno ↦ hlv k' (by omega) hkM (quiet_wait hp2.1.1.2.1 hno)
        ((hown1.trans hown2).trans (OwnOn.of_wait hno))) with
    hrun | ⟨m3, s3, hm3, hm3M, hback, hp3, hq3, hK3, hmp3, hst3, hno3, hIS3, hlp3⟩
  · exact .inl hrun
  -- the call kept the live blocks and keys (`startKeep`), and `DTORS`' bytes
  obtain ⟨-, hkept, -, -⟩ := hlp3 hl2 (fun g g' _ ↦ startKeep Call B K g g' s2.data s2.data)
    fun g d hg hlw hd ↦ libCall_at (Lg := Lg') (Rl := fun _ ↦ noBytes)
      (Wl := fun _ _ ↦ InRange ((L.tb i) + L.errnoOff) 4) (Rel := fun _ ↦ noBytes)
      (Pre := fun g m ↦ K g (keyOf m)) (Post := fun g ↦ startKeep Call B K g) hyL hcall (fun g hg ↦ hL.ok g hg.1)
      hstko hsite hce (fun g _ _ _ q hq ↦ hq.elim False.elim (hEo g q)) hPre KeptIn.b g d ⟨hg, hlw⟩ hd
  have hdF₂ : ∀ q, InRange (addrOf dtorsKeyLabel) 8 q → F₂ q := fun q hq ↦
    .inr ⟨fun hc ↦ hap _ (off_dtors hq) (callStk_reg common.stack hT29.rsp hc), (dtors_apart hwa).2.1 _ hq⟩
  have hL3 := StageLib.span (j' := 8) hIB hdo hbo (Nat.le_refl _) hp2.1.1.1 (by omega) (by omega) hp3.1.1.2.1
    (ownOn_call (D := fun _ ↦ False) hm3 hno3
      (dkept_of hy hG hdF₂ hp2.1.1.1 (by omega) hq3 fun j h1 h2 ↦ hst3 j h1 (by omega)) hkept.1
      fun _ h ↦ h.elim) (fun k h1 h2 ↦ hst3 k h1 (by omega)) hL2
  -- back at 30: the facts on the view the call returned to
  refine .inr (.inr ⟨8, view s3 ((r.s (m3 + 1)).view (arch lib Call Spawn) i), m3 + 1, by decide, by omega, by omega,
    SPos.toView hy.refl hp3, ?_, hL3⟩)
  have hnm2 : n ≤ m2 := hp2.1.1.1
  have hq3n := hp3.1.1.2.1
  obtain ⟨⟨⟨-, -, -, -, -, -, -, hR2⟩, -, -⟩, -⟩ := hp2
  obtain ⟨⟨⟨-, -, -, -, -, -, -, hR3⟩, -, -⟩, -⟩ := hp3
  have hoffE : ∀ q, KO L i box tp dp p wp np nl num q → ¬ callStk s1.data rt.budget q := fun q hq hc ↦
    hap q hq.2 (callStk_reg common.stack hT29.rsp hc)
  have hoff3 : ∀ q, KO L i box tp dp p wp np nl num q → ¬ InRange ((L.tb i) + L.errnoOff) 4 q →
      ((r.s (m3 + 1)).view (arch lib Call Spawn) i).get? q = s.data.dmem.get? q := fun q hq he ↦ by
    rw [hK3 q hq.1 (.inr ⟨hoffE q hq, he⟩), hy.keep _ _ hR2 q hq.1, hce.2.2.2.2.2.1 q (hoffF q hq)]
    exact hoff1 q hq
  have hX := factsOff_errno hwa
  have hXt := (errno_pairs hwa).1
  have htm : ∀ w ∈ startTlsWords,
      Mapped ((r.s (m3 + 1)).view (arch lib Call Spawn) i) (blockOf (L.tb i) (addrOf w.1)) w.2 := fun w hw ↦
    mp_tr (common.tlsMap w hw).1 (by have := (common.tlsMap w hw).2; unfold NoWrap at this; omega)
      fun q hq ↦ hoff3 q (ko_tls (htls w hw q hq)) (hXt w hw q hq)
  have hmap3 : Mapped ((r.s (m3 + 1)).view (arch lib Call Spawn) i) (sp - BitVec.ofNat 64 (startDepth rt))
      (startDepth rt + 8) := fun j hj ↦ by
    have hq := inRange_ofNat (a := sp - BitVec.ofNat 64 (startDepth rt)) hj (by omega)
    rw [hy.keep _ _ hR3 _ (.inl (hstk _ hq))]
    exact hback.post.2.2.1 _ (hstk _ hq) (hmap1 j hj)
  have hc3 : WordAt ((r.s (m3 + 1)).view (arch lib Call Spawn) i) tp 8 (2 + o (m3 + 1)) := by
    have h := count_keep r i n hcnt (F₂ := F₂)
      (fun q hq ↦ .inr ⟨fun hc ↦ hap q (off_tp (in_wide hq (by decide))) (callStk_reg common.stack hT29.rsp hc),
        fun he ↦ (errno_pairs hwa).2.2 q he (in_wide hq (by decide))⟩) hown hnm2 2 hc2 (m3 + 1 - m2)
      (by omega)
    rw [show m2 + (m3 + 1 - m2) = m3 + 1 by omega] at h
    exact h hq3n hq3
  have hd3 : ¬ WordAt ((r.s (m3 + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 := by
    have h := dtors_keep r i n hy hG (F₂ := F₂)
      (fun q hq ↦ .inr ⟨fun hc ↦ hap _ (off_dtors hq) (callStk_reg common.stack hT29.rsp hc),
        (dtors_apart hwa).2.1 _ hq⟩) hnm2 hd2 (m3 + 1 - m2) (by omega)
    rw [show m2 + (m3 + 1 - m2) = m3 + 1 by omega] at h
    exact h hq3n hq3 fun j h1 h2 ↦ hst3 j h1 (by omega)
  have hD3 : Mapped ((r.s (m3 + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 := fun j hj ↦ by
    have hq := inRange_ofNat (a := addrOf dtorsKeyLabel) hj (by decide)
    refine hmp3 _ (fun d d' hd h ↦ hy.mapped d d' hd _ (.inl hq) h)
      (fun g hg ↦ hy.not_own_mapped hg (.inl hq))
      (.inr ⟨fun hc ↦ hap _ (off_dtors hq) (callStk_reg common.stack hT29.rsp hc),
        (dtors_apart hwa).2.1 _ hq⟩) ?_
    refine hy.mapped _ _ hR2 _ (.inl hq) ?_
    rw [hce.2.2.2.2.2.1 _ fun hf ↦ hap _ (off_dtors hq) (hfr _ hf)]
    exact hD1 j hj
  obtain ⟨hsv3, hdf3, -⟩ := hback.post
  have hreg : ∀ g, calleeSaved g = true → reg (view s3 ((r.s (m3 + 1)).view (arch lib Call Spawn) i)).data g =
      reg s1.data g := hsv3
  exact StartAt.at30 hpl (common_trX hX hoff3 common htm hmap3 hc3.1 hD3) hback.pc
    (hback.rsp.trans hT29.rsp) ((hreg .rbp rfl).trans hT29.rbp) ((hreg .rbx rfl).trans (hsv1.1.trans rbx))
    ((hreg .r14 rfl).trans (hsv1.2.2.2.1.trans r14)) ((hreg .r15 rfl).trans (hsv1.2.2.2.2.trans r15)) hdf3
    (box_trX hX hoff3 (errno_box hwa) boxW)
    ⟨wa_tr hooks.1 (by decide) fun q hq ↦ hoff3 q (ko_tls (htls _ hh0 q (in_wide hq (by decide))))
        (hXt _ hh0 q (in_wide hq (by decide))),
      wa_tr hooks.2 (by decide) fun q hq ↦
        hoff3 q (ko_tls (htls _ hh0 q (in_sub (o := 8) hq (by decide) (by decide))))
          (hXt _ hh0 q (in_sub (o := 8) hq (by decide) (by decide)))⟩
    (record_trX hX hoff3 record) hc3 hd3

end

end ProverAsm.Threads.Start
