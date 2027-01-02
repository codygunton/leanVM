import ProverX64V3Clmul.Runtime.Threads.Start.Stage5

/-!
# The start's seventh stage: `DTORS`' key to `pthread_setspecific` (threads, a thread's start)

`adv_at87`: after `DTORS`' load (87, `StartAt.at87`, stage `6`, RDI the key, which the view held at that moment),
`key2_run` goes to `lazy_init`'s call (90, `StartAt.at90`, stage `7`) when the key is `0`. Otherwise it goes to
`pthread_setspecific`'s call (29), and the thread calls it and returns to 30 (`StartAt.at30`, stage `8`), or it
runs at `M`. The call asks that the key is live in the library's state. `DtorsLive` gives that from the moment of the
load on, the key being nonzero. So the call is taken with the library's states of `Lg` in which the key is live
(`StartHyp.mono_lg`, `call_upto`'s `hgm`). The call instruction is a step on the frame that reads the GOT slot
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
through `pthread_setspecific` back to 30 (stage `8`), or the start runs at `M`. -/
theorem adv_at87 (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : LibOffProg lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat} {M : Nat}
    {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop}
    (hL : StartLibs lib Call Spawn rt L.errnoOff B K Lg)
    (hy : StartHyp Call Lg R tp (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWr L i box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp) (htls : StartTlsIn L i tb)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hwa : StartWordsApart L i tb box tp dp p wp np nl num) (htbL : tb = (L.tls i).1)
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M) (hI : InvOk lib sp Inv)
    (hcnt : CountOn r i F tp o n M) (hnr : StartNoRead r i F L box n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    (hstko : ∀ g q, StkOf L i q → ¬ Call.own g q)
    (hEo : ∀ g q, InRange ((L.tls i).1 + L.errnoOff) 4 q → ¬ Call.own g q)
    (hlive : DtorsLive r i K n M) :
    Advance r i n tb F (StartRd L i box tp dp p wp np nl num) (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o
      M 6 := by
  subst htbL
  intro s m hmM hp hs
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
  have hu : ThreadStart.TAt k (sp - 80#64) 87 s := ⟨pc, rsp, rbp, hmf⟩
  rcases fr_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfr (fun _ h ↦ h.code) hI.code
      (eventually_keepOk (ThreadStart.key2_run hpl hnwf hu)) hp hmM count with
    hrun | ⟨m1, s1, hm1, hm1M, ⟨hend1, hout1⟩, hp1, hc1, hd1⟩
  · exact .inl hrun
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
  have hooks1 : HooksTls s1.data.dmem (L.tls i).1 :=
    ⟨wa_tr hooks.1 (by decide) fun q hq ↦ hoff1 q (ko_tls (htls _ hh0 q (in_wide hq (by decide)))),
      wa_tr hooks.2 (by decide) fun q hq ↦
        hoff1 q (ko_tls (htls _ hh0 q (in_sub (o := 8) hq (by decide) (by decide))))⟩
  rcases hend1 with ⟨hT29, hne, hsv1, hrdi1, -, hdf1⟩ | ⟨hT90, -, hsv1, hdf1⟩
  rotate_left
  · -- no key: `lazy_init`'s call
    exact .inr (.inr ⟨7, s1, m1, by decide, hm1, hm1M, hp1, StartAt.at90 hpl hcommon1 hT90.pc hT90.rsp hT90.rbp
      (hsv1.1.trans rbx) (hsv1.2.2.2.1.trans r14) (hsv1.2.2.2.2.trans r15) (hdf1.trans df) (box_tr hoff1 boxW)
      hooks1 (record_tr hoff1 record) hc1⟩)
  -- a key: it is live from the load on
  have hv0 : (reg s.data .rdi).toNat ≠ 0 := fun h ↦ hne (BitVec.eq_of_toNat_eq (by simpa using h))
  -- `DTORS` is set on the view from the load on
  have hd1' := hd1 fun h0 ↦ hv0 (key.2.symm.trans h0.2)
  have hkey : keyOf s1.data = (reg s.data .rdi).toNat % 2 ^ 32 := by
    unfold keyOf; rw [hrdi1, BitVec.toNat_setWidth]
  have hlv : ∀ k', m ≤ k' → k' ≤ M → K (r.s k').lib (keyOf s1.data) := fun k' hk hkM ↦ by
    rw [hkey]; exact hlive m hp.1.1.1 hmM _ hv0 key k' hk hkM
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
  rcases spos_keep hsys hsp r i n hy.trans hG (F₂ := fun q ↦ F q ∨ ¬ InRange (sp - 80#64) 88 q)
      (fun _ h ↦ .inl h) hy.keep (fun g hg q hq ↦ hy.not_own hg hq) (W := fun _ ↦ False)
      (Lift.eventually_rel (fun _ _ h ↦ h.mono (fun _ h ↦ h) (fun _ h ↦ h)
          (fun q h ↦ .inl (h.elim (hKf q) fun h ↦ (hgK q h).1)) (fun _ h ↦ h))
        (eventually_stepP_ok (W' := fun _ ↦ False) (wl := allAddrs) (Ok := StartPlace lib) hlib
          (fun _ h ↦ CodePc.prog h.code) hy
          (fun q hq ↦ hq.elim (fun h ↦ h.elim (hKf q) fun h ↦ (hgK q h).1) (hKf q))
          (fun q hq ↦ .inl (hstk q (hfr q hq)))
          (DtorsWhole.apart fun q hq hd ↦ hap q (off_dtors hd) (hfr q hq)) (fun q _ ↦ Site.mem_allAddrs q)
          (fun q hq hin ↦ hq.elim (fun hF ↦ hFW q (.inl (hstk q (hfr q hin))) hF) (· hin))
          (fun _ h ↦ .inr (.inl h.code)) hI.code hwc))
      hp1 hm1M Lift.noReadOn_none with
    hrun | ⟨m2, s2, hm2, hm2M, hce, hp2, hq2, -, hst2⟩
  · exact .inl hrun
  have hc2 : WordAt ((r.s m2).view (arch lib Call Spawn) i) tp 8 (2 + o m2) := by
    have h := count_keep r i n hcnt (F₂ := fun q ↦ F q ∨ ¬ InRange (sp - 80#64) 88 q)
      (fun q hq ↦ .inr fun hf ↦ hap q (off_tp (in_wide hq (by decide))) (hfr q hf)) hown hp1.1.1.1 2 hc1 (m2 - m1)
      (by omega)
    rw [show m1 + (m2 - m1) = m2 by omega] at h
    exact h hp2.1.1.2.1 hq2
  have hd2 : ¬ WordAt ((r.s m2).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 := by
    have h := dtors_keep r i n hy hG (F₂ := fun q ↦ F q ∨ ¬ InRange (sp - 80#64) 88 q)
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
    F q ∨ (¬ callStk s1.data rt.budget q ∧ ¬ InRange ((L.tls i).1 + L.errnoOff) 4 q)
  let W : BitVec 64 → Prop := fun q ↦ StkOf L i q ∨ InRange box 24 q ∨ InRange ((L.tls i).1 + L.errnoOff) 4 q
  -- at `pthread_setspecific`'s entry, RSP `sp - 80`: a state of the guard
  have hinv2 : Inv s2 := hI.call s2 hl2 (by rw [hce.1]; exact hL.spec_ne_free) (by
    rw [hce.2.2.1, hT29.rsp]; unfold InRange; bv_omega)
  have hstep : StepP lib Call Spawn (L.tls i).1 F₂ W (StartRd L i box tp dp p wp np nl num) R Lg'
      (StartPlace lib) Inv s2 _ :=
    ⟨⟨lib_at (Lg := Lg') (Rl := fun _ ↦ noBytes) (Wl := fun _ _ ↦ InRange ((L.tls i).1 + L.errnoOff) 4)
        (Rel := fun _ ↦ noBytes) (Pre := fun g m ↦ K g (keyOf m)) (Post := fun g ↦ startKeep Call B K g)
        (Wn := InRange ((L.tls i).1 + L.errnoOff) 4) hyL hl (hL.start_ne_sys hlm)
        (start_cut (Lg := Lg') hL.start hlm
          (fun _ _ _ h ↦ h.elim (fun h ↦ absurd h.1 hL.spec_ne.1) (fun h ↦ h.2))
          fun _ _ _ h ↦ startIn_setspecific h)
        (fun _ _ _ _ _ hpc hsp' ↦ (hL.spawnOff _ _ _ _ _ _ hsp').1 ⟨_, hlm, hpc⟩)
        (fun g hg ↦ hL.ok g hg.1) hstko (fun _ _ _ h ↦ h) (fun _ _ _ _ h ↦ h.2)
        (fun q hq hc ↦ hq.elim (fun hF ↦ hFW q (.inl (hsite.stk q hc)) hF) (fun h ↦ h.1 hc)) hsite hce
        (fun g _ _ _ q hq ↦ hq.elim False.elim (hEo g q)) (fun _ _ _ _ _ h ↦ h)
        (fun q hq he ↦ hq.elim (fun hF ↦ hFW q (.inr (.inr (.inr (.inr (.inr (.inr (.inr he))))))) hF)
          fun h ↦ h.2 he) (fun g _ q hq ↦ hEo g q hq)
        (fun g d hg _ ↦ by show K g (keyOf (view s2 d).data); rw [callEnd_key hce d]; exact hg.2),
      start_atom (Lg := Lg') hL.start hlm hyL hsite hce hl2 (fun _ _ _ h ↦ absurd h.1 hL.spec_ne.2)
        (fun _ _ _ h ↦ h.elim (fun h ↦ absurd h.1 hL.spec_ne.1) (fun h ↦ .inr (.inr h.2))) fun _ h ↦ .inl h⟩,
      place_lib hl2, hinv2⟩
  have hF₂ : ∀ q, F q → F₂ q := fun _ h ↦ .inl h
  rcases call_upto (Lg := Lg') hsys hsp r i n hy.trans hF₂ hy.keep (fun g hg q hq ↦ hy.not_own hg.1 hq) hstep
      (fun _ g hg d₁ d₂ d₃ ↦ hy.lib g d₁ d₂ d₃ hg.1)
      hp2 hm2M ((hG.mono hp2.1.1.1 (Nat.le_refl _)).and fun k' hk hkb ↦ hlv k' (by omega) hkb)
      (hnr.mono hp2.1.1.1 (Nat.le_refl _)) with
    hrun | ⟨m3, s3, hm3, hm3M, hback, hp3, hq3, hK3, hmp3, hst3⟩
  · exact .inl hrun
  -- back at 30: the facts on the view the call returned to
  refine .inr (.inr ⟨8, view s3 ((r.s (m3 + 1)).view (arch lib Call Spawn) i), m3 + 1, by decide, by omega, by omega,
    SPos.toView hy.refl hp3, ?_⟩)
  have hnm2 : n ≤ m2 := hp2.1.1.1
  have hq3n := hp3.1.1.2.1
  obtain ⟨⟨⟨-, -, -, -, -, -, -, hR2⟩, -, -⟩, -⟩ := hp2
  obtain ⟨⟨⟨-, -, -, -, -, -, -, hR3⟩, -, -⟩, -⟩ := hp3
  have hoffE : ∀ q, KO L i box tp dp p wp np nl num q → ¬ callStk s1.data rt.budget q := fun q hq hc ↦
    hap q hq.2 (callStk_reg common.stack hT29.rsp hc)
  have hoff3 : ∀ q, KO L i box tp dp p wp np nl num q → ¬ InRange ((L.tls i).1 + L.errnoOff) 4 q →
      ((r.s (m3 + 1)).view (arch lib Call Spawn) i).get? q = s.data.dmem.get? q := fun q hq he ↦ by
    rw [hK3 q hq.1 (.inr ⟨hoffE q hq, he⟩), hy.keep _ _ hR2 q hq.1, hce.2.2.2.2.2.1 q (hoffF q hq)]
    exact hoff1 q hq
  have hX := factsOff_errno hwa
  have hXt := (errno_pairs hwa).1
  have htm : ∀ w ∈ startTlsWords,
      Mapped ((r.s (m3 + 1)).view (arch lib Call Spawn) i) (blockOf (L.tls i).1 (addrOf w.1)) w.2 := fun w hw ↦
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
      (fun g hg ↦ hy.not_own_mapped hg.1 (.inl hq))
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
