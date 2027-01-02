import ProverX64V3Clmul.Runtime.Threads.Start.Stage9

/-!
# The start's thirteenth and fourteenth stages: naming the thread (threads, a thread's start)

`adv_at53`: at `pthread_self`'s call (53, `StartAt.at53`, stage `12`) the thread calls it (`tcall_upto`; its contract
keeps the caller's bytes and its result is not used) and `setn_run` brings it to `pthread_setname_np`'s call (56,
`StartAt.at56`, stage `13`), RSI the name's copy at `sp - 72`, whose last byte is `0`. `adv_at56`: it calls
`pthread_setname_np`, whose contract asks for a `NUL` within the 16 bytes at RSI (the copy's last byte, on the
thread's stack, which the rely keeps), and `named_run` brings it to the box's load (58, `StartAt.at58`, stage `14`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Runtime.LibcWitness (inRange_ofNat eq_add_of_inRange)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

omit [Host] in
/-- The byte at `sp - 57` (the name's copy's last) is in the start's frame, above the call's stack at 53 and 56. -/
theorem nul_frame {rt : Runtime} {sp : BitVec 64} {d : DataMem} (hs : StartStack d rt sp) {u : MachineData}
    (hrsp : rspOf u = sp - 80#64 + 8#64) :
    InRange (sp - 80#64) 88 (sp - 80#64 + 23#64) ∧ ¬ callStk u rt.budget (sp - 80#64 + 23#64) := by
  have hnw := hs.noWrap
  unfold NoWrap startDepth startFrames at hnw
  refine ⟨inRange_ofNat (a := sp - 80#64) (show 23 < 88 by decide) (by decide), fun hc ↦ ?_⟩
  unfold callStk InRange at hc
  rw [hrsp] at hc
  bv_omega

/-- **Stage `12` advances**: `pthread_self`'s call (53) and `setn_run` to `pthread_setname_np`'s call (56, stage
`13`), or the start runs at `M`. -/
theorem adv_at53 (hsys : lib (Kraken.label! "syscall"))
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
    (hstko : ∀ g q, StkOf L i q → ¬ Call.own g q) (hIB : ∀ s, Inv s → BoxLive sp s)
    (hdo : DtorsOthers r i F K n M) (hbo : BoxOthers r i F sp box B n M) :
    AdvanceL r i n tb F (StartRd L i box tp dp p wp np nl num) (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o
      K B M 12 := by
  subst htbL
  intro s m hmM hp hs hL0
  cases hs with
  | @at53 _ _ k hpl common pc rsp rbp rbx r14 r15 df boxW hooks current record count dtors nul =>
  obtain ⟨hfr, hmf, hnwf⟩ := tFrame common.stack
  have hT : ThreadStart.TAt k (sp - 80#64) 53 s := ⟨pc, rsp, rbp, hmf⟩
  have hnd := hL.startApart.1
  have hlm : "pthread_self" ∈ startLabels := by simp [startLabels]
  have hls : "pthread_self" ∈ threadSyms := by simp [threadSyms]
  have hl : lib (Kraken.label! "pthread_self") := hL.startLib _ ⟨_, hlm, rfl⟩
  have hne : ∀ l ∈ ["pthread_key_create", "__cxa_thread_atexit_impl", "pthread_setspecific",
      "pthread_setname_np"], Kraken.label! "pthread_self" ≠ Kraken.label! l := by
    intro l hl' e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl | rfl | rfl <;> simp [startHeapAddrs, e] at hnd
  have hlf : Kraken.label! "pthread_self" ≠ Kraken.label! glibcAlloc.free := fun e ↦ by
    simp [startHeapAddrs, e] at hnd
  have hyL : StartHyp Call (fun g ↦ Lg g ∧ True) R tp (StartKeptB L i box tp dp p wp np nl num)
      (StartWr L i box tp wp num) := hy.mono_lg fun _ h ↦ h.1
  have hcut := start_cut (Lg := fun g ↦ Lg g ∧ True) (Post := startKeep Call B K) (Rl := fun _ ↦ noBytes)
    (Wl := fun _ ↦ noBytes) (Rel := fun _ ↦ noBytes) (Pre := fun _ _ ↦ True) (tb := L.tb i) hL.start hlm
    (fun _ _ _ h ↦ h.elim (fun h ↦ absurd h.1 (hne _ (by simp)))
      fun h ↦ h.1.elim (fun e ↦ absurd e (hne _ (by simp))) fun e ↦ absurd e (hne _ (by simp)))
    fun _ _ _ h ↦ startIn_self h
  rcases tcall_upto (Kx := fun _ ↦ True) (Wn := fun _ ↦ False) hsys hsp
      hlib hy hFW hstk hap hwa hG hI hcnt hnr hown hpl tsSelf53 callLeaf_sites.2.2.2.1 (by decide)
      (List.mem_append_left _ hls) hl hlf hT
      common.stack common.image common.rtGot common.gotNoWrap df common.dtors hp hmM count dtors
      (fun _ _ _ ↦ trivial) (fun _ h ↦ h.elim) (fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)
      (fun s2 hce hsite ↦
        have hl2 : lib s2.pc := hce.1 ▸ hl
        ⟨lib_at (Lg := fun g ↦ Lg g ∧ True) (Rl := fun _ ↦ noBytes) (Wl := fun _ ↦ noBytes)
            (Rel := fun _ ↦ noBytes) (Pre := fun _ _ ↦ True) (Post := fun g ↦ startKeep Call B K g)
            (Wn := fun _ ↦ False) hyL hl (hL.start_ne_sys hlm) hcut
            (fun _ _ _ _ _ hpc hsp' ↦ (hL.spawnOff _ _ _ _ _ _ hsp').1 ⟨_, hlm, hpc⟩)
            (fun g hg ↦ hL.ok g hg.1) hstko (fun _ _ _ h ↦ h) (fun _ _ _ _ h ↦ h.2)
            (fun q hq hc ↦ hq.elim (fun hF ↦ hFW q (.inl (hsite.stk q hc)) hF) (fun h ↦ h.1 hc)) hsite hce
            (fun _ _ _ _ _ hq ↦ hq.elim False.elim False.elim) (fun _ _ _ _ _ h ↦ h) (fun _ _ h ↦ h)
            (fun _ _ _ h ↦ h.elim) (fun _ _ _ _ ↦ trivial),
          start_atom (Lg := fun g ↦ Lg g ∧ True) hL.start hlm hyL hsite hce hl2
            (fun _ _ _ h ↦ absurd h.1 (hne _ (by simp)))
            (fun _ _ _ h ↦ h.elim (fun h ↦ absurd h.1 (hne _ (by simp))) (fun h ↦ .inr (.inr h.2)))
            fun _ h ↦ .inl h⟩) hIB hdo hbo
      (fun s2 hce hsite g d hg hd ↦ Call.mono _ _ _ _ _ (fun _ _ h ↦ h.1)
        (libCall_at hyL hcut (fun g hg ↦ hL.ok g hg.1) hstko hsite hce
          (fun _ _ _ _ _ hq ↦ hq.elim False.elim False.elim) (fun _ _ _ _ ↦ trivial) KeptIn.b g d hg hd))
      (Nat.le_refl 12) hL0 with
    hrun | ⟨m3, s3, hm3, hm3M, hback, hp3, hoff3, hstk3, hmap3, hc3, hd3, hD3, hL3⟩
  · exact .inl hrun
  -- back at 54, on the view: `setn_run` to 56
  have hfm3 := (tFrame (d := (r.s (m3 + 1)).view (arch lib Call Spawn) i)
    ⟨hmap3, common.stack.noWrap, common.stack.align⟩).2.1
  have hu54 : ThreadStart.TAt k (sp - 80#64) 54 (view s3 ((r.s (m3 + 1)).view (arch lib Call Spawn) i)) :=
    ⟨hback.pc, hback.rsp.trans hT.rsp, (hback.post.1 .rbp rfl).trans hT.rbp, hfm3⟩
  obtain ⟨common3, boxW3, hooks3, record3, current3⟩ := facts_call htls hwa hoff3 hmap3 hc3.1 hD3 common boxW
    hooks record current
  rcases fr_upto_st hsys hsp hlib hy hG.prog hcnt hown hFW hstk hap hfr (fun _ h ↦ h.code)
      (fun s h ↦ ⟨hI.code s h, h.not_lib hlib⟩)
      (eventually_keepOk (ThreadStart.setn_run hpl hnwf hu54)) hp3 hm3M hc3 with
    hrun | ⟨m4, s4, hm4, hm4M, ⟨⟨hT56, hsv4, -, hrsi4, hnul4, hdf4⟩, hso4⟩, hp4, hc4, hd4, hst4, hdk4⟩
  · exact .inl hrun
  have hL4 := StageLib.pure (j' := 13) hsys hsp hIB hdo hbo (by decide) hp3.1.1.1 hm4 hm4M hp4.1.1.2.1 hst4 hdk4 hL3
  obtain ⟨common4, boxW4, hooks4, record4, current4⟩ := facts_frame htls hwa hap hso4 hT56.mapped common3 boxW3
    hooks3 record3 current3
  obtain ⟨hnf, hnc⟩ := nul_frame common.stack rsp
  have hsv : ∀ g, calleeSaved g = true → reg s3.data g = reg s.data g := hback.post.1
  exact .inr (.inr ⟨13, s4, m4, by decide, by omega, hm4M, hp4, StartAt.at56 hpl common4 hT56.pc hT56.rsp
    hT56.rbp (hsv4.1.trans ((hsv .rbx rfl).trans rbx)) (hsv4.2.2.2.1.trans ((hsv .r14 rfl).trans r14))
    (hsv4.2.2.2.2.trans ((hsv .r15 rfl).trans r15)) hrsi4 (hdf4.trans hback.post.2.1) boxW4 hooks4 current4
    record4 hc4 (hd4 hd3)
    (hnul4.trans ((hstk3 _ (hstk _ (hfr _ hnf)) hnc fun h ↦ h).trans nul)), hL4⟩)

/-- **Stage `13` advances**: `pthread_setname_np`'s call (56), the name's copy at RSI ending within its 16 bytes, and
`named_run` to the box's load (58, stage `14`), or the start runs at `M`. -/
theorem adv_at56 (hsys : lib (Kraken.label! "syscall"))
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
    (hstko : ∀ g q, StkOf L i q → ¬ Call.own g q) (hIB : ∀ s, Inv s → BoxLive sp s)
    (hdo : DtorsOthers r i F K n M) (hbo : BoxOthers r i F sp box B n M) :
    AdvanceL r i n tb F (StartRd L i box tp dp p wp np nl num) (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o
      K B M 13 := by
  subst htbL
  intro s m hmM hp hs hL0
  cases hs with
  | @at56 _ _ k hpl common pc rsp rbp rbx r14 r15 rsi df boxW hooks current record count dtors nul =>
  obtain ⟨hfr, hmf, hnwf⟩ := tFrame common.stack
  have hT : ThreadStart.TAt k (sp - 80#64) 56 s := ⟨pc, rsp, rbp, hmf⟩
  have hnd := hL.startApart.1
  have hlm : "pthread_setname_np" ∈ startLabels := by simp [startLabels]
  have hls : "pthread_setname_np" ∈ threadSyms := by simp [threadSyms]
  have hl : lib (Kraken.label! "pthread_setname_np") := hL.startLib _ ⟨_, hlm, rfl⟩
  have hne : ∀ l ∈ ["pthread_key_create", "__cxa_thread_atexit_impl", "pthread_setspecific"],
      Kraken.label! "pthread_setname_np" ≠ Kraken.label! l := by
    intro l hl' e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl | rfl <;> simp [startHeapAddrs, e] at hnd
  have hlf : Kraken.label! "pthread_setname_np" ≠ Kraken.label! glibcAlloc.free := fun e ↦ by
    simp [startHeapAddrs, e] at hnd
  have hyL : StartHyp Call (fun g ↦ Lg g ∧ True) R tp (StartKeptB L i box tp dp p wp np nl num)
      (StartWr L i box tp wp num) := hy.mono_lg fun _ h ↦ h.1
  obtain ⟨hnf, hnc⟩ := nul_frame common.stack rsp
  -- the name's copy: 16 bytes in the frame
  have hname : ∀ q, InRange (sp - 80#64 + 8#64) 16 q → InRange (sp - 80#64) 88 q := fun q hq ↦
    in_sub (o := 8) hq (by decide) (by decide)
  have hnw16 : NoWrap (sp - 80#64 + 8#64) 16 := by unfold NoWrap; bv_omega
  have hcut := start_cut (Lg := fun g ↦ Lg g ∧ True) (Post := startKeep Call B K)
    (Rl := fun _ m ↦ InRange (reg m .rsi) 16) (Wl := fun _ ↦ noBytes) (Rel := fun _ ↦ noBytes)
    (Pre := fun _ m ↦ Mapped m.dmem (reg m .rsi) 16 ∧ NoWrap (reg m .rsi) 16 ∧
      ∃ i < 16, m.dmem.get? (reg m .rsi + BitVec.ofNat 64 i) = some 0) (tb := L.tb i) hL.start hlm
    (fun _ _ _ h ↦ h.elim (fun h ↦ absurd h.1 (hne _ (by simp)))
      fun h ↦ h.1.elim (fun e ↦ absurd e (hne _ (by simp))) fun e ↦ absurd e (hne _ (by simp)))
    fun _ _ _ h ↦ startIn_setname h
  have hRWo : ∀ s2, CallEnd k 56 (sp - 80#64) 88 8 (Kraken.label! "pthread_setname_np") s s2 →
      ∀ g d, (Lg g ∧ True) → R s2.data.dmem d →
        ∀ q, InRange (reg (view s2 d).data .rsi) 16 q ∨ noBytes (view s2 d).data q → ¬ Call.own g q :=
    fun s2 hce g d _ _ q hq ↦ by
      have hr : reg (view s2 d).data .rsi = sp - 80#64 + 8#64 := (hce.2.2.2.1 .rsi (by decide)).trans rsi
      exact hq.elim (fun h ↦ hstko g q (hstk q (hfr q (hname q (by rwa [hr] at h))))) False.elim
  have hPre : ∀ s2, CallEnd k 56 (sp - 80#64) 88 8 (Kraken.label! "pthread_setname_np") s s2 →
      ∀ g d, (Lg g ∧ True) → R s2.data.dmem d →
        Mapped (view s2 d).data.dmem (reg (view s2 d).data .rsi) 16 ∧ NoWrap (reg (view s2 d).data .rsi) 16 ∧
          ∃ i < 16, (view s2 d).data.dmem.get? (reg (view s2 d).data .rsi + BitVec.ofNat 64 i) = some 0 :=
    fun s2 hce _ d _ hd ↦ by
      have hrsi2 : reg (view s2 d).data .rsi = sp - 80#64 + 8#64 := (hce.2.2.2.1 .rsi (by decide)).trans rsi
      show Mapped d _ 16 ∧ NoWrap _ 16 ∧ ∃ i < 16, d.get? (_ + BitVec.ofNat 64 i) = some 0
      rw [hrsi2]
      refine ⟨fun x hx ↦ ?_, hnw16, 15, by decide, ?_⟩
      · have hq : InRange (sp - 80#64) 88 (sp - 80#64 + 8#64 + BitVec.ofNat 64 x) :=
          hname _ (inRange_ofNat hx (by decide))
        rw [hy.keep _ _ hd _ (.inl (hstk _ (hfr _ hq)))]
        obtain ⟨he, hlt⟩ := eq_add_of_inRange hq
        rw [he]; exact hce.2.2.2.2.2.2.2 _ hlt
      · rw [show sp - 80#64 + 8#64 + BitVec.ofNat 64 15 = sp - 80#64 + 23#64 by bv_omega,
          hy.keep _ _ hd _ (.inl (hstk _ (hfr _ hnf))), callEnd_get hce (Nat.le_refl _) hT.rsp ?_]
        · exact nul
        · rw [hT.rsp]; unfold InRange; bv_omega
  rcases tcall_upto (Kx := fun _ ↦ True) (Wn := fun _ ↦ False) hsys hsp
      hlib hy hFW hstk hap hwa hG hI hcnt hnr hown hpl tsName56 callLeaf_sites.2.2.2.2.1 (by decide)
      (List.mem_append_left _ hls) hl hlf hT
      common.stack common.image common.rtGot common.gotNoWrap df common.dtors hp hmM count dtors
      (fun _ _ _ ↦ trivial) (fun _ h ↦ h.elim) (fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)
      (fun s2 hce hsite ↦
        have hl2 : lib s2.pc := hce.1 ▸ hl
        have hrsi2 : ∀ d, reg (view s2 d).data .rsi = sp - 80#64 + 8#64 := fun _ ↦
          (hce.2.2.2.1 .rsi (by decide)).trans rsi
        ⟨lib_at (Lg := fun g ↦ Lg g ∧ True) (Rl := fun _ m ↦ InRange (reg m .rsi) 16) (Wl := fun _ ↦ noBytes)
            (Rel := fun _ ↦ noBytes)
            (Pre := fun _ m ↦ Mapped m.dmem (reg m .rsi) 16 ∧ NoWrap (reg m .rsi) 16 ∧
              ∃ i < 16, m.dmem.get? (reg m .rsi + BitVec.ofNat 64 i) = some 0)
            (Post := fun g ↦ startKeep Call B K g) (Wn := fun _ ↦ False) hyL hl (hL.start_ne_sys hlm) hcut
            (fun _ _ _ _ _ hpc hsp' ↦ (hL.spawnOff _ _ _ _ _ _ hsp').1 ⟨_, hlm, hpc⟩)
            (fun g hg ↦ hL.ok g hg.1) hstko (fun _ _ _ h ↦ h) (fun _ _ _ _ h ↦ h.2)
            (fun q hq hc ↦ hq.elim (fun hF ↦ hFW q (.inl (hsite.stk q hc)) hF) (fun h ↦ h.1 hc)) hsite hce
            (hRWo s2 hce) (fun _ _ _ _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ _ _ h ↦ h.elim) (hPre s2 hce),
          start_atom (Lg := fun g ↦ Lg g ∧ True) hL.start hlm hyL hsite hce hl2
            (fun d _ q hq ↦ .inl (hstk q (hfr q (hname q (by have h := hq.2; rwa [hrsi2] at h)))))
            (fun _ _ _ h ↦ h.elim (fun h ↦ absurd h.1 (hne _ (by simp)))
              fun h ↦ h.1.elim (fun e ↦ absurd e (hne _ (by simp))) fun e ↦ absurd e (hne _ (by simp)))
            fun _ h ↦ .inl h⟩) hIB hdo hbo
      (fun s2 hce hsite g d hg hd ↦ Call.mono _ _ _ _ _ (fun _ _ h ↦ h.1)
        (libCall_at hyL hcut (fun g hg ↦ hL.ok g hg.1) hstko hsite hce (hRWo s2 hce) (hPre s2 hce) KeptIn.b
          g d hg hd))
      (Nat.le_refl 13) hL0 with
    hrun | ⟨m3, s3, hm3, hm3M, hback, hp3, hoff3, -, hmap3, hc3, hd3, hD3, hL3⟩
  · exact .inl hrun
  -- back at 57, on the view: `named_run` to 58
  have hfm3 := (tFrame (d := (r.s (m3 + 1)).view (arch lib Call Spawn) i)
    ⟨hmap3, common.stack.noWrap, common.stack.align⟩).2.1
  have hu57 : ThreadStart.TAt k (sp - 80#64) 57 (view s3 ((r.s (m3 + 1)).view (arch lib Call Spawn) i)) :=
    ⟨hback.pc, hback.rsp.trans hT.rsp, (hback.post.1 .rbp rfl).trans hT.rbp, hfm3⟩
  obtain ⟨common3, boxW3, hooks3, record3, current3⟩ := facts_call htls hwa hoff3 hmap3 hc3.1 hD3 common boxW
    hooks record current
  rcases fr_upto_st hsys hsp hlib hy hG.prog hcnt hown hFW hstk hap hfr (fun _ h ↦ h.code)
      (fun s h ↦ ⟨hI.code s h, h.not_lib hlib⟩)
      (eventually_keepOk (ThreadStart.named_run hpl hnwf hu57)) hp3 hm3M hc3 with
    hrun | ⟨m4, s4, hm4, hm4M, ⟨⟨hT58, hsv4, hdf4⟩, hso4⟩, hp4, hc4, hd4, hst4, hdk4⟩
  · exact .inl hrun
  have hL4 := StageLib.pure (j' := 14) hsys hsp hIB hdo hbo (by decide) hp3.1.1.1 hm4 hm4M hp4.1.1.2.1 hst4 hdk4 hL3
  obtain ⟨common4, boxW4, hooks4, record4, current4⟩ := facts_frame htls hwa hap hso4 hT58.mapped common3 boxW3
    hooks3 record3 current3
  have hsv : ∀ g, calleeSaved g = true → reg s3.data g = reg s.data g := hback.post.1
  exact .inr (.inr ⟨14, s4, m4, by decide, by omega, hm4M, hp4, StartAt.at58 hpl common4 hT58.pc hT58.rsp
    hT58.rbp (hsv4.1.trans ((hsv .rbx rfl).trans rbx)) (hsv4.2.2.2.1.trans ((hsv .r14 rfl).trans r14))
    (hsv4.2.2.2.2.trans ((hsv .r15 rfl).trans r15)) (hdf4.trans hback.post.2.1) boxW4 hooks4 current4
    record4 hc4 (hd4 hd3), hL4⟩)

end

end ProverAsm.Threads.Start
