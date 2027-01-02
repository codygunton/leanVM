import ProverX64V3Clmul.Runtime.Threads.Start.Stage7

/-!
# The start's tenth stage: `CURRENT` and the name's pointer (threads, a thread's start)

`adv_at35`: at `CURRENT`'s store (35, `StartAt.at35`, stage `9`) the thread stores its handle's `Thread` (`tp + 16`,
R15) into `CURRENT` (`cur35_run`), reads the handle from the box again (36, `box36_run`) and the name's pointer (37,
`name37_run`), and `name_run` brings it to the name's length (40, `StartAt.at40`, stage `10`) or, with no name, to the
box's load (58, `StartAt.at58`, stage `14`), or it runs at `M`. The store changes the one word; every other fact's
region is apart from it (`factsOff_tls`, `StartWordsApart.std`), so the facts are carried, and `CURRENT`'s word with
them from here on (for `StartEnd.ready`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Runtime.LibcWitness (inRange_ofNat eq_add_of_inRange)

section
variable [Host] {L : PoolLayout} {i : Nat} {tb box tp dp p wp np : BitVec 64} {nl num : Nat}

omit [Host] in
/-- **The bytes `thread_start` copies of the name**, as `copy_run` computes them from its length `nl` (with the `NUL`,
at least `1`): `nameCopy nl`. -/
theorem copyLen_eq {nl : Nat} (h1 : 1 ≤ nl) (h2 : nl < 2 ^ 64) :
    (if (BitVec.ofNat 64 nl - 1#64).ult 15#64 then BitVec.ofNat 64 nl - 1#64 else 15#64) =
      BitVec.ofNat 64 (nameCopy nl) := by
  unfold nameCopy
  split <;> rename_i h
  · simp only [BitVec.ult, decide_eq_true_eq] at h; bv_omega
  · simp only [BitVec.ult, decide_eq_true_eq] at h; bv_omega

/-- **`CURRENT`'s word is off every other thread-local word** (`StartWordsApart.std`). -/
theorem cur_apart (hw : StartWordsApart L i tb box tp dp p wp np nl num) {w : Label × Nat}
    (hw0 : w ∈ startTlsWords) (hne : (currentDtpoffLabel, 8) ≠ w) :
    ∀ q, InRange (blockOf tb (addrOf w.1)) w.2 q → ¬ InRange (blockOf tb (addrOf currentDtpoffLabel)) 8 q :=
  fun q hq hc ↦ hw.std (currentDtpoffLabel, 8) List.mem_cons_self w hw0 hne q hc hq

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

/-- **Stage `9` advances**: `CURRENT`'s store (35), the box's and the name's loads (36, 37), to the name's length (40,
stage `10`) or, with no name, to the box's load (58, stage `14`), or the start runs at `M`. -/
theorem adv_at35 (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : TextOk lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat} {M : Nat}
    (hy : StartHyp Call Lg R tp (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWrO L i tb box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp) (htls : StartTlsIn L i tb)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num) (hca : StartCountApart L i box tp dp p wp np nl num)
    (hwa : StartWordsApart L i tb box tp dp p wp np nl num)
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M) (hI : InvOk lib sp Inv)
    (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    {K : G → Nat → Prop} {B : G → BitVec 64 → Nat → Prop} (hIB : ∀ s, Inv s → BoxLive sp s)
    (hdo : DtorsOthers r i F K n M) (hbo : BoxOthers r i F sp box B n M) :
    AdvanceL r i n tb F (StartRd L i box tp dp p wp np nl num) (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o
      K B M 9 := by
  intro s m hmM hp hs hL0
  have hIl : ∀ s, TsBox s.pc → Inv s ∧ ¬ lib s.pc := fun s h ↦ ⟨hI.code s h, h.not_lib hlib⟩
  cases hs with
  | @at35 _ _ k hpl common pc rsp rbp rbx r14 r15 rax df boxW hooks record count dtors =>
  obtain ⟨hfr, hmf, hnwf⟩ := tFrame common.stack
  have hoffF : ∀ q, KO L i box tp dp p wp np nl num q → ¬ InRange (sp - 80#64) 88 q := fun q hq hf ↦
    hap q hq.2 (hfr q hf)
  have hc0 : (currentDtpoffLabel, 8) ∈ startTlsWords := List.mem_cons_self
  have hh0 : (spawnHooksDtpoffLabel, 9) ∈ startTlsWords :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  -- 35: `CURRENT`'s store
  have hb35 := ThreadStart.cur35_run hpl pc (by rw [rax]; exact (common.tlsMap _ hc0).1)
    (by rw [rax]; exact (common.tlsMap _ hc0).2)
  rw [rax, r15] at hb35
  rcases word_upto_st hsys hsp hlib hy hG.prog hcnt hown hFW hca (fun q h ↦ (ko_tls (htls _ hc0 q h)).1)
      (fun q h ↦ (StartWrO.tls htls hc0 h)) (hwa.tls_dtors _ hc0) (fun _ h ↦ h.code) hIl hb35 hp hmM
      count with
    hrun | ⟨m1, s1, hm1, hm1M, ⟨hpc1, hw1, hregs1, hdf1, hso1⟩, hp1, hc1, hd1, hst1, hdk1⟩
  · exact .inl hrun
  have hL1 := StageLib.pure (j' := 9) hsys hsp hIB hdo hbo (Nat.le_refl _) hp.1.1.1 hm1 hm1M hp1.1.1.2.1 hst1 hdk1
    hL0
  have hX := factsOff_tls hwa hc0
  have hoff1 : ∀ q, KO L i box tp dp p wp np nl num q →
      ¬ InRange (blockOf tb (addrOf currentDtpoffLabel)) 8 q → s1.data.dmem.get? q = s.data.dmem.get? q :=
    fun q _ hx ↦ hso1 q hx
  have hxT : ∀ q, InRange (blockOf tb (addrOf currentDtpoffLabel)) 8 q → KO L i box tp dp p wp np nl num q :=
    fun q h ↦ ko_tls (htls _ hc0 q h)
  have htm : ∀ w ∈ startTlsWords, Mapped s1.data.dmem (blockOf tb (addrOf w.1)) w.2 := fun w hw ↦ by
    by_cases hwe : (currentDtpoffLabel, 8) = w
    · subst hwe; exact hw1.1
    · exact mp_tr (common.tlsMap w hw).1 (by have := (common.tlsMap w hw).2; unfold NoWrap at this; omega)
        fun q hq ↦ hso1 q (cur_apart hwa hw hwe q hq)
  have hmap1 : Mapped s1.data.dmem (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8) := fun j hj ↦ by
    have hnw := common.stack.noWrap
    unfold NoWrap at hnw
    have hq := inRange_ofNat (a := sp - BitVec.ofNat 64 (startDepth rt)) hj (by omega)
    rw [hso1 _ fun hx ↦ hap _ (hxT _ hx).2 hq]
    exact common.stack.mapped j hj
  have hcnt1 : Mapped s1.data.dmem tp 8 := fun j hj ↦ by
    have hq := inRange_ofNat (a := tp) hj (by decide)
    rw [hso1 _ fun hx ↦ hca _ hq (hxT _ hx).1]
    exact common.handle.cnt j hj
  have hne9 : (currentDtpoffLabel, 8) ≠ (spawnHooksDtpoffLabel, 9) := fun h ↦
    absurd (congrArg Prod.snd h) (by decide)
  have hooks1 : HooksTls s1.data.dmem tb :=
    ⟨wa_tr hooks.1 (by decide) fun q hq ↦
      hso1 q (cur_apart hwa hh0 hne9 q (in_wide hq (by decide))),
    wa_tr hooks.2 (by decide) fun q hq ↦
      hso1 q (cur_apart hwa hh0 hne9 q (in_sub (o := 8) hq (by decide) (by decide)))⟩
  have hD1 : Mapped s1.data.dmem (addrOf dtorsKeyLabel) 8 := mp_tr common.dtors (by decide) fun q hq ↦
    hso1 q fun hx ↦ (dtors_apart hwa).1 _ hc0 q hx hq
  have common1 := common_trX hX hoff1 common htm hmap1 hcnt1 hD1
  have boxW1 := box_trX hX hoff1 (tls_box hwa hc0) boxW
  have record1 := record_trX hX hoff1 record
  -- 36: the handle from the box into R15
  have hb36 := ThreadStart.box36_run hpl hpc1 (by rw [hregs1]; exact rbx) boxW1.mapped boxW1.noWrap
  rcases ro_upto_st hsys hsp hlib hy hG.prog hcnt hown (fun q h ↦ .inr (.inr (.inl h))) (fun _ h ↦ h.code) hIl hb36
      hp1 hm1M hc1 with
    hrun | ⟨m2, s2, hm2, hm2M, ⟨hpc2, hr152, hregs2, hdf2, hmem2⟩, hp2, hc2, hd2, hst2, hdk2⟩
  · exact .inl hrun
  have hL2 := StageLib.pure (j' := 9) hsys hsp hIB hdo hbo (Nat.le_refl _) hp1.1.1.1 hm2 hm2M hp2.1.1.2.1 hst2 hdk2
    hL1
  have h15 : reg s2.data .r15 = tp := hr152.trans (ofNat_word0 boxW1.handle)
  -- 37: the name's pointer into RSI
  have hnwW : NoWrap (tp + 16#64) 24 := by
    have := common1.handle.arcNoWrap; unfold NoWrap at *; bv_omega
  have hb37 := ThreadStart.name37_run hpl hpc2 h15 (fun j hj ↦ by rw [hmem2]; exact common1.handle.words j hj)
    hnwW
  rcases ro_upto_st hsys hsp hlib hy hG.prog hcnt hown (fun q h ↦ (ko_words h).1) (fun _ h ↦ h.code) hIl hb37
      hp2 hm2M hc2 with
    hrun | ⟨m3, s3, hm3, hm3M, ⟨hpc3, hrsi3, hregs3, hdf3, hmem3⟩, hp3, hc3, hd3, hst3, hdk3⟩
  · exact .inl hrun
  have hL3 := StageLib.pure (j' := 9) hsys hsp hIB hdo hbo (Nat.le_refl _) hp2.1.1.1 hm3 hm3M hp3.1.1.2.1 hst3 hdk3
    hL2
  have hname : WordAt s2.data.dmem (tp + 16#64 + BitVec.ofNat 64 8) 8 np.toNat := by
    rw [show tp + 16#64 + BitVec.ofNat 64 8 = tp + 24#64 by bv_omega]
    exact wa_tr common1.handle.name (by decide) fun q _ ↦ hmem2 q
  have hrsi : reg s3.data .rsi = np := by
    rw [hrsi3, hname.2]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt np.isLt)
  -- 38: no name to 58, else to the name's length (40)
  have hreg3 : ∀ g, g ≠ .rsi → g ≠ .r15 → reg s3.data g = reg s.data g := fun g h1 h2 ↦
    (hregs3 g h1).trans ((hregs2 g h2).trans (hregs1 g))
  have hmem31 : ∀ q, s3.data.dmem.get? q = s1.data.dmem.get? q := fun q ↦ (hmem3 q).trans (hmem2 q)
  have hu38 : ThreadStart.TAt k (sp - 80#64) 38 s3 :=
    ⟨hpc3, by show reg s3.data .rsp = _; rw [hreg3 .rsp (by decide) (by decide)]; exact rsp,
      by rw [hreg3 .rbp (by decide) (by decide)]; exact rbp,
      fun j hj ↦ by
        rw [hmem31, hso1 _ fun hx ↦ hoffF _ (hxT _ hx) (inRange_ofNat hj (by decide))]
        exact hmf j hj⟩
  rcases fr_upto_st hsys hsp hlib hy hG.prog hcnt hown hFW hstk hap hfr (fun _ h ↦ h.code) hIl
      (eventually_keepOk (ThreadStart.name_run hpl hnwf hu38)) hp3 hm3M hc3 with
    hrun | ⟨m4, s4, hm4, hm4M, ⟨hend4, hso4⟩, hp4, hc4, hd4, hst4, hdk4⟩
  · exact .inl hrun
  have hL4 := StageLib.pure (j' := 10) hsys hsp hIB hdo hbo (by decide) hp3.1.1.1 hm4 hm4M hp4.1.1.2.1 hst4 hdk4 hL3
  -- the facts at `s4`, from those at `s1`: the loads changed no byte, the walk none off the frame
  have hoff4 : ∀ q, KO L i box tp dp p wp np nl num q → s4.data.dmem.get? q = s1.data.dmem.get? q :=
    fun q hq ↦ (hso4 q (hoffF q hq)).trans (hmem31 q)
  obtain ⟨j4, hT4⟩ : ∃ j, ThreadStart.TAt k (sp - 80#64) j s4 := hend4.elim (fun h ↦ ⟨_, h.1⟩) (fun h ↦ ⟨_, h.1⟩)
  have hmap4 : Mapped s4.data.dmem (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8) := fun j hj ↦ by
    by_cases hf : InRange (sp - 80#64) 88 (sp - BitVec.ofNat 64 (startDepth rt) + BitVec.ofNat 64 j)
    · obtain ⟨he, hlt⟩ := eq_add_of_inRange hf
      rw [he]; exact hT4.mapped _ hlt
    · rw [hso4 _ hf, hmem31]; exact hmap1 j hj
  have hcnt4 : Mapped s4.data.dmem tp 8 := mp_tr hcnt1 (by decide) fun q hq ↦
    (hso4 q fun hf ↦ hap q (off_tp (in_wide hq (by decide))) (hfr q hf)).trans (hmem31 q)
  have hD4 : Mapped s4.data.dmem (addrOf dtorsKeyLabel) 8 := mp_tr hD1 (by decide) fun q hq ↦
    (hso4 q fun hf ↦ hap q (off_dtors hq) (hfr q hf)).trans (hmem31 q)
  have common4 := common_tr hoff4 common1 htls hmap4 hcnt4 hD4
  have hooks4 : HooksTls s4.data.dmem tb :=
    ⟨wa_tr hooks1.1 (by decide) fun q hq ↦ hoff4 q (ko_tls (htls _ hh0 q (in_wide hq (by decide)))),
      wa_tr hooks1.2 (by decide) fun q hq ↦
        hoff4 q (ko_tls (htls _ hh0 q (in_sub (o := 8) hq (by decide) (by decide))))⟩
  have hcur4 : WordAt s4.data.dmem (blockOf tb (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat :=
    wa_tr hw1 (by decide) fun q hq ↦ hoff4 q (hxT q hq)
  have hd4' := hd4 (hd3 (hd2 (hd1 dtors)))
  rcases hend4 with ⟨hT58, -, hsv4, hdf4⟩ | ⟨hT40, hnz, hsv4, hrsi4, hdf4⟩
  · exact .inr (.inr ⟨14, s4, m4, by decide, by omega, hm4M, hp4, StartAt.at58 hpl common4 hT58.pc hT58.rsp
      hT58.rbp (hsv4.1.trans ((hreg3 .rbx (by decide) (by decide)).trans rbx))
      (hsv4.2.2.2.1.trans ((hreg3 .r14 (by decide) (by decide)).trans r14))
      (hsv4.2.2.2.2.trans ((hregs3 .r15 (by decide)).trans h15))
      (hdf4.trans (hdf3.trans (hdf2.trans (hdf1.trans df)))) (box_tr hoff4 boxW1) hooks4 hcur4
      (record_tr hoff4 record1) hc4 hd4', ⟨fun h ↦ absurd h (by decide), fun _ ↦ hL4.2 (by decide)⟩⟩)
  · exact .inr (.inr ⟨10, s4, m4, by decide, by omega, hm4M, hp4, StartAt.at40 hpl common4 hT40.pc hT40.rsp
      hT40.rbp (hsv4.1.trans ((hreg3 .rbx (by decide) (by decide)).trans rbx))
      (hsv4.2.2.2.1.trans ((hreg3 .r14 (by decide) (by decide)).trans r14))
      (hsv4.2.2.2.2.trans ((hregs3 .r15 (by decide)).trans h15)) (hrsi4.trans hrsi)
      (fun h ↦ hnz (by rw [hrsi, h]; rfl)) (hdf4.trans (hdf3.trans (hdf2.trans (hdf1.trans df))))
      (box_tr hoff4 boxW1) hooks4 hcur4 (record_tr hoff4 record1) hc4 hd4', hL4⟩)

/-- **Stage `10` advances**: the name's length (40) and `copy_run` to `memcpy`'s call (49, stage `11`), or with an
empty name to `pthread_self`'s (53, stage `12`), or the start runs at `M`. -/
theorem adv_at40 (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : TextOk lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat} {M : Nat}
    (hy : StartHyp Call Lg R tp (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWrO L i tb box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp) (htls : StartTlsIn L i tb)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M) (hI : InvOk lib sp Inv)
    (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    {K : G → Nat → Prop} {B : G → BitVec 64 → Nat → Prop} (hIB : ∀ s, Inv s → BoxLive sp s)
    (hdo : DtorsOthers r i F K n M) (hbo : BoxOthers r i F sp box B n M) :
    AdvanceL r i n tb F (StartRd L i box tp dp p wp np nl num) (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o
      K B M 10 := by
  intro s m hmM hp hs hL0
  have hIl : ∀ s, TsBox s.pc → Inv s ∧ ¬ lib s.pc := fun s h ↦ ⟨hI.code s h, h.not_lib hlib⟩
  cases hs with
  | @at40 _ _ k hpl common pc rsp rbp rbx r14 r15 rsi _ df boxW hooks current record count dtors =>
  obtain ⟨hfr, hmf, hnwf⟩ := tFrame common.stack
  have hoffF : ∀ q, KO L i box tp dp p wp np nl num q → ¬ InRange (sp - 80#64) 88 q := fun q hq hf ↦
    hap q hq.2 (hfr q hf)
  have hh0 : (spawnHooksDtpoffLabel, 9) ∈ startTlsWords :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hal : (sp - 80#64).toNat % 16 = 8 := by
    have := common.stack.align
    have hnw := common.stack.noWrap
    unfold NoWrap startDepth startFrames at hnw
    bv_omega
  -- 40: the name's length into RAX
  have hnwW : NoWrap (tp + 16#64) 24 := by
    have := common.handle.arcNoWrap; unfold NoWrap at *; bv_omega
  have hb40 := ThreadStart.len40_run hpl pc r15 common.handle.words hnwW
  rcases ro_upto_st hsys hsp hlib hy hG.prog hcnt hown (fun q h ↦ (ko_words h).1) (fun _ h ↦ h.code) hIl hb40
      hp hmM count with
    hrun | ⟨m1, s1, hm1, hm1M, ⟨hpc1, hrax1, hregs1, hdf1, hmem1⟩, hp1, hc1, hd1, hst1, hdk1⟩
  · exact .inl hrun
  have hL1 := StageLib.pure (j' := 10) hsys hsp hIB hdo hbo (Nat.le_refl _) hp.1.1.1 hm1 hm1M hp1.1.1.2.1 hst1 hdk1
    hL0
  have hnl : nl < 2 ^ 64 := by
    have := wordOf_lt8 s.data.dmem (tp + 32#64); rwa [common.handle.len.2] at this
  have hrax : reg s1.data .rax = BitVec.ofNat 64 nl := by
    rw [hrax1, show tp + 16#64 + BitVec.ofNat 64 16 = tp + 32#64 by bv_omega, common.handle.len.2]
  -- 41: to `memcpy` (49), or with an empty name to `pthread_self` (53)
  have hu41 : ThreadStart.TAt k (sp - 80#64) 41 s1 :=
    ⟨hpc1, by show reg s1.data .rsp = _; rw [hregs1 .rsp (by decide)]; exact rsp,
      by rw [hregs1 .rbp (by decide)]; exact rbp, fun j hj ↦ by rw [hmem1]; exact hmf j hj⟩
  rcases fr_upto_st hsys hsp hlib hy hG.prog hcnt hown hFW hstk hap hfr (fun _ h ↦ h.code) hIl
      (eventually_keepOk (ThreadStart.copy_run hpl hnwf hal hu41)) hp1 hm1M hc1 with
    hrun | ⟨m2, s2, hm2, hm2M, ⟨hend2, hso2⟩, hp2, hc2, hd2, hst2, hdk2⟩
  · exact .inl hrun
  have hL2 := StageLib.pure (j' := 11) hsys hsp hIB hdo hbo (by decide) hp1.1.1.1 hm2 hm2M hp2.1.1.2.1 hst2 hdk2 hL1
  -- the facts at `s2`: the load changed no byte, the walk none off the frame
  have hoff2 : ∀ q, KO L i box tp dp p wp np nl num q → s2.data.dmem.get? q = s.data.dmem.get? q :=
    fun q hq ↦ (hso2 q (hoffF q hq)).trans (hmem1 q)
  obtain ⟨j2, hT2⟩ : ∃ j, ThreadStart.TAt k (sp - 80#64) j s2 := hend2.elim (fun h ↦ ⟨_, h.1⟩) (fun h ↦ ⟨_, h.1⟩)
  have hmap2 : Mapped s2.data.dmem (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8) := fun j hj ↦ by
    by_cases hf : InRange (sp - 80#64) 88 (sp - BitVec.ofNat 64 (startDepth rt) + BitVec.ofNat 64 j)
    · obtain ⟨he, hlt⟩ := eq_add_of_inRange hf
      rw [he]; exact hT2.mapped _ hlt
    · rw [hso2 _ hf, hmem1]; exact common.stack.mapped j hj
  have hcnt2 : Mapped s2.data.dmem tp 8 := mp_tr common.handle.cnt (by decide) fun q hq ↦
    (hso2 q fun hf ↦ hap q (off_tp (in_wide hq (by decide))) (hfr q hf)).trans (hmem1 q)
  have hD2 : Mapped s2.data.dmem (addrOf dtorsKeyLabel) 8 := mp_tr common.dtors (by decide) fun q hq ↦
    (hso2 q fun hf ↦ hap q (off_dtors hq) (hfr q hf)).trans (hmem1 q)
  have common2 := common_tr hoff2 common htls hmap2 hcnt2 hD2
  have hooks2 : HooksTls s2.data.dmem tb :=
    ⟨wa_tr hooks.1 (by decide) fun q hq ↦ hoff2 q (ko_tls (htls _ hh0 q (in_wide hq (by decide)))),
      wa_tr hooks.2 (by decide) fun q hq ↦
        hoff2 q (ko_tls (htls _ hh0 q (in_sub (o := 8) hq (by decide) (by decide))))⟩
  have hcur2 : WordAt s2.data.dmem (blockOf tb (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat :=
    wa_tr current (by decide) fun q hq ↦ hoff2 q (ko_tls (htls _ List.mem_cons_self q hq))
  have hreg1 : ∀ g, g ≠ .rax → reg s1.data g = reg s.data g := hregs1
  rcases hend2 with ⟨hT53, -, hsv2, hdf2, hnul2⟩ | ⟨hT49, -, hsv2, hrdi2, hrdx2, hrsi2, hdf2, hnul2⟩
  · exact .inr (.inr ⟨12, s2, m2, by decide, by omega, hm2M, hp2, StartAt.at53 hpl common2 hT53.pc hT53.rsp
      hT53.rbp (hsv2.1.trans ((hreg1 .rbx (by decide)).trans rbx))
      (hsv2.2.2.2.1.trans ((hreg1 .r14 (by decide)).trans r14))
      (hsv2.2.2.2.2.trans ((hreg1 .r15 (by decide)).trans r15)) (hdf2.trans (hdf1.trans df))
      (box_tr hoff2 boxW) hooks2 hcur2 (record_tr hoff2 record) hc2 (hd2 (hd1 dtors)) hnul2,
      ⟨fun h ↦ absurd h (by decide), fun _ ↦ hL2.2 (by decide)⟩⟩)
  · exact .inr (.inr ⟨11, s2, m2, by decide, by omega, hm2M, hp2, StartAt.at49 hpl common2 hT49.pc hT49.rsp
      hT49.rbp (hsv2.1.trans ((hreg1 .rbx (by decide)).trans rbx))
      (hsv2.2.2.2.1.trans ((hreg1 .r14 (by decide)).trans r14))
      (hsv2.2.2.2.2.trans ((hreg1 .r15 (by decide)).trans r15)) hrdi2
      (hrsi2.trans ((hreg1 .rsi (by decide)).trans rsi))
      (by rw [hrdx2, hrax]; exact copyLen_eq common.handle.pos hnl)
      (hdf2.trans (hdf1.trans df)) (box_tr hoff2 boxW) hooks2 hcur2 (record_tr hoff2 record) hc2
      (hd2 (hd1 dtors)) hnul2, hL2⟩)

end

end ProverAsm.Threads.Start
