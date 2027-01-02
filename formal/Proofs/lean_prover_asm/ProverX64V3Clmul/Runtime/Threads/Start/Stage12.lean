import ProverX64V3Clmul.Runtime.Threads.Start.Stage11

/-!
# The start's fifteenth stage: the reference dropped, to `free` (threads, a thread's start)

`adv_at58`: at the box's load (58, `StartAt.at58`, stage `14`) the thread reads the closure's data (58, into R14) and
its vtable (59, into R12) from the box, drops its reference to the handle (60, the count's `lock decq`, `rmw_upto` with
`cnt_dec`: from `2 + c` to `1 + c`, not zero, so `drop_run` goes on to 66 and not to `drop_slow`), and calls `free`
through its GOT slot (66, `got_callOk`), to `free`'s entry (`StartAt.atFree`, stage `15`), RDI the box.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Runtime.LibcWitness (inRange_ofNat eq_add_of_inRange)

/-- A word read at `a + 8` that holds `t`. -/
theorem ofNat_word8 {d : DataMem} {a t : BitVec 64} (h : WordAt d (a + 8#64) 8 t.toNat) :
    BitVec.ofNat 64 (wordOf d (a + BitVec.ofNat 64 8) 8) = t := by
  rw [show BitVec.ofNat 64 8 = 8#64 from rfl, h.2]
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt t.isLt)

/-- A word read at `a + 16` that holds `t`. -/
theorem ofNat_word16 {d : DataMem} {a t : BitVec 64} (h : WordAt d (a + 16#64) 8 t.toNat) :
    BitVec.ofNat 64 (wordOf d (a + BitVec.ofNat 64 16) 8) = t := by
  rw [show BitVec.ofNat 64 16 = 16#64 from rfl, h.2]
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt t.isLt)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

/-- **Stage `14` advances**: the box's loads (58, 59), the reference's drop (60) and the call of `free` (66), to
`free`'s entry (stage `15`), or the start runs at `M`; its steps, off the library's places, keep `StageLib`. -/
theorem adv_at58 (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : TextOk lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat} {M : Nat}
    (hy : StartHyp Call Lg R tp (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWrO L i tb box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp) (htls : StartTlsIn L i tb)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num) (hca : StartCountApart L i box tp dp p wp np nl num)
    (hwa : StartWordsApart L i tb box tp dp p wp np nl num) (htbL : tb = (L.tb i))
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M) (hI : InvOk lib sp Inv)
    (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    {K : G → Nat → Prop} {B : G → BitVec 64 → Nat → Prop} (hIB : ∀ s, Inv s → BoxLive sp s)
    (hdo : DtorsOthers r i F K n M) (hbo : BoxOthers r i F sp box B n M) :
    AdvanceL r i n tb F (StartRd L i box tp dp p wp np nl num) (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o
      K B M 14 := by
  subst htbL
  intro s m hmM hp hs hL0
  have hIl : ∀ s, TsBox s.pc → Inv s ∧ ¬ lib s.pc := fun s h ↦ ⟨hI.code s h, h.not_lib hlib⟩
  cases hs with
  | @at58 _ _ k hpl common pc rsp rbp rbx r14 r15 df boxW hooks current record count dtors =>
  obtain ⟨hfr, hmf, hnwf⟩ := tFrame common.stack
  have hnw := common.stack.noWrap
  unfold NoWrap at hnw
  have hoffF : ∀ q, KO L i box tp dp p wp np nl num q → ¬ InRange (sp - 80#64) 88 q := fun q hq hf ↦
    hap q hq.2 (hfr q hf)
  have hnT : ∀ q, StartKeptB L i box tp dp p wp np nl num q → ¬ InRange tp 8 q := fun q hk ht ↦ hca q ht hk
  -- 58, 59: the closure's data into R14, its vtable into R12
  have hb58 := ThreadStart.box58_run hpl pc rbx boxW.mapped boxW.noWrap
  rcases ro_upto_st hsys hsp hlib hy hG.prog hcnt hown (fun q h ↦ .inr (.inr (.inl h))) (fun _ h ↦ h.code) hIl hb58
      hp hmM count with
    hrun | ⟨m1, s1, hm1, hm1M, ⟨hpc1, hr141, hregs1, hdf1, hmem1⟩, hp1, hc1, hd1, hst1, hdk1⟩
  · exact .inl hrun
  have hL1 := StageLib.pure (j' := 14) hsys hsp hIB hdo hbo (Nat.le_refl _) hp.1.1.1 hm1 hm1M hp1.1.1.2.1 hst1 hdk1
    hL0
  have hb59 := ThreadStart.box59_run hpl hpc1 ((hregs1 .rbx (by decide)).trans rbx)
    (fun j hj ↦ by rw [hmem1]; exact boxW.mapped j hj) boxW.noWrap
  rcases ro_upto_st hsys hsp hlib hy hG.prog hcnt hown (fun q h ↦ .inr (.inr (.inl h))) (fun _ h ↦ h.code) hIl hb59
      hp1 hm1M hc1 with
    hrun | ⟨m2, s2, hm2, hm2M, ⟨hpc2, hr122, hregs2, hdf2, hmem2⟩, hp2, hc2, hd2, hst2, hdk2⟩
  · exact .inl hrun
  have hL2 := StageLib.pure (j' := 14) hsys hsp hIB hdo hbo (Nat.le_refl _) hp1.1.1.1 hm2 hm2M hp2.1.1.2.1 hst2 hdk2
    hL1
  have hmem21 : ∀ q, s2.data.dmem.get? q = s.data.dmem.get? q := fun q ↦ (hmem2 q).trans (hmem1 q)
  have hreg2 : ∀ g, g ≠ .r14 → g ≠ .r12 → reg s2.data g = reg s.data g := fun g h1 h2 ↦
    (hregs2 g h2).trans (hregs1 g h1)
  have h14 : reg s2.data .r14 = dp := (hregs2 .r14 (by decide)).trans (hr141.trans (ofNat_word8 boxW.data))
  have h12 : reg s2.data .r12 = addrOf startVtableLabel :=
    hr122.trans (ofNat_word16 (wa_tr boxW.vtable (by decide) fun q _ ↦ hmem1 q))
  have h15 : reg s2.data .r15 = tp := (hreg2 .r15 (by decide) (by decide)).trans r15
  -- 60: the handle's `lock decq`
  have hnw8 : NoWrap tp 8 := by have := common.handle.arcNoWrap; unfold NoWrap at *; omega
  have hf2 : Mapped s2.data.dmem tp 8 := fun j hj ↦ by rw [hmem21]; exact common.handle.cnt j hj
  have hl60 : ¬ lib s2.pc := by rw [hpc2]; exact not_lib_at hlib hpl ThreadStart.code60
  have hst60 := cnt_stepA (lib := lib) (Call := Call) (Spawn := Spawn) (F := F) (Wa := fun _ ↦ False)
    (tb := (L.tb i)) hpl (.inr ⟨rfl, rfl⟩) hy (fun q hF hq ↦ hFW q (.inr (.inr (.inr (.inl hq)))) hF) hpc2 hl60
    h15 hf2 hnw8 common.handle.align
  have hsp60 : StepP lib Call Spawn (L.tb i) F (fun _ ↦ False) (StartRd L i box tp dp p wp np nl num) R Lg
      (StartPlace lib) (fun s ↦ Inv s ∧ ¬ lib s.pc) s2 _ :=
    ⟨⟨hst60.1, Lift.AtomAt.mono (fun _ h ↦ h) (fun q h ↦ .inr (.inr (.inr (.inr (.inl h))))) hst60.2⟩,
      place_code (c := ProverX64V3Clmul.Runtime.ThreadStart.code) (by simp [startCodes]) hpl (by decide +kernel)
        hpc2, hIl _ (by rw [hpc2]; exact ThreadStart.tsBox_of hpl (by decide) (by decide +kernel))⟩
  rcases rmw_upto hsys hsp r i n hlib hy hG.prog hpl ThreadStart.code60 decStep60.1 hsp60 hpc2 (base0 h15) hnw8
      (fun d hd j hj ↦ hy.mapped _ _ hd _ (.inr (inRange_ofNat hj (by decide))) (hf2 j hj)) hp2 hm2M
      Lift.noReadOn_none hcnt hown (x := 2) hc2
      (fun q hq hd ↦ (dtors_apart hwa).2.2 _ hd (in_wide hq (by decide))) with
    hrun | ⟨m3', s3, hm3, hm3M, ⟨⟨hpc3, hregs3, hdf3, d3', hR3, hw3', -, hso3⟩, hkept3⟩, hp3, hoeq, d, hxd, hw3, hfl3,
      -, hst3, hdk3, hdd3⟩
  · exact .inl hrun
  have hL3 := StageLib.pure (j' := 14) hsys hsp hIB hdo hbo (Nat.le_refl _) hp2.1.1.1 (by omega) (by omega)
    hp3.1.1.2.1 (fun k h1 h2 ↦ hst3 k h1 (by omega)) hdd3 hL2
  obtain ⟨hv3, hzf3⟩ := cnt_dec hxd (by omega) decStep60.2 hfl3
  have hc3 : WordAt ((r.s (m3' + 1)).view (arch lib Call Spawn) i) tp 8 (1 + o (m3' + 1)) := by
    rw [hv3] at hw3; rw [hoeq, show 1 + o m3' = 2 + o m3' - 1 by omega]; exact hw3
  have hd3 := hdk3 (hd2 (hd1 dtors))
  have hmem3 : ∀ q, StartKeptB L i box tp dp p wp np nl num q → s3.data.dmem.get? q = s.data.dmem.get? q :=
    fun q hq ↦ (hkept3 q hq (hnT q hq)).trans (hmem21 q)
  have hD3 : Mapped s3.data.dmem (addrOf dtorsKeyLabel) 8 := fun j hj ↦ by
    have hq := inRange_ofNat (a := addrOf dtorsKeyLabel) hj (by decide)
    rw [hso3 _ fun ht ↦ (dtors_apart hwa).2.2 _ hq (in_wide ht (by decide))]
    exact hy.mapped _ _ hR3 _ (.inl hq) (by rw [hmem21]; exact common.dtors j hj)
  have hmf3 : Mapped s3.data.dmem (sp - 80#64) 88 := fun j hj ↦ by
    have hq := inRange_ofNat (a := sp - 80#64) hj (by decide)
    rw [hmem3 _ (.inl (hstk _ (hfr _ hq)))]; exact hmf j hj
  -- 61: a reference left (ZF clear), to `free` of the box (66)
  have hreg3 : ∀ g, g ≠ .r14 → g ≠ .r12 → reg s3.data g = reg s.data g := fun g h1 h2 ↦
    (hregs3 g).trans (hreg2 g h1 h2)
  have hu61 : ThreadStart.TAt k (sp - 80#64) 61 s3 :=
    ⟨hpc3.trans (congrArg Host.addrOf (by omega)),
      by show reg s3.data .rsp = _; rw [hreg3 .rsp (by decide) (by decide)]; exact rsp,
      by rw [hreg3 .rbp (by decide) (by decide)]; exact rbp, hmf3⟩
  rcases fr_upto_st hsys hsp hlib hy hG.prog hcnt hown hFW hstk hap hfr (fun _ h ↦ h.code) hIl
      (eventually_keepOk (ThreadStart.drop_run hpl hnwf hu61)) hp3 hm3M hc3 with
    hrun | ⟨m4, s4, hm4, hm4M, ⟨hend4, hso4⟩, hp4, hc4, hd4, hst4, hdk4⟩
  · exact .inl hrun
  have hL4 := StageLib.pure (j' := 14) hsys hsp hIB hdo hbo (Nat.le_refl _) hp3.1.1.1 hm4 hm4M hp4.1.1.2.1 hst4 hdk4
    hL3
  rcases hend4 with ⟨hT66, -, hsv4, hrdi4, hdf4⟩ | ⟨-, hbad, -⟩
  rotate_left
  · exact absurd hbad (by rw [hzf3]; simp)
  -- the facts at 66: the loads and the drop changed no kept byte, the walk none off the frame
  have hoff4 : ∀ q, KO L i box tp dp p wp np nl num q → s4.data.dmem.get? q = s.data.dmem.get? q :=
    fun q hq ↦ (hso4 q (hoffF q hq)).trans (hmem3 q hq.1)
  have hmap4 : Mapped s4.data.dmem (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8) := fun j hj ↦ by
    by_cases hf : InRange (sp - 80#64) 88 (sp - BitVec.ofNat 64 (startDepth rt) + BitVec.ofNat 64 j)
    · obtain ⟨he, hlt⟩ := eq_add_of_inRange hf
      rw [he]; exact hT66.mapped _ hlt
    · rw [hso4 _ hf, hmem3 _ (.inl (hstk _ (inRange_ofNat hj (by omega))))]
      exact common.stack.mapped j hj
  have hcnt4 : Mapped s4.data.dmem tp 8 := mp_tr hw3'.1 (by decide) fun q hq ↦
    hso4 q fun hf ↦ hap q (off_tp (in_wide hq (by decide))) (hfr q hf)
  have hD4 : Mapped s4.data.dmem (addrOf dtorsKeyLabel) 8 := mp_tr hD3 (by decide) fun q hq ↦
    hso4 q fun hf ↦ hap q (off_dtors hq) (hfr q hf)
  obtain ⟨common4, boxW4, hooks4, record4, current4⟩ := facts_call htls hwa (fun q hq _ ↦ hoff4 q hq) hmap4 hcnt4
    hD4 common boxW hooks record current
  -- 66: the call of `free` through its GOT slot
  rcases tgot_upto_st hsys hsp hlib hy hFW hstk hap hG hI hcnt hown hpl tsFree66 callLeaf_sites.2.2.2.2.2.1
      (by decide) (by simp [startRtSyms]) hT66 common4.stack common4.image common4.rtGot common4.gotNoWrap hp4 hm4M hc4
      (hd4 hd3) with
    hrun | ⟨m5, s5, hm5, hm5M, hce, hp5, hc5, hd5, hst5, hdk5⟩
  · exact .inl hrun
  have hL5 := StageLib.pure (j' := 15) hsys hsp hIB hdo hbo (by decide) hp4.1.1.1 hm5 hm5M hp5.1.1.2.1 hst5 hdk5 hL4
  obtain ⟨common5, boxW5, hooks5, record5, current5⟩ := facts_frame htls hwa hap hce.2.2.2.2.2.1
    hce.2.2.2.2.2.2.2 common4 boxW4 hooks4 record4 current4
  have hreg5 : ∀ g, g ≠ .rsp → reg s5.data g = reg s4.data g := hce.2.2.2.1
  exact .inr (.inr ⟨15, s5, m5, by decide, by omega, hm5M, hp5, StartAt.atFree hpl common5 hce.1 hce.2.1
    (by rw [hce.2.2.1, hT66.rsp, BitVec.add_sub_cancel]) ((hreg5 .rbp (by decide)).trans hT66.rbp)
    ((hreg5 .rbx (by decide)).trans (hsv4.1.trans ((hreg3 .rbx (by decide) (by decide)).trans rbx)))
    ((hreg5 .rdi (by decide)).trans (hrdi4.trans ((hreg3 .rbx (by decide) (by decide)).trans rbx)))
    ((hreg5 .r12 (by decide)).trans (hsv4.2.1.trans ((hregs3 .r12).trans h12)))
    ((hreg5 .r14 (by decide)).trans (hsv4.2.2.2.1.trans ((hregs3 .r14).trans h14)))
    ((hreg5 .r15 (by decide)).trans (hsv4.2.2.2.2.trans ((hregs3 .r15).trans h15)))
    (hce.2.2.2.2.1.trans (hdf4.trans (hdf3.trans (hdf2.trans (hdf1.trans df))))) boxW5 hooks5 current5 record5
    hc5 hd5, hL5⟩)

end

end ProverAsm.Threads.Start
