import ProverX64V3Clmul.Runtime.Threads.Start.StageKit

/-!
# The start's fourth stage: `CURRENT` and `ID` of a new thread (threads, a thread's start)

`adv_at15`: from `CURRENT`'s test (15, `StartAt.at15`, stage `3`, RAX the thread's block `tb`), `CURRENT` is `0`
(`FreshTls`), so `cur_run` goes on to 18 (not to the abort at 104); `ID`'s load (18) finds `0`, the handle's id is read
(19), and `id_run` goes to the id's store (85, `StartAt.at85`, stage `4`; not to 104 nor to 24). Or the start runs at
`M`. No step of this stage writes a byte off the frame: the accesses at 15, 18 and 19 only read (`word_upto`,
`ro_upto`), so every fact of the stage is carried.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Runtime.LibcWitness (inRange_ofNat eq_add_of_inRange)

/-- A word read as `0` is `0`. -/
theorem ofNat_word_zero {d : DataMem} {a : BitVec 64} (h : WordAt d a 8 0) :
    BitVec.ofNat 64 (wordOf d a 8) = 0#64 := by
  rw [h.2]

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

/-- **Stage `3` advances**: from `CURRENT`'s test (15), the new thread's `CURRENT` and `ID` both `0`, to the id's store
(85, stage `4`), or the start runs at `M`; its steps, off the library's places, keep `StageLib`. -/
theorem adv_at15 (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : TextOk lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat} {M : Nat}
    {K : G → Nat → Prop} {B : G → BitVec 64 → Nat → Prop}
    (hy : StartHyp Call Lg R tp (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWr L i box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp) (htls : StartTlsIn L i tb)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num) (hca : StartCountApart L i box tp dp p wp np nl num)
    (hwa : StartWordsApart L i tb box tp dp p wp np nl num)
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M) (hI : InvOk lib sp Inv)
    (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q) (hIB : ∀ s, Inv s → BoxLive sp s)
    (hdo : DtorsOthers r i F K n M) (hbo : BoxOthers r i F sp box B n M) :
    AdvanceL r i n tb F (StartRd L i box tp dp p wp np nl num) (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o
      K B M 3 := by
  intro s m hmM hp hs hL0
  cases hs with
  | @at15 _ _ k hpl common pc rsp rbp rbx r15 rax df boxW tls record count =>
  have hIl : ∀ s, TsBox s.pc → Inv s ∧ ¬ lib s.pc := fun s h ↦ ⟨hI.code s h, h.not_lib hlib⟩
  obtain ⟨hfr, hmf, hnwf⟩ := tFrame common.stack
  have hoffF : ∀ q, KO L i box tp dp p wp np nl num q → ¬ InRange (sp - 80#64) 88 q := fun q hq hf ↦
    hap q hq.2 (hfr q hf)
  have hmemT : ∀ w ∈ startTlsWords, (∀ q, InRange (blockOf tb (addrOf w.1)) w.2 q →
      KO L i box tp dp p wp np nl num q) := fun w hw q hq ↦ ko_tls (htls w hw q hq)
  have hc0 : (currentDtpoffLabel, 8) ∈ startTlsWords := List.mem_cons_self
  have hi0 : (startIdDtpoffLabel, 8) ∈ startTlsWords := List.mem_cons_of_mem _ List.mem_cons_self
  -- 15: `CURRENT`'s test, `0`
  have hb15 := ThreadStart.tls15_run hpl pc (a := blockOf tb (addrOf currentDtpoffLabel))
    (congrArg (· + addrOf currentDtpoffLabel) rax)
    (common.tlsMap _ hc0).1 (common.tlsMap _ hc0).2
  rcases word_upto_st hsys hsp hlib hy hG.prog hcnt hown hFW hca (fun q h ↦ (hmemT _ hc0 q h).1)
      (fun q h ↦ .inr (.inl (htls _ hc0 q h))) (hwa.tls_dtors _ hc0) (fun _ h ↦ h.code) hIl hb15 hp hmM
      count with
    hrun | ⟨m1, s1, hm1, hm1M, ⟨hpc1, hzf1, hregs1, hdf1, hmem1⟩, hp1, hc1, -, hst1, hd1⟩
  · exact .inl hrun
  have hL1 := StageLib.pure (j' := 3) hsys hsp hIB hdo hbo (Nat.le_refl _) hp.1.1.1 hm1 hm1M hp1.1.1.2.1 hst1 hd1 hL0
  have hz1 : s1.data.status.zf = true := by rw [hzf1, tls.1.2]; rfl
  -- 16: to 18, `CURRENT` being `0`
  have hu16 : ThreadStart.TAt k (sp - 80#64) 16 s1 :=
    ⟨hpc1.trans (congrArg Host.addrOf (by omega)), by show reg s1.data .rsp = _; rw [hregs1]; exact rsp,
      by rw [hregs1]; exact rbp, fun j hj ↦ by rw [hmem1]; exact hmf j hj⟩
  rcases fr_upto_st hsys hsp hlib hy hG.prog hcnt hown hFW hstk hap hfr (fun _ h ↦ h.code) hIl
      (eventually_keepOk (ThreadStart.cur_run hpl hnwf hu16)) hp1 hm1M hc1 with
    hrun | ⟨m2, s2, hm2, hm2M, ⟨hend2, hso2⟩, hp2, hc2, -, hst2, hd2⟩
  · exact .inl hrun
  have hL2 := StageLib.pure (j' := 3) hsys hsp hIB hdo hbo (Nat.le_refl _) hp1.1.1.1 hm2 hm2M hp2.1.1.2.1 hst2 hd2
    hL1
  rcases hend2 with ⟨-, hbad⟩ | ⟨hT2, -, hrbx2, -, -, hr142, hr152, hrax2, hdf2⟩
  · exact absurd hz1 (by rw [hbad]; decide)
  have hout2 : ∀ q, ¬ InRange (sp - 80#64) 88 q → s2.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦
    (hso2 q hq).trans (hmem1 q)
  have hrax2' : reg s2.data .rax = tb := hrax2.trans ((hregs1 .rax).trans rax)
  -- 18: `ID`'s load, `0`
  have hmapI : Mapped s2.data.dmem (blockOf tb (addrOf startIdDtpoffLabel)) 8 := fun j hj ↦ by
    have hq : InRange (blockOf tb (addrOf startIdDtpoffLabel)) 8 (blockOf tb (addrOf startIdDtpoffLabel) +
      BitVec.ofNat 64 j) := inRange_ofNat hj (by decide)
    rw [hout2 _ (hoffF _ (hmemT _ hi0 _ hq))]; exact (common.tlsMap _ hi0).1 j hj
  have hb18 := ThreadStart.tls18_run hpl (hT2.pc) (a := blockOf tb (addrOf startIdDtpoffLabel))
    (congrArg (· + addrOf ThreadStart.idDtpoffLabel) hrax2') hmapI (common.tlsMap _ hi0).2
  rcases word_upto_st hsys hsp hlib hy hG.prog hcnt hown hFW hca (fun q h ↦ (hmemT _ hi0 q h).1)
      (fun q h ↦ .inr (.inl (htls _ hi0 q h))) (hwa.tls_dtors _ hi0) (fun _ h ↦ h.code) hIl hb18 hp2
      hm2M hc2 with
    hrun | ⟨m3, s3, hm3, hm3M, ⟨hpc3, hrdx3, hregs3, hdf3, hmem3⟩, hp3, hc3, -, hst3, hd3⟩
  · exact .inl hrun
  have hL3 := StageLib.pure (j' := 3) hsys hsp hIB hdo hbo (Nat.le_refl _) hp2.1.1.1 hm3 hm3M hp3.1.1.2.1 hst3 hd3
    hL2
  have hrdx3' : reg s3.data .rdx = 0#64 := by
    rw [hrdx3]
    exact ofNat_word_zero (wa_tr tls.2.1 (by decide) fun q hq ↦ hout2 q (hoffF q (hmemT _ hi0 q hq)))
  -- 19: the handle's id into RCX
  have hnwW : NoWrap (tp + 16#64) 24 := by
    have := common.handle.arcNoWrap; unfold NoWrap at *; bv_omega
  have hwords3 : Mapped s3.data.dmem (tp + 16#64) 24 := fun j hj ↦ by
    have hq : InRange (tp + 16#64) 24 (tp + 16#64 + BitVec.ofNat 64 j) := inRange_ofNat hj (by decide)
    rw [hmem3, hout2 _ (hoffF _ (ko_words hq))]; exact common.handle.words j hj
  have hb19 := ThreadStart.id19_run hpl (hpc3.trans (congrArg Host.addrOf (by omega)))
    (by rw [hregs3 .r15 (by decide), hr152, hregs1, r15]) hwords3 hnwW
  rcases ro_upto_st hsys hsp hlib hy hG.prog hcnt hown (fun q h ↦ (ko_words h).1) (fun _ h ↦ h.code) hIl
      hb19 hp3 hm3M hc3 with
    hrun | ⟨m4, s4, hm4, hm4M, ⟨hpc4, -, hregs4, hdf4, hmem4⟩, hp4, hc4, -, hst4, hd4⟩
  · exact .inl hrun
  have hL4 := StageLib.pure (j' := 3) hsys hsp hIB hdo hbo (Nat.le_refl _) hp3.1.1.1 hm4 hm4M hp4.1.1.2.1 hst4 hd4
    hL3
  -- 20: to 85, `ID` being `0`
  have hreg4 : ∀ g, g ≠ .rcx → g ≠ .rdx → reg s4.data g = reg s2.data g := fun g h1 h2 ↦
    (hregs4 g h1).trans (hregs3 g h2)
  have hu20 : ThreadStart.TAt k (sp - 80#64) 20 s4 :=
    ⟨hpc4, by show reg s4.data .rsp = _; rw [hreg4 .rsp (by decide) (by decide)]; exact hT2.rsp,
      by rw [hreg4 .rbp (by decide) (by decide)]; exact hT2.rbp,
      fun j hj ↦ by rw [hmem4, hmem3]; exact hT2.mapped j hj⟩
  have hrdx4 : reg s4.data .rdx = 0#64 := (hregs4 .rdx (by decide)).trans hrdx3'
  rcases fr_upto_st hsys hsp hlib hy hG.prog hcnt hown hFW hstk hap hfr (fun _ h ↦ h.code) hIl
      (eventually_keepOk (ThreadStart.id_run hpl hnwf hu20)) hp4 hm4M hc4 with
    hrun | ⟨m5, s5, hm5, hm5M, ⟨hend5, hso5⟩, hp5, hc5, -, hst5, hd5⟩
  · exact .inl hrun
  rcases hend5 with ⟨hT5, -, hsv5, hrax5, hdf5⟩ | ⟨-, hbad, -⟩ | ⟨-, ⟨hbad, -⟩, -⟩
  rotate_left
  · exact absurd hrdx4 hbad
  · exact absurd hrdx4 hbad
  refine .inr (.inr ⟨4, s5, m5, by decide, by omega, hm5M, hp5, ?_,
    StageLib.pure hsys hsp hIB hdo hbo (by decide) hp4.1.1.1 hm5 hm5M hp5.1.1.2.1 hst5 hd5 hL4⟩)
  have hout5 : ∀ q, ¬ InRange (sp - 80#64) 88 q → s5.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦
    (hso5 q hq).trans ((hmem4 q).trans ((hmem3 q).trans (hout2 q hq)))
  have hoff : ∀ q, KO L i box tp dp p wp np nl num q → s5.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦
    hout5 q (hoffF q hq)
  have hcnt5 : Mapped s5.data.dmem tp 8 := fun j hj ↦ by
    rw [hout5 _ fun hf ↦ hap _ (off_tp (in_wide (inRange_ofNat hj (by decide)) (by decide))) (hfr _ hf)]
    exact common.handle.cnt j hj
  have hmap5 : Mapped s5.data.dmem (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8) := fun j hj ↦ by
    by_cases hf : InRange (sp - 80#64) 88 (sp - BitVec.ofNat 64 (startDepth rt) + BitVec.ofNat 64 j)
    · obtain ⟨he, hlt⟩ := eq_add_of_inRange hf
      rw [he]; exact hT5.mapped _ hlt
    · rw [hout5 _ hf]; exact common.stack.mapped j hj
  have hrbx5 : reg s5.data .rbx = box :=
    hsv5.1.trans ((hreg4 .rbx (by decide) (by decide)).trans (hrbx2.trans ((hregs1 .rbx).trans rbx)))
  have hr145 : reg s5.data .r14 = tb :=
    hsv5.2.2.2.1.trans ((hreg4 .r14 (by decide) (by decide)).trans (hr142.trans ((hregs1 .rax).trans rax)))
  have hr155 : reg s5.data .r15 = tp :=
    hsv5.2.2.2.2.trans ((hreg4 .r15 (by decide) (by decide)).trans (hr152.trans ((hregs1 .r15).trans r15)))
  have hrax5' : reg s5.data .rax = blockOf tb (addrOf startIdDtpoffLabel) :=
    hrax5.trans (congrArg (· + addrOf ThreadStart.idDtpoffLabel)
      ((hreg4 .rax (by decide) (by decide)).trans hrax2'))
  have hD5 : Mapped s5.data.dmem (addrOf dtorsKeyLabel) 8 := mp_tr common.dtors (by decide) fun q hq ↦
    hout5 q fun hf ↦ hap q (off_dtors hq) (hfr q hf)
  exact StartAt.at85 hpl (common_tr hoff common htls hmap5 hcnt5 hD5) hT5.pc hT5.rsp hT5.rbp hrbx5 hr145 hr155
    hrax5'
    (hdf5.trans (hdf4.trans (hdf3.trans (hdf2.trans (hdf1.trans df))))) (box_tr hoff boxW) (fresh_tr hoff htls tls)
    (record_tr hoff record) hc5

end

end ProverAsm.Threads.Start
