import ProverX64V3Clmul.Runtime.Threads.Start.Stage0

/-!
# The start's second stage: the handle's reference for `CURRENT` (threads, a thread's start)

`adv_at8`: from `thread_start`'s directive 8 (`StartAt.at8`, stage `1`), the box's first load (8, the handle into
R15, `box8_run`), the handle's `lock incq` (9, `rmw_upto`: the count goes from `1 + c` to `2 + c`) and the segment
after it (`inc_run`) bring the thread to the call of `__tls_get_addr` (14, `StartAt.at14`, stage `2`), or it runs
at `M`. The count stays below `2 ^ 63` (`x0 + 3 < 2 ^ 63`, the others' references never growing: `countOn_le`), so
the overflow's `ud2` (99) is not reached. The count's 8 bytes are none of the kept bytes (`StartCountApart`), so
the `lock incq` changes none of the facts the stage carries.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Runtime.LibcWitness (inRange_ofNat eq_add_of_inRange)

/-- The box's 24 bytes are mapped: its three words. -/
theorem StartBox.mapped [Kraken.Labels] {d : DataMem} {box t dp p : BitVec 64} {num : Nat}
    (h : StartBox d box t dp p num) : Mapped d box 24 := fun j hj ↦ by
  by_cases h8 : j < 8
  · exact h.handle.1 j h8
  by_cases h16 : j < 16
  · have := h.data.1 (j - 8) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (j - 8) = j by omega] at this
  · have := h.vtable.1 (j - 16) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + (j - 16) = j by omega] at this

/-- A word read at offset `0` is its value. -/
theorem ofNat_word0 {d : DataMem} {a t : BitVec 64} (h : WordAt d a 8 t.toNat) :
    BitVec.ofNat 64 (wordOf d (a + BitVec.ofNat 64 0) 8) = t := by
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h.2]
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt t.isLt)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

/-- **The others hold no more references than at `n`** (`CountOn`: `o` never grows while thread `i` keeps `F`). -/
theorem countOn_le {r : Run (arch lib Call Spawn)} {i : Nat} {tp : BitVec 64} {o : Nat → Nat} {n M : Nat}
    (hc : CountOn r i F tp o n M) : ∀ e, n + e ≤ M → Lift.Quiet r i F n (n + e) → o (n + e) ≤ o n
  | 0, _, _ => Nat.le_refl _
  | e + 1, hM, hq => by
    have h1 := countOn_le hc e (by omega) (hq.mono (by omega))
    have h2 := (hc (n + e) (by omega) (by omega) (hq.mono (by omega))).1
    rw [show n + (e + 1) = n + e + 1 by omega]
    omega

/-- **Stage `1` advances**: from directive 8, the box's load, the handle's `lock incq` and the segment after it to
the call of `__tls_get_addr` (14, stage `2`), or the start runs at `M`; its steps, off the library's places, keep
`StageLib`. -/
theorem adv_at8 (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : TextOk lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat} {M : Nat}
    {K : G → Nat → Prop} {B : G → BitVec 64 → Nat → Prop}
    (hy : StartHyp Call Lg R tp (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWrO L i tb box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp) (htls : StartTlsIn L i tb)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num) (hca : StartCountApart L i box tp dp p wp np nl num)
    (hwa : StartWordsApart L i tb box tp dp p wp np nl num)
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M) (hI : InvOk lib sp Inv)
    (hIB : ∀ s, Inv s → BoxLive sp s) (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q) (hox : o n ≤ x0) (hx0 : x0 + 3 < 2 ^ 63)
    (hdo : DtorsOthers r i F K n M) (hbo : BoxOthers r i F sp box B n M) :
    AdvanceL r i n tb F (StartRd L i box tp dp p wp np nl num) (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o
      K B M 1 := by
  intro s m hmM hp hs hL
  cases hs with
  | @at8 _ _ k hpl common pc rsp rbp rdi df boxW tls record count =>
  have hnm : n ≤ m := hp.1.1.1
  have hnw := common.stack.noWrap
  unfold NoWrap at hnw
  have hD : 80 ≤ startDepth rt := by unfold startDepth startFrames; omega
  have hfb : ∀ j < 88, InRange (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8)
      (sp - 80#64 + BitVec.ofNat 64 j) := by
    intro j hj
    unfold InRange
    bv_omega
  have hfr : ∀ q, InRange (sp - 80#64) 88 q →
      InRange (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8) q := fun q hq ↦ by
    obtain ⟨he, hlt⟩ := eq_add_of_inRange hq
    rw [he]; exact hfb _ hlt
  have hnwf : (sp - 80#64).toNat + 88 ≤ 2 ^ 64 := by bv_omega
  -- the stack's bytes are kept, none of them the count's
  have hstkK : ∀ q, InRange (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8) q →
      StartKeptB L i box tp dp p wp np nl num q := fun q hq ↦ .inl (hstk q hq)
  have hnT : ∀ q, StartKeptB L i box tp dp p wp np nl num q → ¬ InRange tp 8 q := fun q hk ht ↦ hca q ht hk
  have hok : ∀ pc, TsBox pc → StartPlace lib pc := fun _ h ↦ .inr (.inl h.code)
  have hIl : ∀ s, TsBox s.pc → Inv s ∧ ¬ lib s.pc := fun s h ↦ ⟨hI.code s h, h.not_lib hlib⟩
  have hIB' : ∀ s, Inv s ∧ ¬ lib s.pc → BoxLive sp s := fun s h ↦ hIB s h.1
  -- 8: the handle into R15
  have hb8 := ThreadStart.box8_run hpl pc rdi boxW.mapped boxW.noWrap
  rcases spos_keep hsys hsp r i n hy.trans hG.prog (F₂ := fun _ ↦ True) (fun _ _ ↦ trivial) hy.keep
      (fun g hg q hq ↦ hy.not_own hg hq) (W := fun _ ↦ False)
      (Lift.eventually_rel (fun _ _ h ↦ h.mono (fun _ h ↦ h) (fun _ h ↦ h)
          (fun q h ↦ .inl (.inr (.inr (.inl h)))) (fun _ h ↦ h))
        (ro_stepP (W' := fun _ ↦ False) hlib hy (fun q h ↦ .inr (.inr (.inl h))) hok
          hIl hb8))
      hp hmM Lift.noReadOn_none with
    hrun | ⟨m1, s1, hm1, hm1M, ⟨hpc1, hr15, hregs1, hdf1, hmem1⟩, hp1, hq1, -, hst1⟩
  · exact .inl hrun
  have hL1 := StageLib.span (j' := 1) hIB' hdo hbo (Nat.le_refl _) hp.1.1.1 hm1 hm1M hp1.1.1.2.1
    (ownOn_pure hsys hsp hst1 (dkept_of hy hG.prog (fun _ _ ↦ trivial) hp.1.1.1 hm1M hq1 hst1)) hst1 hL
  have h15 : reg s1.data .r15 = tp := hr15.trans (ofNat_word0 boxW.handle)
  have hc1 : WordAt ((r.s m1).view (arch lib Call Spawn) i) tp 8 (1 + o m1) := by
    have h := count_keep r i n hcnt (F₂ := fun _ ↦ True) (fun _ _ ↦ trivial) hown hp.1.1.1 1 count (m1 - m)
      (by omega)
    rw [show m + (m1 - m) = m1 by omega] at h
    exact h hp1.1.1.2.1 hq1
  -- 9: the handle's `lock incq`
  have hnw8 : NoWrap tp 8 := by have := common.handle.arcNoWrap; unfold NoWrap at *; omega
  have hf1 : Mapped s1.data.dmem tp 8 := fun j hj ↦ by rw [hmem1]; exact common.handle.cnt j hj
  have hD1 : Mapped s1.data.dmem (addrOf dtorsKeyLabel) 8 := fun j hj ↦ by rw [hmem1]; exact common.dtors j hj
  have hl9 : ¬ lib s1.pc := by rw [hpc1]; exact not_lib_at hlib hpl ThreadStart.code9
  have hst9 := cnt_stepA (lib := lib) (Call := Call) (Spawn := Spawn) (F := F) (Wa := fun _ ↦ False) (tb := tb) hpl
    (.inl ⟨rfl, rfl⟩) hy
    (fun q hF hq ↦ hFW q (.inr (.inr (.inr (.inl hq)))) hF) hpc1 hl9 h15 hf1 hnw8 common.handle.align
  have hsp9 : StepP lib Call Spawn tb F (fun _ ↦ False) (StartRd L i box tp dp p wp np nl num) R Lg
      (StartPlace lib) (fun s ↦ Inv s ∧ ¬ lib s.pc) s1 _ :=
    ⟨⟨hst9.1, Lift.AtomAt.mono (fun _ h ↦ h) (fun q h ↦ .inr (.inr (.inr (.inr (.inl h))))) hst9.2⟩,
      place_code (c := ProverX64V3Clmul.Runtime.ThreadStart.code) (by simp [startCodes]) hpl (by decide +kernel)
        hpc1, hIl _ (by rw [hpc1]; exact ThreadStart.tsBox_of hpl (by decide) (by decide +kernel))⟩
  rcases rmw_upto hsys hsp r i n hlib hy hG.prog hpl ThreadStart.code9 incStep9.1 hsp9 hpc1 (base0 h15) hnw8
      (fun d hd j hj ↦ hy.mapped _ _ hd _ (.inr (inRange_ofNat hj (by decide))) (hf1 j hj)) hp1 hm1M
      Lift.noReadOn_none hcnt hown hc1 (fun q hq hd ↦ (dtors_apart hwa).2.2 _ hd (in_wide hq (by decide))) with
    hrun | ⟨m2', s2, hm2, hm2M, ⟨⟨hpc2, hregs2, hdf2, d2', hR2, hw2', -, hso2⟩, hkept2⟩, hp2, hoeq, d, hxd, hw2, hfl2,
      -, hst2, -, hd2⟩
  · exact .inl hrun
  have hst2' : ∀ k, m1 ≤ k → k < m2' + 1 → StandsAt r i (fun s ↦ Inv s ∧ ¬ lib s.pc) k := fun k h1 h2 ↦
    hst2 k h1 (by omega)
  have hL2 := StageLib.span (j' := 1) hIB' hdo hbo (Nat.le_refl _) hp1.1.1.1 (by omega) (by omega)
    hp2.1.1.2.1 (ownOn_pure hsys hsp hst2' hd2) hst2' hL1
  have hole : o m2' ≤ x0 := by
    have h := countOn_le hcnt (m2' - n) (by omega)
      (by rw [show n + (m2' - n) = m2' by omega]; exact hp2.1.1.2.1.mono (by omega))
    rw [show n + (m2' - n) = m2' by omega] at h
    omega
  obtain ⟨hv2, hsf2, hzf2⟩ := cnt_inc hxd (by omega) incStep9.2.1 incStep9.2.2.1 incStep9.2.2.2 hfl2
  have hc2 : WordAt ((r.s (m2' + 1)).view (arch lib Call Spawn) i) tp 8 (2 + o (m2' + 1)) := by
    rw [hv2] at hw2; rw [hoeq, show 2 + o m2' = 1 + o m2' + 1 by omega]; exact hw2
  -- `DTORS` in `s2`: mapped on the view the step found, and apart from the count
  have hD2 : Mapped s2.data.dmem (addrOf dtorsKeyLabel) 8 := fun j hj ↦ by
    have hq := inRange_ofNat (a := addrOf dtorsKeyLabel) hj (by decide)
    rw [hso2 _ fun ht ↦ (dtors_apart hwa).2.2 _ hq (in_wide ht (by decide))]
    exact hy.mapped _ _ hR2 _ (.inl hq) (hD1 j hj)
  -- the memory of `s2`: the kept bytes as at `s`
  have hmem2 : ∀ q, StartKeptB L i box tp dp p wp np nl num q → s2.data.dmem.get? q = s.data.dmem.get? q :=
    fun q hq ↦ (hkept2 q hq (hnT q hq)).trans (hmem1 q)
  have hmf : Mapped s2.data.dmem (sp - 80#64) 88 := fun j hj ↦ by
    rw [hmem2 _ (hstkK _ (hfb j hj))]
    obtain ⟨he, hlt⟩ := eq_add_of_inRange (hfb j hj)
    rw [he]; exact common.stack.mapped _ hlt
  -- 10: to the call of `__tls_get_addr` (14)
  have hreg2 : ∀ g, g ≠ .r15 → reg s2.data g = reg s.data g := fun g hg ↦ (hregs2 g).trans (hregs1 g hg)
  have hu : ThreadStart.TAt k (sp - 80#64) 10 s2 :=
    ⟨hpc2.trans (congrArg Host.addrOf (by omega)),
      by show reg s2.data .rsp = _; rw [hreg2 .rsp (by decide)]; exact rsp,
      by rw [hreg2 .rbp (by decide)]; exact rbp, hmf⟩
  have hw := eventually_keepOk (ThreadStart.inc_run hpl hnwf hu)
  rcases frame_keep hsys hsp r i n hlib hy hG.prog (b := sp - 80#64) (len := 88)
      (fun q hq ↦ hstk q (hfr q hq)) (fun q hF hq ↦ hFW q (.inl (hstk q (hfr q hq))) hF)
      (fun q hq hd ↦ hap q (off_dtors hd) (hfr q hq))
      (Ok := StartPlace lib) hok hIl hw hp2 hm2M with
    hrun | ⟨m3, s3, hm3, hm3M, ⟨hend, hso⟩, hp3, hq3, -, hst3⟩
  · exact .inl hrun
  rcases hend with ⟨-, hbad⟩ | ⟨hT, -, hrbx, -, -, -, hr15', hrdi3, hdf3⟩
  · exact absurd hbad (by rw [hsf2, hzf2]; simp)
  have hd3 := dkept_of hy hG.prog (fun q hq ↦ .inr fun hf ↦ hap q (off_dtors hq) (hfr q hf)) hp2.1.1.1 hm3M hq3 hst3
  refine .inr (.inr ⟨2, s3, m3, by decide, by omega, hm3M, hp3, ?_,
    StageLib.span hIB' hdo hbo (by decide) hp2.1.1.1 hm3 hm3M hp3.1.1.2.1 (ownOn_pure hsys hsp hst3 hd3) hst3 hL2⟩)
  have hoff : ∀ q, KO L i box tp dp p wp np nl num q → s3.data.dmem.get? q = s.data.dmem.get? q :=
    fun q hq ↦ (hso q fun hf ↦ hap q hq.2 (hfr q hf)).trans (hmem2 q hq.1)
  have hcnt3 : Mapped s3.data.dmem tp 8 := fun j hj ↦ by
    rw [hso _ fun hf ↦ hap _ (off_tp (in_wide (inRange_ofNat hj (by decide)) (by decide))) (hfr _ hf)]
    exact hw2'.1 j hj
  have hmap3 : Mapped s3.data.dmem (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8) := fun j hj ↦ by
    by_cases hf : InRange (sp - 80#64) 88 (sp - BitVec.ofNat 64 (startDepth rt) + BitVec.ofNat 64 j)
    · obtain ⟨he, hlt⟩ := eq_add_of_inRange hf
      rw [he]; exact hT.mapped _ hlt
    · rw [hso _ hf, hmem2 _ (hstkK _ (inRange_ofNat hj (by omega)))]
      exact common.stack.mapped j hj
  have hcount : WordAt ((r.s m3).view (arch lib Call Spawn) i) tp 8 (2 + o m3) := by
    have h := count_keep r i n hcnt (F₂ := fun q ↦ F q ∨ ¬ InRange (sp - 80#64) 88 q)
      (fun q hq ↦ .inr fun hf ↦ hap q (off_tp (in_wide hq (by decide))) (hfr q hf)) hown hp2.1.1.1 2 hc2
      (m3 - (m2' + 1)) (by omega)
    rw [show m2' + 1 + (m3 - (m2' + 1)) = m3 by omega] at h
    exact h hp3.1.1.2.1 hq3
  have hD3 : Mapped s3.data.dmem (addrOf dtorsKeyLabel) 8 := mp_tr hD2 (by decide) fun q hq ↦
    hso q fun hf ↦ hap q (off_dtors hq) (hfr q hf)
  exact StartAt.at14 hpl (common_tr hoff common htls hmap3 hcnt3 hD3) hT.pc hT.rsp hT.rbp
    (hrbx.trans ((hreg2 .rdi (by decide)).trans rdi)) (hr15'.trans ((hregs2 .r15).trans h15)) hrdi3
    (hdf3.trans (hdf2.trans (hdf1.trans df))) (box_tr hoff boxW) (fresh_tr hoff htls tls) (record_tr hoff record)
    hcount

end

end ProverAsm.Threads.Start
