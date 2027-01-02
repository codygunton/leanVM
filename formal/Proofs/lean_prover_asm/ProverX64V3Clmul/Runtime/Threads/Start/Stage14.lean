import ProverX64V3Clmul.Runtime.Threads.Start.Stage9
import ProverX64V3Clmul.Runtime.Threads.Start.TlsCall

/-!
# The start's third stage: the call of `__tls_get_addr` (threads, a thread's start)

`tplt_upto` is a direct call of `__tls_get_addr` through its stub at `thread_start`'s frame, from the call instruction
to the library's entry: the call instruction and the stub (`plt_stub`), a run on the frame carried by `frun_upto`. The
library's step is taken alone by `lcall_upto` (`tls_at`, `tls_atom`), since it may write the thread's `errno` word.

`adv_at14`: from the call at 14 (`StartAt.at14`, stage `2`), the TLS call returns to 15 (`StartAt.at15`, stage `3`,
RAX the thread's block), or the start runs at `M`. The `errno` word is none of the stage's facts' regions
(`factsOff_errno`, from `StartWordsApart`) and none of the count's bytes, so the facts and the count are carried
(`FactsOff`, `common_trX`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

/-- **A call of `__tls_get_addr` through its stub at `thread_start`'s frame, up to `M`** (`plt_stub` by `frun_upto`):
at `j`, from the state `s1` at a position at `m1`, the stub placed at `ks`: the start runs at `M`, or at `m2` it
stands at `__tls_get_addr`'s entry (`CallEnd`), the count its `v` references plus the others', `DTORS` still set if it
was; thread `i` stood at states of `Inv` off the library's places from `m1` up to `m2`, and its steps kept `DTORS`'
bytes (`DKept`). -/
theorem tplt_upto (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : TextOk lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {num nl : Nat} {o : Nat → Nat} {M : Nat}
    (hy : StartHyp Call Lg R tp (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWr L i box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M) (hI : InvOk lib sp Inv)
    (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    {ks : Nat} (hstub : Placed tlsStubCode ks)
    {k j : Nat} (hpl : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k) {S' : Sym.SState}
    (hw : Sym.run ProverX64V3Clmul.Runtime.ThreadStart.code ProverX64V3Clmul.Runtime.ThreadStart.jumpTargets
      ((j + 1) :: ThreadStart.tOff) j (cPlt 88 8) = some [⟨[], S', .call "__tls_get_addr@PLT" (j + 1)⟩])
    (hcl : CallLeaf S' 8) (hj : j ∉ (j + 1) :: ThreadStart.tOff)
    {s1 : MachineState} {m1 : Nat} (hT : ThreadStart.TAt k (sp - 80#64) j s1)
    (hstack : StartStack s1.data.dmem rt sp)
    (hrt : ∀ l ∈ startRtSyms, WordAt s1.data.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat)
    (hp1 : SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s1 m1) (hm1M : m1 ≤ M) {v : Nat}
    (hc1 : WordAt ((r.s m1).view (arch lib Call Spawn) i) tp 8 (v + o m1)) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m2 s2, m1 ≤ m2 ∧ m2 ≤ M ∧ CallEnd k j (sp - 80#64) 88 8 (Kraken.label! "__tls_get_addr") s1 s2 ∧
        SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s2 m2 ∧
        WordAt ((r.s m2).view (arch lib Call Spawn) i) tp 8 (v + o m2) ∧
        (¬ WordAt ((r.s m1).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m2).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        (∀ j, m1 ≤ j → j < m2 → StandsAt r i (fun s ↦ Inv s ∧ ¬ lib s.pc) j) ∧ DKept r i m1 m2 := by
  obtain ⟨hfr, -, hnwf⟩ := tFrame hstack
  have hls : "__tls_get_addr" ∈ startRtSyms := by simp [startRtSyms]
  have hgK : ∀ q, InRange (gotAddr "__tls_get_addr") 8 q → KO L i box tp dp p wp np nl num q := fun q hq ↦
    ko_img (.inr (.inl ⟨_, hls, hq⟩))
  exact frun_upto_st hsys hsp hy hap hfr hG.prog hcnt hown
    (plt_stub (W := fun _ ↦ False) (Ok₀ := TsBox) hlib hy hstub hpl hw hj hcl hT.pc hT.rsp hnwf
      (fun q hq ↦ hstk q (hfr q hq)) hT.mapped (hrt _ hls) (fun q hq hf ↦ hap q (hgK q hq).2 (hfr q hf))
      (fun q hq ↦ (hgK q hq).1)
      (fun q hq hin ↦ hq.elim (fun hF ↦ hFW q (.inl (hstk q (hfr q hin))) hF) (· hin))
      (fun q hq hd ↦ hap q (off_dtors hd) (hfr q hq)) (ThreadStart.tsOk hpl)
      (fun _ h ↦ .inr (.inl h.code)) (fun s h ↦ ⟨hI.code s h, h.not_lib hlib⟩)
      (fun st h ↦ ⟨by rw [h.1]; exact stub_place hstub, hI.stub ks st hstub h.1 (by
        rw [h.2.2.1, hT.rsp]; unfold InRange; bv_omega), by rw [h.1]; exact not_lib_stub hlib hstub⟩))
    hp1 hm1M hc1

/-- **Stage `2` advances**: the TLS call at 14 (`tplt_upto`, then `lcall_upto_w` with `tls_at` and `tls_atom`) to its
return at 15 (stage `3`, RAX the thread's block), or the start runs at `M`; the call keeps the library's state
(`call_keeps`, by `TlsCalls`), so `StageLib`. -/
theorem adv_at14 (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : TextOk lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat} {M : Nat}
    {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop}
    (hL : StartLibs lib Call Spawn rt L.errnoOff B K Lg)
    (hy : StartHyp Call Lg R tp (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWr L i box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp) (htls : StartTlsIn L i tb)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hwa : StartWordsApart L i tb box tp dp p wp np nl num) (htbL : tb = (L.tb i))
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M) (hI : InvOk lib sp Inv)
    (hcnt : CountOn r i F tp o n M) (hnr : StartNoRead r i F L box n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    (hstko : ∀ g q, StkOf L i q → ¬ Call.own g q)
    (hEo : ∀ g q, InRange ((L.tb i) + L.errnoOff) 4 q → ¬ Call.own g q)
    {ks : Nat} (hstub : Placed tlsStubCode ks) (hIB : ∀ s, Inv s → BoxLive sp s)
    (hdo : DtorsOthers r i F K n M) (hbo : BoxOthers r i F sp box B n M) :
    AdvanceL r i n tb F (StartRd L i box tp dp p wp np nl num) (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o
      K B M 2 := by
  subst htbL
  intro s m hmM hp hs hL0
  cases hs with
  | @at14 _ _ k hpl common pc rsp rbp rbx r15 rdi df boxW tls record count =>
  obtain ⟨hfr, hmf, -⟩ := tFrame common.stack
  have hT : ThreadStart.TAt k (sp - 80#64) 14 s := ⟨pc, rsp, rbp, hmf⟩
  -- the `tls_index` at RDI: an image word, kept, off the frame
  have hcur : currentTlsIndexLabel ∈ threadTlsIndexes := by simp [threadTlsIndexes]
  have hidxR : ∀ q, InRange (reg s.data .rdi) 16 q → KO L i box tp dp p wp np nl num q := fun q hq ↦
    ko_img (.inr (.inr (.inr (.inr (.inl ⟨_, hcur, by rw [rdi] at hq; exact hq⟩)))))
  have hi8 : ∀ x < 8, InRange (reg s.data .rdi) 16 (reg s.data .rdi + 8#64 + BitVec.ofNat 64 x) := fun x hx ↦
    in_sub (o := 8) (LibcWitness.inRange_ofNat hx (by decide)) (by decide) (by decide)
  -- the call instruction and the stub, to `__tls_get_addr`'s entry
  rcases tplt_upto hsys hsp hlib hy hFW hstk hap hG hI hcnt hown hstub hpl tsTls14 callLeaf_sites.1 (by decide) hT
      common.stack common.rtGot hp hmM count with
    hrun | ⟨m2, s2, hm2, hm2M, hce, hp2, hc2, -, hst2, hd2⟩
  · exact .inl hrun
  have hL2 := StageLib.span (j' := 2) (fun s h ↦ hIB s h.1) hdo hbo (Nat.le_refl _) hp.1.1.1 hm2 hm2M
    hp2.1.1.2.1 (ownOn_pure hsys hsp hst2 hd2) hst2 hL0
  -- the library's step
  have hlf : Kraken.label! "__tls_get_addr" ≠ Kraken.label! glibcAlloc.free := fun e ↦
    hL.startApart.2 (Kraken.label! glibcAlloc.free) (by simp [startHeapAddrs]) (by rw [← e]; simp)
  let Wn : BitVec 64 → Prop := InRange ((L.tb i) + L.errnoOff) 4
  let Qp : MachineData → Prop := fun m' ↦ (∀ r, calleeSaved r = true → reg m' r = reg s.data r) ∧ m'.df = false ∧
    (∀ q, StkOf L i q → (s.data.dmem.get? q).isSome → (m'.dmem.get? q).isSome) ∧
    reg m' .rax = (L.tb i) + BitVec.ofNat 64 (wordOf s.data.dmem (reg s.data .rdi + 8#64) 8)
  have hy' := hy.mono_lg (Lg' := fun g ↦ Lg g ∧ True) fun _ h ↦ h.1
  have hcall : ∀ (hsite : SiteOk L i rt (sp - 80#64) 88 8 s),
      Lift.StepA lib Call Spawn (L.tb i) (callF F L i rt s.data Wn) (callW L i box)
        (StartRd L i box tp dp p wp np nl num) R (fun g ↦ Lg g ∧ True) s2
        (LibBack k 14 rt.budget s.data (StkOf L i) Wn Qp) := fun hsite ↦ by
        have hnot : ∀ q, KO L i box tp dp p wp np nl num q → ¬ InRange (sp - 80#64) 88 q := fun q hq hf ↦
          hap q hq.2 (hfr q hf)
        refine ⟨DrainWalk.stepAt_mono (fun st'' ⟨h1, h2, h3, h4, h5, h6, h7, d, hd, hrax⟩ ↦
            ⟨h1, h2, h3, h4, h5, h6, h7, hrax.trans (by
              rw [DrainWalk.wordOf_tr (d' := d) (d := s.data.dmem) fun x hx ↦
                (hy.keep _ _ hd _ (hidxR _ (hi8 x hx)).1).trans
                  (hce.2.2.2.2.2.1 _ (hnot _ (hidxR _ (hi8 x hx))))])⟩)
            (tls_at hL.tls hy' hL.tlsLib hL.tls_ne_sys
              (fun g _ g' st' o hpc hS ↦ (hL.spawnOff _ _ _ _ _ _ hS).2.1 hpc) (fun g h ↦ hL.ok g h.1) hstko
              (fun q hq hc ↦ hq.elim (fun hF ↦ hFW q (.inl (hstk q (callStk_reg common.stack rsp hc))) hF)
                fun h ↦ h.1 hc) hEo
              (fun q hq he ↦ hq.elim (fun hF ↦ hFW q (.inr (.inr (.inr (.inr (.inr (.inr (.inr he))))))) hF)
                fun h ↦ h.2.1 he) hsite hce
              (fun g d _ hd ↦ by
                have hm := common.roMapped.1 currentTlsIndexLabel hcur
                rw [rdi]
                refine ⟨mp_tr hm.1 (by decide) fun q hq ↦ ?_, hm.2⟩
                have hq' : InRange (reg s.data .rdi) 16 q := by rw [rdi]; exact hq
                exact (hy.keep _ _ hd _ (hidxR _ hq').1).trans (hce.2.2.2.2.2.1 _ (hnot _ (hidxR _ hq'))))),
          tls_atom hL.tls hy' hsite hce (hce.1 ▸ hL.tlsLib) (fun q hq ↦ (hidxR q hq).1) (fun _ h ↦ .inr (.inr h))
            (fun _ h ↦ .inl h)⟩
  rcases lcall_upto_w (Kx := fun _ ↦ True) (Wn := Wn) (Qp := Qp) (Lw := fun _ ↦ True) hsys hsp hy hstk hap hwa hG hI
      hcnt hnr hown hL.tlsLib hlf (tFrame common.stack).1 (tFrame common.stack).2.2 (Nat.le_refl _) (by decide)
      (e := 72) (by decide) (by decide) hT.rsp (by rw [hT.rsp]; bv_omega) common.stack df common.dtors hce hp2 hm2M
      hc2 (fun _ _ _ ↦ trivial) (fun _ h ↦ .inr h) (fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)
      (fun hs ↦ ⟨stepAt_true (hcall hs).1, (hcall hs).2⟩) (fun _ _ _ _ ↦ trivial) with
    hrun | ⟨m3, s3, hm3, hm3M, hback, hp3, hoff3, -, hmap3, hc3, -, hD3, hst3, hd3, hno3, -, hlp3⟩
  · exact .inl hrun
  -- the call kept the library's state
  have hsite : SiteOk L i rt (sp - 80#64) 88 8 s :=
    siteOk_of hstk common.stack (tFrame common.stack).1 (tFrame common.stack).2.2 (Nat.le_refl _) (by decide)
      hT.rsp (e := 72) (by rw [hT.rsp]; bv_omega) (by decide) (by decide) df
  obtain ⟨l, hkept, -, -⟩ := hlp3 (fun g g' _ ↦ LiveKept B K (fun _ ↦ False) g g') fun g d hg _ hd ↦
    call_keeps ((hL.tls (L.tb i) g (view s2 d) hce.1).2.2)
      ((((hcall hsite).1.resolve_left fun h ↦ h.1 (hce.1 ▸ hL.tlsLib)).2.2 g d hg hd).2.2.2.2.2.2
        (fun _ _ ↦ True) fun _ _ _ _ _ ↦ trivial)
  have hL3 := StageLib.span (j' := 3) hIB hdo hbo (by decide) hp2.1.1.1 (by omega) (by omega) hp3.1.1.2.1
    (ownOn_call (D := fun _ ↦ False) hm3 hno3 hd3 hkept fun _ h ↦ h.elim) (fun k h1 h2 ↦ hst3 k h1 (by omega)) hL2
  -- back at 15, on the view: the facts carried off the `errno` word
  have hX := factsOff_errno hwa
  have hXt := (errno_pairs hwa).1
  have htm : ∀ w ∈ startTlsWords, Mapped ((r.s (m3 + 1)).view (arch lib Call Spawn) i)
      (blockOf (L.tb i) (addrOf w.1)) w.2 := fun w hw ↦
    mp_tr (common.tlsMap w hw).1 (by have := (common.tlsMap w hw).2; unfold NoWrap at this; omega)
      fun q hq ↦ hoff3 q (ko_tls (htls w hw q hq)) (hXt w hw q hq)
  have hsv : ∀ g, calleeSaved g = true → reg s3.data g = reg s.data g := hback.post.1
  have hrax : reg s3.data .rax = (L.tb i) := by
    rw [hback.post.2.2.2, rdi, (common.image.2.2.2 currentTlsIndexLabel hcur).2]
    simp
  exact .inr (.inr ⟨3, _, m3 + 1, by decide, by omega, by omega, hp3,
    StartAt.at15 hpl (common_trX hX hoff3 common htm hmap3 hc3.1 hD3) hback.pc (hback.rsp.trans rsp)
      ((hsv .rbp rfl).trans rbp) ((hsv .rbx rfl).trans rbx) ((hsv .r15 rfl).trans r15) hrax hback.post.2.1
      (box_trX hX hoff3 (errno_box hwa) boxW) (fresh_trX hoff3 htls hXt tls) (record_trX hX hoff3 record) hc3, hL3⟩)

end

end ProverAsm.Threads.Start
