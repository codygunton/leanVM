import ProverX64V3Clmul.Runtime.Threads.Start.Stage10

/-!
# The start's twelfth stage: the name's copy (threads, a thread's start)

`adv_at49`: at `memcpy`'s call (49, `StartAt.at49`, stage `11`) the thread copies the name's first `nameCopy nl`
bytes into the frame's buffer at `sp - 56` (`tcall_upto`, the call's step by `MemCalls` at `rt.loose`,
`LibContracts.mem`: `Site.stepAt_mem` and `Site.atomAt_mem`), and `self_run` brings it to `pthread_self`'s call (53,
`StartAt.at53`, stage `12`), the buffer copied to `sp - 72`. The buffer's last byte (`sp - 41`) was cleared before the
call and the copy does not reach it, so the copy's last byte at `sp - 57` is `0`.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Runtime.LibcWitness (inRange_ofNat eq_add_of_inRange)

/-- `thread_start` copies at most 15 bytes of the name. -/
theorem nameCopy_le (nl : Nat) : nameCopy nl ≤ 15 := by unfold nameCopy; omega

/-- **Two regions of the same length, apart byte by byte, are `Apart`** (both empty ones too). -/
theorem apart_same {a b : BitVec 64} {n : Nat} (h : ∀ j < n, ¬ InRange a n (b + BitVec.ofNat 64 j)) :
    Apart a n b n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold Apart; omega
  · exact apart_of_not hn hn h

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

/-- **Stage `11` advances**: `memcpy`'s call (49) and `self_run` to `pthread_self`'s call (53, stage `12`), or the
start runs at `M`. -/
theorem adv_at49 (hsys : lib (Kraken.label! "syscall"))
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
      K B M 11 := by
  subst htbL
  intro s m hmM hp hs hL0
  cases hs with
  | @at49 _ _ k hpl common pc rsp rbp rbx r14 r15 rdi rsi rdx df boxW hooks current record count dtors nul =>
  obtain ⟨hfr, hmf, hnwf⟩ := tFrame common.stack
  have hnw := common.stack.noWrap
  unfold NoWrap startDepth startFrames at hnw
  have hT : ThreadStart.TAt k (sp - 80#64) 49 s := ⟨pc, rsp, rbp, hmf⟩
  have hls : "memcpy" ∈ threadSyms ++ startRtSyms := by simp [threadSyms, startRtSyms]
  have hl : lib (Kraken.label! "memcpy") := hL.memLib _ (.inl rfl)
  have hlf : Kraken.label! "memcpy" ≠ Kraken.label! glibcAlloc.free := fun e ↦
    hL.startApart.2 (Kraken.label! glibcAlloc.free) (by simp [startHeapAddrs]) (by rw [← e]; simp)
  have hn15 := nameCopy_le nl
  have hn : (reg s.data .rdx).toNat = nameCopy nl := by
    rw [rdx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  -- the copy's destination, in the frame, and its source, the name, off the stack
  have hdst : ∀ q, InRange (sp - 80#64 + 24#64) (nameCopy nl) q → InRange (sp - 80#64) 88 q := fun q hq ↦
    in_sub (o := 24) hq (by omega) (by decide)
  have hsrc : ∀ q, InRange np (nameCopy nl) q → ¬ InRange (sp - 80#64) 88 q := fun q hq hf ↦
    hap q (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))))) (hfr q hf)
  let Wn : BitVec 64 → Prop := InRange (sp - 80#64 + 24#64) (nameCopy nl)
  let Qp : MachineData → Prop := fun m' ↦ (∀ r, calleeSaved r = true → reg m' r = reg s.data r) ∧ m'.df = false ∧
    ∀ q, StkOf L i q → (s.data.dmem.get? q).isSome → (m'.dmem.get? q).isSome
  have hstepF : ∀ s2, CallEnd k 49 (sp - 80#64) 88 8 (Kraken.label! "memcpy") s s2 →
      SiteOk L i rt (sp - 80#64) 88 8 s →
      Lift.StepA lib Call Spawn (L.tb i) (callF F L i rt s.data Wn) (callW L i box)
        (StartRd L i box tp dp p wp np nl num) R (fun g ↦ Lg g ∧ True) s2
        (LibBack k 49 rt.budget s.data (StkOf L i) Wn Qp) := fun s2 hce hsite ↦ by
        -- the call's state: the site's registers but RSP, its memory the site's but the return address
        have hreg2 : ∀ g, g ≠ .rsp → reg s2.data g = reg s.data g := hce.2.2.2.1
        have hrsp2 : rspOf s2.data = sp - 80#64 := by rw [hce.2.2.1, hT.rsp]; bv_omega
        have hget2 : ∀ q, ¬ InRange (rspOf s.data - 8#64) 8 q → s2.data.dmem.get? q = s.data.dmem.get? q :=
          fun q hq ↦ callEnd_get hce (Nat.le_refl _) hT.rsp hq
        have hfm2 : Mapped s2.data.dmem (sp - 80#64) 88 := hce.2.2.2.2.2.2.2
        have hl2 : lib s2.pc := hce.1 ▸ hl
        let Rd : BitVec 64 → Prop := fun q ↦ callStk s.data rt.budget q ∨ InRange np (nameCopy nl) q
        let Wr : BitVec 64 → Prop := fun q ↦ callStk s.data rt.budget q ∨ Wn q
        have hWrS : ∀ q, Wr q → StackReg rt sp q := fun q hq ↦
          hq.elim (callStk_reg common.stack hT.rsp) fun h ↦ hfr q (hdst q h)
        have hRdK : ∀ q, Rd q ∨ Wr q → StartKeptB L i box tp dp p wp np nl num q := fun q hq ↦ by
          rcases hq with (h | h) | (h | h)
          · exact .inl (hstk q (callStk_reg common.stack hT.rsp h))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
          · exact .inl (hstk q (callStk_reg common.stack hT.rsp h))
          · exact .inl (hstk q (hfr q (hdst q h)))
        have hAg : ∀ d₁ d₂, R d₁ d₂ → Ag Rd Wr d₁ d₂ := fun d₁ d₂ hR q hq ↦ (hy.keep d₁ d₂ hR q (hRdK q hq)).symm
        let P : MachineState → Prop :=
          RetOf (fun m m' ↦ UpToScratch rt.budget MemcpyPost m m' ∧ m'.df = false) s2.data
        -- `memcpy`'s contract at the call's state
        have hin : MemCallIn rt.loose Rd Wr s2 P := by
          have hsk := hsite.view_stack hy hce (hy.refl s2.data.dmem)
          have hrdi2 : reg s2.data .rdi = sp - 80#64 + 24#64 := (hreg2 .rdi (by decide)).trans rdi
          have hrsi2 : reg s2.data .rsi = np := (hreg2 .rsi (by decide)).trans rsi
          have hn2 : (reg s2.data .rdx).toNat = nameCopy nl := by rw [hreg2 .rdx (by decide)]; exact hn
          refine .inl ⟨rt.budget, Nat.le_refl _, hce.1, ?_, hsk.1, DataRule.loose ⟨hsk.2.1, ?_⟩, fun q hq ↦ ?_,
            fun q hq ↦ ?_, fun _ h ↦ h⟩
          · dsimp only [MemcpyPre]
            rw [hrdi2, hrsi2, hn2]
            refine ⟨⟨Nat.zero_le _, by rw [hrsp2]; bv_omega, fun x hx ↦ ?_⟩, fun x hx ↦ ?_, fun x hx ↦ ?_,
              by unfold NoWrap; bv_omega, common.handle.bytesNoWrap,
              apart_same fun j hj h ↦ hsrc _ (inRange_ofNat hj (by omega)) (hdst _ h), ?_⟩
            · rw [hrsp2, show sp - 80#64 - BitVec.ofNat 64 0 = sp - 80#64 by bv_omega]
              exact hfm2 x (by omega)
            · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
              exact hfm2 (24 + x) (by omega)
            · have hq := inRange_ofNat (a := np) hx (by omega)
              rw [hget2 _ fun h ↦ hsrc _ hq (by
                unfold InRange at h ⊢; rw [hT.rsp] at h; bv_omega)]
              exact common.handle.bytes x hx
            · unfold Apart; rw [hrsp2]; bv_omega
          · exact hce.2.2.2.2.1.trans df
          · rcases hq with h | h
            · exact .inr (by rw [hrsi2, hn2] at h; exact h)
            · exact .inl ((scratchRet_callStk hce.2.2.1).1 h)
          · rcases hq with h | h
            · exact .inr (by rw [hrdi2, hn2] at h; exact h)
            · exact .inl (scratch_callStk hce.2.2.1 h)
        have hst := Site.stepAt_mem (tb := (L.tb i)) (F := callF F L i rt s.data Wn) (Lg := fun g ↦ Lg g ∧ True)
          hL.mem hL.libApart hL.memLib hL.spawnMem (wl := allAddrs) hAg
          (fun g _ q hq ↦ hstko g q (hstk q (hWrS q hq)))
          (fun g d₁ d₂ d₃ hg ↦ hy.lib g d₁ d₂ d₃ hg.1)
          (fun d₁ d₂ e₁ e₂ hR h₁ h₂ hag ↦ hy.wr Wr (fun q hq ↦ .inl (hstk q (hWrS q hq)))
            (DtorsWhole.apart fun q hq hd ↦ hap q (off_dtors hd) (hWrS q hq)) d₁ d₂ e₁ e₂ hR h₁ h₂
            fun q hq ↦ (hag q (.inr hq)).symm)
          (fun q _ ↦ Site.mem_allAddrs q)
          (fun q hq hw ↦ hq.elim (fun hF ↦ hFW q (.inl (hstk q (hWrS q hw))) hF)
            fun ⟨hc, _, hwn⟩ ↦ hw.elim hc hwn) hin
        refine ⟨DrainWalk.stepAt_mono (fun st' h ↦ ?_) hst,
          Lift.AtomAt.mono (fun q hq ↦ .inl (hstk q (hWrS q hq))) (fun q hq ↦ .inl (hRdK q (.inl hq)))
            (Site.atomAt_mem hL.mem hL.libApart hL.memLib hAg hin)⟩
        -- `memcpy`'s return
        obtain ⟨hpc', hrsp', ⟨⟨d, hpost, hsc⟩, hkept⟩, hdf'⟩ := h
        obtain ⟨-, -, hso, hsv, -⟩ := hpost
        have hrdi2 : reg s2.data .rdi = sp - 80#64 + 24#64 := (hreg2 .rdi (by decide)).trans rdi
        have hn2 : (reg s2.data .rdx).toNat = nameCopy nl := by rw [hreg2 .rdx (by decide)]; exact hn
        have hmem : ∀ q, ¬ callStk s.data rt.budget q → ¬ Wn q → st'.data.dmem.get? q = s.data.dmem.get? q :=
          fun q hc hw ↦ by
            rw [hsc q fun h ↦ hc (scratch_callStk hce.2.2.1 h), hso q (by rw [hrdi2, hn2]; exact hw),
              hget2 q fun h ↦ hc (hsite.ret_stk h)]
        have hmp : ∀ q, StkOf L i q → (s.data.dmem.get? q).isSome → (st'.data.dmem.get? q).isSome :=
          fun q hq hu ↦ hkept q (hsite.view_isSome hy hce (hy.refl _) hq hu)
        exact ⟨hpc'.trans hce.2.1, by rw [hrsp', hce.2.2.1, BitVec.sub_add_cancel], fun q _ hc hw ↦ hmem q hc hw,
          fun q hq _ hu ↦ hmp q hq hu,
          fun g hg ↦ (hsv g hg).trans (hreg2 g fun e ↦ by subst e; exact absurd hg (by decide)), hdf', hmp⟩
  rcases tcall_upto (Kx := fun _ ↦ True) (Wn := Wn) (Qp := Qp) hsys hsp hlib hy hFW hstk hap hwa hG hI hcnt hnr hown
      hpl tsMem49 callLeaf_sites.2.2.1 (by decide) hls hl hlf hT common.stack common.image common.rtGot
      common.gotNoWrap df common.dtors hp hmM count dtors (fun _ _ _ ↦ trivial) (fun q h ↦ hfr q (hdst q h))
      (fun _ h ↦ h) hstepF hIB hdo hbo
      (fun s2 hce hsite g d hg hd ↦ call_keeps ((hL.mem (L.tb i) g (view s2 d) (.inl hce.1)).2.2.1)
        ((((hstepF s2 hce hsite).1.resolve_left fun h ↦ h.1 (hce.1 ▸ hl)).2.2 g d hg hd).2.2.2.2.2.2
          (fun _ _ ↦ True) fun _ _ _ _ _ ↦ trivial))
      (Nat.le_refl 11) hL0 with
    hrun | ⟨m3, s3, hm3, hm3M, hback, hp3, hoff3, hstk3, hmap3, hc3, hd3, hD3, hL3⟩
  · exact .inl hrun
  -- back at 50, on the view: `self_run` to 53
  have hal : (sp - 80#64).toNat % 16 = 8 := by have := common.stack.align; bv_omega
  have hfm3 := (tFrame (d := (r.s (m3 + 1)).view (arch lib Call Spawn) i)
    ⟨hmap3, common.stack.noWrap, common.stack.align⟩).2.1
  have hu50 : ThreadStart.TAt k (sp - 80#64) 50 (view s3 ((r.s (m3 + 1)).view (arch lib Call Spawn) i)) :=
    ⟨hback.pc, hback.rsp.trans hT.rsp, (hback.post.1 .rbp rfl).trans hT.rbp, hfm3⟩
  obtain ⟨common3, boxW3, hooks3, record3, current3⟩ := facts_call htls hwa hoff3 hmap3 hc3.1 hD3 common boxW
    hooks record current
  rcases fr_upto_st hsys hsp hlib hy hG.prog hcnt hown hFW hstk hap hfr (fun _ h ↦ h.code)
      (fun s h ↦ ⟨hI.code s h, h.not_lib hlib⟩)
      (eventually_keepOk (ThreadStart.self_run hpl hnwf hal hu50)) hp3 hm3M hc3 with
    hrun | ⟨m4, s4, hm4, hm4M, ⟨⟨hT53, hsv4, hnul4, hdf4⟩, hso4⟩, hp4, hc4, hd4, hst4, hdk4⟩
  · exact .inl hrun
  have hL4 := StageLib.pure (j' := 12) hsys hsp hIB hdo hbo (by decide) hp3.1.1.1 hm4 hm4M hp4.1.1.2.1 hst4 hdk4 hL3
  obtain ⟨common4, boxW4, hooks4, record4, current4⟩ := facts_frame htls hwa hap hso4 hT53.mapped common3 boxW3
    hooks3 record3 current3
  -- the buffer's last byte: on the stack, above the call's stack, past the copy
  have hb39 : InRange (sp - 80#64) 88 (sp - 80#64 + 39#64) := inRange_ofNat (show 39 < 88 by decide) (by decide)
  have hnul3 : ((r.s (m3 + 1)).view (arch lib Call Spawn) i).get? (sp - 80#64 + 39#64) = some 0 := by
    rw [hstk3 _ (hstk _ (hfr _ hb39)) (fun hc ↦ by
        unfold callStk InRange at hc; rw [rsp] at hc; bv_omega)
      (fun hw ↦ by
        change InRange (sp - 80#64 + 24#64) (nameCopy nl) _ at hw; unfold InRange at hw; bv_omega)]
    exact nul
  have hsv : ∀ g, calleeSaved g = true → reg s3.data g = reg s.data g := hback.post.1
  exact .inr (.inr ⟨12, s4, m4, by decide, by omega, hm4M, hp4, StartAt.at53 hpl common4 hT53.pc hT53.rsp
    hT53.rbp (hsv4.1.trans ((hsv .rbx rfl).trans rbx)) (hsv4.2.2.2.1.trans ((hsv .r14 rfl).trans r14))
    (hsv4.2.2.2.2.trans ((hsv .r15 rfl).trans r15)) (hdf4.trans hback.post.2.1) boxW4 hooks4 current4
    record4 hc4 (hd4 hd3) (hnul4.trans hnul3), hL4⟩)

end

end ProverAsm.Threads.Start
