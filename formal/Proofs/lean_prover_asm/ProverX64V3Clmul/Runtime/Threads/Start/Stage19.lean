import ProverX64V3Clmul.Runtime.Threads.Start.Stage20
import ProverX64V3Clmul.Runtime.Threads.Start.Stage23Init
import ProverX64V3Clmul.Runtime.Threads.Start.RegSegs
import ProverX64V3Clmul.Runtime.Threads.Start.AtexitCall

/-!
# The start's twentieth stage: the spawn hooks' call of `register` (threads, a thread's start)

`adv_atHkReg`: from the spawn hooks' call of `register` (91, `StartAt.atHkReg`, stage `19`), the hooks' frame the 112
bytes at `sp - 360`: the call (`hkReg91`, its return address at `sp - 368`), `register`'s walk (`rg_run`: its 56
bytes at `sp - 424`, the GOT slot of `__cxa_thread_atexit_impl` not `0`, `CxaThreadAtexitLinked`) and its tail jump,
then `__cxa_thread_atexit_impl`'s step by its contract (`lib_atF`, taken by `lcall_upto_kf` from the site `u`: the
state at the tail jump with RSP as at the call of `register`, so the call is one library call of the hooks' 91). It
returns to the hooks' 92 (`StartAt.atHk92`, stage `20`), or it ends the process (`StartEnd.fatal`), or the start runs
at `M`.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

/-- **Stage `19` advances**: from the spawn hooks' call of `register` (91), through `register` and
`__cxa_thread_atexit_impl`, back to the hooks' 92 (stage `20`), or to the end by `abort` (`StartEnd.fatal`), or the
start runs at `M`. Beyond the stages after the box's free: `register` placed at `kr` and its slot not `0`
(`CxaThreadAtexitLinked`). -/
theorem adv_atHkReg (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : TextOk lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat} {M : Nat}
    {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop}
    (hL : StartLibs lib Call Spawn rt L.errnoOff B K Lg)
    (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWrO L i tb box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp) (htls : StartTlsIn L i tb)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num) (hba : StartBoxApart box dp p np nl)
    (hwa : StartWordsApart L i tb box tp dp p wp np nl num) (htbL : tb = (L.tb i))
    (hG : Guard r i F R Lg (fun _ ↦ True) n n M) (hcnt : CountOn r i F tp o n M)
    (hnr : StartNoRead r i F L box n M) (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    (hstko : ∀ g q, StkOf L i q → ¬ Call.own g q)
    (hEo : ∀ g q, InRange ((L.tb i) + L.errnoOff) 4 q → ¬ Call.own g q)
    (hln : (Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0)
    {kr : Nat} (hkr : Placed ProverX64V3Clmul.Runtime.Register.code kr) :
    Advance r i n tb F (StartRd L i box tp dp p wp np nl num) (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o
      M 19 := by
  subst htbL
  intro s m hmM hp hs
  cases hs with
  | @atHkReg _ _ ks kh hks hkh common pc rsp ret rdi r14 r15 rbx df clos hooks current record count dtors =>
  have hnw := common.stack.noWrap
  unfold NoWrap startDepth startFrames at hnw
  obtain ⟨hfrT, hmfT, hnwfT⟩ := stkFrame common.stack (o := 368) (len := 120) (by decide) (by decide)
  obtain ⟨hfrG, -, hnwG⟩ := stkFrame common.stack (o := 424) (len := 64) (by decide) (by decide)
  have retS := (stkFrame common.stack (o := 256) (len := 8) (by decide) (by decide)).1
  have cT := copy_off common.stack (o := 368) (len := 120) (by decide) (by decide)
  have cG := copy_off common.stack (o := 424) (len := 64) (by decide) (by decide)
  have hcopy : ∀ q, InRange (sp - 248#64 + 64#64) 56 q → StackReg rt sp q := fun q hq ↦
    (stkFrame common.stack (o := 248) (len := 176) (by decide) (by decide)).1 q
      (in_sub (o := 64) hq (by decide) (by decide))
  -- 91: the call of `register`, its return address at `sp - 368`
  have hrsp0 : rspOf s.data = sp - 368#64 + 8#64 := by rw [rsp]; bv_omega
  rcases fr_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfrT (Ok₀ := CodePc) (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (plt_callOk hkh hkReg91 callLeaf_reg91 (Nat.le_refl _) pc hrsp0 hmfT hnwfT (codeOk hkh))
      hp hmM count (hKi := KeptIn.a) with
    hrun | ⟨m1, s1, hm1, hm1M, ⟨hpc1, hret1, hrsp1, hregs1, hdf1, hso1, hin1, hmf1⟩, hp1, hc1, hd1⟩
  · exact .inl hrun
  have hce1 : CallEnd kh 91 (sp - 368#64) 120 8 s1.pc s s1 := ⟨rfl, hret1, hrsp1, hregs1, hdf1, hso1, hin1, hmf1⟩
  have hk1 : ∀ q, ¬ InRange (sp - 368#64) 8 q → s1.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦
    callEnd_kept hce1 (Nat.le_refl _) (by simpa using hq)
  obtain ⟨common1, hooks1, record1, current1⟩ := factsC_frame htls hwa hap hfrT hso1 hmf1 common hooks record current
  have clos1 := closure_tr clos fun q hq ↦ hso1 q (cT q hq)
  have ret1 := ret_tr ret fun q hq ↦ hk1 q fun h ↦ by unfold InRange at hq h; bv_omega
  have hrsp1' : rspOf s1.data = sp - 368#64 := by rw [hrsp1, hrsp0]; bv_omega
  -- `register`, to its tail jump (its 56 bytes at `sp - 424`, the GOT slot read)
  have hls : "__cxa_thread_atexit_impl" ∈ startRtSyms := by simp [startRtSyms]
  have hgI : ∀ q, InRange (gotAddr "__cxa_thread_atexit_impl") 8 q → StartImage q := fun q hq ↦
    .inr (.inl ⟨_, hls, hq⟩)
  rcases mix_upto hsys hsp hlib hy hG hcnt hown hFW
      (Rd := fun q ↦ InRange (sp - 424#64) 64 q ∨ InRange (gotAddr "__cxa_thread_atexit_impl") 8 q)
      (Wr := InRange (sp - 424#64) 64)
      (fun q h ↦ h.elim (fun h ↦ h.elim (fun h ↦ .inl (hstk q (hfrG q h))) fun h ↦ KeptIn.a.img q (hgI q h))
        fun h ↦ .inl (hstk q (hfrG q h)))
      (fun q h ↦ .inl (hstk q (hfrG q h))) (fun q h hd ↦ hap q (off_dtors hd) (hfrG q h))
      (fun q h ht ↦ hap q (off_tp (in_wide ht (by decide))) (hfrG q h)) (Ok₀ := CodePc) (fun _ h ↦ .inr (.inl h))
      (eventually_keepOk <| rg_run hkr hln (hpc1.trans (hkr.label (j := 0) rfl)) (by rw [hrsp1']; bv_omega) (common1.rtGot _ hls)
        (common1.gotNoWrap _ (List.mem_append_right _ hls))
        (stkFrame common1.stack (o := 424) (len := 64) (by decide) (by decide)).2.1 hnwG
        (apart_of_not (by decide) (by decide) fun j hj hf ↦
          hap _ (off_img (hgI _ (LibcWitness.inRange_ofNat hj (by decide)))) (hfrG _ hf)))
      hp1 hm1M hc1 (hKi := KeptIn.a) with
    hrun | ⟨m2, s2, hm2, hm2M, ⟨⟨hpc2, hrsp2, -, -, hrdx2, hsv2, -, hdf2, hso2, hmap2⟩, hso2'⟩, hp2, hc2, hd2⟩
  · exact .inl hrun
  obtain ⟨common2, hooks2, record2, current2⟩ :=
    factsC_frame htls hwa hap hfrG hso2' hmap2 common1 hooks1 record1 current1
  have clos2 := closure_tr clos1 fun q hq ↦ hso2' q (cG q hq)
  have ret2 := ret_tr ret1 fun q hq ↦ hso2' q fun h ↦ by unfold InRange at hq h; bv_omega
  -- the site of the library's call: the tail jump's state, RSP as at the call of `register`
  let u : MachineState :=
    ⟨{ s2.data with regs := s2.data.regs.set64 .rsp (sp - 360#64) }, Host.addrOf (kh + 91)⟩
  have hursp : rspOf u.data = sp - 360#64 := NativeRustcX64.Sym.get64_set64_self s2.data.regs .rsp _
  have hureg : ∀ g, g ≠ .rsp → reg u.data g = reg s2.data g := fun g hg ↦
    NativeRustcX64.Sym.get64_set64_ne s2.data.regs (r := .rsp) (r' := g) _ (Ne.symm hg)
  have hret2 : retOf s2.data = Host.addrOf (kh + (91 + 1)) :=
    (ProverX64V3Clmul.Runtime.retOf_congr (m := s1.data) (by rw [hrsp2, hrsp1']; bv_omega) fun j hj ↦
      hso2 _ (by rw [hrsp1']; unfold InRange; bv_omega)).trans hret1
  have hce2 : CallEnd kh 91 (sp - 368#64) 120 8 (Kraken.label! "__cxa_thread_atexit_impl") u s2 :=
    ⟨hpc2, hret2, by rw [hrsp2, hursp]; bv_omega, fun g hg ↦ (hureg g hg).symm, rfl, fun _ _ ↦ rfl,
      fun _ _ _ ↦ rfl, (stkFrame common2.stack (o := 368) (len := 120) (by decide) (by decide)).2.1⟩
  -- the library's step
  have hlm : "__cxa_thread_atexit_impl" ∈ startLabels := by simp [startLabels]
  have hl : lib (Kraken.label! "__cxa_thread_atexit_impl") := hL.startLib _ ⟨_, hlm, rfl⟩
  have hnd := hL.startApart.1
  have hneN : Kraken.label! "__cxa_thread_atexit_impl" ≠ Kraken.label! "pthread_setname_np" := fun e ↦ by
    simp [startHeapAddrs, e] at hnd
  have hneK : Kraken.label! "__cxa_thread_atexit_impl" ≠ Kraken.label! "pthread_key_create" := fun e ↦ by
    simp [startHeapAddrs, e] at hnd
  have hyL : StartHyp Call (fun g ↦ Lg g ∧ True) R tp (StartKept L i box tp dp p wp np nl num)
      (StartWr L i box tp wp num) := hy.mono_lg fun _ h ↦ h.1
  let Qp : MachineData → Prop := fun m' ↦ (∀ r, calleeSaved r = true → reg m' r = reg u.data r) ∧
    m'.df = false ∧ (∀ q, StkOf L i q → (u.data.dmem.get? q).isSome → (m'.dmem.get? q).isSome) ∧
    ∃ g g' m, (Lg g ∧ True) ∧ (∀ r, r ≠ .rsp → reg m r = reg u.data r) ∧
      (startKeep Call B K g g' m m' ∧ (reg m' .rax).setWidth 32 = 0)
  have hdfu : u.data.df = false := hdf2.trans (hdf1.trans df)
  rcases lcall_upto_kf (Kx := fun _ ↦ True) (Lw := fun _ ↦ True) (Wn := InRange ((L.tb i) + L.errnoOff) 4)
      (Fat := CallFatal lib rt.budget u.data) (Qp := Qp) hsys hsp hy hstk hap hwa hG hcnt hnr hown hl hfrT hnwfT
      (Nat.le_refl _) (by decide) (e := 360) (by decide) (by decide) (by rw [hursp]; bv_omega) hursp
      common2.stack hdfu common2.dtors hce2 trivial hp2 hm2M hc2 (fun _ _ _ ↦ trivial) (fun _ h ↦ .inr h)
      (fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩) (fun hsite ↦
        ⟨stepAt_true (lib_atF (Lg := fun g ↦ Lg g ∧ True) (Rl := fun _ ↦ noBytes)
            (Wl := fun _ _ ↦ InRange ((L.tb i) + L.errnoOff) 4) (Rel := fun _ ↦ noBytes)
            (Pre := fun _ m ↦ reg m .rdx = addrOf dsoHandleWordLabel)
            (Post := fun g g' m m' ↦ startKeep Call B K g g' m m' ∧ (reg m' .rax).setWidth 32 = 0)
            (Wn := InRange ((L.tb i) + L.errnoOff) 4) hyL hl (hL.start_ne_sys hlm)
            (fun g s' _ hpc' ↦
              have h := hL.start (L.tb i) g s' ⟨_, hlm, hpc'⟩
              ⟨fun q hq ↦ by
                  rw [h.2.1, hpc'] at hq
                  exact hq.imp id fun h' ↦ h'.elim (fun h ↦ absurd h.1 hneK) fun h ↦ h.2,
                fun Q ⟨hQ, hQf⟩ ↦ (h.2.2.1 Q).2 (startIn_atexit hQ hQf), h.2.2.2⟩)
            (fun _ _ _ _ _ hpc' hsp' ↦ (hL.spawnOff _ _ _ _ _ _ hsp').1 ⟨_, hlm, hpc'⟩)
            (fun g hg ↦ hL.ok g hg.1) hstko (fun _ _ _ h ↦ h) (fun _ _ _ _ h ↦ h.1.2)
            (fun q hq hc ↦ hq.elim (fun hF ↦ hFW q (.inl (hsite.stk q hc)) hF) (fun h ↦ h.1 hc)) hsite hce2
            (fun g _ _ _ q hq ↦ hq.elim False.elim (hEo g q)) (fun _ _ _ _ _ h ↦ h)
            (fun q hq he ↦ hq.elim (fun hF ↦ hFW q (.inr (.inr (.inr (.inr (.inr he))))) hF)
              fun h ↦ h.2.1 he)
            (fun g _ q hq ↦ hEo g q hq) (fun _ _ _ _ ↦ hrdx2) KeptIn.a),
          start_atom (Lg := fun g ↦ Lg g ∧ True) hL.start hlm hyL hsite hce2 (hce2.1 ▸ hl)
            (fun _ _ _ h ↦ absurd h.1 hneN)
            (fun _ _ _ h ↦ h.elim (fun h ↦ absurd h.1 hneK) (fun h ↦ .inr (.inr h.2))) (fun _ h ↦ .inl h)
            KeptIn.a⟩)
      (fun _ _ _ _ ↦ trivial) KeptIn.a with
    hrun | ⟨m3, s3, hm3, hm3M, ⟨⟨hfs1, hfs2⟩, hcs⟩, hp3, hstk3⟩ |
      ⟨m3, s3, hm3, hm3M, hback, hp3, hoff3, hstk3, hmap3, hc3, hd3, hD3, -⟩
  · exact .inl hrun
  · -- `__cxa_thread_atexit_impl` ended the process: its return address is on the thread's stack
    have hret3 : retOf (view s3 ((r.s (m3 + 1)).view (arch lib Call Spawn) i)).data = retOf s3.data :=
      ProverX64V3Clmul.Runtime.retOf_congr rfl fun j hj ↦
        hstk3 _ (hstk _ (callStk_regE common2.stack (e := 360) (by decide) hursp (hcs j hj)))
    have hfat : FatalStop lib (view s3 ((r.s (m3 + 1)).view (arch lib Call Spawn) i)) :=
      ⟨hfs1, by rw [hret3]; exact hfs2⟩
    obtain ⟨⟨⟨-, hq, t, ht, -, hr, hat⟩, -, ha⟩, -⟩ := hp3
    exact .inr (.inl ⟨m3 + 1, by omega, by omega, hq, ha, t, ht, hr, by rw [hat.1]; exact StartEnd.fatal hfat⟩)
  -- back at the hooks' 92, on the view
  let V3 := (r.s (m3 + 1)).view (arch lib Call Spawn) i
  obtain ⟨common3, hooks3, record3, current3⟩ :=
    facts_callA htls hwa hba hoff3 hmap3 hc3.1 hD3 common2 hooks2 record2 current2
  have hnotCS : ∀ q, InRange (sp - 360#64) 360 q → ¬ callStk u.data rt.budget q := fun q hq ↦
    not_callStk (n := 360) (by rw [hursp]; bv_omega) (by rw [hursp]; bv_omega) (by rw [hursp]; exact hq)
  have hstkE : ∀ q, StackReg rt sp q → ¬ InRange ((L.tb i) + L.errnoOff) 4 q := fun q hq he ↦
    hap q (.inr (.inl he)) hq
  have hkeep3 : ∀ q, InRange (sp - 360#64) 360 q → StackReg rt sp q → V3.get? q = s2.data.dmem.get? q :=
    fun q hq hs ↦ hstk3 q (hstk q hs) (hnotCS q hq) (hstkE q hs)
  have clos3 := closure_tr clos2 fun q hq ↦
    hkeep3 q (by unfold InRange at hq ⊢; bv_omega) (hcopy q hq)
  have ret3 := ret_tr ret2 fun q hq ↦ hkeep3 q (by unfold InRange at hq ⊢; bv_omega) (retS q hq)
  have hsv3 : ∀ g, calleeSaved g = true → reg s3.data g = reg u.data g := hback.post.1
  exact .inr (.inr ⟨20, view s3 V3, m3 + 1, by decide, by omega, by omega, hp3,
    StartAt.atHk92 hks hkh common3 hback.pc (hback.rsp.trans hursp) ret3
      ((hsv3 .r14 rfl).trans ((hureg .r14 (by decide)).trans (hsv2.2.2.2.1.trans ((hregs1 .r14 (by decide)).trans r14))))
      ((hsv3 .r15 rfl).trans ((hureg .r15 (by decide)).trans (hsv2.2.2.2.2.trans ((hregs1 .r15 (by decide)).trans r15))))
      ((hsv3 .rbx rfl).trans ((hureg .rbx (by decide)).trans (hsv2.1.trans ((hregs1 .rbx (by decide)).trans rbx))))
      hback.post.2.1 clos3 hooks3 current3 record3 hc3 (hd3 (hd2 (hd1 dtors)))⟩)

end

end ProverAsm.Threads.Start
