import ProverX64V3Clmul.Runtime.Threads.Start.LzRun

/-!
# The start's eighth stage: `lazy_init`, then `pthread_setspecific` (threads, a thread's start)

`adv_at90`: at the call of `LazyKey::lazy_init` (90, `StartAt.at90`, stage `7`, `DTORS` read as `0`), the call
instruction (`plt_callOk`, `tsLazy90`) enters `lazy_init` with the return address `k + 91` at `sp - 80`, so its
frame is the 48 bytes at `sp - 120`. `lz_run` takes it through `lazy_init` (its keys, its install of `DTORS`) back to
91, or to an end (refused: out of keys, two keys `0`, a failed delete), with the installed key in RAX, live from then
on. `lazy_run` brings the thread to `pthread_setspecific`'s call (93, RDI the key), which it calls as `adv_at87` does
at 29 (the call instruction by `tgot_upto`, the library's step by `lcall_upto`, its contract asking the key live), and
returns to 94 (`StartAt.at94`, stage `8`), the facts on the view the call returned to. Or the start runs at `M`.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Runtime.LibcWitness (inRange_ofNat eq_add_of_inRange)
open ProverAsm.Threads.Start.LazyInit (LEntry)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

/-- **Stage `7` advances**: from `lazy_init`'s call (90), through `lazy_init` and `pthread_setspecific` back to 94
(stage `8`), or to an end of the start (refused), or the start runs at `M`. -/
theorem adv_at90 (hsys : lib (Kraken.label! "syscall"))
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
    (hlive : DtorsLive r i K n M) (hkh : KeysHeld r i K n M) (hgot : StackGotApart rt sp)
    (hal : (addrOf dtorsKeyLabel).toNat % 8 = 0) {kl : Nat}
    (hpll : Placed ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code kl) :
    Advance r i n tb F (StartRd L i box tp dp p wp np nl num) (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o
      M 7 := by
  subst htbL
  intro s m hmM hp hs
  cases hs with
  | @at90 _ _ k hpl common pc rsp rbp rbx r14 r15 df boxW hooks record count =>
  have hf0 : LzFacts L i rt sp box tp dp p wp np nl num s.data := ⟨common, boxW, hooks, record, r14, r15, df⟩
  obtain ⟨hfr, hmf, hnwf⟩ := tFrame common.stack
  -- 90: the call of `lazy_init`, its return address `k + 91` at `sp - 80`
  rcases fr_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfr (b := sp - 80#64) (len := 88) (fun _ h ↦ h.code)
      hI.code (plt_callOk (Ok := TsBox) hpl tsLazy90 callLeaf_lazy90 (Nat.le_refl _) pc rsp hmf hnwf
        (ThreadStart.tsOk hpl)) hp hmM count with
    hrun | ⟨m1, s1, hm1, hm1M, ⟨hpc1, hret1, hrsp1, hregs1, hdf1, hso1, -, hmf1⟩, hp1, hc1, -⟩
  · exact .inl hrun
  have hf1 := hf0.frame htls hwa hap hfr hso1 hmf1 (hregs1 .r14 (by decide)) (hregs1 .r15 (by decide)) hdf1
  have hlz := stkFrame hf1.common.stack (o := 120) (len := 48) (by decide) (by decide)
  have h80 := stkFrame hf1.common.stack (o := 80) (len := 8) (by decide) (by decide)
  have he40 : sp - BitVec.ofNat 64 80 = sp - 120#64 + BitVec.ofNat 64 40 := by bv_omega
  have hrsp1' : rspOf s1.data = sp - 120#64 + BitVec.ofNat 64 40 := by rw [hrsp1, rsp]; bv_omega
  have hm40 : Mapped s1.data.dmem (sp - 120#64 + BitVec.ofNat 64 40) 8 := by rw [← he40]; exact h80.2.1
  have hw : Int64.ofBitVec (BitVec.ofNat 64 (wordOf s1.data.dmem (sp - 120#64 + BitVec.ofNat 64 40) 8)) =
      Host.addrOf (k + 91) := by
    rw [← hrsp1', ← retOf_wordOf (by rw [hrsp1']; exact hm40), hret1]
  have hent : LEntry kl (sp - 120#64) s1 :=
    ⟨hpc1.trans (hpll.label (j := 0) rfl), by rw [hrsp1, rsp]; bv_omega, hlz.2.1⟩
  -- `lazy_init`, back at 91
  rcases lz_run (x0 := x0) hsys hsp hlib hL hy hFW hstk htls hap hwa hG hI hcnt hnr hown hstko hgot hal hlive hkh
      hpll hw hent hf1 ((hregs1 .rbx (by decide)).trans rbx)
      (by rw [hregs1 .rbp (by decide), rbp]; bv_omega) ⟨hm40, rfl⟩ hp1 hm1M hc1 with
    hrun | hend | ⟨m2, u2, hm2, hm2M, hT2, hf2, hrbx2, hp2, hc2, hd2, hlv2⟩
  · exact .inl hrun
  · exact .inr (.inl (hend.mono hm1))
  -- 91 → 93: RDI the key
  obtain ⟨hfr2, -, hnwf2⟩ := tFrame hf2.common.stack
  rcases fr_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfr2 (fun _ h ↦ h.code) hI.code
      (eventually_keepOk (ThreadStart.lazy_run hpl hnwf2 hT2)) hp2 hm2M hc2 with
    hrun | ⟨m3, u3, hm3, hm3M, ⟨⟨hT3, hsv3, hrdi3, -, hdf3⟩, hso3⟩, hp3, hc3, hd3⟩
  · exact .inl hrun
  have hf3 := hf2.frame htls hwa hap hfr2 hso3 hT3.mapped hsv3.2.2.2.1 hsv3.2.2.2.2 hdf3
  have hrbx3 : reg u3.data .rbx = box := hsv3.1.trans hrbx2
  have hlv : ∀ k', m3 ≤ k' → k' ≤ M → K (r.s k').lib (keyOf u3.data) := fun k' hk hkM ↦ by
    unfold keyOf; rw [hrdi3]; exact hlv2 k' (by omega) hkM
  -- 93: the call instruction through `pthread_setspecific`'s slot
  have hls : "pthread_setspecific" ∈ threadSyms ++ startRtSyms := by simp [threadSyms]
  rcases tgot_upto hsys hsp hlib hy hFW hstk hap hG hI hcnt hown hpl tsSpec93 callLeaf_sites.2.2.2.2.2.2.1
      (by decide) hls hT3 hf3.common.stack hf3.common.image hf3.common.rtGot hf3.common.gotNoWrap hp3 hm3M hc3
      (hd3 hd2) with
    hrun | ⟨m4, s4, hm4, hm4M, hce, hp4, hc4, hd4⟩
  · exact .inl hrun
  -- the library's step: `pthread_setspecific`, from library states in which the key is live
  have hlm : "pthread_setspecific" ∈ startLabels := by simp [startLabels]
  have hl : lib (Kraken.label! "pthread_setspecific") := hL.startLib _ ⟨_, hlm, rfl⟩
  have hl2 : lib s4.pc := hce.1 ▸ hl
  let Lg' : G → Prop := fun g ↦ Lg g ∧ K g (keyOf u3.data)
  have hyL : StartHyp Call Lg' R tp (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num) :=
    hy.mono_lg fun _ h ↦ h.1
  rcases lcall_upto (Kx := fun g ↦ K g (keyOf u3.data)) (Wn := InRange ((L.tls i).1 + L.errnoOff) 4)
      (Qp := LibRetQ L i u3.data Lg' (startKeep Call B K)) hsys hsp hy hstk hap hwa hG hI hcnt hnr hown hl
      hL.spec_ne_free (tFrame hf3.common.stack).1 (tFrame hf3.common.stack).2.2 (Nat.le_refl _) (by decide)
      (e := 72) (by decide) (by decide) hT3.rsp (by rw [hT3.rsp]; bv_omega) hf3.common.stack hf3.df
      hf3.common.dtors hce hp4 hm4M hc4 (fun k' hk hkM ↦ hlv k' (by omega) hkM) (fun _ h ↦ .inr h)
      (fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩) (fun hsite ↦
        ⟨lib_at (Lg := Lg') (Rl := fun _ ↦ noBytes) (Wl := fun _ _ ↦ InRange ((L.tls i).1 + L.errnoOff) 4)
            (Rel := fun _ ↦ noBytes) (Pre := fun g m ↦ K g (keyOf m)) (Post := startKeep Call B K)
            (Wn := InRange ((L.tls i).1 + L.errnoOff) 4) hyL hl (hL.start_ne_sys hlm)
            (start_cut (Lg := Lg') hL.start hlm
              (fun _ _ _ h ↦ h.elim (fun h ↦ absurd h.1 hL.spec_ne.1) (fun h ↦ h.2))
              fun _ _ _ h ↦ startIn_setspecific h)
            (fun _ _ _ _ _ hpc hsp' ↦ (hL.spawnOff _ _ _ _ _ _ hsp').1 ⟨_, hlm, hpc⟩)
            (fun g hg ↦ hL.ok g hg.1) hstko (fun _ _ _ h ↦ h) (fun _ _ _ _ h ↦ h.2)
            (fun q hq hc ↦ hq.elim (fun hF ↦ hFW q (.inl (hsite.stk q hc)) hF) (fun h ↦ h.1 hc)) hsite hce
            (fun g _ _ _ q hq ↦ hq.elim False.elim (hEo g q)) (fun _ _ _ _ _ h ↦ h)
            (fun q hq he ↦ hq.elim (fun hF ↦ hFW q (.inr (.inr (.inr (.inr (.inr (.inr (.inr he))))))) hF)
              fun h ↦ h.2.1 he) (fun g _ q hq ↦ hEo g q hq)
            (fun g d hg _ ↦ by show K g (keyOf (view s4 d).data); rw [callEnd_key hce d]; exact hg.2),
          start_atom (Lg := Lg') hL.start hlm hyL hsite hce hl2 (fun _ _ _ h ↦ absurd h.1 hL.spec_ne.2)
            (fun _ _ _ h ↦ h.elim (fun h ↦ absurd h.1 hL.spec_ne.1) (fun h ↦ .inr (.inr h.2))) fun _ h ↦ .inl h⟩) with
    hrun | ⟨m5, s5, hm5, hm5M, hback, hp5, hoff5, -, hmap5, hc5, hd5, hD5⟩
  · exact .inl hrun
  -- back at 94, on the view: the facts carried off the `errno` word
  have hsv : ∀ g, calleeSaved g = true → reg s5.data g = reg u3.data g := hback.post.1
  have hf5 := hf3.tr (u' := (view s5 ((r.s (m5 + 1)).view (arch lib Call Spawn) i)).data) htls hwa
    (fun q hq hx ↦ hoff5 q hq fun he ↦ hx (.inl he)) hmap5 hc5.1 hD5 (hsv .r14 rfl) (hsv .r15 rfl)
    (hback.post.2.1.trans hf3.df.symm)
  exact .inr (.inr ⟨8, _, m5 + 1, by decide, by omega, by omega, hp5,
    StartAt.at94 hpl hf5.common hback.pc (hback.rsp.trans hT3.rsp) ((hsv .rbp rfl).trans hT3.rbp)
      ((hsv .rbx rfl).trans hrbx3) hf5.r14 hf5.r15 hf5.df hf5.boxW hf5.hooks hf5.record hc5 (hd5 hd4)⟩)

end

end ProverAsm.Threads.Start
