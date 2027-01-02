import ProverX64V3Clmul.Runtime.Threads.Start.OncePath
import ProverX64V3Clmul.Runtime.Threads.Start.Stage23Adv

/-!
# The start's last stage, the record followed (threads, a thread's start)

Stage `23` (`adv_atHd12`) run with the record in `F₁ ⊇ F ∪ RecW` (`Start/OnceMem.lean`):

- `init_phased`: `hd_init` with `once_phased` in place of `once_body`: 250 → 251, the run anchored at `n` up to
  `Once::call`'s `lock cmpxchgl`, re-anchored after its `xchgl` at `c`;
- `trace23`: from stage `23` the record's trace (`OnceTrace`) to `M`, or to the start's end at some `m5 ≤ M`.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Pool (BufIn)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

/-- **The loop head's call of `OnceLock::initialize` (250) to its return (251), the record followed**
(`hd_init` cut as `once_phased`): the record's trace to `M`, or `hd_init`'s facts at `m'` with the trace up to the
moment `c` after `Once::call`'s `xchgl` and, from `c` on, the run re-anchored within `F₁ ⊇ RecW`: the buffer naming
no byte of the record at `c`, the `Once` word `0` and the handle word `tp` on the view there. -/
theorem init_phased (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) (hlib : TextOk lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {sp box tp dp p wp np : BitVec 64} {num nl : Nat} {o : Nat → Nat} {M : Nat}
    (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWr L i box tp wp num q → ¬ F q) {F₁ : BitVec 64 → Prop} (hF1 : ∀ q, F q → F₁ q)
    (hF1W : ∀ q, StartWrO L i (L.tb i) box tp wp num q → ¬ F₁ q) (hF1R : ∀ q, RecW wp num q → F₁ q)
    (hrs : RecOffStack L i wp num)
    (hstk : StartStackIn L i rt sp) (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hwa : StartWordsApart L i (L.tb i) box tp dp p wp np nl num)
    (hk : Lift.KeepOn r i F R n n M) (hLg : ∀ k, k ≤ M → Lg (r.s k).lib) (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    {kl ki ko kc : Nat} (hkl : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code kl)
    (hki : Placed ProverX64V3Clmul.Std.GetOrInitClosure0.code ki)
    (hko : Placed ProverX64V3Clmul.Isa.OnceCall.code ko)
    (hkc : Placed ProverX64V3Clmul.Runtime.ThreadCellInitClosure.code kc) (htls : StartTlsIn L i (L.tb i))
    (hrn : NoWrap (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 12)
    (hgn : ∀ l ∈ threadSyms ++ startRtSyms, NoWrap (gotAddr l) 8)
    (hvn : NoWrap (addrOf handleVtableLabel + 32#64) 8) (htp0 : tp ≠ 0)
    (hb0 : BufIn r i n fun q ↦ ¬ RecW wp num q)
    (hv0 : WordAt ((r.s n).view (arch lib Call Spawn) i) (onceAddr wp num) 4 3)
    {s : MachineState} {m : Nat} (hmM : m ≤ M)
    (hp : SPos r i n (L.tb i) F₁ (StartRd L i box tp dp p wp np nl num) R s m)
    (hat : HAt kl (sp - 376#64) p 250 s) (f : LhF rt sp (L.tb i) tp p wp num s.data.dmem)
    (hrdi : reg s.data .rdi = wp + BitVec.ofNat 64 num * 24#64)
    (hrsi : reg s.data .rsi = sp - 376#64 + BitVec.ofNat 64 24)
    (honce : WordAt s.data.dmem (onceAddr wp num) 4 3)
    (hslot : WordAt s.data.dmem (sp - 376#64 + BitVec.ofNat 64 24) 8 tp.toNat) {v : Nat}
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (v + o m)) :
    OnceTrace r i wp tp num n M ∨
      ∃ c m' s', n < c ∧ c ≤ m' ∧ m ≤ m' ∧ m' ≤ M ∧ (∀ k, n ≤ k → k < c → RecPre r wp num k) ∧
        Lift.Quiet r i F n c ∧ BufIn r i c (fun q ↦ ¬ RecW wp num q) ∧
        WordAt ((r.s c).view (arch lib Call Spawn) i) (onceAddr wp num) 4 0 ∧
        WordAt ((r.s c).view (arch lib Call Spawn) i) (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8
          tp.toNat ∧
        SPos r i c (L.tb i) F₁ (StartRd L i box tp dp p wp np nl num) R s' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (v + o m') ∧
        (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        HAt kl (sp - 376#64) p 251 s' ∧ LhF rt sp (L.tb i) tp p wp num s'.data.dmem ∧
        WordAt s'.data.dmem (onceAddr wp num) 4 0 ∧
        WordAt s'.data.dmem (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 tp.toNat ∧
        WordAt s'.data.dmem (sp - 376#64 + BitVec.ofNat 64 24) 8 0 ∧
        reg s'.data .r13 = reg s.data .r13 ∧ reg s'.data .r14 = reg s.data .r14 ∧
        reg s'.data .r15 = reg s.data .r15 ∧ s'.data.df = s.data.df ∧
        SameOutside s.data.dmem s'.data.dmem
          (fun q ↦ InRange (sp - 552#64) 176 q ∨ InRange (sp - 376#64 + BitVec.ofNat 64 24) 8 q ∨ RecW wp num q) := by
  have e24 : sp - 376#64 + BitVec.ofNat 64 24 = sp - 352#64 := sp_add rfl (by decide)
  rw [e24] at hrsi hslot ⊢
  have hst := f.stack
  have hsz : (sp - 552#64).toNat + 560 ≤ 2 ^ 64 := (stkFrame hst (o := 552) (len := 560) (by decide) (by decide)).2.2
  have hS := (stkFrame hst (o := 552) (len := 560) (by decide) (by decide)).1
  have hoff : ∀ q, InRange (onceAddr wp num) 4 q → ¬ StackReg rt sp q := fun q hq ↦ hap q (ko_once hq).2
  have hroff : ∀ q, InRange (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 q → ¬ StackReg rt sp q :=
    fun q hq ↦ hap q (ko_rec hq).2
  have hrecS : ∀ q, RecW wp num q → ¬ StackReg rt sp q := fun q h ↦ h.elim (hroff q) (hoff q)
  have hsub : ∀ a la, la ≤ a → a ≤ 552 → ∀ q, InRange (sp - BitVec.ofNat 64 a) la q → StackReg rt sp q :=
    fun a la h1 h2 q hq ↦ hS q (stk_in hsz (a := a) (la := la) (b := 552) (lb := 560) h2 (by decide) (by omega)
      (by omega) hq)
  have hG1 : Guard r i F₁ R Lg (fun _ ↦ True) n n M := Guard.of_all (KeepOn.anti hF1 hk) hLg
  have hcnt1 := CountOn.anti hF1 hcnt
  -- 250 → `Once::call`'s entry
  rcases init_in hsys hsp hlib hy hstk hap hwa hG1 hcnt1 hown hF1W hkl hki hko hrn hmM hp hat hst
      hrdi hrsi honce hc with
    hrun | ⟨m1, s1, hm1, hm1M, hp1, hc1, hd1, he1, hret1, hrsi1, hrdx1, hregs1, hdf1, ha1, he01, he81, honce1,
      ⟨x, hx1, hxr⟩, hmI1, hso1⟩
  · exact .inl (trace_pre hy hF1 hF1R hLg hk (Nat.le_refl M) hrun.1.1 hb0 hv0)
  have hX1 : ∀ q, (InRange (sp - 432#64) 56 q ∨ InRange (onceAddr wp num) 4 q) →
      StackReg rt sp q ∨ RecW wp num q ∨ IdW (L.tb i) q ∨ InRange tp 8 q := fun q h ↦
    h.elim (fun h ↦ .inl (hsub 432 56 (by decide) (by decide) q h)) fun h ↦ .inr (.inl (.inr h))
  have f1 := f.off hstk htls hwa hap hX1 (fun q _ hx ↦ hso1 q hx)
    (fun q h ↦ by
      rcases h with h | h
      · obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange h
        rw [he]
        by_cases h8 : (q - (sp - 432#64)).toNat < 8
        · have h' := he1.mapped ((q - (sp - 432#64)).toNat + 104) (by omega)
          rwa [show sp - 536#64 + BitVec.ofNat 64 ((q - (sp - 432#64)).toNat + 104) =
            sp - 432#64 + BitVec.ofNat 64 (q - (sp - 432#64)).toNat by bv_omega] at h'
        · have h' := hmI1 ((q - (sp - 432#64)).toNat - 8) (by omega)
          rwa [show sp - 424#64 + BitVec.ofNat 64 ((q - (sp - 432#64)).toNat - 8) =
            sp - 432#64 + BitVec.ofNat 64 (q - (sp - 432#64)).toNat by bv_omega] at h'
      · obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange h
        rw [he]
        exact he1.once _ hlt)
    (mp_tr f.cnt (by decide) fun q hq ↦ hso1 q fun h ↦ h.elim
      (fun h ↦ hap q (off_tp (in_wide hq (by decide))) (hsub 432 56 (by decide) (by decide) q h))
      fun h ↦ rec_tp hwa q (.inr h) (in_wide hq (by decide)))
  have hslot1 := wa_off hso1 (by decide) (fun q hq hx ↦ hx.elim
    (stk_off hsz (a := 352) (la := 8) (b := 432) (lb := 56) (by decide) (by decide) (.inr (by decide)) hq)
    fun h ↦ hoff q h (hsub 352 8 (by decide) (by decide) q hq)) hslot
  -- `Once::call`, the record followed
  rcases once_phased hsys hsp hlib hy hFW hF1 hF1W hF1R hrs hstk hap hwa hk hLg hcnt hown hko hkc hrn hgn hvn htp0
      hb0 hv0 hm1M hp1 he1 hret1 hrsi1 hrdx1 f1 ha1 he01 he81 honce1 hslot1 hmI1 hc1 with
    htr | ⟨c, m2, s2, hnc, hcm2, hm12, hm2M, hpre, hqc, hbc, h0c, htc, hp2, hc2, hd2, hpc2, hrsp2, hr13_2, hr14_2, hr15_2,
      hdf2, hz2, hh2, hv2, hmI2, hmF2, hso2⟩
  · exact .inl htr
  have hx2 := wa_off hso2 (by decide) (fun q hq hx ↦ by
    rcases hx with hx | hx | hx
    · exact stk_off hsz (a := 384) (la := 8) (b := 552) (lb := 160) (by decide) (by decide) (.inr (by decide)) hq hx
    · exact stk_off hsz (a := 384) (la := 8) (b := 352) (lb := 8) (by decide) (by decide) (.inl (by decide)) hq hx
    · exact hrecS q hx (hsub 384 8 (by decide) (by decide) q hq)) hx1
  -- back in `initialize`, to 251, the run anchored at `c`
  have hGC : Guard r i F₁ R Lg (fun _ ↦ True) c c M :=
    ((Guard.of_all hk hLg).mono hnc.le (Nat.le_refl _)).restart hF1 hqc
  have hcntC := CountOn.restart hF1 hnc.le hcnt hqc
  rcases init_out hsys hsp hlib hy hstk hap hGC hcntC hown hF1W (kl := kl) hki hst hm2M hp2 hpc2
      hrsp2 hmI2 hx2 hxr hc2 with
    hrun | ⟨m3, s3, hm3, hm3M, hp3, hc3, hd3, hpc3, hrsp3, hregs3, hdf3, hmI3, hso3⟩
  · exact .inl (trace_post hy hF1 hF1R hLg hk hnc (Nat.le_refl M) hpre hqc hrun.1.1 hbc h0c htc)
  -- the memory from `s` to `s3`
  have hnI : ∀ q, ¬ InRange (sp - 552#64) 176 q → ¬ InRange (sp - 424#64) 48 q := fun q h hq ↦
    h (stk_in hsz (a := 424) (la := 48) (b := 552) (lb := 176) (by decide) (by decide) (by decide) (by decide) hq)
  have hso : SameOutside s.data.dmem s3.data.dmem
      (fun q ↦ InRange (sp - 552#64) 176 q ∨ InRange (sp - 352#64) 8 q ∨ RecW wp num q) := fun q hq ↦ by
    have hq1 : ¬ InRange (sp - 552#64) 176 q := fun h ↦ hq (.inl h)
    rw [hso3 q (hnI q hq1), hso2 q fun h ↦ by
        rcases h with h | h | h
        · exact hq1 (stk_in hsz (a := 552) (la := 160) (b := 552) (lb := 176) (by decide) (by decide) (by decide)
            (by decide) h)
        · exact hq (.inr (.inl h))
        · exact hq (.inr (.inr h)),
      hso1 q fun h ↦ by
        rcases h with h | h
        · exact hq1 (stk_in hsz (a := 432) (la := 56) (b := 552) (lb := 176) (by decide) (by decide) (by decide)
            (by decide) h)
        · exact hq (.inr (.inr (.inr h)))]
  have hR3 : ∀ q, RecW wp num q → s3.data.dmem.get? q = s2.data.dmem.get? q := fun q h ↦
    hso3 q fun hx ↦ hrecS q h (hsub 424 48 (by decide) (by decide) q hx)
  have hV3 : ∀ q, InRange (sp - 352#64) 8 q → s3.data.dmem.get? q = s2.data.dmem.get? q := fun q h ↦
    hso3 q (stk_off hsz (a := 352) (la := 8) (b := 424) (lb := 48) (by decide) (by decide) (.inr (by decide)) h)
  have hz3 := wa_tr hz2 (by decide) fun q hq ↦ hR3 q (.inr hq)
  have hh3 := wa_tr hh2 (by decide) fun q hq ↦ hR3 q (.inl hq)
  have hv3 := wa_tr hv2 (by decide) hV3
  have hmX : ∀ q, (InRange (sp - 552#64) 176 q ∨ InRange (sp - 352#64) 8 q ∨ RecW wp num q) →
      (s3.data.dmem.get? q).isSome := fun q h ↦ by
    rcases h with h | h | h | h
    · obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange h
      rw [he]
      by_cases h8 : (q - (sp - 552#64)).toNat < 128
      · rw [hso3 _ (stk_off hsz (a := 552) (la := 128) (b := 424) (lb := 48) (by decide) (by decide)
          (.inl (by decide)) (LibcWitness.inRange_ofNat h8 (by decide)))]
        exact hmF2 _ h8
      · have h' := hmI3 ((q - (sp - 552#64)).toNat - 128) (by omega)
        rwa [show sp - 424#64 + BitVec.ofNat 64 ((q - (sp - 552#64)).toNat - 128) =
          sp - 552#64 + BitVec.ofNat 64 (q - (sp - 552#64)).toNat by bv_omega] at h'
    · obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange h
      rw [he]
      exact hv3.1 _ hlt
    · obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange h
      rw [he]
      exact hh3.1 _ hlt
    · obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange h
      rw [he]
      exact hz3.1 _ hlt
  have hX : ∀ q, (InRange (sp - 552#64) 176 q ∨ InRange (sp - 352#64) 8 q ∨ RecW wp num q) →
      StackReg rt sp q ∨ RecW wp num q ∨ IdW (L.tb i) q ∨ InRange tp 8 q := fun q h ↦ by
    rcases h with h | h | h
    · exact .inl (hsub 552 176 (by decide) (by decide) q h)
    · exact .inl (hsub 352 8 (by decide) (by decide) q h)
    · exact .inr (.inl h)
  have f3 := f.off hstk htls hwa hap hX (fun q _ hx ↦ hso q hx) hmX
    (mp_tr f.cnt (by decide) fun q hq ↦ hso q fun h ↦ by
      rcases h with h | h | h
      · exact hap q (off_tp (in_wide hq (by decide))) (hsub 552 176 (by decide) (by decide) q h)
      · exact hap q (off_tp (in_wide hq (by decide))) (hsub 352 8 (by decide) (by decide) q h)
      · exact rec_tp hwa q h (in_wide hq (by decide)))
  have hmL3 : Mapped s3.data.dmem (sp - 376#64) 128 := fun j hj ↦ by
    have hq : InRange (sp - 376#64) 128 (sp - 376#64 + BitVec.ofNat 64 j) := LibcWitness.inRange_ofNat hj (by decide)
    by_cases hv : InRange (sp - 352#64) 8 (sp - 376#64 + BitVec.ofNat 64 j)
    · obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange hv
      rw [he]
      exact hv3.1 _ hlt
    · rw [hso _ fun h ↦ by
        rcases h with h | h | h
        · exact stk_off hsz (a := 376) (la := 128) (b := 552) (lb := 176) (by decide) (by decide)
            (.inr (by decide)) hq h
        · exact hv h
        · exact hrecS _ h (hsub 376 128 (by decide) (by decide) _ hq)]
      exact hat.mapped j hj
  refine .inr ⟨c, m3, s3, hnc, by omega, by omega, hm3M, hpre, hqc, hbc, h0c, htc, hp3, hc3, fun h ↦ hd3 (hd2 (hd1 h)),
    ⟨hpc3, hrsp3, (hregs3 .r14 (by decide)).trans (hr14_2.trans ((hregs1 .r14 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hat.r14)), hmL3⟩, f3, hz3, hh3, hv3,
    (hregs3 .r13 (by decide)).trans (hr13_2.trans (hregs1 .r13 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide))),
    (hregs3 .r14 (by decide)).trans (hr14_2.trans (hregs1 .r14 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide))),
    (hregs3 .r15 (by decide)).trans (hr15_2.trans (hregs1 .r15 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide))),
    hdf3.trans (hdf2.trans hdf1), hso⟩

/-- **Stage `23`, the record followed** (`adv_atHd12` with the record in `F₁`): from the loop head's 12
(`StartAt.atHd12`) at `m`, the run anchored at `n` within `F₁ ⊇ F ∪ RecW`, the `Once` word `3` on the view and the
buffer naming no byte of the record at `n`: the record's trace to `M`, or the start's end (`StartEnd`) at some `m5`
with `m ≤ m5 ≤ M` and the trace to `m5`. -/
theorem trace23 (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) (hlib : TextOk lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat} {M : Nat}
    (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWr L i box tp wp num q → ¬ F q) {F₁ : BitVec 64 → Prop} (hF1 : ∀ q, F q → F₁ q)
    (hF1W : ∀ q, StartWrO L i tb box tp wp num q → ¬ F₁ q) (hF1R : ∀ q, RecW wp num q → F₁ q)
    (hrs : RecOffStack L i wp num) (hstk : StartStackIn L i rt sp) (htls : StartTlsIn L i tb)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num) (hca : StartCountApart L i box tp dp p wp np nl num)
    (hwa : StartWordsApart L i tb box tp dp p wp np nl num) (htbL : tb = (L.tb i))
    (hk : Lift.KeepOn r i F R n n M) (hLg : ∀ k, k ≤ M → Lg (r.s k).lib) (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q) (hox : o n ≤ x0) (hx0 : x0 + 3 < 2 ^ 63)
    {ki ko kc : Nat} (hki : Placed ProverX64V3Clmul.Std.GetOrInitClosure0.code ki)
    (hko : Placed ProverX64V3Clmul.Isa.OnceCall.code ko)
    (hkc : Placed ProverX64V3Clmul.Runtime.ThreadCellInitClosure.code kc)
    (hb0 : BufIn r i n fun q ↦ ¬ RecW wp num q)
    (hv0 : WordAt ((r.s n).view (arch lib Call Spawn) i) (onceAddr wp num) 4 3)
    {s : MachineState} {m : Nat} (hmM : m ≤ M) (hp : SPos r i n tb F₁ (StartRd L i box tp dp p wp np nl num) R s m)
    (hs : StartAt rt sp tb box tp dp p wp np num nl (o m) 23 s ((r.s m).view (arch lib Call Spawn) i)) :
    OnceTrace r i wp tp num n M ∨
      ∃ m5, m ≤ m5 ∧ m5 ≤ M ∧ OnceTrace r i wp tp num n m5 ∧ ∃ t', (r.s m5).thr i = some t' ∧
        StartEnd lib sp tb p wp tp x0 num (view t'.st ((r.s m5).view (arch lib Call Spawn) i)) := by
  subst htbL
  cases hs with
  | @atHd12 _ _ kl hkl common pc rsp r14 rbx rax df current record count dtors =>
  have f := LhF.of common record current
  have hfl := stkFrame common.stack (o := 376) (len := 128) (by decide) (by decide)
  have hG1 : Guard r i F₁ R Lg (fun _ ↦ True) n n M := Guard.of_all (KeepOn.anti hF1 hk) hLg
  have hcnt1 := CountOn.anti hF1 hcnt
  have doneA : RunsOk r i n F₁ (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M →
      OnceTrace r i wp tp num n M := fun h ↦ trace_pre hy hF1 hF1R hLg hk (Nat.le_refl M) h.1.1 hb0 hv0
  -- 12 → 24
  rcases hd_arr hsys hsp hlib hy hF1W hstk htls hap hca hwa hG1 hcnt1 hown hkl record.poolNoWrap hmM hp f pc rsp
      r14 rbx rax df record.once count with
    hrun | ⟨m1, s1, hm1, hm1M, hp1, hc1, hd1, hat1, f1, hid1, hit1, honce1, hrax1, hr15_1, hr13_1, hdf1, hw56_1⟩
  · exact .inl (doneA hrun)
  -- 24 → 31
  rcases hd_cur hsys hsp hlib hy hF1W hstk htls hap hca hwa hG1 hcnt1 hown hox hx0 hkl
      common.handle.arcNoWrap common.handle.align hm1M hp1 hat1 f1 hrax1 hc1 with
    hrun | ⟨m2, s2, hm2, hm2M, hp2, hc2, hd2, hat2, f2, hkeep2, -, hregs2, hdf2, hw24_2⟩
  · exact .inl (doneA hrun)
  have hnslot : ∀ q, ¬ StackReg rt sp q → ¬ InRange (sp - 376#64 + BitVec.ofNat 64 24) 8 q := fun q hs hx ↦
    hs (hfl.1 q (in_sub hx (by decide) (by decide)))
  have honce2 := wa_tr honce1 (by decide) fun q hq ↦
    hkeep2 q (.inr (.inr (.inr (.inr (.inr (.inl hq)))))) (hnslot q (hap q (ko_once hq).2))
  -- 31 → 250
  rcases hd_once hsys hsp hlib hy hF1W hstk htls hap hwa hG1 hcnt1 hown hkl record.noWrap hm2M hp2 hat2 f2
      ((hregs2 .r13 (by decide)).trans hr13_1) honce2 hc2 with
    hrun | ⟨m3, s3, hm3, hm3M, hp3, hc3, hd3, hat3, f3, hmem3, hrdi3, hrsi3, hregs3, hdf3⟩
  · exact .inl (doneA hrun)
  -- 250 → 251, the record followed
  rcases init_phased hsys hsp hlib hy hFW hF1 hF1W hF1R hrs hstk hap hwa hk hLg hcnt hown hkl hki hko hkc htls
      record.noWrap common.gotNoWrap common.vtNoWrap common.handle.nz hb0 hv0 hm3M hp3 hat3 f3
      (hrdi3.trans ((hregs2 .r13 (by decide)).trans hr13_1)) hrsi3 (wa_tr honce2 (by decide) fun q _ ↦ hmem3 q)
      (wa_tr hw24_2 (by decide) fun q _ ↦ hmem3 q) hc3 with
    htr | ⟨c, m4, s4, hnc, hcm4, hm34, hm4M, hpre, hqc, hbc, h0c, htc, hp4, hc4, hd4, hat4, f4, hz4, hh4, hv4, -, -, hr15_4,
      hdf4, hso4⟩
  · exact .inl htr
  -- 251 → 51, the run anchored at `c`
  have hGC : Guard r i F₁ R Lg (fun _ ↦ True) c c M :=
    ((Guard.of_all hk hLg).mono hnc.le (Nat.le_refl _)).restart hF1 hqc
  have hcntC := CountOn.restart hF1 hnc.le hcnt hqc
  rcases hd_back hsys hsp hlib hy hF1W hstk hap hGC hcntC hown hkl common.gotNoWrap hm4M hp4 hat4 f4 hv4 hc4 with
    hrun | ⟨m5, s5, hm5, hm5M, hp5, hc5, hd5, hat5, hr13_5, hrbx5, hrbp5, hdf5, hw16_5, hout5, hk56_5⟩
  · exact .inl (trace_post hy hF1 hF1R hLg hk hnc (Nat.le_refl M) hpre hqc hrun.1.1 hbc h0c htc)
  have htr5 : OnceTrace r i wp tp num n m5 :=
    trace_post hy hF1 hF1R hLg hk hnc hm5M hpre hqc hp5.1.1.2.1 hbc h0c htc
  have hnm : n ≤ m := hp.1.1.1
  -- the end, on the view
  have hsz : (sp - 552#64).toNat + 560 ≤ 2 ^ 64 :=
    (stkFrame common.stack (o := 552) (len := 560) (by decide) (by decide)).2.2
  have hS := (stkFrame common.stack (o := 552) (len := 560) (by decide) (by decide)).1
  have hrecS : ∀ q, RecW wp num q → ¬ StackReg rt sp q := fun q h ↦
    h.elim (fun h ↦ hap q (ko_rec h).2) fun h ↦ hap q (ko_once h).2
  -- a byte off the stack and the record's words, carried from `s2` to `s5`
  have carry : ∀ q, ¬ StackReg rt sp q → ¬ RecW wp num q → s5.data.dmem.get? q = s2.data.dmem.get? q :=
    fun q hs hr ↦ by
      rw [hout5 q fun hx ↦ hs (hfl.1 q hx), hso4 q fun h ↦ by
        rcases h with h | h | h
        · exact hs (hS q (stk_in hsz (a := 552) (la := 176) (b := 552) (lb := 560) (by decide) (by decide)
            (by decide) (by decide) h))
        · exact hs (hfl.1 q (in_sub h (by decide) (by decide)))
        · exact hr h, hmem3 q]
  -- a thread-local word of the start, from `s1` to `s5`
  have hT : ∀ {l : Label} {k : Nat}, (l, k) ∈ startTlsWords → ∀ q, InRange (blockOf (L.tb i) (addrOf l)) k q →
      s5.data.dmem.get? q = s1.data.dmem.get? q := fun hw q hq ↦
    have hin := tls_in htls hw q hq
    (carry q (hap q (ko_tls hin).2) (rec_tls hwa hw q hq)).trans
      (hkeep2 q (.inr (.inl hin)) (hnslot q (hap q (ko_tls hin).2)))
  have hid5 := wa_tr hid1 (by decide) (hT workerId_mem)
  have hit5 := wa_tr hit1 (by decide) (hT inTask_mem)
  have hcur5 := wa_tr f4.current (by decide) fun q hq ↦
    hout5 q fun hx ↦ hap q (ko_tls (tls_in htls current_mem q hq)).2 (hfl.1 q hx)
  have hent5 := wa_tr hh4 (by decide) fun q hq ↦ hout5 q fun hx ↦ hap q (ko_rec hq).2 (hfl.1 q hx)
  have hz5 := wa_tr hz4 (by decide) fun q hq ↦ hout5 q fun hx ↦ hap q (ko_once hq).2 (hfl.1 q hx)
  -- the frame's word at 56
  have e56 : sp - 376#64 + BitVec.ofNat 64 56 = sp - 320#64 := sp_add rfl (by decide)
  have e24 : sp - 376#64 + BitVec.ofNat 64 24 = sp - 352#64 := sp_add rfl (by decide)
  rw [e56] at hw56_1 hk56_5
  rw [e24] at hkeep2 hso4
  have hw56_5 := wa_tr hw56_1 (by decide) fun q hq ↦ by
    have hst : StackReg rt sp q := hS q (stk_in hsz (a := 320) (la := 8) (b := 552) (lb := 560) (by decide)
      (by decide) (by decide) (by decide) hq)
    have hn24 := stk_off hsz (a := 320) (la := 8) (b := 352) (lb := 8) (by decide) (by decide) (.inr (by decide)) hq
    rw [hk56_5 q hq, hso4 q fun h ↦ by
        rcases h with h | h | h
        · exact stk_off hsz (a := 320) (la := 8) (b := 552) (lb := 176) (by decide) (by decide) (.inr (by decide))
            hq h
        · exact hn24 h
        · exact hrecS q h hst,
      hmem3 q]
    exact hkeep2 q (.inl (hstk q hst)) hn24
  -- `CURRENT`'s address at the frame's 16
  rw [hr15_4, hregs3 .r15 (by decide) (by decide) (by decide), hregs2 .r15 (by decide), hr15_1] at hw16_5
  -- the count's references the others hold, at most `x0`
  have hole : o m5 ≤ x0 := by
    have hq : Lift.Quiet r i F n m5 := DrainWalk.quiet_restart r i n hF1 hqc hp5.1.1.2.1
    have h := countOn_le hcnt (m5 - n) (by omega) (by rw [show n + (m5 - n) = m5 by omega]; exact hq)
    rw [show n + (m5 - n) = m5 by omega] at h
    omega
  obtain ⟨⟨⟨-, -, t, ht, -, -, hat⟩, -, -⟩, -⟩ := hp5
  -- the view keeps the kept bytes (the rely, `StartHyp.keep`)
  have hK : ∀ q, StartKept L i box tp dp p wp np nl num q →
      ((r.s m5).view (arch lib Call Spawn) i).get? q = s5.data.dmem.get? q := fun q hk ↦ hy.keep _ _ hat.2 q hk
  refine .inr ⟨m5, by omega, hm5M, htr5, t, ht, ?_⟩
  rw [hat.1]
  exact StartEnd.ready hkl hat5.pc hat5.rsp hat5.r14 hr13_5
    (wa_tr hid5 (by decide) fun q hq ↦ hK q (.inr (.inl (tls_in htls workerId_mem q hq))))
    (wa_tr hit5 (by decide) fun q hq ↦ hK q (.inr (.inl (tls_in htls inTask_mem q hq))))
    (wa_tr hcur5 (by decide) fun q hq ↦ hK q (.inr (.inl (tls_in htls current_mem q hq))))
    (wa_tr hent5 (by decide) fun q hq ↦ hK q (.inr (.inr (.inr (.inr (.inl hq))))))
    (wa_tr hz5 (by decide) fun q hq ↦ hK q (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))
    ⟨o m5, hole, by rw [Nat.add_comm]; exact hc5⟩ (hd5 (hd4 (hd3 (hd2 (hd1 dtors)))))
    hrbx5 hrbp5 (hdf5.trans (hdf4.trans (hdf3.trans (hdf2.trans hdf1))))
    (wa_tr hw16_5 (by decide) fun q hq ↦ hK q (.inl (hstk q (hfl.1 q (in_sub hq (by decide) (by decide))))))
    (by
      rw [show sp - 376#64 + 56#64 = sp - 320#64 from e56]
      exact wa_tr hw56_5 (by decide) fun q hq ↦ hK q (.inl (hstk q (hS q (stk_in hsz (a := 320) (la := 8)
        (b := 552) (lb := 560) (by decide) (by decide) (by decide) (by decide) hq)))))

end

end ProverAsm.Threads.Start
