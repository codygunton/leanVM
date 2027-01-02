import ProverX64V3Clmul.Runtime.Threads.Start.Stage17
import ProverX64V3Clmul.Runtime.Threads.Start.Stage16
import ProverX64V3Clmul.Runtime.Threads.Start.Stage13
import ProverX64V3Clmul.Runtime.Threads.Start.HkSegs
import ProverX64V3Clmul.Runtime.Threads.Start.HkAccess

/-!
# The start's nineteenth stage: the spawn hooks, to `register` (threads, a thread's start)

`adv_atHooks`: at the shim's call of the spawn hooks (23, `StartAt.atHooks`, stage `18`), the call instruction
(`plt_callOk`, `shHooks23`) enters the hooks (placed at `kh`) with the return address the shim's 24 at `sp - 256`, so
their frame is the 112 bytes at `sp - 360`. The prologue (`hkHead_run`), the closure's hooks' word (9, `data9_run`: the
copy's word at 24, `0`), the walk to the TLS call (`hkRead_run`), the call of `__tls_get_addr` through its stub at 13
(`plt_stub`, then `lcall_upto_k` with `tls_at`, `tls_atom`: RAX the thread's block), `hkGetAddr_run` (R14
`SPAWN_HOOKS`' word), the state byte's load (15, `state15_run`: `1`, the new thread's) and `hkState_run` bring the
thread to the call of `register` (91, `StartAt.atHkReg`, stage `19`). Or the start runs at `M`.

After the box's free, the kept bytes are `StartKept` (`KeptIn.a`); the TLS call's kept bytes off the stack are
carried off the `errno` word and the box (`facts_callA`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

section
variable [Host] {L : PoolLayout} {i : Nat} {box tp dp p wp np : BitVec 64} {nl num : Nat}

/-- The facts' regions off `X` and off `Y` are off `X ∨ Y`. -/
theorem FactsOff.or {X Y : BitVec 64 → Prop} (h₁ : FactsOff L i box tp dp p wp np nl num X)
    (h₂ : FactsOff L i box tp dp p wp np nl num Y) :
    FactsOff L i box tp dp p wp np nl num (fun q ↦ X q ∨ Y q) :=
  ⟨fun q hq hx ↦ hx.elim (h₁.dp q hq) (h₂.dp q hq), fun q hq hx ↦ hx.elim (h₁.workers q hq) (h₂.workers q hq),
    fun q hq hx ↦ hx.elim (h₁.handle q hq) (h₂.handle q hq), fun q hq hx ↦ hx.elim (h₁.once q hq) (h₂.once q hq),
    fun q hq hx ↦ hx.elim (h₁.words q hq) (h₂.words q hq), fun q hq hx ↦ hx.elim (h₁.name q hq) (h₂.name q hq),
    fun q hq hx ↦ hx.elim (h₁.image q hq) (h₂.image q hq)⟩

/-- **The common facts, the worker's record and `CURRENT` after the box's free, carried to `d'` across a library
call**: the kept bytes (`StartKept`) off the stack and the `errno` word as at `d`, the stack, the count and `DTORS`
mapped. The box, freed, is not kept, and none of the facts' regions meets it (`factsOff_box`). -/
theorem factsD_callA {rt : Runtime} {sp : BitVec 64} (htls : StartTlsIn L i (L.tls i).1)
    (hwa : StartWordsApart L i (L.tls i).1 box tp dp p wp np nl num) (hba : StartBoxApart box dp p np nl)
    {d d' : DataMem}
    (hoff : ∀ q, StartKept L i box tp dp p wp np nl num q → StartOff L i box tp dp p wp np nl num q →
      ¬ InRange ((L.tls i).1 + L.errnoOff) 4 q → d'.get? q = d.get? q)
    (hmap : Mapped d' (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8)) (hcnt : Mapped d' tp 8)
    (hD : Mapped d' (addrOf dtorsKeyLabel) 8)
    (common : StartCommon rt sp (L.tls i).1 tp p wp np nl d) (record : StartRecord d p wp num)
    (current : WordAt d (blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat) :
    StartCommon rt sp (L.tls i).1 tp p wp np nl d' ∧ StartRecord d' p wp num ∧
      WordAt d' (blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat := by
  have hX := (factsOff_errno hwa).or (factsOff_box hba hwa)
  have hoffX : ∀ q, KO L i box tp dp p wp np nl num q →
      ¬ (InRange ((L.tls i).1 + L.errnoOff) 4 q ∨ InRange box 24 q) → d'.get? q = d.get? q := fun q hq hx ↦
    hq.1.cases.elim (fun hk ↦ hoff q hk hq.2 fun he ↦ hx (.inl he)) fun hb ↦ absurd (.inr hb) hx
  have hXt : ∀ w ∈ startTlsWords, ∀ q, InRange (blockOf (L.tls i).1 (addrOf w.1)) w.2 q →
      ¬ (InRange ((L.tls i).1 + L.errnoOff) 4 q ∨ InRange box 24 q) := fun w hw q hq hx ↦
    hx.elim ((errno_pairs hwa).1 w hw q hq) fun hb ↦
      (hwa.reads _ List.mem_cons_self _ (List.mem_map_of_mem hw) q hq).1 hb
  have hc0 : (currentDtpoffLabel, 8) ∈ startTlsWords := List.mem_cons_self
  have htm : ∀ w ∈ startTlsWords, Mapped d' (blockOf (L.tls i).1 (addrOf w.1)) w.2 := fun w hw ↦
    mp_tr (common.tlsMap w hw).1 (by have := (common.tlsMap w hw).2; unfold NoWrap at this; omega)
      fun q hq ↦ hoffX q (ko_tls (htls w hw q hq)) (hXt w hw q hq)
  exact ⟨common_trX hX hoffX common htm hmap hcnt hD, record_trX hX hoffX record,
    wa_tr current (by decide) fun q hq ↦ hoffX q (ko_tls (htls _ hc0 q hq)) (hXt _ hc0 q hq)⟩

/-- **The facts of a stage after the box's free, carried to `d'` across a library call**: the kept bytes
(`StartKept`) off the stack and the `errno` word as at `d`, the stack, the count and `DTORS` mapped. The box, freed,
is not kept, and none of the facts' regions meets it (`factsOff_box`). -/
theorem facts_callA {rt : Runtime} {sp : BitVec 64} (htls : StartTlsIn L i (L.tls i).1)
    (hwa : StartWordsApart L i (L.tls i).1 box tp dp p wp np nl num) (hba : StartBoxApart box dp p np nl)
    {d d' : DataMem}
    (hoff : ∀ q, StartKept L i box tp dp p wp np nl num q → StartOff L i box tp dp p wp np nl num q →
      ¬ InRange ((L.tls i).1 + L.errnoOff) 4 q → d'.get? q = d.get? q)
    (hmap : Mapped d' (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8)) (hcnt : Mapped d' tp 8)
    (hD : Mapped d' (addrOf dtorsKeyLabel) 8)
    (common : StartCommon rt sp (L.tls i).1 tp p wp np nl d) (hooks : HooksTls d (L.tls i).1)
    (record : StartRecord d p wp num)
    (current : WordAt d (blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat) :
    StartCommon rt sp (L.tls i).1 tp p wp np nl d' ∧ HooksTls d' (L.tls i).1 ∧ StartRecord d' p wp num ∧
      WordAt d' (blockOf (L.tls i).1 (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat := by
  obtain ⟨c, r, cu⟩ := factsD_callA htls hwa hba hoff hmap hcnt hD common record current
  have hh0 : (spawnHooksDtpoffLabel, 9) ∈ startTlsWords :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hk : ∀ q, InRange (blockOf (L.tls i).1 (addrOf spawnHooksDtpoffLabel)) 9 q → d'.get? q = d.get? q :=
    fun q hq ↦
      have hko : KO L i box tp dp p wp np nl num q := ko_tls (htls _ hh0 q hq)
      hoff q (hko.1.cases.resolve_right fun hb ↦ tls_box hwa hh0 q hb hq) hko.2 ((errno_pairs hwa).1 _ hh0 q hq)
  exact ⟨c, ⟨wa_tr hooks.1 (by decide) fun q hq ↦ hk q (in_wide hq (by decide)),
    wa_tr hooks.2 (by decide) fun q hq ↦ hk q (in_sub (o := 8) hq (by decide) (by decide))⟩, r, cu⟩

end

/-- **The closure's words carried** where its 56 bytes did not change. -/
theorem closure_tr [Kraken.Labels] {d d' : DataMem} {dp p : BitVec 64} {num : Nat} (h : StartClosure d dp p num)
    (hd : ∀ q, InRange dp 56 q → d'.get? q = d.get? q) : StartClosure d' dp p num where
  cap := wa_tr h.cap (by decide) fun q hq ↦ hd q (in_wide hq (by decide))
  len := wa_tr h.len (by decide) fun q hq ↦ hd q (in_sub (o := 16) hq (by decide) (by decide))
  hooks := wa_tr h.hooks (by decide) fun q hq ↦ hd q (in_sub (o := 24) hq (by decide) (by decide))
  pool := wa_tr h.pool (by decide) fun q hq ↦ hd q (in_sub (o := 32) hq (by decide) (by decide))
  num := wa_tr h.num (by decide) fun q hq ↦ hd q (in_sub (o := 40) hq (by decide) (by decide))
  dpMapped := mp_tr h.dpMapped (by decide) hd
  dpNoWrap := h.dpNoWrap

/-- **A return address's word carried** where its 8 bytes did not change. -/
theorem ret_tr {d d' : DataMem} {a : BitVec 64} {x : Int64}
    (h : Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt d a 8).getD 0)) = x)
    (hd : ∀ q, InRange a 8 q → d'.get? q = d.get? q) :
    Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt d' a 8).getD 0)) = x := by
  rw [LibcWitness.loadInt_congr (d := d) fun j hj ↦ hd _ (LibcWitness.inRange_ofNat hj (by decide))]
  exact h

/-- **After a call instruction** (`CallEnd`'s bytes, the frame the `n` bytes at `b` with RSP `b + o`): every byte
but the return address's 8, at `b + (o - 8)`, is as at the site. -/
theorem callEnd_kept [Host] {k j : Nat} {b : BitVec 64} {n o : Nat} {pc' : Int64} {u st : MachineState}
    (hce : CallEnd k j b n o pc' u st) (ho8 : 8 ≤ o) {q : BitVec 64}
    (hq : ¬ InRange (b + BitVec.ofNat 64 (o - 8)) 8 q) : st.data.dmem.get? q = u.data.dmem.get? q := by
  by_cases hf : InRange b n q
  · obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange hf
    rw [he]
    refine hce.2.2.2.2.2.2.1 _ hlt ?_
    rcases Nat.lt_or_ge (q - b).toNat (o - 8) with h | h
    · exact .inl h
    · refine .inr (Classical.byContradiction fun hc ↦ hq ?_)
      unfold InRange at hf ⊢
      bv_omega
  · exact hce.2.2.2.2.2.1 q hf

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

/-- **Stage `18` advances**: from the shim's call of the spawn hooks (23), into the hooks, through the TLS call and
`SPAWN_HOOKS`' state byte (`1`, a new thread's), to the call of `register` (91, stage `19`), or the start runs at
`M`. -/
theorem adv_atHooks (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : LibOffProg lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat} {M : Nat}
    {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop}
    (hL : StartLibs lib Call Spawn rt L.errnoOff B K Lg)
    (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWr L i box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp) (htls : StartTlsIn L i tb)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hca : StartCountApart L i box tp dp p wp np nl num) (hba : StartBoxApart box dp p np nl)
    (hwa : StartWordsApart L i tb box tp dp p wp np nl num) (htbL : tb = (L.tls i).1)
    (hG : Guard r i F R Lg (fun _ ↦ True) n n M) (hcnt : CountOn r i F tp o n M)
    (hnr : StartNoRead r i F L box n M) (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    (hstko : ∀ g q, StkOf L i q → ¬ Call.own g q)
    (hEo : ∀ g q, InRange ((L.tls i).1 + L.errnoOff) 4 q → ¬ Call.own g q)
    {kh kst : Nat} (hkh : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure0.code kh)
    (hstub : Placed tlsStubCode kst) :
    Advance r i n tb F (StartRd L i box tp dp p wp np nl num) (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o
      M 18 := by
  subst htbL
  intro s m hmM hp hs
  cases hs with
  | @atHooks _ _ ks hks common pc rsp rdi df clos hooks current record count dtors =>
  -- the regions: the call's 184 bytes at `sp - 256`, the hooks' frame at `sp - 360`, the TLS call's 120 at `sp - 368`
  obtain ⟨hfr0, hmf0, hnwf0⟩ := stkFrame common.stack (o := 256) (len := 184) (by decide) (by decide)
  have hfb := stkFrame common.stack (o := 360) (len := 112) (by decide) (by decide)
  have hcopy : ∀ q, InRange (sp - 248#64 + 64#64) 56 q → StackReg rt sp q := fun q hq ↦
    (stkFrame common.stack (o := 248) (len := 176) (by decide) (by decide)).1 q
      (in_sub (o := 64) hq (by decide) (by decide))
  -- 23: the call of the hooks
  have hrsp0 : rspOf s.data = sp - 256#64 + BitVec.ofNat 64 8 := by rw [rsp]; bv_omega
  rcases fr_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfr0 (Ok₀ := CodePc) (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (plt_callOk hks shHooks23 callLeaf_hooks23 (Nat.le_refl _) pc hrsp0 hmf0 hnwf0 (codeOk hks)) hp hmM count
      (hKi := KeptIn.a) with
    hrun | ⟨m1, s1, hm1, hm1M, ⟨hpc1, hret1, hrsp1, hregs1, hdf1, hso1, hin1, hmf1⟩, hp1, hc1, hd1⟩
  · exact .inl hrun
  have hce1 : CallEnd ks 23 (sp - 256#64) 184 8 s1.pc s s1 :=
    ⟨rfl, hret1, hrsp1, hregs1, hdf1, hso1, hin1, hmf1⟩
  have hk1 : ∀ q, ¬ InRange (sp - 256#64) 8 q → s1.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦
    callEnd_kept hce1 (Nat.le_refl _) (by simpa using hq)
  obtain ⟨common1, hooks1, record1, current1⟩ :=
    factsC_frame htls hwa hap hfr0 hso1 hmf1 common hooks record current
  have hrsp1' : rspOf s1.data = sp - 256#64 := by rw [hrsp1, rsp]; bv_omega
  have hret1' : Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt s1.data.dmem (sp - 256#64) 8).getD 0)) =
      Host.addrOf (ks + 24) := by
    have h := hret1
    unfold retOf at h
    rwa [hrsp1'] at h
  have hcpy1 : ∀ q, InRange (sp - 248#64 + 64#64) 56 q → ¬ InRange (sp - 256#64) 8 q := fun q hq hr ↦ by
    unfold InRange at hq hr; bv_omega
  have clos1 := closure_tr clos fun q hq ↦ hk1 q (hcpy1 q hq)
  -- 0 → 9: the hooks' prologue
  have hent : Hooks.HkEntry kh (sp - 360#64) s1 :=
    ⟨hpc1.trans (hkh.label (j := 0) rfl), by rw [hrsp1']; bv_omega,
      (stkFrame common1.stack (o := 360) (len := 112) (by decide) (by decide)).2.1⟩
  rcases fr_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfb.1 (Ok₀ := CodePc) (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (eventually_keepOk (Hooks.hkHead_run hkh hfb.2.2 hent)) hp1 hm1M hc1 (hKi := KeptIn.a) with
    hrun | ⟨m2, s2, hm2, hm2M, ⟨⟨hat2, hrbx2, -, -, -, -, hdf2, hrk2, hrdi2⟩, hso2⟩, hp2, hc2, hd2⟩
  · exact .inl hrun
  obtain ⟨common2, hooks2, record2, current2⟩ :=
    factsC_frame htls hwa hap hfb.1 hso2 hat2.mapped common1 hooks1 record1 current1
  have hcpyF : ∀ q, InRange (sp - 248#64 + 64#64) 56 q → ¬ InRange (sp - 360#64) 112 q := fun q hq hf ↦ by
    unfold InRange at hq hf; bv_omega
  have clos2 := closure_tr clos1 fun q hq ↦ hso2 q (hcpyF q hq)
  have hretR : ∀ q, InRange (sp - 256#64) 8 q → InRange (sp - 360#64 + BitVec.ofNat 64 104) 8 q := fun q hq ↦ by
    unfold InRange at hq ⊢; bv_omega
  have hret2 := ret_tr hret1' fun q hq ↦ hrk2 q (hretR q hq)
  have hrdi1 : reg s1.data .rdi = sp - 248#64 + 64#64 := (hregs1 .rdi (by decide)).trans rdi
  -- 9: the closure's hooks' word, `0`, into R15
  rcases ro_upto hsys hsp hlib hy hG hcnt hown (a := sp - 248#64 + 64#64) (len := 32)
      (fun q hq ↦ .inl (hstk q (hcopy q (in_wide hq (by decide))))) (Ok₀ := CodePc) (fun _ h ↦ h)
      (fun _ _ ↦ trivial)
      (Hooks.data9_run hkh hat2.pc (hrdi2.trans hrdi1) (fun j hj ↦ clos2.dpMapped j (by omega))
        (by have := clos2.dpNoWrap; unfold NoWrap at this ⊢; omega)) hp2 hm2M hc2 (hKi := KeptIn.a) with
    hrun | ⟨m3, s3, hm3, hm3M, ⟨hpc3, hr15, hrg3, hdf3, hmem3⟩, hp3, hc3, hd3⟩
  · exact .inl hrun
  have h15 : reg s3.data .r15 = 0#64 := by
    rw [hr15, show BitVec.ofNat 64 24 = 24#64 from rfl, clos2.hooks.2]
  have hat3 : Hooks.HkAt kh (sp - 360#64) 10 s3 :=
    ⟨hpc3, (hrg3 .rsp (by decide)).trans hat2.rsp, mp_tr hat2.mapped (by decide) fun q _ ↦ hmem3 q⟩
  -- 10 → 13: to the TLS call
  rcases fr_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfb.1 (Ok₀ := CodePc) (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (eventually_keepOk (Hooks.hkRead_run hkh hfb.2.2 hat3)) hp3 hm3M hc3 (hKi := KeptIn.a) with
    hrun | ⟨m4, s4, hm4, hm4M, ⟨⟨hat4, hsv4, hrdi4, hdf4, hrk4⟩, hso4⟩, hp4, hc4, hd4⟩
  · exact .inl hrun
  have hd34 : ∀ q, s4.data.dmem.get? q = s2.data.dmem.get? q ∨ InRange (sp - 360#64) 112 q := fun q ↦ by
    by_cases hf : InRange (sp - 360#64) 112 q
    · exact .inr hf
    · exact .inl ((hso4 q hf).trans (hmem3 q))
  have common4 := (factsC_frame htls hwa hap hfb.1 (fun q hq ↦ (hso4 q hq).trans (hmem3 q)) hat4.mapped common2
    hooks2 record2 current2)
  obtain ⟨common4, hooks4, record4, current4⟩ := common4
  have clos4 := closure_tr clos2 fun q hq ↦ (hso4 q (hcpyF q hq)).trans (hmem3 q)
  have hret4 := ret_tr hret2 fun q hq ↦ (hrk4 q (hretR q hq)).trans (hmem3 q)
  have hrbx4 : reg s4.data .rbx = sp - 248#64 + 64#64 :=
    hsv4.1.trans ((hrg3 .rbx (by decide)).trans (hrbx2.trans hrdi1))
  have h154 : reg s4.data .r15 = 0#64 := hsv4.2.2.2.2.trans h15
  -- 13: the call instruction and the stub, to `__tls_get_addr`'s entry
  obtain ⟨hfrT, hmfT, hnwfT⟩ := stkFrame common4.stack (o := 368) (len := 120) (by decide) (by decide)
  have hls : "__tls_get_addr" ∈ startRtSyms := by simp [startRtSyms]
  have hgI : ∀ q, InRange (gotAddr "__tls_get_addr") 8 q → StartImage q := fun q hq ↦ .inr (.inl ⟨_, hls, hq⟩)
  have hrsp4 : rspOf s4.data = sp - 368#64 + 8#64 := by rw [hat4.rsp]; bv_omega
  rcases frun_upto hsys hsp hy hap hfrT hG hcnt hown
      (plt_stub (W := fun _ ↦ False) (Ok₀ := CodePc) hlib hy hstub hkh hkTls13 (by decide)
        callLeaf_sites.2.2.2.2.2.2.2.2.2.2.2.2.1 hat4.pc hrsp4 hnwfT (fun q hq ↦ hstk q (hfrT q hq)) hmfT
        (common4.rtGot _ hls) (fun q hq hf ↦ hap q (off_img (hgI q hq)) (hfrT q hf))
        (fun q hq ↦ KeptIn.a.img q (hgI q hq))
        (fun q hq hin ↦ hq.elim (fun hF ↦ hFW q (.inl (hstk q (hfrT q hin))) hF) (· hin))
        (fun q hq hd ↦ hap q (off_dtors hd) (hfrT q hq)) (codeOk hkh) (fun _ h ↦ CodePc.prog h)
        (fun _ h ↦ .inr (.inl h)) (fun _ _ ↦ trivial)
        (fun st h ↦ ⟨by rw [h.1]; exact stub_place hstub, trivial⟩) KeptIn.a)
      hp4 hm4M hc4 with
    hrun | ⟨m5, s5, hm5, hm5M, hce5, hp5, hc5, hd5⟩
  · exact .inl hrun
  -- the library's step
  have hcur : spawnHooksTlsIndexLabel ∈ threadTlsIndexes := by simp [threadTlsIndexes]
  have hidxI : ∀ q, InRange (reg s4.data .rdi) 16 q → StartImage q := fun q hq ↦
    .inr (.inr (.inr (.inr (.inl ⟨_, hcur, by rw [hrdi4] at hq; exact hq⟩))))
  have hnotT : ∀ q, StartImage q → ¬ InRange (sp - 368#64) 120 q := fun q hq hf ↦ hap q (off_img hq) (hfrT q hf)
  have hi8 : ∀ x < 8, InRange (reg s4.data .rdi) 16 (reg s4.data .rdi + 8#64 + BitVec.ofNat 64 x) := fun x hx ↦
    in_sub (o := 8) (LibcWitness.inRange_ofNat hx (by decide)) (by decide) (by decide)
  let Qp : MachineData → Prop := fun m' ↦ (∀ r, calleeSaved r = true → reg m' r = reg s4.data r) ∧ m'.df = false ∧
    (∀ q, StkOf L i q → (s4.data.dmem.get? q).isSome → (m'.dmem.get? q).isSome) ∧
    reg m' .rax = (L.tls i).1 + BitVec.ofNat 64 (wordOf s4.data.dmem (reg s4.data .rdi + 8#64) 8)
  have hy' := hy.mono_lg (Lg' := fun g ↦ Lg g ∧ True) fun _ h ↦ h.1
  rcases lcall_upto_k (Kx := fun _ ↦ True) (Lw := fun _ ↦ True) (Wn := InRange ((L.tls i).1 + L.errnoOff) 4)
      (Qp := Qp) hsys hsp hy hstk hap hwa hG hcnt hnr hown hL.tlsLib hfrT hnwfT (Nat.le_refl _) (by decide)
      (e := 360) (by decide) (by decide) hrsp4 hat4.rsp common4.stack
      (hdf4.trans (hdf3.trans (hdf2.trans (hdf1.trans df))))
      common4.dtors hce5 trivial hp5 hm5M hc5 (fun _ _ _ ↦ trivial) (fun _ h ↦ .inr h)
      (fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩) (fun hsite ↦ by
        refine ⟨stepAt_true (DrainWalk.stepAt_mono (fun st'' ⟨h1, h2, h3, h4, h5, h6, h7, d, hd, hrax⟩ ↦
            ⟨h1, h2, h3, h4, h5, h6, h7, hrax.trans (by
              rw [DrainWalk.wordOf_tr (d' := d) (d := s4.data.dmem) fun x hx ↦
                (hy.keep _ _ hd _ (KeptIn.a.img _ (hidxI _ (hi8 x hx)))).trans
                  (hce5.2.2.2.2.2.1 _ (hnotT _ (hidxI _ (hi8 x hx))))])⟩)
            (tls_at hL.tls hy' hL.tlsLib hL.tls_ne_sys
              (fun g _ g' st' o hpc hS ↦ (hL.spawnOff _ _ _ _ _ _ hS).2.1 hpc) (fun g h ↦ hL.ok g h.1) hstko
              (fun q hq hc ↦ hq.elim (fun hF ↦ hFW q (.inl (hsite.stk q hc)) hF) fun h ↦ h.1 hc) hEo
              (fun q hq he ↦ hq.elim (fun hF ↦ hFW q (.inr (.inr (.inr (.inr (.inr (.inr (.inr he))))))) hF)
                fun h ↦ h.2.1 he) hsite hce5
              (fun g d _ hd ↦ by
                have hm := common4.roMapped.1 spawnHooksTlsIndexLabel hcur
                rw [hrdi4]
                refine ⟨mp_tr hm.1 (by decide) fun q hq ↦ ?_, hm.2⟩
                have hq' : InRange (reg s4.data .rdi) 16 q := by rw [hrdi4]; exact hq
                exact (hy.keep _ _ hd _ (KeptIn.a.img _ (hidxI _ hq'))).trans
                  (hce5.2.2.2.2.2.1 _ (hnotT _ (hidxI _ hq')))) KeptIn.a)),
          tls_atom hL.tls hy' hsite hce5 (hce5.1 ▸ hL.tlsLib) (fun q hq ↦ KeptIn.a.img q (hidxI q hq))
            (fun _ h ↦ .inr (.inr h)) (fun _ h ↦ .inl h) KeptIn.a⟩)
      (fun _ _ _ _ ↦ trivial) KeptIn.a with
    hrun | ⟨m6, s6, hm6, hm6M, hback, hp6, hoff6, hstk6, hmap6, hc6, hd6, hD6, -⟩
  · exact .inl hrun
  -- back at 14, on the view: the facts off the `errno` word and the box
  let V6 := (r.s (m6 + 1)).view (arch lib Call Spawn) i
  obtain ⟨common6, hooks6, record6, current6⟩ :=
    facts_callA htls hwa hba hoff6 hmap6 hc6.1 hD6 common4 hooks4 record4 current4
  have hnotCS : ∀ q, InRange (sp - 360#64) 360 q → ¬ callStk s4.data rt.budget q := fun q hq ↦ by
    have hnw4 := common4.stack.noWrap
    unfold NoWrap startDepth startFrames at hnw4
    exact not_callStk (n := 360) (by rw [hat4.rsp]; bv_omega) (by rw [hat4.rsp]; bv_omega)
      (by rw [hat4.rsp]; exact hq)
  have hstkE : ∀ q, StackReg rt sp q → ¬ InRange ((L.tls i).1 + L.errnoOff) 4 q := fun q hq he ↦
    hap q (.inr (.inl he)) hq
  have hkeep6 : ∀ q, InRange (sp - 360#64) 360 q → StackReg rt sp q → V6.get? q = s4.data.dmem.get? q :=
    fun q hq hs ↦ hstk6 q (hstk q hs) (hnotCS q hq) (hstkE q hs)
  have hcpyS : ∀ q, InRange (sp - 248#64 + 64#64) 56 q → InRange (sp - 360#64) 360 q := fun q hq ↦ by
    unfold InRange at hq ⊢; bv_omega
  have clos6 := closure_tr clos4 fun q hq ↦ hkeep6 q (hcpyS q hq) (hcopy q hq)
  have hret6 := ret_tr hret4 fun q hq ↦ hkeep6 q (by unfold InRange at hq ⊢; bv_omega)
    (hfb.1 q (in_sub (o := 104) (hretR q hq) (by decide) (by decide)))
  have hsv6 : ∀ g, calleeSaved g = true → reg s6.data g = reg s4.data g := hback.post.1
  have hrax6 : reg s6.data .rax = (L.tls i).1 := by
    rw [hback.post.2.2.2, hrdi4,
      show (Kraken.label! Hooks.hooksTlsldLabel).toBitVec = addrOf spawnHooksTlsIndexLabel from rfl,
      (common4.image.2.2.2 spawnHooksTlsIndexLabel hcur).2]
    simp
  have hfb6 := stkFrame (d := V6) ⟨hmap6, common4.stack.noWrap, common4.stack.align⟩ (o := 360) (len := 112)
    (by decide) (by decide)
  have hat6 : Hooks.HkAt kh (sp - 360#64) 14 (view s6 V6) :=
    ⟨hback.pc, hback.rsp.trans hat4.rsp, hfb6.2.1⟩
  -- 14 → 15: R14 `SPAWN_HOOKS`' word
  rcases fr_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfb.1 (Ok₀ := CodePc) (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (eventually_keepOk (Hooks.hkGetAddr_run hkh hfb.2.2 hat6)) hp6 hm6M hc6 (hKi := KeptIn.a) with
    hrun | ⟨m7, s7, hm7, hm7M, ⟨⟨hat7, hrbx7, -, -, hr147, hr157, hrax7, hdf7, hrk7⟩, hso7⟩, hp7, hc7, hd7⟩
  · exact .inl hrun
  obtain ⟨common7, hooks7, record7, current7⟩ :=
    factsC_frame htls hwa hap hfb.1 hso7 hat7.mapped common6 hooks6 record6 current6
  have clos7 := closure_tr clos6 fun q hq ↦ hso7 q (hcpyF q hq)
  have hret7 := ret_tr hret6 fun q hq ↦ hrk7 q (hretR q hq)
  have hcell : reg s7.data .r14 = blockOf (L.tls i).1 (addrOf spawnHooksDtpoffLabel) := by
    rw [hr147]; show reg s6.data .rax + _ = _; rw [hrax6]; rfl
  -- 15: the state byte, `1`
  have hh0 : (spawnHooksDtpoffLabel, 9) ∈ startTlsWords :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hcellT := htls _ hh0
  have hcellM := common7.tlsMap _ hh0
  have hax7 : reg s7.data .rax + addrOf Hooks.hooksDtpoffLabel =
      blockOf (L.tls i).1 (addrOf spawnHooksDtpoffLabel) := by
    rw [hrax7, ← hcell, hr147]; rfl
  rcases word_upto hsys hsp hlib hy hG hcnt hown hFW hca (a := blockOf (L.tls i).1 (addrOf spawnHooksDtpoffLabel))
      (len := 9) (fun q hq ↦ .inr (.inl (hcellT q hq))) (fun q hq ↦ .inr (.inl (hcellT q hq)))
      (fun q hq ↦ hwa.tls_dtors _ hh0 q hq) (Ok₀ := CodePc) (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (Hooks.state15_run hkh hat7.pc hax7 hcellM.1 hcellM.2) hp7 hm7M hc7 (hKi := KeptIn.a) with
    hrun | ⟨m8, s8, hm8, hm8M, ⟨hpc8, hrax8, hrg8, hdf8, hmem8⟩, hp8, hc8, hd8⟩
  · exact .inl hrun
  have hbyte : (reg s8.data .rax).setWidth 32 = 1 := by
    rw [hrax8, hooks7.2.2]; rfl
  have hat8 : Hooks.HkAt kh (sp - 360#64) 16 s8 :=
    ⟨hpc8, (hrg8 .rsp (by decide)).trans hat7.rsp, mp_tr hat7.mapped (by decide) fun q _ ↦ hmem8 q⟩
  -- 16 → 91: the call of `register`
  rcases fr_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfb.1 (Ok₀ := CodePc) (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (eventually_keepOk (Hooks.hkState_run hkh hfb.2.2 hat8)) hp8 hm8M hc8 (hKi := KeptIn.a) with
    hrun | ⟨m9, s9, hm9, hm9M, ⟨hend9, hso9⟩, hp9, hc9, hd9⟩
  · exact .inl hrun
  rcases hend9 with ⟨-, hne, -⟩ | ⟨hat9, -, hsv9, hrdi9, hdf9, hrk9⟩ | ⟨-, hz, -⟩
  · exact absurd hbyte hne
  rotate_left
  · exact absurd (hbyte.symm.trans hz) (by decide)
  have hso89 : SameOutside s7.data.dmem s9.data.dmem (InRange (sp - 360#64) 112) := fun q hq ↦
    (hso9 q hq).trans (hmem8 q)
  obtain ⟨common9, hooks9, record9, current9⟩ :=
    factsC_frame htls hwa hap hfb.1 hso89 hat9.mapped common7 hooks7 record7 current7
  have hr148 : reg s8.data .r14 = blockOf (L.tls i).1 (addrOf spawnHooksDtpoffLabel) :=
    (hrg8 .r14 (by decide)).trans hcell
  exact .inr (.inr ⟨19, s9, m9, by decide, by omega, hm9M, hp9,
    StartAt.atHkReg hks hkh common9 hat9.pc hat9.rsp
      (ret_tr hret7 fun q hq ↦ (hrk9 q (hretR q hq)).trans (hmem8 q)) (hrdi9.trans hr148)
      (hsv9.2.2.2.1.trans hr148)
      (hsv9.2.2.2.2.trans ((hrg8 .r15 (by decide)).trans (hr157.trans
        ((hsv6 .r15 rfl).trans h154))))
      (hsv9.1.trans ((hrg8 .rbx (by decide)).trans (hrbx7.trans ((hsv6 .rbx rfl).trans hrbx4))))
      (hdf9.trans (hdf8.trans (hdf7.trans hback.post.2.1)))
      (closure_tr clos7 fun q hq ↦ (hso9 q (hcpyF q hq)).trans (hmem8 q)) hooks9 current9 record9 hc9
      (hd9 (hd8 (hd7 (hd6 (hd5 (hd4 (hd3 (hd2 (hd1 dtors)))))))))⟩)

end

end ProverAsm.Threads.Start
