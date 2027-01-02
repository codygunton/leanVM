import ProverX64V3Clmul.Runtime.Threads.Start.Stage21

/-!
# The start's twenty-third stage: the loop head's call of `__tls_get_addr` (threads, a thread's start)

`adv_atHd11`: at the loop head's call of `__tls_get_addr` (11, `StartAt.atHd11`, stage `22`), its frame the 128 bytes
at `sp - 376`: the call instruction and the stub (`plt_stub`, `hdTls11`; the call's frame the 136 bytes at
`sp - 384`), then the library's step (`lcall_upto_k` with `tls_at`, `tls_atom`: RAX the thread's block, from
`WORKER_ID`'s `tls_index`), back at 12 on the view (`StartAt.atHd12`, stage `23`). Or the start runs at `M`.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

/-- **Stage `22` advances**: from the loop head's call of `__tls_get_addr` (11), through the stub and the library, to
its return at 12 (stage `23`), or the start runs at `M`. -/
theorem adv_atHd11 (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : LibOffProg lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat} {M : Nat}
    {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop}
    (hL : StartLibs lib Call Spawn rt L.errnoOff B K Lg)
    (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWr L i box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp) (htls : StartTlsIn L i tb)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num) (hba : StartBoxApart box dp p np nl)
    (hwa : StartWordsApart L i tb box tp dp p wp np nl num) (htbL : tb = (L.tls i).1)
    (hG : Guard r i F R Lg (fun _ ↦ True) n n M) (hcnt : CountOn r i F tp o n M)
    (hnr : StartNoRead r i F L box n M) (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    (hstko : ∀ g q, StkOf L i q → ¬ Call.own g q)
    (hEo : ∀ g q, InRange ((L.tls i).1 + L.errnoOff) 4 q → ¬ Call.own g q)
    {kst : Nat} (hstub : Placed tlsStubCode kst) :
    Advance r i n tb F (StartRd L i box tp dp p wp np nl num) (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o
      M 22 := by
  subst htbL
  intro s m hmM hp hs
  cases hs with
  | @atHd11 _ _ kl hkl common pc rsp r14 rbx rdi df current record count dtors =>
  -- 11: the call instruction and the stub, to `__tls_get_addr`'s entry
  obtain ⟨hfrT, hmfT, hnwfT⟩ := stkFrame common.stack (o := 384) (len := 136) (by decide) (by decide)
  have hls : "__tls_get_addr" ∈ startRtSyms := by simp [startRtSyms]
  have hgI : ∀ q, InRange (gotAddr "__tls_get_addr") 8 q → StartImage q := fun q hq ↦ .inr (.inl ⟨_, hls, hq⟩)
  have hrsp : rspOf s.data = sp - 384#64 + 8#64 := by rw [rsp]; bv_omega
  rcases frun_upto hsys hsp hy hap hfrT hG hcnt hown
      (plt_stub (W := fun _ ↦ False) (Ok₀ := HeadPc) hlib hy hstub hkl hdTls11 (by decide)
        callLeaf_sites.2.2.2.2.2.2.2.2.2.2.2.1 pc hrsp hnwfT (fun q hq ↦ hstk q (hfrT q hq)) hmfT
        (common.rtGot _ hls) (fun q hq hf ↦ hap q (off_img (hgI q hq)) (hfrT q hf))
        (fun q hq ↦ KeptIn.a.img q (hgI q hq))
        (fun q hq hin ↦ hq.elim (fun hF ↦ hFW q (.inl (hstk q (hfrT q hin))) hF) (· hin))
        (fun q hq hd ↦ hap q (off_dtors hd) (hfrT q hq)) (headPc_cons hkl) (fun _ h ↦ h.prog)
        (fun _ ⟨k, j, hp, hj, he⟩ ↦ place_head hp hj he) (fun _ _ ↦ trivial)
        (fun st h ↦ ⟨by rw [h.1]; exact stub_place hstub, trivial⟩) KeptIn.a)
      hp hmM count with
    hrun | ⟨m5, s5, hm5, hm5M, hce5, hp5, hc5, hd5⟩
  · exact .inl hrun
  -- the library's step
  have hcur : workerIdTlsIndexLabel ∈ threadTlsIndexes := by simp [threadTlsIndexes]
  have hidxI : ∀ q, InRange (reg s.data .rdi) 16 q → StartImage q := fun q hq ↦
    .inr (.inr (.inr (.inr (.inl ⟨_, hcur, by rw [rdi] at hq; exact hq⟩))))
  have hnotT : ∀ q, StartImage q → ¬ InRange (sp - 384#64) 136 q := fun q hq hf ↦ hap q (off_img hq) (hfrT q hf)
  have hi8 : ∀ x < 8, InRange (reg s.data .rdi) 16 (reg s.data .rdi + 8#64 + BitVec.ofNat 64 x) := fun x hx ↦
    in_sub (o := 8) (LibcWitness.inRange_ofNat hx (by decide)) (by decide) (by decide)
  let Qp : MachineData → Prop := fun m' ↦ (∀ r, calleeSaved r = true → reg m' r = reg s.data r) ∧ m'.df = false ∧
    (∀ q, StkOf L i q → (s.data.dmem.get? q).isSome → (m'.dmem.get? q).isSome) ∧
    reg m' .rax = (L.tls i).1 + BitVec.ofNat 64 (wordOf s.data.dmem (reg s.data .rdi + 8#64) 8)
  have hy' := hy.mono_lg (Lg' := fun g ↦ Lg g ∧ True) fun _ h ↦ h.1
  rcases lcall_upto_k (Kx := fun _ ↦ True) (Lw := fun _ ↦ True) (Wn := InRange ((L.tls i).1 + L.errnoOff) 4)
      (Qp := Qp) hsys hsp hy hstk hap hwa hG hcnt hnr hown hL.tlsLib hfrT hnwfT (Nat.le_refl _) (by decide)
      (e := 376) (by decide) (by decide) hrsp rsp common.stack df
      common.dtors hce5 trivial hp5 hm5M hc5 (fun _ _ _ ↦ trivial) (fun _ h ↦ .inr h)
      (fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩) (fun hsite ↦ by
        refine ⟨stepAt_true (DrainWalk.stepAt_mono (fun st'' ⟨h1, h2, h3, h4, h5, h6, h7, d, hd, hrax⟩ ↦
            ⟨h1, h2, h3, h4, h5, h6, h7, hrax.trans (by
              rw [DrainWalk.wordOf_tr (d' := d) (d := s.data.dmem) fun x hx ↦
                (hy.keep _ _ hd _ (KeptIn.a.img _ (hidxI _ (hi8 x hx)))).trans
                  (hce5.2.2.2.2.2.1 _ (hnotT _ (hidxI _ (hi8 x hx))))])⟩)
            (tls_at hL.tls hy' hL.tlsLib hL.tls_ne_sys
              (fun g _ g' st' o hpc hS ↦ (hL.spawnOff _ _ _ _ _ _ hS).2.1 hpc) (fun g h ↦ hL.ok g h.1) hstko
              (fun q hq hc ↦ hq.elim (fun hF ↦ hFW q (.inl (hsite.stk q hc)) hF) fun h ↦ h.1 hc) hEo
              (fun q hq he ↦ hq.elim (fun hF ↦ hFW q (.inr (.inr (.inr (.inr (.inr (.inr (.inr he))))))) hF)
                fun h ↦ h.2.1 he) hsite hce5
              (fun g d _ hd ↦ by
                have hm := common.roMapped.1 workerIdTlsIndexLabel hcur
                rw [rdi]
                refine ⟨mp_tr hm.1 (by decide) fun q hq ↦ ?_, hm.2⟩
                have hq' : InRange (reg s.data .rdi) 16 q := by rw [rdi]; exact hq
                exact (hy.keep _ _ hd _ (KeptIn.a.img _ (hidxI _ hq'))).trans
                  (hce5.2.2.2.2.2.1 _ (hnotT _ (hidxI _ hq')))) KeptIn.a)),
          tls_atom hL.tls hy' hsite hce5 (hce5.1 ▸ hL.tlsLib) (fun q hq ↦ KeptIn.a.img q (hidxI q hq))
            (fun _ h ↦ .inr (.inr h)) (fun _ h ↦ .inl h) KeptIn.a⟩)
      (fun _ _ _ _ ↦ trivial) KeptIn.a with
    hrun | ⟨m6, s6, hm6, hm6M, hback, hp6, hoff6, -, hmap6, hc6, hd6, hD6, -⟩
  · exact .inl hrun
  -- back at 12, on the view
  let V6 := (r.s (m6 + 1)).view (arch lib Call Spawn) i
  obtain ⟨common6, record6, current6⟩ :=
    factsD_callA htls hwa hba hoff6 hmap6 hc6.1 hD6 common record current
  have hsv6 : ∀ g, calleeSaved g = true → reg s6.data g = reg s.data g := hback.post.1
  have hrax6 : reg s6.data .rax = (L.tls i).1 := by
    rw [hback.post.2.2.2, rdi, (common.image.2.2.2 workerIdTlsIndexLabel hcur).2]
    simp
  exact .inr (.inr ⟨23, view s6 V6, m6 + 1, by decide, by omega, by omega, hp6,
    StartAt.atHd12 hkl common6 hback.pc (hback.rsp.trans rsp) ((hsv6 .r14 rfl).trans r14)
      ((hsv6 .rbx rfl).trans rbx) hrax6 hback.post.2.1 current6 record6 hc6 (hd6 (hd5 dtors))⟩)

end

end ProverAsm.Threads.Start
