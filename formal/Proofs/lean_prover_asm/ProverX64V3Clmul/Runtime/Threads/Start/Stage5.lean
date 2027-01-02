import ProverX64V3Clmul.Runtime.Threads.Start.Stage4

/-!
# The start's sixth stage: `DTORS`' load (threads, a thread's start)

`adv_at86`: at `DTORS`' load (86, `StartAt.at86`, stage `5`) the thread reads std's `DTORS` key into RDI and comes to
87 (`StartAt.at87`, stage `6`), or it runs at `M`. The key is another thread's to set (`lazy_init`'s `lock cmpxchg`),
so the load is a step from every view (`dtors_stepA`). What it read is what the view held at that moment
(`dtors_upto`, by `dtors_mem` on the run's step: a load drains nothing, and its end's memory is the view after it):
`at87`'s `key`, which `DtorsKey` (`StageLib`) makes live there and `dtorsKey_span` keeps live, once it is not `0`.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Runtime.LibcWitness (inRange_ofNat eq_add_of_inRange)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **`DTORS`' load in the run** (`thread_start` 24 or 86): thread `i`'s step reads the key from its view, so RDI
after it is the word the view holds in `DTORS` after it, the view unchanged by the step. -/
theorem dtors_mem (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) (hlib : TextOk lib) {k j : Nat}
    (hp : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k) (hj : j = 24 ∨ j = 86) {i : Nat}
    {S S' : Sys MachineState DataMem Ent G} {t : Thr MachineState} (h : Step (arch lib Call Spawn) i S S')
    (ht : S.thr i = some t) (hr : t.mode = .run) (hpc : t.st.pc = Host.addrOf (k + j))
    (hmap : Mapped (S.view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8) (hnw : NoWrap (addrOf dtorsKeyLabel) 8) :
    ∃ l, S'.thr i = some { t with st := l } ∧
      reg l.data .rdi = BitVec.ofNat 64 (wordOf (S'.view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8) ∧
      Mapped (S'.view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 ∧
      ∀ q, (S'.view (arch lib Call Spawn) i).get? q = (S.view (arch lib Call Spawn) i).get? q := by
  obtain ⟨ins, hc⟩ : ∃ ins, ProverX64V3Clmul.Runtime.ThreadStart.code[j]? = some (.instr ins) := by
    rcases hj with rfl | rfl
    exacts [⟨_, ThreadStart.code24⟩, ⟨_, ThreadStart.code86⟩]
  have hl : ¬ lib t.st.pc := hpc ▸ not_lib_at hlib hp hc
  have hs : Lift.StepAt lib Call Spawn t.tb (fun _ ↦ False) (· = ·) (fun _ ↦ True)
      (X64.view t.st (S.view (arch lib Call Spawn) i)) (fun st ↦
        reg st.data .rdi = BitVec.ofNat 64 (wordOf st.data.dmem (addrOf dtorsKeyLabel) 8) ∧
        Mapped st.data.dmem (addrOf dtorsKeyLabel) 8 ∧
        ∀ q, st.data.dmem.get? q = (S.view (arch lib Call Spawn) i).get? q) := by
    refine Lift.stepAt_any hl fun d hd ↦ ?_
    subst hd
    have hacc := ThreadStart.dtors_step (m := { t.st.data with dmem := S.view (arch lib Call Spawn) i }) hp hj hmap
      hnw
    rw [← hpc] at hacc
    refine stepS.mono (fun st _ _ ⟨⟨_, h2, _, _, h5⟩, _⟩ ↦ ?_) (stepS_of_step1Acc hacc)
    have hso : SameOutside (S.view (arch lib Call Spawn) i) st.data.dmem (fun _ ↦ False) := fun q _ ↦ h5 q
    exact ⟨⟨⟨h2.trans (by rw [wordOf_same hso (by decide) fun _ _ h ↦ h]; rfl),
        mapped_same hso (by decide) (fun _ _ h ↦ h) hmap, h5⟩, rfl, fun _ h ↦ h.elim, fun _ _ _ _ h ↦ h⟩,
      changed_of (wl := []) _ fun a _ hne ↦ absurd (h5 a).symm hne⟩
  have hat : Lift.At (· = ·) t (S.view (arch lib Call Spawn) i) (X64.view t.st (S.view (arch lib Call Spawn) i)) :=
    ⟨rfl, rfl⟩
  obtain ⟨-, hmv⟩ := Lift.can_step hsys hsp ht rfl hr hat trivial hs
  obtain ⟨l, hl', -, ⟨m₁, hP, hm₁, heq⟩, -⟩ := hmv S' h trivial
  have hm₁' : m₁.dmem = S'.view (arch lib Call Spawn) i := hm₁
  obtain ⟨hrdi, hmap₁, hsame⟩ : reg m₁ .rdi = BitVec.ofNat 64 (wordOf m₁.dmem (addrOf dtorsKeyLabel) 8) ∧
      Mapped m₁.dmem (addrOf dtorsKeyLabel) 8 ∧ ∀ q, m₁.dmem.get? q = (S.view (arch lib Call Spawn) i).get? q := hP
  have hreg0 := congrArg (fun m : MachineData ↦ reg m .rdi) heq
  have hreg : reg l.data .rdi = reg m₁ .rdi := hreg0
  rw [hm₁'] at hrdi hmap₁ hsame
  exact ⟨l, hl', hreg.trans hrdi, hmap₁, hsame⟩

variable {R : DataMem → DataMem → Prop} {Lg : G → Prop} {tb : BitVec 64} {F : BitVec 64 → Prop}

/-- **`DTORS`' load in the run, up to `M`** (`thread_start` 24 or 86; `step_upto_g` with `dtors_mem`): thread `i`,
standing at the load at the fresh moment `m`, the count on its view its own `x` references plus the others' `o m`,
runs at `M` from a place of `Ok`, or took the load at some `m' < M`. Then it stands at the load's end (`mid`) at
`m' + 1`, RDI the word its view holds in `DTORS` then, and the count on its view still its `x` plus the others'; it
stood at states of `Inv` from `m` to `m'`, and its one step kept the library's state and its view. -/
theorem dtors_upto (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) (r : Run (arch lib Call Spawn)) (i n : Nat)
    (hlib : TextOk lib) (htr : ∀ a b c, R a b → R b c → R a c) {M : Nat} {Inv : MachineState → Prop}
    (hG : Guard r i F R Lg Inv n n M) {k j : Nat} (hp : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k)
    (hj : j = 24 ∨ j = 86) {W Rd : BitVec 64 → Prop} {Ok : Int64 → Prop} {s : MachineState}
    {mid : MachineState → Prop} (hs : StepP lib Call Spawn tb F W Rd R Lg Ok Inv s mid)
    (hpc : s.pc = Host.addrOf (k + j)) (hmapR : ∀ d, R s.data.dmem d → Mapped d (addrOf dtorsKeyLabel) 8)
    (hnw : NoWrap (addrOf dtorsKeyLabel) 8) {m : Nat} (hps : SPos r i n tb F Rd R s m) (hmM : m ≤ M)
    (hnr : Lift.NoReadOn r i F W n m M) {tp : BitVec 64} {o : Nat → Nat} (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q) {x : Nat}
    (hx : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (x + o m)) :
    RunsOk r i n F Rd Ok M ∨ ∃ m' s', m ≤ m' ∧ m' < M ∧ mid s' ∧ SPos r i n tb F Rd R s' (m' + 1) ∧
      reg s'.data .rdi =
        BitVec.ofNat 64 (wordOf ((r.s (m' + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8) ∧
      Mapped ((r.s (m' + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 ∧
      WordAt ((r.s (m' + 1)).view (arch lib Call Spawn) i) tp 8 (x + o (m' + 1)) ∧
      (∀ j, m ≤ j → j ≤ m' → StandsAt r i Inv j) ∧
      (∀ k, m ≤ k → k < m' + 1 → Lift.IS r i k → (r.s (k + 1)).lib = (r.s k).lib) ∧ DKept r i m (m' + 1) := by
  obtain ⟨⟨⟨hn, hq, t, ht, htb, hr, hat⟩, hfr, ha⟩, hrd⟩ := hps
  have hG' : Guard r i F R Lg Inv n m (m + (M - m)) := by
    rw [show m + (M - m) = M by omega]; exact hG.mono hn (Nat.le_refl _)
  have hnr' : Lift.NoReadOn r i F W n m (m + (M - m)) := by rw [show m + (M - m) = M by omega]; exact hnr
  rcases step_upto_g hsys hsp r i htr n n hs.1 hs.2.2 (M - m) m t hn hfr hq ht htb hr hat hG' hnr' with
    ⟨hte, hate, hqM, haM, hrM, -⟩ |
      ⟨m', hm', hm'M, hIS, hno', hq1, ha1, hr1, htm, hatm, l, m₁, hl, -, hm₁, hag₁, heq₁⟩
  · rw [show m + (M - m) = M by omega] at hte hate hqM haM hrM
    exact .inl (runsOk_of hsys hsp r i n hG (by omega) hqM (ha.trans haM) (hrd.trans hrM) hte htb hr hate hs.2.1
      hs.2.2 hs.1)
  -- the count before the step: the others' moves only, over the wait
  have hxm : WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (x + o m') := by
    have h := count_keep r i n hcnt (F₂ := InRange tp 8) (fun _ h ↦ h) hown hn x hx (m' - m) (by omega)
      (hq1.mono (by omega)) fun j h1 h2 hj ↦ absurd hj (hno' j h1 (by omega))
    rwa [show m + (m' - m) = m' by omega] at h
  obtain ⟨l', hl', hrdi, hmap', hsame⟩ := dtors_mem hsys hsp hlib hp hj hIS.2 htm hr ((at_pc hatm).trans hpc)
    (hmapR _ hatm.2) hnw
  have hnl : ¬ lib t.st.pc := by
    rw [(at_pc hatm).trans hpc]
    rcases hj with rfl | rfl
    exacts [not_lib_at hlib hp ThreadStart.code24, not_lib_at hlib hp ThreadStart.code86]
  have honly : ∀ k, m ≤ k → k < m' + 1 → Lift.IS r i k → k = m' := fun k h1 h2 hk ↦ by
    rcases Nat.lt_or_ge k m' with hlt | hge
    · exact absurd hk (hno' k h1 hlt)
    · omega
  obtain rfl : l = l' := congrArg Thr.st (Option.some.inj (hl.symm.trans hl'))
  have hoeq : o (m' + 1) = o m' := (hcnt m' (by omega) (by omega) (hq1.mono (by omega))).2.1 hIS
  have hreg0 := congrArg (fun m : MachineData ↦ reg m .rdi) heq₁
  have hreg : reg l.data .rdi = reg m₁ .rdi := hreg0
  refine .inr ⟨m', ⟨m₁, l.pc⟩, hm', by omega, hm₁,
    ⟨⟨⟨by omega, hq1, _, hl, htb, hr, Lift.at_end hag₁ heq₁⟩, Lift.Fresh.step (by omega) hIS, ha.trans ha1⟩,
      hrd.trans hr1⟩, hreg.symm.trans hrdi, hmap', ?_,
    fun j h1 h2 ↦ stands_wait r i hG.onView ht hr hat hs.2.2 h1 fun j' h1' h2' ↦ hno' j' h1' (by omega),
    fun k h1 h2 hk ↦ by obtain rfl := honly k h1 h2 hk; exact Lift.step_lib_nolib hsys hsp hIS.2 htm hnl,
    fun k h1 h2 hk q _ ↦ by obtain rfl := honly k h1 h2 hk; exact hsame q⟩
  rw [hoeq]
  exact DrainWalk.wordAt_tr hxm fun _ _ ↦ hsame _

/-- **Stage `5` advances**: `DTORS`' load (86), to 87 (stage `6`) with the key it read, or the start runs at `M`; the
load keeps the library's state and the view, so `StageLib`. -/
theorem adv_at86 (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : TextOk lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat} {M : Nat}
    {K : G → Nat → Prop} {B : G → BitVec 64 → Nat → Prop}
    (hy : StartHyp Call Lg R tp (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hstk : StartStackIn L i rt sp) (htls : StartTlsIn L i tb)
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M) (hI : InvOk lib sp Inv)
    (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    (hal : (addrOf dtorsKeyLabel).toNat % 8 = 0) (hIB : ∀ s, Inv s → BoxLive sp s)
    (hdo : DtorsOthers r i F K n M) (hbo : BoxOthers r i F sp box B n M) :
    AdvanceL r i n tb F (StartRd L i box tp dp p wp np nl num) (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o
      K B M 5 := by
  intro s m hmM hp hs hL0
  cases hs with
  | @at86 _ _ k hpl common pc rsp rbp rbx r14 r15 df boxW hooks record count =>
  have hnwD : NoWrap (addrOf dtorsKeyLabel) 8 := by
    unfold NoWrap; have := (addrOf dtorsKeyLabel).isLt; omega
  have hl : ¬ lib s.pc := by rw [pc]; exact not_lib_at hlib hpl ThreadStart.code86
  have hst := dtors_stepA (lib := lib) (Call := Call) (Spawn := Spawn) (F := F) (Wa := fun _ ↦ False) (tb := tb)
    hpl (.inr rfl) hy pc hl common.dtors hnwD hal
  have hsp86 : StepP lib Call Spawn tb F (fun _ ↦ False) (StartRd L i box tp dp p wp np nl num) R Lg
      (StartPlace lib) Inv s _ :=
    ⟨⟨hst.1, Lift.AtomAt.mono (fun _ h ↦ h) (fun q h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
        hst.2⟩,
      place_code (c := ProverX64V3Clmul.Runtime.ThreadStart.code) (by simp [startCodes]) hpl (by decide +kernel) pc,
      hI.code _ (by rw [pc]; exact ThreadStart.tsBox_of hpl (by decide) (by decide +kernel))⟩
  rcases dtors_upto hsys hsp r i n hlib hy.trans hG hpl (.inr rfl) hsp86 pc
      (fun d hd j hj ↦ hy.mapped _ _ hd _ (.inl (inRange_ofNat hj (by decide))) (common.dtors j hj)) hnwD hp hmM
      Lift.noReadOn_none hcnt hown count with
    hrun | ⟨m1, s1, hm1, hm1M, ⟨⟨hpc1, -, hregs1, hdf1, hD1, d1, hR1, hmem1⟩, hkept1⟩, hp1, hrdi1, hmapV, hc1,
      hst1, hlib1, hd1⟩
  · exact .inl hrun
  refine .inr (.inr ⟨6, s1, m1 + 1, by decide, by omega, by omega, hp1, ?_,
    StageLib.span hIB hdo hbo (by decide) hp.1.1.1 (by omega) (by omega) hp1.1.1.2.1 (OwnOn.of_pure hlib1 hd1)
      (fun k h1 h2 ↦ hst1 k h1 (by omega)) hL0⟩)
  -- the kept bytes as at `s`; the count's word mapped on the view the load found
  have hoff : ∀ q, KO L i box tp dp p wp np nl num q → s1.data.dmem.get? q = s.data.dmem.get? q :=
    fun q hq ↦ hkept1 q hq.1 id
  have hmap : Mapped s1.data.dmem (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8) := fun j hj ↦ by
    have hnw := common.stack.noWrap
    unfold NoWrap at hnw
    rw [hkept1 _ (.inl (hstk _ (inRange_ofNat hj (by omega)))) id]
    exact common.stack.mapped j hj
  have hcnt1 : Mapped s1.data.dmem tp 8 := fun j hj ↦ by
    rw [hmem1]
    exact hy.mapped _ _ hR1 _ (.inr (inRange_ofNat hj (by decide))) (common.handle.cnt j hj)
  have hh0 : (spawnHooksDtpoffLabel, 9) ∈ startTlsWords :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hooks1 : HooksTls s1.data.dmem tb :=
    ⟨wa_tr hooks.1 (by decide) fun q hq ↦ hoff q (ko_tls (htls _ hh0 q (in_wide hq (by decide)))),
      wa_tr hooks.2 (by decide) fun q hq ↦
        hoff q (ko_tls (htls _ hh0 q (in_sub (o := 8) hq (by decide) (by decide))))⟩
  have hkey : WordAt ((r.s (m1 + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8
      (reg s1.data .rdi).toNat :=
    ⟨hmapV, by rw [hrdi1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (DrainWalk.wordOf8_lt _ _)]⟩
  exact StartAt.at87 hpl (common_tr hoff common htls hmap hcnt1 hD1)
    (hpc1.trans (congrArg Host.addrOf (by omega)))
    (by show reg s1.data .rsp = _; rw [hregs1 .rsp (by decide)]; exact rsp)
    ((hregs1 .rbp (by decide)).trans rbp) ((hregs1 .rbx (by decide)).trans rbx)
    ((hregs1 .r14 (by decide)).trans r14) ((hregs1 .r15 (by decide)).trans r15) (hdf1.trans df)
    (box_tr hoff boxW) hooks1 (record_tr hoff record) hkey hc1

end

end ProverAsm.Threads.Start
