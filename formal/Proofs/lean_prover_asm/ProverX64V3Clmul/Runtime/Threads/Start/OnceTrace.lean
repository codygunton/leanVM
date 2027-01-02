import ProverX64V3Clmul.Runtime.Threads.Start.OnceStage

/-!
# What a worker's start does to its record (threads, a thread's start)

`once_mem`: from its first moment `n` up to `M` and its start's end, worker `i`'s record on memory: up to some moment
`x` (its `Once::call`'s `xchgl` of COMPLETE) the `Once` word at `onceAddr wp num` is not `0`; after it the word is
`0`, the handle word at `wp + 24 * num` the handle `tp`, and `i`'s buffer names no byte of the record (`OnceWin`).
`once_buf`: at a moment where the word is `0` on memory, the buffer names no byte of the record.

The proof (`once_trace`) runs `start_safe`'s stages with the record in `F` (`F ∪ RecW`, by `rec_off`): the stages
before the last keep it (`stages_adv`, `stages_upto`), and the last is `trace23` (`Start/OnceStage.lean`). Beside
`start_safe`'s premises it takes `RecOffStack` (the record off the thread's stack, owed by the pool's setup) and, for
`once_trace`, the buffer at `n` naming no byte of the record, which `once_mem` proves at the thread's first moment
(`buf_new`). The window ends at `M` or at the start's end (`StartEnd`), whichever comes first: no premise speaks of the
moments after the end.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Pool (BufIn)

/-- Every stage of the start holds the worker's record (`StartRecord`) on the state's memory. -/
theorem StartAt.record [Host] {rt : Runtime} {sp tb box tp dp p wp np : BitVec 64} {num nl c j : Nat}
    {st : MachineState} {d : DataMem} (h : StartAt rt sp tb box tp dp p wp np num nl c j st d) :
    StartRecord st.data.dmem p wp num := by
  cases h <;> assumption

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **The record's trace while the start lasts**, from `n` to `M`: for some moment `x`, at each `k` from `n` up to
`M` before which thread `i` stood at no end of its start (`StartEnd`), the `Once` word is not `0` on memory if
`k ≤ x`, and `RecPost` holds if `x < k` (the word `0` and the handle word `tp` on memory, `i`'s buffer naming no
byte of the record). -/
def OnceWin (r : Run (arch lib Call Spawn)) (i : Nat) (sp tb p wp tp : BitVec 64) (x0 num n M : Nat) : Prop :=
  ∃ x, ∀ k, n ≤ k → k ≤ M → (∀ j, n ≤ j → j < k → ∀ t', (r.s j).thr i = some t' →
      ¬ StartEnd lib sp tb p wp tp x0 num (view t'.st ((r.s j).view (arch lib Call Spawn) i))) →
    (k ≤ x → RecPre r wp num k) ∧ (x < k → RecPost r i wp tp num k)

/-- **`OnceWin` from the trace to `M` or to an end of the start**: an end at `m5` comes at or after every moment of
the window. -/
theorem onceWin_of {r : Run (arch lib Call Spawn)} {i : Nat} {sp tb p wp tp : BitVec 64} {x0 num n M : Nat}
    (h : OnceTrace r i wp tp num n M ∨ ∃ m5, n ≤ m5 ∧ m5 ≤ M ∧ OnceTrace r i wp tp num n m5 ∧
      ∃ t', (r.s m5).thr i = some t' ∧
        StartEnd lib sp tb p wp tp x0 num (view t'.st ((r.s m5).view (arch lib Call Spawn) i))) :
    OnceWin r i sp tb p wp tp x0 num n M := by
  rcases h with ⟨x, hpre, hpost⟩ | ⟨m5, h1, _, ⟨x, hpre, hpost⟩, t', ht', he⟩
  · exact ⟨x, fun k h1 h2 _ ↦ ⟨hpre k h1 h2, fun h ↦ hpost k h h2⟩⟩
  · refine ⟨x, fun k hk1 _ hno ↦ ?_⟩
    have hk : k ≤ m5 := Nat.le_of_not_lt fun h ↦ hno m5 h1 h t' ht' he
    exact ⟨hpre k hk1 hk, fun h ↦ hpost k h hk⟩

/-- **The record's trace over the start** (`start_safe`'s run with the record in `F`): from `n`, the buffer naming no
byte of the record there, the trace to `M`, or the start's end at some `m5 ≤ M` and the trace to `m5`. -/
theorem once_trace {rt : Runtime} {L : PoolLayout} {S0 : Sys MachineState DataMem Ent G} {Lg : G → Prop}
    {R : DataMem → DataMem → Prop} {F : BitVec 64 → Prop} {B : G → BitVec 64 → Nat → Prop}
    {K : G → Nat → Prop}
    (hok : ∀ g, Lg g → Call.ok g)
    (hspL : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hspM : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc)
    (hspO : ∀ tb g st g' st' o, Spawn tb g st g' st' o →
      ¬ StartPc st.pc ∧ st.pc ≠ Kraken.label! "__tls_get_addr" ∧ st.pc ≠ Kraken.label! glibcAlloc.free)
    (hln : CxaThreadAtexitLinked)
    {kts kst klz ks kh kr kd kg kl ki ko kc : Nat}
    (hkts : Placed ProverX64V3Clmul.Runtime.ThreadStart.code kts) (hkst : Placed tlsStubCode kst)
    (hklz : Placed ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code klz)
    (hks : Placed ProverX64V3Clmul.Pool.Closure0Closure1Shim.code ks)
    (hkh : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure0.code kh)
    (hkr : Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hkd : Placed ProverX64V3Clmul.Runtime.SpawnHooksDrop.code kd)
    (hkg : Placed ProverX64V3Clmul.Runtime.DropBoxFnOnceSlice.code kg)
    (hkl : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code kl)
    (hki : Placed ProverX64V3Clmul.Std.GetOrInitClosure0.code ki)
    (hko : Placed ProverX64V3Clmul.Isa.OnceCall.code ko)
    (hkc : Placed ProverX64V3Clmul.Runtime.ThreadCellInitClosure.code kc)
    (hkrT : ¬ lib (Host.addrOf (kr + ProverX64V3Clmul.Runtime.Register.code.length)))
    (hTh : ThreadsAt lib Call Spawn L S0) (hC : LibContracts rt Call lib L.errnoOff B K)
    (hO : OwnApart Call (ThreadsOwn L))
    (r : Run (arch lib Call Spawn)) (hr0 : r.s 0 = S0)
    {i n M : Nat} {t0 : Thr MachineState} {sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat}
    (hLg : ∀ k, k ≤ M → Lg (r.s k).lib) (hnM : n ≤ M)
    (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWr L i box tp wp num q → ¬ F q) (hx0 : x0 + 3 < 2 ^ 63)
    (hal : (addrOf dtorsKeyLabel).toNat % 8 = 0)
    (ht0 : (r.s n).thr i = some t0) (hrun : t0.mode = .run)
    (hstk : StartStackIn L i rt sp) (hfit : StartTlsFit)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hca : StartCountApart L i box tp dp p wp np nl num) (hba : StartBoxApart box dp p np nl)
    (hwa : StartWordsApart L i t0.tb box tp dp p wp np nl num)
    (hmid : StartMid rt sp t0.tb box tp dp p wp np num nl (o n) (view t0.st ((r.s n).view (arch lib Call Spawn) i))
      ((r.s n).view (arch lib Call Spawn) i))
    (hk : Lift.KeepOn r i F R n n M) (hox : o n ≤ x0) (hcnt : CountOn r i F tp o n M)
    (hbo : BoxOn r i F sp box n M) (hbl : BoxNotLib r i sp box n M)
    (hdo : DtorsOthers r i F K n M) (hkeys : KeysHeld r i K n M) (hgot : StackGotApart rt sp)
    (hbx : BoxOthers r i F sp box B n M) (hnr : StartNoRead r i F L box n M)
    -- the record
    (hrs : RecOffStack L i wp num) (hb0 : BufIn r i n fun q ↦ ¬ RecW wp num q) :
    OnceTrace r i wp tp num n M ∨ ∃ m5, n ≤ m5 ∧ m5 ≤ M ∧ OnceTrace r i wp tp num n m5 ∧
      ∃ t', (r.s m5).thr i = some t' ∧
        StartEnd lib sp t0.tb p wp tp x0 num (view t'.st ((r.s m5).view (arch lib Call Spawn) i)) := by
  -- `start_safe`'s preamble
  obtain ⟨hi, htbL⟩ := hTh.1 (r.s n) (hr0 ▸ reach_run r n) i t0 ht0
  have htls : StartTlsIn L i t0.tb := by rw [htbL]; exact startTlsIn_of hTh.2.2.2 hi hfit
  have hL : StartLibs lib Call Spawn rt L.errnoOff B K Lg :=
    { hC with ok := hok, spawnLib := hspL, spawnMem := hspM, spawnOff := hspO }
  have hLB : StartLibs lib Call Spawn rt L.errnoOff B K (LgBox Call Lg box) :=
    { hC with ok := fun g h ↦ hok g h.1, spawnLib := hspL, spawnMem := hspM, spawnOff := hspO }
  have hsys := hL.sys
  have hlib : TextOk lib := hC.text
  have hR : RegTail lib := regTail_of hkr hkrT
  have hstko : ∀ g q, StkOf L i q → ¬ Call.own g q := stk_not_own hO hi
  have hEo : ∀ g q, InRange ((L.tb i) + L.errnoOff) 4 q → ¬ Call.own g q := fun g q hq ↦
    hO g q ⟨i, hi, .inr (.inr hq)⟩
  have hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q := fun k q hk hq ↦
    hy.not_own_mapped (hLg (k + 1) hk) (.inr hq)
  have hRs : ∀ j d, startRs box R j d d := fun j d ↦ by
    unfold startRs
    split
    · exact ⟨hy.refl d, fun _ _ ↦ rfl⟩
    · exact hy.refl d
  -- the record in `F`: no stage but the last writes it
  have hF' : ∀ q, F q → F q ∨ RecW wp num q := fun _ h ↦ .inl h
  have hF'R : ∀ q, RecW wp num q → F q ∨ RecW wp num q := fun _ h ↦ .inr h
  have hFWO' : ∀ q, StartWrO L i t0.tb box tp wp num q → ¬ (F q ∨ RecW wp num q) := fun q h hf ↦
    hf.elim (hFW q h.wr) (rec_off hrs hwa q h)
  have hadv := stages_adv hsys hspL hlib hR hln hkts hkst hklz hks hkh hkr hkd hkg hkl hL hLB hLg hy hFWO' hx0 hal
    hstk htls htbL hap hca hba hwa (KeepOn.anti hF' hk) hox (CountOn.anti hF' hcnt) (BoxOn.anti hF' hbo) hbl hown
    hstko hEo (DtorsOthers.anti hF' hdo) hkeys hgot (BoxOthers.anti hF' hbx) (StartNoRead.anti hF' hnr)
  obtain ⟨j, hj⟩ := hmid
  have hv0 : WordAt ((r.s n).view (arch lib Call Spawn) i) (onceAddr wp num) 4 3 := hj.record.once
  have hp : ∀ j, SPos r i n t0.tb (fun q ↦ F q ∨ RecW wp num q) (StartRd L i box tp dp p wp np nl num)
      (startRs box R j) (view t0.st ((r.s n).view (arch lib Call Spawn) i)) n := fun j ↦
    ⟨⟨⟨Nat.le_refl _, DrainWalk.quiet_nil, t0, ht0, rfl, hrun, rfl, hRs j _⟩, ⟨Nat.le_refl _, .inl rfl⟩,
      Lift.AtomOn.nil⟩, Lift.ReadOn.nil⟩
  -- stage `23`
  have h23 : ∀ s m, m ≤ M → SPos r i n t0.tb (fun q ↦ F q ∨ RecW wp num q) (StartRd L i box tp dp p wp np nl num)
      (startRs box R 23) s m →
      StartAt rt sp t0.tb box tp dp p wp np num nl (o m) 23 s ((r.s m).view (arch lib Call Spawn) i) →
      OnceTrace r i wp tp num n M ∨ ∃ m5, n ≤ m5 ∧ m5 ≤ M ∧ OnceTrace r i wp tp num n m5 ∧
        ∃ t', (r.s m5).thr i = some t' ∧
          StartEnd lib sp t0.tb p wp tp x0 num (view t'.st ((r.s m5).view (arch lib Call Spawn) i)) :=
    fun s m hmM hp hs ↦ by
      have hnm : n ≤ m := hp.1.1.1
      rw [startRs_post (by decide)] at hp
      exact (trace23 hsys hspL hlib hy hFW hF' hFWO' hF'R hrs hstk htls hap hca hwa htbL hk hLg hcnt hown hox hx0
        hki hko hkc hb0 hv0 hmM hp hs).imp_right fun ⟨m5, h1, h2, h3⟩ ↦ ⟨m5, by omega, h2, h3⟩
  rcases Nat.lt_or_ge j 23 with hj23 | hj23
  · rcases stages_upto hadv (23 - j) j _ n (Nat.le_refl _) hj23 hnM (hp j) hj
        ⟨fun _ ↦ hdo.1, fun h15 ↦ hbx.1 ⟨t0, ht0, hj.boxLive hlib hR hL.freeLib h15⟩⟩ with
      h | ⟨n', h1, h2, hq, -, t', ht', -, hend⟩ | ⟨j', s', m', hJ, -, hm', hp', hs'⟩
    · exact .inl (trace_pre hy hF' hF'R hLg hk (Nat.le_refl M) h.1.1 hb0 hv0)
    · exact .inr ⟨n', h1, h2, trace_pre hy hF' hF'R hLg hk h2 hq hb0 hv0, t', ht', hend⟩
    · obtain rfl : j' = 23 := by have := hs'.lt; unfold startStages at this; omega
      exact h23 s' m' hm' hp' hs'
  · obtain rfl : j = 23 := by have := hj.lt; unfold startStages at this; omega
    exact h23 _ n hnM (hp 23) hj

/-- **A worker's start keeps its record as `Woken` needs** (`once_mem`): `start_safe`'s premises at the thread's first
moment `n` (none at `n - 1`), and the record off its stack (`RecOffStack`, owed by the pool's setup), give the
record's trace over the start on memory and `i`'s buffer (`OnceWin`) up to `M` and the start's end. -/
theorem once_mem {rt : Runtime} {L : PoolLayout} {S0 : Sys MachineState DataMem Ent G} {Lg : G → Prop}
    {R : DataMem → DataMem → Prop} {F : BitVec 64 → Prop} {B : G → BitVec 64 → Nat → Prop}
    {K : G → Nat → Prop}
    (hok : ∀ g, Lg g → Call.ok g)
    (hspL : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hspM : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc)
    (hspO : ∀ tb g st g' st' o, Spawn tb g st g' st' o →
      ¬ StartPc st.pc ∧ st.pc ≠ Kraken.label! "__tls_get_addr" ∧ st.pc ≠ Kraken.label! glibcAlloc.free)
    (hln : CxaThreadAtexitLinked)
    {kts kst klz ks kh kr kd kg kl ki ko kc : Nat}
    (hkts : Placed ProverX64V3Clmul.Runtime.ThreadStart.code kts) (hkst : Placed tlsStubCode kst)
    (hklz : Placed ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code klz)
    (hks : Placed ProverX64V3Clmul.Pool.Closure0Closure1Shim.code ks)
    (hkh : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure0.code kh)
    (hkr : Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hkd : Placed ProverX64V3Clmul.Runtime.SpawnHooksDrop.code kd)
    (hkg : Placed ProverX64V3Clmul.Runtime.DropBoxFnOnceSlice.code kg)
    (hkl : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code kl)
    (hki : Placed ProverX64V3Clmul.Std.GetOrInitClosure0.code ki)
    (hko : Placed ProverX64V3Clmul.Isa.OnceCall.code ko)
    (hkc : Placed ProverX64V3Clmul.Runtime.ThreadCellInitClosure.code kc)
    (hkrT : ¬ lib (Host.addrOf (kr + ProverX64V3Clmul.Runtime.Register.code.length)))
    (hTh : ThreadsAt lib Call Spawn L S0) (hC : LibContracts rt Call lib L.errnoOff B K)
    (hO : OwnApart Call (ThreadsOwn L))
    (r : Run (arch lib Call Spawn)) (hr0 : r.s 0 = S0)
    {i n M : Nat} {t0 : Thr MachineState} {sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat}
    (hLg : ∀ k, k ≤ M → Lg (r.s k).lib) (hnM : n ≤ M)
    (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWr L i box tp wp num q → ¬ F q) (hx0 : x0 + 3 < 2 ^ 63)
    (hal : (addrOf dtorsKeyLabel).toNat % 8 = 0)
    (ht0 : (r.s n).thr i = some t0) (hrun : t0.mode = .run)
    (hstk : StartStackIn L i rt sp) (hfit : StartTlsFit)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hca : StartCountApart L i box tp dp p wp np nl num) (hba : StartBoxApart box dp p np nl)
    (hwa : StartWordsApart L i t0.tb box tp dp p wp np nl num)
    (hmid : StartMid rt sp t0.tb box tp dp p wp np num nl (o n) (view t0.st ((r.s n).view (arch lib Call Spawn) i))
      ((r.s n).view (arch lib Call Spawn) i))
    (hk : Lift.KeepOn r i F R n n M) (hox : o n ≤ x0) (hcnt : CountOn r i F tp o n M)
    (hbo : BoxOn r i F sp box n M) (hbl : BoxNotLib r i sp box n M)
    (hdo : DtorsOthers r i F K n M) (hkeys : KeysHeld r i K n M) (hgot : StackGotApart rt sp)
    (hbx : BoxOthers r i F sp box B n M) (hnr : StartNoRead r i F L box n M)
    -- the record, and `n` the thread's first moment
    (hrs : RecOffStack L i wp num) (hn : 0 < n) (hnew : (r.s (n - 1)).thr i = none) :
    OnceWin r i sp t0.tb p wp tp x0 num n M := by
  have hb : (r.s n).buf i = [] := by
    have h := buf_new r hnew (t := t0) (by rw [Nat.sub_add_cancel hn]; exact ht0)
    rwa [Nat.sub_add_cancel hn] at h
  exact onceWin_of (once_trace hok hspL hspM hspO hln hkts hkst hklz hks hkh hkr hkd hkg hkl hki hko hkc hkrT hTh hC
    hO r hr0 hLg hnM hy hFW hx0 hal ht0 hrun hstk hfit hap hca hba hwa hmid hk hox hcnt hbo hbl hdo hkeys hgot hbx
    hnr hrs (bufIn_nil hb))

/-- **The worker's buffer holds no byte of its record once its `Once` word is `0` on memory** (`once_buf`, from
`once_mem`'s `OnceWin`): at a moment of the window where the word is `0` on memory, the moment is after the `xchgl`. -/
theorem once_buf {r : Run (arch lib Call Spawn)} {i : Nat} {sp tb p wp tp : BitVec 64} {x0 num n M : Nat}
    (h : OnceWin r i sp tb p wp tp x0 num n M) {k : Nat} (h1 : n ≤ k) (h2 : k ≤ M)
    (hno : ∀ j, n ≤ j → j < k → ∀ t', (r.s j).thr i = some t' →
      ¬ StartEnd lib sp tb p wp tp x0 num (view t'.st ((r.s j).view (arch lib Call Spawn) i)))
    (h0 : WordAt (r.s k).mem (onceAddr wp num) 4 0) : BufIn r i k fun q ↦ ¬ RecW wp num q := by
  obtain ⟨x, hx⟩ := h
  rcases Nat.lt_or_ge x k with hlt | hle
  · exact ((hx k h1 h2 hno).2 hlt).2.2
  · exact absurd h0 ((hx k h1 h2 hno).1 hle)

end

end ProverAsm.Threads.Start
