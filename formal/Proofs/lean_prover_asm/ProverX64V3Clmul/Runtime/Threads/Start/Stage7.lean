import ProverX64V3Clmul.Runtime.Threads.Start.Stage6

/-!
# The start's ninth stage: `pthread_setspecific`'s result (threads, a thread's start)

`adv_at30`: back from `pthread_setspecific` (30, `StartAt.at30`, or 94 after `lazy_init`, `StartAt.at94`, stage `8`,
its result in EAX), `spec_run` goes to the
call of `key::unix::fail` (97) when the call failed, and the call instruction (`plt_callOk`, `tsFail97`) brings the
thread to `key::unix::fail`'s entry: the start ended, refused (`StartEnd.refused`, `Spawn.StartRefused`). When the call
succeeded, `spec_run` goes to `CURRENT`'s store (35, `StartAt.at35`, stage `9`). Or the start runs at `M`. Both pieces
write only the frame, so every fact of the stage is carried, `DTORS` set on the view among them (`fr_upto`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Runtime.LibcWitness (inRange_ofNat eq_add_of_inRange)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

/-- **Stage `8` advances**: from `pthread_setspecific`'s return (30, or 94 after `lazy_init`), a failure to
`key::unix::fail` (the start ended, refused), a success to `CURRENT`'s store (35, stage `9`), or the start runs at
`M`; its steps, off the library's places, keep `StageLib`. -/
theorem adv_at30 (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : TextOk lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat} {M : Nat}
    {K : G → Nat → Prop} {B : G → BitVec 64 → Nat → Prop}
    (hy : StartHyp Call Lg R tp (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWrO L i tb box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp) (htls : StartTlsIn L i tb)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M) (hI : InvOk lib sp Inv)
    (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q) (hIB : ∀ s, Inv s → BoxLive sp s)
    (hdo : DtorsOthers r i F K n M) (hbo : BoxOthers r i F sp box B n M) :
    AdvanceL r i n tb F (StartRd L i box tp dp p wp np nl num) (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o
      K B M 8 := by
  intro s m hmM hp hs hL0
  obtain ⟨k, j, hj, hpl, common, pc, rsp, rbp, rbx, r14, r15, df, boxW, hooks, record, count, dtors⟩ :
      ∃ k j, (j = 30 ∨ j = 94) ∧ Placed ProverX64V3Clmul.Runtime.ThreadStart.code k ∧
        StartCommon rt sp tb tp p wp np nl s.data.dmem ∧ s.pc = Host.addrOf (k + j) ∧
        rspOf s.data = sp - 80#64 + 8#64 ∧ reg s.data .rbp = sp - 80#64 + 72#64 ∧ reg s.data .rbx = box ∧
        reg s.data .r14 = tb ∧ reg s.data .r15 = tp ∧ s.data.df = false ∧ StartBox s.data.dmem box tp dp p num ∧
        HooksTls s.data.dmem tb ∧ StartRecord s.data.dmem p wp num ∧
        WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (2 + o m) ∧
        ¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 := by
    cases hs with
    | @at30 _ _ k hpl common pc rsp rbp rbx r14 r15 df boxW hooks record count dtors =>
      exact ⟨k, 30, .inl rfl, hpl, common, pc, rsp, rbp, rbx, r14, r15, df, boxW, hooks, record, count, dtors⟩
    | @at94 _ _ k hpl common pc rsp rbp rbx r14 r15 df boxW hooks record count dtors =>
      exact ⟨k, 94, .inr rfl, hpl, common, pc, rsp, rbp, rbx, r14, r15, df, boxW, hooks, record, count, dtors⟩
  obtain ⟨hfr, hmf, hnwf⟩ := tFrame common.stack
  have hoffF : ∀ q, KO L i box tp dp p wp np nl num q → ¬ InRange (sp - 80#64) 88 q := fun q hq hf ↦
    hap q hq.2 (hfr q hf)
  have hh0 : (spawnHooksDtpoffLabel, 9) ∈ startTlsWords :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  -- 30 (or 94): to 97 on a failure, to 35 on success
  have hu : ThreadStart.TAt k (sp - 80#64) j s := ⟨pc, rsp, rbp, hmf⟩
  rcases fr_upto_st hsys hsp hlib hy hG.prog hcnt hown hFW hstk hap hfr (fun _ h ↦ h.code)
      (fun s h ↦ ⟨hI.code s h, h.not_lib hlib⟩)
      (eventually_keepOk (ThreadStart.spec_run hpl hnwf hj hu)) hp hmM count with
    hrun | ⟨m1, s1, hm1, hm1M, ⟨hend1, hout1⟩, hp1, hc1, hd1, hst1, hdk1⟩
  · exact .inl hrun
  rcases hend1 with ⟨hT97, -, -⟩ | ⟨hT35, -, hrbx1, -, -, hr141, hr151, hrax1, hdf1⟩
  · -- 97: the call of `key::unix::fail`, and the start ended
    rcases fr_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfr (b := sp - 80#64) (len := 88)
        (fun _ h ↦ h.code) hI.code
        (plt_callOk (Ok := TsBox) hpl tsFail97 callLeaf_fail97 (Nat.le_refl _) hT97.pc hT97.rsp hT97.mapped hnwf
          (ThreadStart.tsOk hpl)) hp1 hm1M hc1 with
      hrun | ⟨m2, s2, hm2, hm2M, hQ2, hp2, -, -⟩
    · exact .inl hrun
    exact .inr (.inl (endBy_of hp2 (by omega) hm2M fun _ ↦ .refused (.inl hQ2.1)))
  -- 35: `CURRENT`'s store; the frame's walk changed nothing off the frame
  refine .inr (.inr ⟨9, s1, m1, by decide, hm1, hm1M, hp1, ?_,
    StageLib.pure hsys hsp hIB hdo hbo (by decide) hp.1.1.1 hm1 hm1M hp1.1.1.2.1 hst1 hdk1 hL0⟩)
  have hoff1 : ∀ q, KO L i box tp dp p wp np nl num q → s1.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦
    hout1 q (hoffF q hq)
  have hmap1 : Mapped s1.data.dmem (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8) := fun j hj ↦ by
    by_cases hf : InRange (sp - 80#64) 88 (sp - BitVec.ofNat 64 (startDepth rt) + BitVec.ofNat 64 j)
    · obtain ⟨he, hlt⟩ := eq_add_of_inRange hf
      rw [he]; exact hT35.mapped _ hlt
    · rw [hout1 _ hf]; exact common.stack.mapped j hj
  have hcnt1 : Mapped s1.data.dmem tp 8 := mp_tr common.handle.cnt (by decide) fun q hq ↦
    hout1 q fun hf ↦ hap q (off_tp (in_wide hq (by decide))) (hfr q hf)
  have hD1 : Mapped s1.data.dmem (addrOf dtorsKeyLabel) 8 := mp_tr common.dtors (by decide) fun q hq ↦
    hout1 q fun hf ↦ hap q (off_dtors hq) (hfr q hf)
  exact StartAt.at35 hpl (common_tr hoff1 common htls hmap1 hcnt1 hD1) hT35.pc hT35.rsp hT35.rbp (hrbx1.trans rbx)
    (hr141.trans r14) (by rw [hr151, r15, BitVec.add_comm]) (by rw [hrax1, r14]; rfl) (hdf1.trans df)
    (box_tr hoff1 boxW)
    ⟨wa_tr hooks.1 (by decide) fun q hq ↦ hoff1 q (ko_tls (htls _ hh0 q (in_wide hq (by decide)))),
      wa_tr hooks.2 (by decide) fun q hq ↦
        hoff1 q (ko_tls (htls _ hh0 q (in_sub (o := 8) hq (by decide) (by decide))))⟩
    (record_tr hoff1 record) hc1 (hd1 dtors)

end

end ProverAsm.Threads.Start
