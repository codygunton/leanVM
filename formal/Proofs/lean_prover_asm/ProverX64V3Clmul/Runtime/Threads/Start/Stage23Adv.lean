import ProverX64V3Clmul.Runtime.Threads.Start.Stage23Init

/-!
# The start's twenty-fourth stage, last part: to the first generation load (threads, a thread's start)

`hd_back`: back from `OnceLock::initialize` (251), the jump to `.LBB576_4` (34), the frame's slot at 24 `0` (the
reference moved into the record, so no `lock decq`), RBX to the frame's 8 and `CURRENT`'s address to its 16, the GOT
loads of `syscall` (48) and `__errno_location` (49), and R13 `0` (50), to the generation load (51).

`adv_atHd12`: stage `23` (`StartAt.atHd12`, back from `__tls_get_addr` at the loop head's 12) to the start's end
`StartEnd.ready` at 51, by `hd_arr`, `hd_cur`, `hd_once`, `hd_init` and `hd_back`; or the start runs at `M`.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

/-- **The loop head from `initialize`'s return (251) to the generation load (51)**: the slot at 24 `0`, so no
`lock decq`; RBX `syscall`, RBP `__errno_location`, R13 `0`, the frame's word at 16 `CURRENT`'s address (R15 plus
its `@DTPOFF`), its word at 56 kept, no byte outside the frame changed; or the start runs at `M`. -/
theorem hd_back (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) (hlib : LibOffProg lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {sp box tp dp p wp np : BitVec 64} {num nl : Nat} {o : Nat → Nat} {M : Nat}
    (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWr L i box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hG : Guard r i F R Lg (fun _ ↦ True) n n M) (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    {kl : Nat} (hkl : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code kl)
    (hgn : ∀ l ∈ threadSyms ++ startRtSyms, NoWrap (gotAddr l) 8)
    {s : MachineState} {m : Nat} (hmM : m ≤ M)
    (hp : SPos r i n (L.tls i).1 F (StartRd L i box tp dp p wp np nl num) R s m)
    (hat : HAt kl (sp - 376#64) p 251 s) (f : LhF rt sp (L.tls i).1 tp p wp num s.data.dmem)
    (hslot : WordAt s.data.dmem (sp - 376#64 + BitVec.ofNat 64 24) 8 0) {v : Nat}
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (v + o m)) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ SPos r i n (L.tls i).1 F (StartRd L i box tp dp p wp np nl num) R s' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (v + o m') ∧
        (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        HAt kl (sp - 376#64) p 51 s' ∧ reg s'.data .r13 = 0#64 ∧
        reg s'.data .rbx = (Kraken.label! "syscall").toBitVec ∧
        reg s'.data .rbp = (Kraken.label! "__errno_location").toBitVec ∧ s'.data.df = s.data.df ∧
        WordAt s'.data.dmem (sp - 376#64 + 16#64) 8
          (reg s.data .r15 + (Kraken.label! currentDtpoffLabel).toBitVec).toNat ∧
        (∀ q, ¬ InRange (sp - 376#64) 128 q → s'.data.dmem.get? q = s.data.dmem.get? q) ∧
        (∀ q, InRange (sp - 376#64 + BitVec.ofNat 64 56) 8 q → s'.data.dmem.get? q = s.data.dmem.get? q) := by
  have hfl := stkFrame f.stack (o := 376) (len := 128) (by decide) (by decide)
  have hok : ∀ pc, HeadPc pc → StartPlace lib pc := fun _ ⟨k, j, hp, hj, he⟩ ↦ place_head hp hj he
  -- 251 → 34
  rcases frO_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfl.1 (Ok₀ := HeadPc) (fun _ h ↦ h.prog) hok
      (eventually_keepOk (cOnceRet_run hkl hfl.2.2 hat)) hp hmM hc (hKi := KeptIn.a) with
    hrun | ⟨m1, s1, hm1, hm1M, ⟨⟨hat1, hregs1, hdf1, hfk1⟩, hso1⟩, hp1, hc1, hd1⟩
  · exact .inl hrun
  have hmem1 : ∀ q, s1.data.dmem.get? q = s.data.dmem.get? q := fun q ↦ by
    by_cases hx : InRange (sp - 376#64) 128 q
    · exact hfk1 q (by rw [BitVec.add_zero]; exact hx)
    · exact hso1 q hx
  -- 34 → 48: the slot `0`, no `lock decq`
  have h0 : ∀ j < 8, s1.data.dmem.get? (sp - 376#64 + BitVec.ofNat 64 (24 + j)) = some 0 := fun j hj ↦ by
    rw [hmem1, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact ProverX64V3Clmul.Runtime.wordAt_zero_iff.mp hslot j hj
  rcases frO_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfl.1 (Ok₀ := HeadPc) (fun _ h ↦ h.prog) hok
      (eventually_keepOk (cBack0_run hkl hfl.2.2 hat1 h0)) hp1 hm1M hc1 (hKi := KeptIn.a) with
    hrun | ⟨m2, s2, hm2, hm2M, ⟨⟨hat2, -, -, -, hdf2, hw16, hk56, -⟩, hso2⟩, hp2, hc2, hd2⟩
  · exact .inl hrun
  have himg : ∀ q, StartImage q → s2.data.dmem.get? q = s.data.dmem.get? q := fun q hi ↦
    (hso2 q fun hx ↦ hap q (off_img hi) (hfl.1 q hx)).trans (hmem1 q)
  -- 48, 49: the GOT loads
  have hls : "syscall" ∈ startRtSyms := by simp [startRtSyms]
  have hle : "__errno_location" ∈ threadSyms := by simp [threadSyms]
  have hsl2 := wa_tr (f.rtGot _ hls) (by decide) fun q hq ↦ himg q (.inr (.inl ⟨_, hls, hq⟩))
  rcases roO_upto_st hsys hsp hlib hy hG hcnt hown (a := gotAddr "syscall") (len := 8)
      (fun q hq ↦ KeptIn.a.img q (.inr (.inl ⟨_, hls, hq⟩))) (Ok₀ := HeadPc) (fun _ h ↦ h.prog) hok
      (fun _ _ ↦ trivial)
      (got_run hkl (.inl ⟨rfl, rfl, rfl⟩) hat2.pc hsl2 hsl2.1 (hgn _ (List.mem_append_right _ hls)))
      hp2 hm2M hc2 (hKi := KeptIn.a) with
    hrun | ⟨m3, s3, hm3, hm3M, ⟨hpc3, hrbx3, hregs3, hdf3, hmem3⟩, hp3, hc3, hd3, -⟩
  · exact .inl hrun
  have herr3 := wa_tr (f.image.1 _ hle) (by decide) fun q hq ↦
    (hmem3 q).trans (himg q (.inl ⟨_, hle, hq⟩))
  rcases roO_upto_st hsys hsp hlib hy hG hcnt hown (a := gotAddr "__errno_location") (len := 8)
      (fun q hq ↦ KeptIn.a.img q (.inl ⟨_, hle, hq⟩)) (Ok₀ := HeadPc) (fun _ h ↦ h.prog) hok (fun _ _ ↦ trivial)
      (got_run hkl (.inr ⟨rfl, rfl, rfl⟩) (hpc3.trans (congrArg Host.addrOf (by omega))) herr3 herr3.1
        (hgn _ (List.mem_append_left _ hle)))
      hp3 hm3M hc3 (hKi := KeptIn.a) with
    hrun | ⟨m4, s4, hm4, hm4M, ⟨hpc4, hrbp4, hregs4, hdf4, hmem4⟩, hp4, hc4, hd4, -⟩
  · exact .inl hrun
  have hm42 : ∀ q, s4.data.dmem.get? q = s2.data.dmem.get? q := fun q ↦ (hmem4 q).trans (hmem3 q)
  have hat4 : HAt kl (sp - 376#64) p 50 s4 :=
    ⟨hpc4.trans (congrArg Host.addrOf (by omega)),
      (hregs4 .rsp (by decide)).trans ((hregs3 .rsp (by decide)).trans hat2.rsp),
      (hregs4 .r14 (by decide)).trans ((hregs3 .r14 (by decide)).trans hat2.r14),
      mp_tr hat2.mapped (by decide) fun q _ ↦ hm42 q⟩
  -- 50 → 51: R13 `0`
  rcases frO_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfl.1 (Ok₀ := HeadPc) (fun _ h ↦ h.prog) hok
      (eventually_keepOk (sGot_run' hkl hfl.2.2 hat4)) hp4 hm4M hc4 (hKi := KeptIn.a) with
    hrun | ⟨m5, s5, hm5, hm5M, ⟨⟨hat5, hr13_5, hregs5, hdf5, hfk5⟩, hso5⟩, hp5, hc5, hd5⟩
  · exact .inl hrun
  have hm52 : ∀ q, s5.data.dmem.get? q = s2.data.dmem.get? q := fun q ↦ by
    by_cases hx : InRange (sp - 376#64) 128 q
    · exact (hfk5 q (by rw [BitVec.add_zero]; exact hx)).trans (hm42 q)
    · exact (hso5 q hx).trans (hm42 q)
  refine .inr ⟨m5, s5, by omega, hm5M, hp5, hc5, fun h ↦ hd5 (hd4 (hd3 (hd2 (hd1 h)))), hat5, hr13_5,
    (hregs5 .rbx (by decide) (by decide)).trans ((hregs4 .rbx (by decide)).trans hrbx3),
    (hregs5 .rbp (by decide) (by decide)).trans hrbp4,
    hdf5.trans (hdf4.trans (hdf3.trans (hdf2.trans hdf1))), ?_, fun q hq ↦ (hm52 q).trans ((hso2 q hq).trans
      (hmem1 q)), fun q hq ↦ (hm52 q).trans ((hk56 q hq).trans (hmem1 q))⟩
  have h := wa_tr hw16 (by decide) fun q _ ↦ hm52 q
  rwa [hregs1 .r15 (by decide)] at h

/-- **Stage `23` ends the start**: from the loop head's 12 (`StartAt.atHd12`), `WORKER_ID` and `IN_TASK` stored, the
bounds check, the count's increment, the record's `Once` word INCOMPLETE so `OnceLock::initialize` moves the handle
into the record, and the GOT loads, to the generation load (51): `StartEnd.ready`; or the start runs at `M`. -/
theorem adv_atHd12 (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : LibOffProg lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat} {M : Nat}
    (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWr L i box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp) (htls : StartTlsIn L i tb)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num) (hca : StartCountApart L i box tp dp p wp np nl num)
    (hwa : StartWordsApart L i tb box tp dp p wp np nl num) (htbL : tb = (L.tls i).1)
    (hG : Guard r i F R Lg (fun _ ↦ True) n n M) (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q) (hox : o n ≤ x0) (hx0 : x0 + 3 < 2 ^ 63)
    {ki ko kc : Nat} (hki : Placed ProverX64V3Clmul.Std.GetOrInitClosure0.code ki)
    (hko : Placed ProverX64V3Clmul.Isa.OnceCall.code ko)
    (hkc : Placed ProverX64V3Clmul.Runtime.ThreadCellInitClosure.code kc) :
    Advance r i n tb F (StartRd L i box tp dp p wp np nl num) (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o
      M 23 := by
  subst htbL
  intro s m hmM hp hs
  cases hs with
  | @atHd12 _ _ kl hkl common pc rsp r14 rbx rax df current record count dtors =>
  have f := LhF.of common record current
  have hfl := stkFrame common.stack (o := 376) (len := 128) (by decide) (by decide)
  -- 12 → 24
  rcases hd_arr hsys hsp hlib hy hFW hstk htls hap hca hwa hG hcnt hown hkl record.poolNoWrap hmM hp f pc rsp r14
      rbx rax df record.once count with
    hrun | ⟨m1, s1, hm1, hm1M, hp1, hc1, hd1, hat1, f1, hid1, hit1, honce1, hrax1, hr15_1, hr13_1, hdf1, hw56_1⟩
  · exact .inl hrun
  -- 24 → 31
  rcases hd_cur hsys hsp hlib hy hFW hstk htls hap hca hwa hG hcnt hown hox hx0 hkl common.handle.arcNoWrap
      common.handle.align hm1M hp1 hat1 f1 hrax1 hc1 with
    hrun | ⟨m2, s2, hm2, hm2M, hp2, hc2, hd2, hat2, f2, hkeep2, -, hregs2, hdf2, hw24_2⟩
  · exact .inl hrun
  have hnslot : ∀ q, ¬ StackReg rt sp q → ¬ InRange (sp - 376#64 + BitVec.ofNat 64 24) 8 q := fun q hs hx ↦
    hs (hfl.1 q (in_sub hx (by decide) (by decide)))
  have honce2 := wa_tr honce1 (by decide) fun q hq ↦
    hkeep2 q (.inr (.inr (.inr (.inr (.inr (.inl hq)))))) (hnslot q (hap q (ko_once hq).2))
  -- 31 → 250
  rcases hd_once hsys hsp hlib hy hFW hstk htls hap hca hwa hG hcnt hown hkl record.noWrap hm2M hp2 hat2 f2
      ((hregs2 .r13 (by decide)).trans hr13_1) honce2 hc2 with
    hrun | ⟨m3, s3, hm3, hm3M, hp3, hc3, hd3, hat3, f3, hmem3, hrdi3, hrsi3, hregs3, hdf3⟩
  · exact .inl hrun
  -- 250 → 251
  rcases hd_init hsys hsp hlib hy hFW hstk hap hwa hG hcnt hown hkl hki hko hkc htls record.noWrap
      common.gotNoWrap common.vtNoWrap common.handle.nz hm3M hp3 hat3 f3
      (hrdi3.trans ((hregs2 .r13 (by decide)).trans hr13_1)) hrsi3 (wa_tr honce2 (by decide) fun q _ ↦ hmem3 q)
      (wa_tr hw24_2 (by decide) fun q _ ↦ hmem3 q) hc3 with
    hrun | ⟨m4, s4, hm4, hm4M, hp4, hc4, hd4, hat4, f4, hz4, hh4, hv4, -, -, hr15_4, hdf4, hso4⟩
  · exact .inl hrun
  -- 251 → 51
  rcases hd_back hsys hsp hlib hy hFW hstk hap hG hcnt hown hkl common.gotNoWrap hm4M hp4 hat4 f4 hv4 hc4 with
    hrun | ⟨m5, s5, hm5, hm5M, hp5, hc5, hd5, hat5, hr13_5, hrbx5, hrbp5, hdf5, hw16_5, hout5, hk56_5⟩
  · exact .inl hrun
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
  have hT : ∀ {l : Label} {k : Nat}, (l, k) ∈ startTlsWords → ∀ q, InRange (blockOf (L.tls i).1 (addrOf l)) k q →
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
    have hnm : n ≤ m := hp.1.1.1
    have h := countOn_le hcnt (m5 - n) (by omega)
      (by rw [show n + (m5 - n) = m5 by omega]; exact hp5.1.1.2.1)
    rw [show n + (m5 - n) = m5 by omega] at h
    omega
  obtain ⟨⟨⟨-, hq5, t, ht, -, hr, hat⟩, -, ha5⟩, -⟩ := hp5
  -- the view keeps the kept bytes (the rely, `StartHyp.keep`)
  have hK : ∀ q, StartKept L i box tp dp p wp np nl num q →
      ((r.s m5).view (arch lib Call Spawn) i).get? q = s5.data.dmem.get? q := fun q hk ↦ hy.keep _ _ hat.2 q hk
  refine .inr (.inl ⟨m5, by omega, hm5M, hq5, ha5, t, ht, hr, ?_⟩)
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
