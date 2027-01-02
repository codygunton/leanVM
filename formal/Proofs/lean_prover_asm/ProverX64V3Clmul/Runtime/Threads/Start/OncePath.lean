import ProverX64V3Clmul.Runtime.Threads.Start.OnceMem

/-!
# Futex `Once::call` on a worker's start, the record followed (threads, a thread's start)

`once_phased`: `once_body` cut at the two steps that write the record's `Once` word, so that each of the three pieces
keeps as much of the record as it can (`Start/OnceMem.lean`):

- from `Once::call`'s entry to the `lock cmpxchgl` (30), within `F₁ ⊇ F ∪ RecW`, the run anchored at `n`;
- the `lock cmpxchgl`, a drained step (`lock_upto`): the word `3` becomes `1`;
- from it to the `xchgl` (78), within `F ∪ once`, the run re-anchored after the step (the closure writes the handle
  word);
- the `xchgl`, a drained step: the word becomes `0`, the handle word `tp` on the view and on memory;
- from it to the return into `initialize` (17), within `F₁`, the run re-anchored after the step.

Each run that ends at `M` gives the record's trace to `M` (`OnceTrace`); otherwise the thread stands at 17 with
`once_body`'s facts, the trace up to the `xchgl` and the record's state after it.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Pool (BufIn)

/-- `Once::call`'s `lock cmpxchgl %edx, (%rbx)` (30). -/
theorem cx_at : ProverX64V3Clmul.Isa.OnceCall.code[30]? = some ⸨dir| lock cmpxchgl %edx, (%rbx) ⸩ := by
  decide +kernel

/-- `Once::call`'s `xchgl %eax, (%rbx)` (78). -/
theorem xg_at : ProverX64V3Clmul.Isa.OnceCall.code[78]? = some ⸨dir| xchgl %eax, (%rbx) ⸩ := by
  decide +kernel

namespace Once

open NativeRustcX64.Sym

variable [Host] {fb w : BitVec 64}

/-- **A state whose writes lie in the frame and the `Once` word** (regions `0` and `1` of `envO`, within their sizes)
changed memory there alone. -/
theorem envO_out {u st : MachineData} {S : SState}
    (hb : ∀ x ∈ S.mem, (x.r = 0 ∧ x.off + x.n ≤ 112) ∨ (x.r = 1 ∧ x.off + x.n ≤ 4)) (hwf : (envO fb w u).WFRo)
    (hs : Match (envO fb w u) S st) : SameOutside u.dmem st.dmem (OIn fb w) := fun q hq ↦
  hs.get?_mem0_ro hwf fun ⟨x, hx, b, sz, hbs, h1, h2⟩ ↦ hq (by
    rcases hb x hx with ⟨hr, hn⟩ | ⟨hr, hn⟩ <;> rw [hr] at hbs <;> cases hbs
    · exact .inl (by unfold InRange; bv_omega)
    · exact .inr (by unfold InRange; bv_omega))

/-- The `lock cmpxchgl`'s state wrote the frame and the `Once` word alone. -/
theorem cx_out {u st : MachineData} (hwf : (envO fb w u).WFRo) (hs : Match (envO fb w u) cxS st) :
    SameOutside u.dmem st.dmem (OIn fb w) :=
  envO_out (by decide +kernel) hwf hs

/-- The `xchgl`'s state wrote the `Once` word alone. -/
theorem xg_out {u st : MachineData} (hwf : (envO fb w u).WFRo) (hs : Match (envO fb w u) xgS st) :
    SameOutside u.dmem st.dmem (OIn fb w) :=
  envO_out (by decide +kernel) hwf hs

end Once

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

/-- **Futex `Once::call`, the record followed** (`once_body`'s walk cut at the two steps that write the `Once` word):
the record's trace to `M` (`OnceTrace`), or the thread at `initialize`'s 17 with `once_body`'s facts at a moment
`m'`, the trace up to the moment `c` after the `xchgl`, and from `c` on the run re-anchored within `F₁ ⊇ RecW`: the
buffer naming no byte of the record at `c`, the `Once` word `0` and the handle word `tp` on the view there. -/
theorem once_phased (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) (hlib : TextOk lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {sp box tp dp p wp np : BitVec 64} {num nl : Nat} {o : Nat → Nat} {M : Nat}
    (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWr L i box tp wp num q → ¬ F q) {F₁ : BitVec 64 → Prop} (hF1 : ∀ q, F q → F₁ q)
    (hF1W : ∀ q, StartWrO L i (L.tb i) box tp wp num q → ¬ F₁ q) (hF1R : ∀ q, RecW wp num q → F₁ q)
    (hrs : ∀ q, RecW wp num q → ¬ InRange (L.stack i).1 (L.stack i).2 q)
    (hstk : StartStackIn L i rt sp) (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hwa : StartWordsApart L i (L.tb i) box tp dp p wp np nl num)
    (hk : Lift.KeepOn r i F R n n M) (hLg : ∀ k, k ≤ M → Lg (r.s k).lib) (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    {ki ko kc : Nat} (hko : Placed ProverX64V3Clmul.Isa.OnceCall.code ko)
    (hkc : Placed ProverX64V3Clmul.Runtime.ThreadCellInitClosure.code kc)
    (hrn : NoWrap (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 12)
    (hgn : ∀ l ∈ threadSyms ++ startRtSyms, NoWrap (gotAddr l) 8)
    (hvn : NoWrap (addrOf handleVtableLabel + 32#64) 8) (htp0 : tp ≠ 0)
    (hb0 : BufIn r i n fun q ↦ ¬ RecW wp num q)
    (hv0 : WordAt ((r.s n).view (arch lib Call Spawn) i) (onceAddr wp num) 4 3)
    {s : MachineState} {m : Nat} (hmM : m ≤ M)
    (hp : SPos r i n (L.tb i) F₁ (StartRd L i box tp dp p wp np nl num) R s m)
    (he : Once.OEntry ko (sp - 536#64) (onceAddr wp num) s) (hret : retOf s.data = Host.addrOf (ki + 17))
    (hrsi : reg s.data .rsi = sp - 416#64) (hrdx : reg s.data .rdx = (Kraken.label! handleVtableLabel).toBitVec)
    (f : LhF rt sp (L.tb i) tp p wp num s.data.dmem)
    (ha : WordAt s.data.dmem (sp - 416#64) 8 (sp - 408#64).toNat)
    (he0 : WordAt s.data.dmem (sp - 408#64) 8 (sp - 352#64).toNat)
    (he8 : WordAt s.data.dmem (sp - 400#64) 8 (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)).toNat)
    (honce : WordAt s.data.dmem (onceAddr wp num) 4 3) (hslot : WordAt s.data.dmem (sp - 352#64) 8 tp.toNat)
    (hmI : Mapped s.data.dmem (sp - 424#64) 48) {v : Nat}
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (v + o m)) :
    OnceTrace r i wp tp num n M ∨
      ∃ c m' s', n ≤ c ∧ c ≤ m' ∧ m' ≤ M ∧ (∀ k, n ≤ k → k < c → RecPre r wp num k) ∧
        Lift.Quiet r i F n c ∧ BufIn r i c (fun q ↦ ¬ RecW wp num q) ∧
        WordAt ((r.s c).view (arch lib Call Spawn) i) (onceAddr wp num) 4 0 ∧
        WordAt ((r.s c).view (arch lib Call Spawn) i) (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8
          tp.toNat ∧
        SPos r i c (L.tb i) F₁ (StartRd L i box tp dp p wp np nl num) R s' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (v + o m') ∧
        (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        s'.pc = Host.addrOf (ki + 17) ∧ rspOf s'.data = sp - 424#64 ∧ reg s'.data .r13 = reg s.data .r13 ∧
        reg s'.data .r14 = reg s.data .r14 ∧ reg s'.data .r15 = reg s.data .r15 ∧ s'.data.df = s.data.df ∧
        WordAt s'.data.dmem (onceAddr wp num) 4 0 ∧
        WordAt s'.data.dmem (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 tp.toNat ∧
        WordAt s'.data.dmem (sp - 352#64) 8 0 ∧ Mapped s'.data.dmem (sp - 424#64) 48 ∧
        Mapped s'.data.dmem (sp - 552#64) 128 ∧
        SameOutside s.data.dmem s'.data.dmem
          (fun q ↦ InRange (sp - 552#64) 160 q ∨ InRange (sp - 352#64) 8 q ∨ RecW wp num q) := by
  have hst := f.stack
  have hsz : (sp - 552#64).toNat + 560 ≤ 2 ^ 64 := (stkFrame hst (o := 552) (len := 560) (by decide) (by decide)).2.2
  have hwn := once_noWrap hrn
  have hoff : ∀ q, InRange (onceAddr wp num) 4 q → ¬ StackReg rt sp q := fun q hq ↦ hap q (ko_once hq).2
  have hroff : ∀ q, InRange (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 q → ¬ StackReg rt sp q :=
    fun q hq ↦ hap q (ko_rec hq).2
  have hioff : ∀ q, StartImage q → ¬ StackReg rt sp q := fun q hq ↦ hap q (off_img hq)
  obtain ⟨hfO, hmfO, hnwO⟩ := stkFrame hst (o := 536) (len := 112) (by decide) (by decide)
  have hapOW : Apart (sp - 536#64) 112 (onceAddr wp num) 4 :=
    apart_of_not (by decide) (by decide) fun j hj hf ↦
      hoff _ (LibcWitness.inRange_ofNat hj (by decide)) (hfO _ hf)
  have hOs : ∀ q, Once.OIn (sp - 536#64) (onceAddr wp num) q → StackReg rt sp q ∨ RecW wp num q := fun q h ↦ by
    rcases h with h | h
    exacts [.inl (hfO q h), .inr (.inr h)]
  have hnO : ∀ a la, la ≤ a → a ≤ 552 → (la + 536 ≤ a ∨ 112 + a ≤ 536) → ∀ q,
      InRange (sp - BitVec.ofNat 64 a) la q → ¬ Once.OIn (sp - 536#64) (onceAddr wp num) q :=
    fun a la h1 h2 hd q hq hx ↦ by
      rcases hx with hx | hx
      · exact stk_off hsz (a := a) (la := la) (b := 536) (lb := 112) ⟨h1, h2⟩ (by decide) hd hq hx
      · have hs : StackReg rt sp q := stk_in hsz (a := a) (la := la) (b := 552) (lb := 560) h2 (by decide)
          (by omega) (by omega) hq |> fun h ↦ (stkFrame hst (o := 552) (len := 560) (by decide) (by decide)).1 q h
        exact hoff q hx hs
  have hiO : ∀ q, StartImage q → ¬ Once.OIn (sp - 536#64) (onceAddr wp num) q := fun q hi hx ↦ by
    rcases hx with hx | hx
    exacts [hioff q hi (hfO q hx), (rec_reads hwa q (.inr hx)).2 hi]
  have hrO : ∀ q, InRange (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 q →
      ¬ Once.OIn (sp - 536#64) (onceAddr wp num) q := fun q hq hx ↦ by
    rcases hx with hx | hx
    exacts [hroff q hq (hfO q hx), once_not_rec hrn hx hq]
  -- the runs' guards: within `F₁` from `n`
  have hG1 : Guard r i F₁ R Lg (fun _ ↦ True) n n M := Guard.of_all (KeepOn.anti hF1 hk) hLg
  have hcnt1 := CountOn.anti hF1 hcnt
  have hfW : ∀ q, InRange (sp - 536#64) 112 q → StartWrO L i (L.tb i) box tp wp num q := fun q h ↦
    .inl (hstk q (hfO q h))
  have hnm : n ≤ m := hp.1.1.1
  -- the trace before the `xchgl`: the word `3` from `n` within `F₁`
  have preA : ∀ b, b ≤ M → Lift.Quiet r i F₁ n b → ∀ k, n ≤ k → k ≤ b → RecPre r wp num k := fun b hb hq ↦
    pre_span hy (X := RecW wp num) (fun q h ↦ .inr h) (fun _ h ↦ h) hF1R hLg hk (Nat.le_refl n) hb
      (quiet_anti hF1 hq) hq hb0 (by decide) hv0
  have doneA : RunsOk r i n F₁ (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M →
      OnceTrace r i wp tp num n M := fun h ↦
    ⟨M, fun k h1 h2 _ ↦ preA M (Nat.le_refl _) h.1.1 k h1 h2, fun k h1 h2 ↦ absurd h2 (by omega)⟩
  -- 0 → 14: the prologue
  rcases srW_upto hsys hsp hlib hy hstk hap hwa hG1 hcnt1 hown hF1W (fun _ h ↦ h.wr)
      (Rd := Once.OIn (sp - 536#64) (onceAddr wp num)) (Wr := InRange (sp - 536#64) 112)
      (fun q h ↦ (hOs q h).elim .inl fun h ↦ .inr (.inl h)) (fun q h ↦ .inl (hfO q h)) hfW
      (Ok₀ := CodePc) (fun _ h ↦ .inr (.inl h))
      (Once.oHeadR_run hko hnwO hwn hapOW he) hp hmM hc with
    hrun | ⟨m1, s1, hm1, hm1M, ⟨⟨hat1, hsv1, hf24, hf16, hr12, -, -, -, hw1, hdf1, hfr1⟩, hso1'⟩, hp1, hc1, hd1⟩
  · exact .inl (doneA hrun)
  have hso1 : SameOutside s.data.dmem s1.data.dmem (Once.OIn (sp - 536#64) (onceAddr wp num)) := fun q hq ↦
    hso1' q fun h ↦ hq (.inl h)
  have hmem1 : ∀ q, StartImage q → s1.data.dmem.get? q = s.data.dmem.get? q := fun q hi ↦ hso1 q (hiO q hi)
  -- 14, 15: the GOT loads of `syscall` and `__errno_location`
  have hls : "syscall" ∈ startRtSyms := by simp [startRtSyms]
  have hle : "__errno_location" ∈ threadSyms := by simp [threadSyms]
  have hsys1 := wa_tr (f.rtGot _ hls) (by decide) fun q hq ↦ hmem1 q (.inr (.inl ⟨_, hls, hq⟩))
  rcases srW_upto hsys hsp hlib hy hstk hap hwa hG1 hcnt1 hown hF1W (fun _ h ↦ h.wr)
      (Rd := InRange (gotAddr "syscall") 8) (Wr := fun _ ↦ False) (fun q h ↦ .inr (.inr (.inr (.inl ⟨_, hls, h⟩))))
      (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (Ok₀ := CodePc) (fun _ h ↦ .inr (.inl h))
      (oGot_run hko (.inl ⟨rfl, rfl, rfl⟩) hat1.pc hsys1 hsys1.1 (hgn _ (List.mem_append_right _ hls)))
      hp1 hm1M hc1 with
    hrun | ⟨m2, s2, hm2, hm2M, ⟨⟨hpc2, -, hregs2, hdf2, hmem2⟩, -⟩, hp2, hc2, hd2⟩
  · exact .inl (doneA hrun)
  have herr2 := wa_tr (f.image.1 _ hle) (by decide) fun q hq ↦
    (hmem2 q).trans (hmem1 q (.inl ⟨_, hle, hq⟩))
  rcases srW_upto hsys hsp hlib hy hstk hap hwa hG1 hcnt1 hown hF1W (fun _ h ↦ h.wr)
      (Rd := InRange (gotAddr "__errno_location") 8) (Wr := fun _ ↦ False)
      (fun q h ↦ .inr (.inr (.inl ⟨_, hle, h⟩))) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
      (Ok₀ := CodePc) (fun _ h ↦ .inr (.inl h))
      (oGot_run hko (.inr ⟨rfl, rfl, rfl⟩) (hpc2.trans (congrArg Host.addrOf (by omega))) herr2 herr2.1
        (hgn _ (List.mem_append_left _ hle)))
      hp2 hm2M hc2 with
    hrun | ⟨m3, s3, hm3, hm3M, ⟨⟨hpc3, -, hregs3, hdf3, hmem3⟩, -⟩, hp3, hc3, hd3⟩
  · exact .inl (doneA hrun)
  have hm31 : ∀ q, s3.data.dmem.get? q = s1.data.dmem.get? q := fun q ↦ (hmem3 q).trans (hmem2 q)
  have hreg31 : ∀ g, g ≠ .r14 → g ≠ .r15 → reg s3.data g = reg s1.data g := fun g h1 h2 ↦
    (hregs3 g h2).trans (hregs2 g h1)
  have hat3 : Once.OAt ko (sp - 536#64) (onceAddr wp num) 16 s3 :=
    ⟨hpc3.trans (congrArg Host.addrOf (by omega)), (hreg31 .rsp (by decide) (by decide)).trans hat1.rsp,
      (hreg31 .rbp (by decide) (by decide)).trans hat1.rbp, (hreg31 .rbx (by decide) (by decide)).trans hat1.rbx,
      mp_tr hat1.mapped (by decide) fun q _ ↦ hm31 q, mp_tr hat1.once (by decide) fun q _ ↦ hm31 q⟩
  -- 16 → 20
  rcases srW_upto hsys hsp hlib hy hstk hap hwa hG1 hcnt1 hown hF1W (fun _ h ↦ h.wr)
      (Rd := Once.OIn (sp - 536#64) (onceAddr wp num)) (Wr := InRange (sp - 536#64) 112)
      (fun q h ↦ (hOs q h).elim .inl fun h ↦ .inr (.inl h)) (fun q h ↦ .inl (hfO q h)) hfW
      (Ok₀ := CodePc) (fun _ h ↦ .inr (.inl h))
      (Once.oJmpR_run hko hnwO hwn hapOW hat3 (osaved_tr hsv1 hat1.mapped fun q _ ↦ hm31 q)) hp3 hm3M hc3 with
    hrun | ⟨m4, s4, hm4, hm4M, ⟨⟨hat4, hsv4, hregs4, hw4, hf16_4, hf24_4, hdf4, hfr4⟩, hso4⟩, hp4, hc4, hd4⟩
  · exact .inl (doneA hrun)
  have h3_4 : wordOf s4.data.dmem (onceAddr wp num) 4 = 3 := by
    rw [hw4, wordOf_all hm31, hw1, honce.2]
  have h12_4 : reg s4.data .r12 = 3#64 := by
    rw [hregs4 .r12 (by decide) (by decide) (by decide), hreg31 .r12 (by decide) (by decide), hr12, honce.2]
  -- 20 → 30, the word kept
  rcases srW_upto hsys hsp hlib hy hstk hap hwa hG1 hcnt1 hown hF1W (fun _ h ↦ h.wr)
      (Rd := Once.OIn (sp - 536#64) (onceAddr wp num)) (Wr := InRange (sp - 536#64) 112)
      (fun q h ↦ (hOs q h).elim .inl fun h ↦ .inr (.inl h)) (fun q h ↦ .inl (hfO q h)) hfW
      (Ok₀ := CodePc) (fun _ h ↦ .inr (.inl h))
      (Once.oLoopA_run hko hnwO hwn hapOW hat4 h12_4 ⟨hat4.once, h3_4⟩) hp4 hm4M hc4 with
    hrun | ⟨m5, s5, hm5, hm5M, ⟨⟨hpc5, hma5⟩, -⟩, hp5, hc5, hd5⟩
  · exact .inl (doneA hrun)
  -- 30: the `lock cmpxchgl`, a drained step of thread `i`: the word `3` becomes `1`
  have hKO : ∀ q, Once.OIn (sp - 536#64) (onceAddr wp num) q ∨ Once.OIn (sp - 536#64) (onceAddr wp num) q →
      StartKept L i box tp dp p wp np nl num q := fun q h ↦
    (h.elim id id).elim (fun h ↦ .inl (hstk q (hfO q h))) fun h ↦ rec_kept (.inr h)
  have hWO : ∀ q, Once.OIn (sp - 536#64) (onceAddr wp num) q → StartWr L i box tp wp num q := fun q h ↦
    h.elim (fun h ↦ .inl (hstk q (hfO q h))) fun h ↦ .inr (.inr (.inr (.inr (.inr (.inl h)))))
  have hDO : ∀ q, Once.OIn (sp - 536#64) (onceAddr wp num) q → ¬ InRange (addrOf dtorsKeyLabel) 8 q :=
    fun q h hd ↦ h.elim (fun h ↦ hap q (off_dtors hd) (hfO q h)) fun h ↦ rec_dtors hwa q (.inr h) hd
  have hTO : ∀ q, Once.OIn (sp - 536#64) (onceAddr wp num) q → ¬ InRange tp 8 q :=
    fun q h ht ↦ h.elim (fun h ↦ hap q (off_tp (in_wide ht (by decide))) (hfO q h))
      fun h ↦ rec_tp hwa q (.inr h) (in_wide ht (by decide))
  have hFO : ∀ q, (F q ∨ ¬ Once.OIn (sp - 536#64) (onceAddr wp num) q) →
      ¬ Once.OIn (sp - 536#64) (onceAddr wp num) q := fun q h hw ↦
    h.elim (fun hF ↦ hFW q (hWO q hw) hF) (· hw)
  have hXO : ∀ k, k < M → ∀ q, InRange (addrOf dtorsKeyLabel) 8 q ∨ InRange tp 8 q →
      (F q ∨ ¬ Once.OIn (sp - 536#64) (onceAddr wp num) q) ∧ ¬ Call.own (r.s (k + 1)).lib q :=
    fun k hk q h ↦ h.elim (fun hq ↦ ⟨.inr (hDO q · hq), hy.not_own_mapped (hLg _ (by omega)) (.inl hq)⟩)
      fun hq ↦ ⟨.inr (hTO q · hq), hown k q hk hq⟩
  have hG0 : Guard r i F R Lg (fun _ ↦ True) n n M := Guard.of_all hk hLg
  have hwf4 := (Once.envO_wf hat4.mapped hnwO hat4.once hwn hapOW).toWFRo
  obtain ⟨d5, pc5⟩ := s5
  simp only at hpc5 hma5
  subst hpc5
  have hl30 : ¬ lib (Host.addrOf (ko + 30)) := not_lib_at hlib hko cx_at
  have hok30 : StartPlace lib (Host.addrOf (ko + 30)) :=
    .inr (.inl (codePc_of hko (by simp [startCodes]) (by decide)))
  have hcx := Once.cx_step hko hwf4 hma5
  rcases lock_upto hsys hsp hy hG0
      (stepP_one hy KeptIn.a.sub hKO hWO hDO (fun q hF hw ↦ hFW q (hWO q hw) hF) hl30 hok30 hcx)
      (stepP_one (F := fun q ↦ F q ∨ ¬ Once.OIn (sp - 536#64) (onceAddr wp num) q) hy KeptIn.a.sub hKO hWO hDO
        hFO hl30 hok30 hcx).1.1
      hl30 (fun _ h ↦ flush_lock_at hko cx_at h) (SPos.anti hF1 hp5) hm5M Lift.noReadOn_none with
    ⟨hrun, hno⟩ | ⟨m6, s6, hm6, hm6M, ⟨hcx6, hpc6⟩, hp6, hno6, hIS6, -, hb6, hw6, hkp6⟩
  · exact .inl ⟨M, fun k h1 h2 _ ↦ preA M (Nat.le_refl _) (quiet_upto hp5.1.1.2.1 hno) k h1 h2,
      fun k h1 h2 ↦ absurd h2 (by omega)⟩
  have hnm5 : n ≤ m5 := hp5.1.1.1
  have hpreA := preA m6 (by omega) (quiet_upto hp5.1.1.2.1 hno6)
  have hd6 := dtors_step hy hw6 hkp6 fun q hq ↦ hXO m6 hm6M q (.inl hq)
  have hc6 := count_lock hcnt hown hnm5 hm6 hm6M hp6.1.1.2.1 hno6 hIS6 hkp6 (fun q hq ↦ hXO m6 hm6M q (.inr hq)) hc5
  have hso6 := Once.cx_out hwf4 hcx6
  have hv6 : WordAt ((r.s (m6 + 1)).view (arch lib Call Spawn) i) (onceAddr wp num) 4 1 :=
    wa_tr (Once.once_word hcx6 (v := .lit 1) (by decide) rfl (by decide)) (by decide) fun q hq ↦
      view_kept hy hp6 (rec_kept (.inr hq))
  -- from the step on, within `F ∪ once`, the run re-anchored at `m6 + 1`
  have hnb : n ≤ m6 + 1 := by omega
  have hqnb : Lift.Quiet r i F n (m6 + 1) := hp6.1.1.2.1
  have hGB : Guard r i (fun q ↦ F q ∨ InRange (onceAddr wp num) 4 q) R Lg (fun _ ↦ True) (m6 + 1) (m6 + 1) M :=
    (hG0.mono hnb (Nat.le_refl _)).restart (fun _ h ↦ .inl h) hqnb
  have hcntB := CountOn.restart (F₂ := fun q ↦ F q ∨ InRange (onceAddr wp num) 4 q) (fun _ h ↦ .inl h) hnb hcnt hqnb
  have hFWB : ∀ q, (StartWrO L i (L.tb i) box tp wp num q ∨
      InRange (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 q) →
      ¬ (F q ∨ InRange (onceAddr wp num) 4 q) := by
    rintro q (h | h) (hf | ho)
    · exact hFW q h.wr hf
    · exact rec_off hrs hwa q h (.inr ho)
    · exact hFW q (.inr (.inr (.inr (.inr (.inl h))))) hf
    · exact once_not_rec hrn ho h
  have hWrB : ∀ q, (StartWrO L i (L.tb i) box tp wp num q ∨
      InRange (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 q) → StartWr L i box tp wp num q :=
    fun q h ↦ h.elim (fun h ↦ h.wr) fun h ↦ .inr (.inr (.inr (.inr (.inl h))))
  have preB : ∀ b, b ≤ M → Lift.Quiet r i (fun q ↦ F q ∨ InRange (onceAddr wp num) 4 q) (m6 + 1) b →
      ∀ k, n ≤ k → k ≤ b → RecPre r wp num k := fun b hb hq k h1 h2 ↦
    (Nat.lt_or_ge k (m6 + 1)).elim (fun h ↦ hpreA k h1 (by omega)) fun h ↦
      pre_span hy (X := fun q ↦ InRange (onceAddr wp num) 4 q) (fun _ h ↦ h) (fun _ h ↦ .inr h) (fun _ h ↦ .inr h)
        hLg hk hnb hb (DrainWalk.quiet_restart r i n (fun _ h ↦ .inl h) hqnb hq) hq (bufIn_nil hb6) (v := 1)
        (by decide) hv6 k h h2
  have doneB : RunsOk r i (m6 + 1) (fun q ↦ F q ∨ InRange (onceAddr wp num) 4 q)
      (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M → OnceTrace r i wp tp num n M := fun h ↦
    ⟨M, fun k h1 h2 _ ↦ preB M (Nat.le_refl _) h.1.1 k h1 h2, fun k h1 h2 ↦ absurd h2 (by omega)⟩
  -- 31 → 76, the word kept
  rcases srW_upto hsys hsp hlib hy hstk hap hwa hGB hcntB hown hFWB hWrB
      (Rd := Once.OIn (sp - 536#64) (onceAddr wp num)) (Wr := InRange (sp - 536#64) 112)
      (fun q h ↦ (hOs q h).elim .inl fun h ↦ .inr (.inl h)) (fun q h ↦ .inl (hfO q h)) (fun q h ↦ .inl (hfW q h))
      (Ok₀ := CodePc) (fun _ h ↦ .inr (.inl h))
      (Once.oLoopB_run hko hnwO hwn hapOW hat4.mapped hat4.once h12_4 hsv4
        (hpc6.trans (congrArg Host.addrOf (by omega))) hcx6) hp6.restart (by omega) hc6 with
    hrun | ⟨m7, s7, hm7, hm7M, ⟨⟨hat7, hone7, hrsi7, hrdi7, hrax7, hst7, -, hsv7, -, -, -, -, hdf7, hfr7⟩, hso7⟩,
      hp7, hc7, hd7⟩
  · exact .inl (doneB hrun)
  -- the memory from `s` to `s7`, off `Once::call`'s bytes
  have hm7 : ∀ q, ¬ Once.OIn (sp - 536#64) (onceAddr wp num) q → s7.data.dmem.get? q = s.data.dmem.get? q :=
    fun q hq ↦ by rw [hso7 q fun h ↦ hq (.inl h), hso6 q hq, hso4 q fun h ↦ hq (.inl h), hm31 q, hso1 q hq]
  -- 76: the call of the closure through the vtable's slot
  have e544 : sp - 536#64 - 8#64 = sp - 544#64 := by bv_omega
  obtain ⟨hfC, hmfC, hnwC⟩ := stkFrame hst (o := 544) (len := 120) (by decide) (by decide)
  have hvt : ∀ q, InRange (addrOf handleVtableLabel + 32#64) 8 q → StartImage q := fun q hq ↦
    .inr (.inr (.inr (.inl hq)))
  have hslot7 := wa_tr f.image.2.2.1 (by decide) fun q hq ↦ hm7 q (hiO q (hvt q hq))
  have hmC7 : Mapped s7.data.dmem (sp - 544#64) 120 := fun j hj ↦ by
    by_cases h : j < 8
    · rw [hm7 _ (hnO 544 8 (by decide) (by decide) (.inl (by decide)) _
        (LibcWitness.inRange_ofNat h (by decide)))]
      exact hmfC j hj
    · have h' := hat7.mapped (j - 8) (by omega)
      rwa [show sp - 536#64 + BitVec.ofNat 64 (j - 8) = sp - 544#64 + BitVec.ofNat 64 j by bv_omega] at h'
  have hapCV : Apart (sp - 544#64) 120 (addrOf handleVtableLabel + 32#64) 8 :=
    apart_of_not (by decide) (by decide) fun j hj hf ↦
      hioff _ (hvt _ (LibcWitness.inRange_ofNat hj (by decide))) (hfC _ hf)
  have hax7 : reg s7.data .rax + 32#64 = addrOf handleVtableLabel + 32#64 := by
    rw [hrax7, hf16_4, frW_all hm31, hf16, hrdx]
    rfl
  rcases srW_upto hsys hsp hlib hy hstk hap hwa hGB hcntB hown hFWB hWrB
      (fun q h ↦ by
        rcases h with h | h
        · rw [e544] at h; exact .inl (hfC q h)
        · exact .inr (.inr (hvt q h)))
      (fun q h ↦ by rw [e544] at h; exact .inl (hfC q h))
      (fun q h ↦ by rw [e544] at h; exact .inl (.inl (hstk q (hfC q h))))
      (Ok₀ := CodePc) (fun _ h ↦ .inr (.inl h))
      (oCall76_run hko hat7.pc hat7.rsp hax7 hslot7 hvn (by rw [e544]; exact hmC7) (by rw [e544]; exact hnwC)
        (by rw [e544]; exact hapCV)) hp7 hm7M hc7 with
    hrun | ⟨m8, s8, hm8, hm8M, ⟨⟨hpc8, hret8, hrsp8, hregs8, hdf8, hmC8, hfk8⟩, hso8⟩, hp8, hc8, hd8⟩
  · exact .inl (doneB hrun)
  rw [e544] at hso8 hmC8 hrsp8
  have hm8 : ∀ q, ¬ Once.OIn (sp - 536#64) (onceAddr wp num) q → ¬ InRange (sp - 544#64) 120 q →
      s8.data.dmem.get? q = s.data.dmem.get? q := fun q h1 h2 ↦ (hso8 q h2).trans (hm7 q h1)
  -- the closure: the handle into the record, `0` into the slot and the environment
  have hnC : ∀ a la, la ≤ a → a ≤ 552 → (la + 544 ≤ a ∨ 120 + a ≤ 544) → ∀ q,
      InRange (sp - BitVec.ofNat 64 a) la q → ¬ InRange (sp - 544#64) 120 q :=
    fun a la h1 h2 hd q hq ↦ stk_off hsz (a := a) (la := la) (b := 544) (lb := 120) ⟨h1, h2⟩ (by decide) hd hq
  have hI8 : ∀ q, InRange (sp - 424#64) 48 q → s8.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦
    hm8 q (hnO 424 48 (by decide) (by decide) (.inr (by decide)) q hq)
      (hnC 424 48 (by decide) (by decide) (.inr (by decide)) q hq)
  have hV8 : ∀ q, InRange (sp - 352#64) 8 q → s8.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦
    hm8 q (hnO 352 8 (by decide) (by decide) (.inr (by decide)) q hq)
      (hnC 352 8 (by decide) (by decide) (.inr (by decide)) q hq)
  have hR8 : ∀ q, InRange (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 q →
      s8.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦
    hm8 q (hrO q hq) fun hx ↦ hroff q hq (hfC q hx)
  have hinI : ∀ c, c + 8 ≤ 48 → ∀ q, InRange (sp - BitVec.ofNat 64 (424 - c)) 8 q → InRange (sp - 424#64) 48 q :=
    fun c hc q hq ↦ stk_in hsz (a := 424 - c) (la := 8) (b := 424) (lb := 48) (by omega) (by decide) (by omega)
      (by omega) hq
  have ha8 := wa_tr ha (by decide) fun q hq ↦ hI8 q (hinI 8 (by decide) q hq)
  have he08 := wa_tr he0 (by decide) fun q hq ↦ hI8 q (hinI 16 (by decide) q hq)
  have he88 := wa_tr he8 (by decide) fun q hq ↦ hI8 q (hinI 24 (by decide) q hq)
  have hslot8 := wa_tr hslot (by decide) hV8
  obtain ⟨hfK, hmfK, hnwK⟩ := stkFrame hst (o := 552) (len := 16) (by decide) (by decide)
  have hmK8 : Mapped s8.data.dmem (sp - 552#64) 16 := fun j hj ↦ by
    by_cases h : j < 8
    · have hq : InRange (sp - 552#64) 8 (sp - 552#64 + BitVec.ofNat 64 j) := LibcWitness.inRange_ofNat h (by decide)
      rw [hm8 _ (hnO 552 8 (by decide) (by decide) (.inl (by decide)) _ hq)
        (hnC 552 8 (by decide) (by decide) (.inl (by decide)) _ hq)]
      exact hmfK j hj
    · have h' := hmC8 (j - 8) (by omega)
      rwa [show sp - 544#64 + BitVec.ofNat 64 (j - 8) = sp - 552#64 + BitVec.ofNat 64 j by bv_omega] at h'
  have hmE8 : Mapped s8.data.dmem (sp - 408#64) 16 := fun j hj ↦ by
    by_cases h : j < 8
    · exact he08.1 j h
    · have h' := he88.1 (j - 8) (by omega)
      rwa [show sp - 400#64 + BitVec.ofNat 64 (j - 8) = sp - 408#64 + BitVec.ofNat 64 j by bv_omega] at h'
  have hrnw : NoWrap (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 := by
    unfold NoWrap at hrn ⊢; omega
  have hsA : ∀ a la, 0 < la → la ≤ a → a ≤ 552 → Apart (sp - BitVec.ofNat 64 a) la
      (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 := fun a la h0 h1 h2 ↦
    apart_of_not (by decide) h0 fun j hj hf ↦
      hroff _ (LibcWitness.inRange_ofNat hj (by decide))
        ((stkFrame hst (o := 552) (len := 560) (by decide) (by decide)).1 _
          (stk_in hsz (a := a) (la := la) (b := 552) (lb := 560) h2 (by decide) (by omega) (by omega) hf))
  obtain ⟨hfA, -, hnwA⟩ := stkFrame hst (o := 416) (len := 8) (by decide) (by decide)
  obtain ⟨hfE, -, hnwE⟩ := stkFrame hst (o := 408) (len := 16) (by decide) (by decide)
  obtain ⟨hfV, -, hnwV⟩ := stkFrame hst (o := 352) (len := 8) (by decide) (by decide)
  have hmRh : Mapped s8.data.dmem (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 :=
    mp_tr f.handle (by decide) hR8
  have hmR8 : Sym.AllOf (fun x : BitVec 64 × Nat ↦ Mapped s8.data.dmem x.1 x.2 ∧ NoWrap x.1 x.2)
      (Once.cRegions (sp - 552#64) (sp - 416#64) (sp - 408#64) (sp - 352#64)
        (wp + BitVec.ofNat 64 (workerBytes * num + workerThread))) :=
    ⟨⟨hmK8, hnwK⟩, ⟨ha8.1, hnwA⟩, ⟨hmE8, hnwE⟩, ⟨hslot8.1, hnwV⟩, ⟨hmRh, hrnw⟩, trivial⟩
  have hpw : (Once.cRegions (sp - 552#64) (sp - 416#64) (sp - 408#64) (sp - 352#64)
      (wp + BitVec.ofNat 64 (workerBytes * num + workerThread))).Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2 := by
    refine List.pairwise_cons.2 ⟨fun y hy ↦ ?_, List.pairwise_cons.2 ⟨fun y hy ↦ ?_,
      List.pairwise_cons.2 ⟨fun y hy ↦ ?_, List.pairwise_cons.2 ⟨fun y hy ↦ ?_,
        List.pairwise_cons.2 ⟨fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩⟩⟩⟩⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    · rcases hy with rfl | rfl | rfl | rfl
      exacts [stk_apart hsz (a := 552) (la := 16) (b := 416) (lb := 8) (by decide) (by decide) (.inl (by decide)),
        stk_apart hsz (a := 552) (la := 16) (b := 408) (lb := 16) (by decide) (by decide) (.inl (by decide)),
        stk_apart hsz (a := 552) (la := 16) (b := 352) (lb := 8) (by decide) (by decide) (.inl (by decide)),
        hsA 552 16 (by decide) (by decide) (by decide)]
    · rcases hy with rfl | rfl | rfl
      exacts [stk_apart hsz (a := 416) (la := 8) (b := 408) (lb := 16) (by decide) (by decide) (.inl (by decide)),
        stk_apart hsz (a := 416) (la := 8) (b := 352) (lb := 8) (by decide) (by decide) (.inl (by decide)),
        hsA 416 8 (by decide) (by decide) (by decide)]
    · rcases hy with rfl | rfl
      exacts [stk_apart hsz (a := 408) (la := 16) (b := 352) (lb := 8) (by decide) (by decide) (.inl (by decide)),
        hsA 408 16 (by decide) (by decide) (by decide)]
    · subst hy
      exact hsA 352 8 (by decide) (by decide) (by decide)
  have hvs : sp - 352#64 ≠ 0 := fun h ↦ by
    have := hsz
    bv_omega
  have hval : wordOf s8.data.dmem (sp - 352#64) 8 ≠ 0 := by
    rw [hslot8.2]
    intro h
    exact htp0 (BitVec.eq_of_toNat_eq (by simpa using h))
  have hdi8 : reg s8.data .rdi = sp - 416#64 := by
    rw [hregs8 .rdi (by decide), hrdi7, hf24_4, frW_all hm31, hf24, hrsi]
  have hCs : ∀ q, Once.CIn (sp - 552#64) (sp - 416#64) (sp - 408#64) (sp - 352#64)
      (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) q → StackReg rt sp q ∨
        InRange (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 q := by
    intro q h
    obtain ⟨x, hx, hq⟩ := h
    simp only [Once.cRegions, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [.inl (hfK q hq), .inl (hfA q hq), .inl (hfE q hq), .inl (hfV q hq), .inr hq]
  rcases srW_upto hsys hsp hlib hy hstk hap hwa hGB hcntB hown hFWB hWrB
      (fun q h ↦ (hCs q h).elim .inl fun h ↦ .inr (.inl (.inl h))) (fun q h ↦ (hCs q h).imp_right .inl)
      (fun q h ↦ (hCs q h).elim (fun h ↦ .inl (.inl (hstk q h))) .inr)
      (Ok₀ := CodePc) (fun _ h ↦ .inr (.inl h))
      (Once.cWalk_run hkc (hpc8.trans (hkc.label (j := 0) rfl)) (by rw [hrsp8]; bv_omega) hdi8 hmR8 hpw ha8 he08
        (by rw [show sp - 408#64 + 8#64 = sp - 400#64 by bv_omega]; exact he88) hvs hval) hp8 hm8M hc8 with
    hrun | ⟨m9, s9, hm9, hm9M, ⟨⟨hpc9, hrsp9, hh9, hvs9, -, hrbx9, hrbp9, -, -, -, -, hdf9, hmc9⟩, hso9⟩, hp9, hc9,
      hd9⟩
  · exact .inl (doneB hrun)
  -- 77: back from the closure, the state COMPLETE
  have hnCO : ∀ q, InRange (sp - 536#64) 112 q → ¬ Once.CIn (sp - 552#64) (sp - 416#64) (sp - 408#64)
      (sp - 352#64) (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) q := fun q hq h ↦ by
    obtain ⟨x, hx, hxq⟩ := h
    simp only [Once.cRegions, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact stk_off hsz (a := 536) (la := 112) (b := 552) (lb := 16) (by decide) (by decide) (.inr (by decide))
        hq hxq
    · exact stk_off hsz (a := 536) (la := 112) (b := 416) (lb := 8) (by decide) (by decide) (.inl (by decide))
        hq hxq
    · exact stk_off hsz (a := 536) (la := 112) (b := 408) (lb := 16) (by decide) (by decide) (.inl (by decide))
        hq hxq
    · exact stk_off hsz (a := 536) (la := 112) (b := 352) (lb := 8) (by decide) (by decide) (.inl (by decide))
        hq hxq
    · exact hroff q hxq (hfO q hq)
  have hO9 : ∀ q, InRange (sp - 536#64) 112 q → s9.data.dmem.get? q = s7.data.dmem.get? q := fun q hq ↦
    (hso9 q (hnCO q hq)).trans (hfk8 q hq)
  have hW9 : ∀ q, InRange (onceAddr wp num) 4 q → s9.data.dmem.get? q = s7.data.dmem.get? q := fun q hq ↦ by
    refine (hso9 q fun h ↦ ?_).trans (hso8 q fun hx ↦ hoff q hq (hfC q hx))
    obtain ⟨x, hx, hxq⟩ := h
    simp only [Once.cRegions, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [hoff q hq (hfK q hxq), hoff q hq (hfA q hxq), hoff q hq (hfE q hxq), hoff q hq (hfV q hxq),
      once_not_rec hrn hq hxq]
  have hmr8 : Mapped s8.data.dmem (rspOf s8.data) 8 := by
    rw [hrsp8]
    exact fun j hj ↦ hmC8 j (by omega)
  have hpc9' : s9.pc = Host.addrOf (ko + 77) := by
    rw [hpc9, show sp - 552#64 + 8#64 = rspOf s8.data by rw [hrsp8]; bv_omega,
      pc_ret (d := s8.data.dmem) hmr8 (fun _ _ ↦ rfl), hret8]
  have hat9 : Once.OAt ko (sp - 536#64) (onceAddr wp num) 77 s9 :=
    ⟨hpc9', by rw [hrsp9]; bv_omega, hrbp9.trans ((hregs8 .rbp (by decide)).trans hat7.rbp),
      hrbx9.trans ((hregs8 .rbx (by decide)).trans hat7.rbx), mp_tr hat7.mapped (by decide) hO9,
      mp_tr hat7.once (by decide) hW9⟩
  have h0 : WordAt s9.data.dmem (sp - 536#64 + 32#64) 4 0 :=
    wa_tr hst7 (by decide) fun q hq ↦ hO9 q (in_sub hq (by decide) (by decide))
  have h1 : WordAt s9.data.dmem (onceAddr wp num) 4 1 := wa_tr hone7 (by decide) hW9
  -- 77 → 78
  rcases srW_upto hsys hsp hlib hy hstk hap hwa hGB hcntB hown hFWB hWrB
      (Rd := Once.OIn (sp - 536#64) (onceAddr wp num)) (Wr := InRange (sp - 536#64) 112)
      (fun q h ↦ (hOs q h).elim .inl fun h ↦ .inr (.inl h)) (fun q h ↦ .inl (hfO q h)) (fun q h ↦ .inl (hfW q h))
      (Ok₀ := CodePc) (fun _ h ↦ .inr (.inl h))
      (Once.oAfterA_run hko hnwO hwn hapOW hat9 h0 h1) hp9 hm9M hc9 with
    hrun | ⟨m10, s10, hm10, hm10M, ⟨⟨hpc10, hma10⟩, -⟩, hp10, hc10, hd10⟩
  · exact .inl (doneB hrun)
  -- 78: the `xchgl`, a drained step of thread `i`: the word becomes `0`
  have hwf9 := (Once.envO_wf hat9.mapped hnwO hat9.once hwn hapOW).toWFRo
  obtain ⟨d10, pc10⟩ := s10
  simp only at hpc10 hma10
  subst hpc10
  have hl78 : ¬ lib (Host.addrOf (ko + 78)) := not_lib_at hlib hko xg_at
  have hok78 : StartPlace lib (Host.addrOf (ko + 78)) :=
    .inr (.inl (codePc_of hko (by simp [startCodes]) (by decide)))
  have hxg := Once.xg_step hko hwf9 hma10
  have hGB0 : Guard r i F R Lg (fun _ ↦ True) (m6 + 1) (m6 + 1) M :=
    (hG0.mono hnb (Nat.le_refl _)).restart (fun _ h ↦ h) hqnb
  rcases lock_upto hsys hsp hy hGB0
      (stepP_one hy KeptIn.a.sub hKO hWO hDO (fun q hF hw ↦ hFW q (hWO q hw) hF) hl78 hok78 hxg)
      (stepP_one (F := fun q ↦ F q ∨ ¬ Once.OIn (sp - 536#64) (onceAddr wp num) q) hy KeptIn.a.sub hKO hWO hDO
        hFO hl78 hok78 hxg).1.1
      hl78 (fun _ h ↦ flush_xchg_at hko xg_at h) (SPos.anti (fun _ h ↦ .inl h) hp10) hm10M Lift.noReadOn_none with
    ⟨hrun, hno⟩ | ⟨m11, s11, hm11, hm11M, ⟨hxg11, hpc11⟩, hp11, hno11, hIS11, -, hb11, hw11, hkp11⟩
  · exact .inl ⟨M, fun k h1 h2 _ ↦ preB M (Nat.le_refl _) (quiet_upto hp10.1.1.2.1 hno) k h1 h2,
      fun k h1 h2 ↦ absurd h2 (by omega)⟩
  have hnm10 : n ≤ m10 := by have := hp10.1.1.1; omega
  have hqnc : Lift.Quiet r i F n (m11 + 1) := DrainWalk.quiet_trans hqnb hp11.1.1.2.1
  have hd11 := dtors_step hy hw11 hkp11 fun q hq ↦ hXO m11 hm11M q (.inl hq)
  have hc11 := count_lock hcnt hown hnm10 hm11 hm11M hqnc hno11 hIS11 hkp11
    (fun q hq ↦ hXO m11 hm11M q (.inr hq)) hc10
  have hso11 := Once.xg_out hwf9 hxg11
  have hpreX : ∀ k, n ≤ k → k ≤ m11 → RecPre r wp num k :=
    preB m11 (by omega) (quiet_upto hp10.1.1.2.1 hno11)
  have hh9' : WordAt s9.data.dmem (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 tp.toNat := by
    rw [← hslot8.2]; exact hh9
  have h0c : WordAt ((r.s (m11 + 1)).view (arch lib Call Spawn) i) (onceAddr wp num) 4 0 :=
    wa_tr (Once.once_word hxg11 (v := .lit 0) (by decide) rfl (by decide)) (by decide) fun q hq ↦
      view_kept hy hp11 (rec_kept (.inr hq))
  have htc : WordAt ((r.s (m11 + 1)).view (arch lib Call Spawn) i)
      (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 tp.toNat :=
    wa_tr (wa_off hso11 (by decide) (fun q hq hx ↦ hrO q hq hx) hh9') (by decide) fun q hq ↦
      view_kept hy hp11 (rec_kept (.inl hq))
  -- from the step on, within `F₁`, the run re-anchored at `m11 + 1`
  have hnc : n ≤ m11 + 1 := by omega
  have hGC : Guard r i F₁ R Lg (fun _ ↦ True) (m11 + 1) (m11 + 1) M :=
    (hG0.mono hnc (Nat.le_refl _)).restart hF1 hqnc
  have hcntC := CountOn.restart hF1 hnc hcnt hqnc
  have doneC : RunsOk r i (m11 + 1) F₁ (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M →
      OnceTrace r i wp tp num n M := fun h ↦
    ⟨m11, fun k h1 _ h3 ↦ hpreX k h1 h3, fun k h1 h2 ↦
      post_span hy hF1R hLg hk hnc (Nat.le_refl M) (DrainWalk.quiet_restart r i n hF1 hqnc h.1.1) h.1.1
        (bufIn_nil hb11) h0c htc k (by omega) h2⟩
  -- 79 → 95
  rcases srW_upto hsys hsp hlib hy hstk hap hwa hGC hcntC hown hF1W (fun _ h ↦ h.wr)
      (Rd := Once.OIn (sp - 536#64) (onceAddr wp num)) (Wr := InRange (sp - 536#64) 112)
      (fun q h ↦ (hOs q h).elim .inl fun h ↦ .inr (.inl h)) (fun q h ↦ .inl (hfO q h)) hfW
      (Ok₀ := CodePc) (fun _ h ↦ .inr (.inl h))
      (Once.oAfterB_run hko hnwO hwn hapOW hat9.mapped hat9.once (hpc11.trans (congrArg Host.addrOf (by omega)))
        hxg11) hp11.restart (by omega) hc11 with
    hrun | ⟨m12, s12, hm12, hm12M, ⟨⟨hret12, hz12, hdf12, hfr12⟩, hso12⟩, hp12, hc12, hd12⟩
  · exact .inl (doneC hrun)
  have hso12' : SameOutside s9.data.dmem s12.data.dmem (Once.OIn (sp - 536#64) (onceAddr wp num)) := fun q hq ↦
    (hso12 q fun h ↦ hq (.inl h)).trans (hso11 q hq)
  -- 95: the return into `initialize`
  rcases fr_upto hsys hsp hlib hy hGC hcntC hown hF1W hstk hap hfO (Ok₀ := CodePc) (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (eventually_keepOk (oRet95_run hko hnwO hret12.pc hret12.rsp hret12.mapped)) hp12 hm12M hc12
      (hKi := KeptIn.a) with
    hrun | ⟨m13, s13, hm13, hm13M, ⟨⟨hpc13, hrsp13, hregs13, hdf13, hmf13⟩, hso13⟩, hp13, hc13, hd13⟩
  · exact .inl (doneC hrun)
  have hfr : Once.frW s12.data.dmem (sp - 536#64) 104 = Once.frW s.data.dmem (sp - 536#64) 104 := by
    rw [hfr12, frW_tr (d := s7.data.dmem) (fun j hj ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hat7.mapped (104 + j) (by omega))
      (fun q hq ↦ hO9 q (in_sub hq (by decide) (by decide))), hfr7, hfr4, frW_all hm31, hfr1]
  have hmr : Mapped s.data.dmem (rspOf s.data) 8 := by
    rw [he.rsp]
    exact fun j hj ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact he.mapped (104 + j) (by omega)
  have hpc13' : s13.pc = Host.addrOf (ki + 17) := by
    have h := pc_ret (d := s.data.dmem) hmr (fun _ _ ↦ rfl)
    rw [he.rsp, hret] at h
    rw [hpc13]
    have h' := congrArg Int64.ofBitVec hfr
    unfold Once.frW at h'
    exact h'.trans h
  have hsv9 : Once.OSaved s9.data.dmem (sp - 536#64) s.data := osaved_tr hsv7 hat7.mapped hO9
  -- the memory from `s` to `s13`
  have hso : SameOutside s.data.dmem s13.data.dmem
      (fun q ↦ InRange (sp - 552#64) 160 q ∨ InRange (sp - 352#64) 8 q ∨ RecW wp num q) := fun q hq ↦ by
    have hq1 : ¬ InRange (sp - 552#64) 160 q := fun h ↦ hq (.inl h)
    have hq2 : ¬ InRange (sp - 352#64) 8 q := fun h ↦ hq (.inr (.inl h))
    have hq3 : ¬ RecW wp num q := fun h ↦ hq (.inr (.inr h))
    have hfq : ¬ InRange (sp - 536#64) 112 q := fun h ↦ hq1 (stk_in hsz (a := 536) (la := 112) (b := 552)
      (lb := 160) (by decide) (by decide) (by decide) (by decide) h)
    have nO : ¬ Once.OIn (sp - 536#64) (onceAddr wp num) q := fun h ↦ by
      rcases h with h | h
      exacts [hfq h, hq3 (.inr h)]
    have nC : ¬ Once.CIn (sp - 552#64) (sp - 416#64) (sp - 408#64) (sp - 352#64)
        (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) q := fun h ↦ by
      obtain ⟨x, hx, hxq⟩ := h
      simp only [Once.cRegions, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact hq1 (stk_in hsz (a := 552) (la := 16) (b := 552) (lb := 160) (by decide) (by decide) (by decide)
          (by decide) hxq)
      · exact hq1 (stk_in hsz (a := 416) (la := 8) (b := 552) (lb := 160) (by decide) (by decide) (by decide)
          (by decide) hxq)
      · exact hq1 (stk_in hsz (a := 408) (la := 16) (b := 552) (lb := 160) (by decide) (by decide) (by decide)
          (by decide) hxq)
      · exact hq2 hxq
      · exact hq3 (.inl hxq)
    rw [hso13 q hfq, hso12' q nO, hso9 q nC, hso8 q fun h ↦ hq1 (stk_in hsz (a := 544) (la := 120) (b := 552)
      (lb := 160) (by decide) (by decide) (by decide) (by decide) h), hm7 q nO]
  have hmI13 : Mapped s13.data.dmem (sp - 424#64) 48 := fun j hj ↦ by
    have hq : InRange (sp - 424#64) 48 (sp - 424#64 + BitVec.ofNat 64 j) := LibcWitness.inRange_ofNat hj (by decide)
    rw [hso13 _ (stk_off hsz (a := 424) (la := 48) (b := 536) (lb := 112) (by decide) (by decide) (.inr (by decide))
      hq), hso12' _ (hnO 424 48 (by decide) (by decide) (.inr (by decide)) _ hq)]
    by_cases hcq : Once.CIn (sp - 552#64) (sp - 416#64) (sp - 408#64) (sp - 352#64)
        (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) (sp - 424#64 + BitVec.ofNat 64 j)
    · obtain ⟨x, hx, hxq⟩ := hcq
      obtain ⟨he', hlt⟩ := LibcWitness.eq_add_of_inRange hxq
      rw [he']
      exact hmc9 x hx _ hlt
    · rw [hso9 _ hcq, hI8 _ hq]
      exact hmI j hj
  have hmF13 : Mapped s13.data.dmem (sp - 552#64) 128 := fun j hj ↦ by
    by_cases h : j < 16
    · have hq : InRange (sp - 552#64) 16 (sp - 552#64 + BitVec.ofNat 64 j) := LibcWitness.inRange_ofNat h (by decide)
      rw [hso13 _ (stk_off hsz (a := 552) (la := 16) (b := 536) (lb := 112) (by decide) (by decide)
        (.inl (by decide)) hq), hso12' _ (hnO 552 16 (by decide) (by decide) (.inl (by decide)) _ hq)]
      exact hmc9 _ List.mem_cons_self j h
    · have h' := hmf13 (j - 16) (by omega)
      rwa [show sp - 536#64 + BitVec.ofNat 64 (j - 16) = sp - 552#64 + BitVec.ofNat 64 j by bv_omega] at h'
  refine .inr ⟨m11 + 1, m13, s13, hnc, by omega, hm13M, fun k h1 h2 ↦ hpreX k h1 (by omega), hqnc,
    bufIn_nil hb11, h0c, htc, hp13, hc13,
    fun h ↦ hd13 (hd12 (hd11 (hd10 (hd9 (hd8 (hd7 (hd6 (hd5 (hd4 (hd3 (hd2 (hd1 h)))))))))))), hpc13', by rw [hrsp13]; bv_omega,
    (hregs13 .r13 (by decide)).trans (hret12.r13.trans hsv9.r13),
    (hregs13 .r14 (by decide)).trans (hret12.r14.trans hsv9.r14),
    (hregs13 .r15 (by decide)).trans (hret12.r15.trans hsv9.r15),
    hdf13.trans (hdf12.trans (hdf9.trans (hdf8.trans (hdf7.trans (hdf4.trans (hdf3.trans (hdf2.trans hdf1))))))),
    wa_off hso13 (by decide) (fun q hq hx ↦ hoff q hq (hfO q hx)) hz12,
    wa_off hso13 (by decide) (fun q hq hx ↦ hroff q hq (hfO q hx))
      (wa_off hso12' (by decide) (fun q hq hx ↦ hrO q hq hx) (by rw [← hslot8.2]; exact hh9)),
    wa_off hso13 (by decide) (fun q hq hx ↦ stk_off hsz (a := 352) (la := 8) (b := 536) (lb := 112) (by decide)
        (by decide) (.inr (by decide)) hq hx)
      (wa_off hso12' (by decide) (fun q hq hx ↦ hnO 352 8 (by decide) (by decide) (.inr (by decide)) q hq hx) hvs9),
    hmI13, hmF13, hso⟩

end

end ProverAsm.Threads.Start
