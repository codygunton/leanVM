import ProverX64V3Clmul.Runtime.Threads.Start.Stage2

/-!
# The start's fifth stage: the thread's id (threads, a thread's start)

`adv_at85`: at the id's store (85, `StartAt.at85`, stage `4`) the thread stores the handle's id into its `ID` word
(`id85_run`) and comes to `DTORS`' load (86, `StartAt.at86`, stage `5`), or it runs at `M`. The store changes the one
word; every other fact's region is apart from it (`StartWordsApart`: `factsOff_tls` for the regions of other blocks,
`std` for the other thread-local words), so the facts are carried, of the fresh thread-locals `SPAWN_HOOKS`' words
(`HooksTls`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Runtime.LibcWitness (inRange_ofNat eq_add_of_inRange)

section
variable [Host] {L : PoolLayout} {i : Nat} {tb box tp dp p wp np : BitVec 64} {nl num : Nat}

/-- **A thread-local word of the start is off every fact's region of another block** (`StartWordsApart`: the
thread-local words' block is apart from the record's and the handle's, and off the box, the closure's data, the
workers' array, the name and the image's words). -/
theorem factsOff_tls (hw : StartWordsApart L i tb box tp dp p wp np nl num) {w : Label × Nat}
    (hw0 : w ∈ startTlsWords) : FactsOff L i box tp dp p wp np nl num (InRange (blockOf tb (addrOf w.1)) w.2) := by
  have hb := hw.blocks
  unfold startBlocks at hb
  have h0 := (List.pairwise_cons.1 hb).1
  have hm : (blockOf tb (addrOf w.1), w.2) ∈ startTlsWords.map (fun w ↦ (blockOf tb (addrOf w.1), w.2)) :=
    List.mem_map_of_mem hw0
  have hr : ∀ q, InRange (blockOf tb (addrOf w.1)) w.2 q →
      ¬ InRange box 24 q ∧ ¬ InRange dp 56 q ∧ ¬ InRange (p + BitVec.ofNat 64 poolWorkers) 16 q ∧
        ¬ InRange np (nameCopy nl) q ∧ ¬ StartImage q :=
    hw.reads _ List.mem_cons_self (blockOf tb (addrOf w.1), w.2) hm
  have h1 : ∀ r ∈ [(wp + BitVec.ofNat 64 (workerBytes * num + workerThread), 8), (onceAddr wp num, 4)], ∀ q,
      InRange (blockOf tb (addrOf w.1)) w.2 q → ¬ InRange r.1 r.2 q := fun r hr' q hq ↦
    h0 _ List.mem_cons_self _ hm r hr' q hq
  have h4 : ∀ q, InRange (blockOf tb (addrOf w.1)) w.2 q → ¬ InRange tp 40 q := fun q hq ↦
    h0 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) _ hm
      (tp, 40) List.mem_cons_self q hq
  exact
    { dp := fun q hq hx ↦ (hr q hx).2.1 hq
      workers := fun q hq hx ↦ (hr q hx).2.2.1 hq
      handle := fun q hq hx ↦ h1 (wp + BitVec.ofNat 64 (workerBytes * num + workerThread), 8) List.mem_cons_self q
        hx hq
      once := fun q hq hx ↦ h1 (onceAddr wp num, 4) (List.mem_cons_of_mem _ List.mem_cons_self) q hx hq
      words := fun q hq hx ↦ h4 q hx (in_sub (o := 16) hq (by decide) (by decide))
      name := fun q hq hx ↦ (hr q hx).2.2.2.1 hq
      image := fun q hq hx ↦ (hr q hx).2.2.2.2 hq }

/-- **A thread-local word of the start is off the box** (`StartWordsApart.reads`). -/
theorem tls_box (hw : StartWordsApart L i tb box tp dp p wp np nl num) {w : Label × Nat}
    (hw0 : w ∈ startTlsWords) : ∀ q, InRange box 24 q → ¬ InRange (blockOf tb (addrOf w.1)) w.2 q :=
  fun q hq hx ↦ (hw.reads _ List.mem_cons_self (blockOf tb (addrOf w.1), w.2) (List.mem_map_of_mem hw0) q hx).1 hq

/-- **`ID`'s word is off every other thread-local word** (`StartWordsApart.std`). -/
theorem id_apart (hw : StartWordsApart L i tb box tp dp p wp np nl num) {w : Label × Nat} (hw0 : w ∈ startTlsWords)
    (hne : (startIdDtpoffLabel, 8) ≠ w) :
    ∀ q, InRange (blockOf tb (addrOf w.1)) w.2 q → ¬ InRange (blockOf tb (addrOf startIdDtpoffLabel)) 8 q :=
  fun q hq hid ↦ hw.std (startIdDtpoffLabel, 8) (List.mem_cons_of_mem _ List.mem_cons_self) w hw0 hne q hid hq

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

/-- **Stage `4` advances**: the id's store (85), to `DTORS`' load (86, stage `5`), or the start runs at `M`; its steps,
off the library's places, keep `StageLib`. -/
theorem adv_at85 (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : TextOk lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat} {M : Nat}
    {K : G → Nat → Prop} {B : G → BitVec 64 → Nat → Prop}
    (hy : StartHyp Call Lg R tp (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWrO L i tb box tp wp num q → ¬ F q) (htls : StartTlsIn L i tb)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num) (hca : StartCountApart L i box tp dp p wp np nl num)
    (hwa : StartWordsApart L i tb box tp dp p wp np nl num)
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M) (hI : InvOk lib sp Inv)
    (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q) (hIB : ∀ s, Inv s → BoxLive sp s)
    (hdo : DtorsOthers r i F K n M) (hbo : BoxOthers r i F sp box B n M) :
    AdvanceL r i n tb F (StartRd L i box tp dp p wp np nl num) (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o
      K B M 4 := by
  intro s m hmM hp hs hL0
  cases hs with
  | @at85 _ _ k hpl common pc rsp rbp rbx r14 r15 rax df boxW tls record count =>
  have hi0 : (startIdDtpoffLabel, 8) ∈ startTlsWords := List.mem_cons_of_mem _ List.mem_cons_self
  have hh0 : (spawnHooksDtpoffLabel, 9) ∈ startTlsWords :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hb85 := ThreadStart.id85_run hpl pc (by rw [rax]; exact (common.tlsMap _ hi0).1)
    (by rw [rax]; exact (common.tlsMap _ hi0).2)
  rw [rax] at hb85
  rcases word_upto_st hsys hsp hlib hy hG.prog hcnt hown hFW hca (fun q h ↦ (ko_tls (htls _ hi0 q h)).1)
      (fun q h ↦ (StartWrO.tls htls hi0 h)) (hwa.tls_dtors _ hi0) (fun _ h ↦ h.code)
      (fun s h ↦ ⟨hI.code s h, h.not_lib hlib⟩) hb85 hp hmM count with
    hrun | ⟨m1, s1, hm1, hm1M, ⟨hpc1, hw1, hregs1, hdf1, hso1⟩, hp1, hc1, -, hst1, hd1⟩
  · exact .inl hrun
  refine .inr (.inr ⟨5, s1, m1, by decide, hm1, hm1M, hp1, ?_,
    StageLib.pure hsys hsp hIB hdo hbo (by decide) hp.1.1.1 hm1 hm1M hp1.1.1.2.1 hst1 hd1 hL0⟩)
  have hX := factsOff_tls hwa hi0
  have hoff : ∀ q, KO L i box tp dp p wp np nl num q →
      ¬ InRange (blockOf tb (addrOf startIdDtpoffLabel)) 8 q → s1.data.dmem.get? q = s.data.dmem.get? q :=
    fun q _ hx ↦ hso1 q hx
  have hxT : ∀ q, InRange (blockOf tb (addrOf startIdDtpoffLabel)) 8 q → KO L i box tp dp p wp np nl num q :=
    fun q h ↦ ko_tls (htls _ hi0 q h)
  have htm : ∀ w ∈ startTlsWords, Mapped s1.data.dmem (blockOf tb (addrOf w.1)) w.2 := fun w hw ↦ by
    by_cases hwe : (startIdDtpoffLabel, 8) = w
    · subst hwe; exact hw1.1
    · exact mp_tr (common.tlsMap w hw).1 (by have := (common.tlsMap w hw).2; unfold NoWrap at this; omega)
        fun q hq ↦ hso1 q (id_apart hwa hw hwe q hq)
  have hmap : Mapped s1.data.dmem (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8) := fun j hj ↦ by
    have hnw := common.stack.noWrap
    unfold NoWrap at hnw
    have hq := inRange_ofNat (a := sp - BitVec.ofNat 64 (startDepth rt)) hj (by omega)
    rw [hso1 _ fun hx ↦ hap _ (hxT _ hx).2 hq]
    exact common.stack.mapped j hj
  have hcnt1 : Mapped s1.data.dmem tp 8 := fun j hj ↦ by
    have hq := inRange_ofNat (a := tp) hj (by decide)
    rw [hso1 _ fun hx ↦ hca _ hq (hxT _ hx).1]
    exact common.handle.cnt j hj
  have hne9 : (startIdDtpoffLabel, 8) ≠ (spawnHooksDtpoffLabel, 9) := fun h ↦
    absurd (congrArg Prod.snd h) (by decide)
  have hooks : HooksTls s1.data.dmem tb :=
    ⟨wa_tr tls.2.2.1 (by decide) fun q hq ↦
      hso1 q (id_apart hwa hh0 hne9 q (in_wide hq (by decide))),
    wa_tr tls.2.2.2 (by decide) fun q hq ↦
      hso1 q (id_apart hwa hh0 hne9 q (in_sub (o := 8) hq (by decide) (by decide)))⟩
  have hD1 : Mapped s1.data.dmem (addrOf dtorsKeyLabel) 8 := mp_tr common.dtors (by decide) fun q hq ↦
    hso1 q fun hx ↦ (dtors_apart hwa).1 _ hi0 q hx hq
  exact StartAt.at86 hpl (common_trX hX hoff common htm hmap hcnt1 hD1) hpc1
    (by show reg s1.data .rsp = _; rw [hregs1]; exact rsp) (by rw [hregs1]; exact rbp)
    (by rw [hregs1]; exact rbx) (by rw [hregs1]; exact r14) (by rw [hregs1]; exact r15) (hdf1.trans df)
    (box_trX hX hoff (tls_box hwa hi0) boxW) hooks (record_trX hX hoff record) hc1

end

end ProverAsm.Threads.Start
