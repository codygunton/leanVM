import ProverX64V3Clmul.Runtime.Threads.Start.StageKit

/-!
# The start's third stage: the call of `__tls_get_addr` (threads, a thread's start)

`adv_at14`: from the call at 14 (`StartAt.at14`, stage `2`), the TLS call returns to 15 (`StartAt.at15`, stage `3`,
RAX the thread's block), or the start runs at `M`. The call is the one step of the start not proved here: it waits
for `TlsCalls` to be keyed at glibc's `__tls_get_addr` (the program's stub `__tls_get_addr@PLT` a program instruction
after lane B's `PltJmp`). So `adv_at14` takes the call's run as its premise `htls`, in the form its contract will give
(`TlsCallRun`): a run of the start's steps from the site to the return at 15, writing the call's scratch stack and the
thread's `errno` word only (outside the library's bytes), the callee-saved registers and RSP kept, DF clear, RAX the
block plus the `tls_index`'s offset, the thread's stack and the count kept mapped, and every kept byte outside the
call's stack and the `errno` word unchanged.

The `errno` word is none of the stage's facts' regions (`factsOff_errno`, from `StartWordsApart`) and none of the
count's bytes, so the facts and the count are carried (`FactsOff`, `common_trX`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Runtime.LibcWitness (inRange_ofNat eq_add_of_inRange)

section
variable [Host] {L : PoolLayout} {i : Nat} {tb box tp dp p wp np : BitVec 64} {nl num : Nat}

/-- `startBlocks`' pairs that the `errno` word's block is in: the thread-local words' block before it, the record's
before it, the handle's `ArcInner` after it. -/
theorem errno_pairs (hw : StartWordsApart L i tb box tp dp p wp np nl num) :
    (∀ w ∈ startTlsWords, ∀ q, InRange (blockOf tb (addrOf w.1)) w.2 q → ¬ InRange ((L.tls i).1 + L.errnoOff) 4 q) ∧
    (∀ r ∈ [(wp + BitVec.ofNat 64 (workerBytes * num + workerThread), 8), (onceAddr wp num, 4)], ∀ q,
      InRange r.1 r.2 q → ¬ InRange ((L.tls i).1 + L.errnoOff) 4 q) ∧
    (∀ q, InRange ((L.tls i).1 + L.errnoOff) 4 q → ¬ InRange tp 40 q) := by
  have hb := hw.blocks
  unfold startBlocks at hb
  have h0 := (List.pairwise_cons.1 hb).1
  have hb1 := (List.pairwise_cons.1 hb).2
  have h1 := (List.pairwise_cons.1 hb1).1
  have hb3 := (List.pairwise_cons.1 (List.pairwise_cons.1 (List.pairwise_cons.1 hb1).2).2).1
  have m3 : [((L.tls i).1 + L.errnoOff, 4)] ∈ [[(wp + BitVec.ofNat 64 (workerBytes * num + workerThread), 8),
      (onceAddr wp num, 4)], [(addrOf dtorsKeyLabel, 8)], [((L.tls i).1 + L.errnoOff, 4)], [(tp, 40)]] :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨fun w hw' q hq ↦ h0 _ m3 _ (List.mem_map_of_mem hw') _ List.mem_cons_self q hq,
    fun r hr q hq ↦ h1 _ (List.mem_cons_of_mem _ List.mem_cons_self) _ hr _ List.mem_cons_self q hq,
    fun q hq ↦ hb3 _ List.mem_cons_self _ List.mem_cons_self _ List.mem_cons_self q hq⟩

/-- **The thread's `errno` word is off the box** (`StartWordsApart.reads`). -/
theorem errno_box (hw : StartWordsApart L i tb box tp dp p wp np nl num) :
    ∀ q, InRange box 24 q → ¬ InRange ((L.tls i).1 + L.errnoOff) 4 q := fun q hq he ↦
  (hw.reads [((L.tls i).1 + L.errnoOff, 4)]
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    ((L.tls i).1 + L.errnoOff, 4) List.mem_cons_self q he).1 hq

/-- **The thread's `errno` word is off every fact's region** (`StartWordsApart`: its block is apart from the
thread-local words', the record's and the handle's, and off the box, the closure's data, the workers' array, the name
and the image's words). -/
theorem factsOff_errno (hw : StartWordsApart L i tb box tp dp p wp np nl num) :
    FactsOff L i box tp dp p wp np nl num (InRange ((L.tls i).1 + L.errnoOff) 4) := by
  obtain ⟨-, hrec, htp⟩ := errno_pairs hw
  have hm : [((L.tls i).1 + L.errnoOff, 4)] ∈ startBlocks L i tb tp wp num :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hr : ∀ q, InRange ((L.tls i).1 + L.errnoOff) 4 q →
      ¬ InRange box 24 q ∧ ¬ InRange dp 56 q ∧ ¬ InRange (p + BitVec.ofNat 64 poolWorkers) 16 q ∧
        ¬ InRange np (nameCopy nl) q ∧ ¬ StartImage q :=
    hw.reads [((L.tls i).1 + L.errnoOff, 4)] hm ((L.tls i).1 + L.errnoOff, 4) List.mem_cons_self
  exact
    { dp := fun q hq he ↦ (hr q he).2.1 hq
      workers := fun q hq he ↦ (hr q he).2.2.1 hq
      handle := hrec (wp + BitVec.ofNat 64 (workerBytes * num + workerThread), 8) List.mem_cons_self
      once := hrec (onceAddr wp num, 4) (List.mem_cons_of_mem _ List.mem_cons_self)
      words := fun q hq he ↦ htp q he (in_sub (o := 16) hq (by decide) (by decide))
      name := fun q hq he ↦ (hr q he).2.2.2.1 hq
      image := fun q hq he ↦ (hr q he).2.2.2.2 hq }

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

variable (lib Call Spawn) in
/-- **The TLS call at 14 from the site `u`, as `TlsCalls` at glibc's `__tls_get_addr` will give it** (`thread_start`
placed at `k`, the `errno` word `off` from the block `tb`): the call instruction, the stub's jump and the library's
step, as a run of the start's steps from places of the start, at states of the guard `Inv`; they read within
`StartRd`, write (of what the others may read) the thread's stack, the box or its `errno` word (`StartNoRead`'s
bytes), and keep every byte outside the
call's stack and the `errno` word (`F₂`) but the library's. At the return (15): RSP as at the site, the callee-saved
registers kept, DF clear, RAX the block plus the `tls_index`'s offset (the word at RDI plus 8 at the site), the
thread's stack, the count and `DTORS` still mapped, and every kept byte outside the call's stack and the `errno` word as at
the site. The premise of `adv_at14`, until `PltJmp` lands. -/
def TlsCallRun (tb : BitVec 64) (F : BitVec 64 → Prop) (R : DataMem → DataMem → Prop) (Lg : G → Prop)
    (Inv : MachineState → Prop)
    (L : PoolLayout) (i : Nat) (rt : Runtime) (box tp dp p wp np : BitVec 64) (nl num : Nat) (off : BitVec 64)
    (k : Nat) (u : MachineState) : Prop :=
  Eventually (StepP lib Call Spawn tb (fun q ↦ F q ∨ (¬ callStk u.data rt.budget q ∧ ¬ InRange (tb + off) 4 q))
      (fun q ↦ StkOf L i q ∨ InRange box 24 q ∨ InRange (tb + off) 4 q) (StartRd L i box tp dp p wp np nl num) R Lg
      (StartPlace lib) Inv)
    (fun st ↦ st.pc = Host.addrOf (k + 15) ∧ rspOf st.data = rspOf u.data ∧
      (∀ r, calleeSaved r = true → reg st.data r = reg u.data r) ∧ st.data.df = false ∧
      reg st.data .rax = tb + BitVec.ofNat 64 (wordOf u.data.dmem (reg u.data .rdi + 8#64) 8) ∧
      (∀ q, StkOf L i q ∨ InRange tp 8 q ∨ InRange (addrOf dtorsKeyLabel) 8 q → (u.data.dmem.get? q).isSome →
        (st.data.dmem.get? q).isSome) ∧
      ∀ q, StartKeptB L i box tp dp p wp np nl num q → ¬ callStk u.data rt.budget q → ¬ InRange (tb + off) 4 q →
        st.data.dmem.get? q = u.data.dmem.get? q) u

omit [Host] in
/-- The call's stack at the site (RSP `sp - 72`) lies in the start's stack region. -/
theorem callStk_reg {rt : Runtime} {sp : BitVec 64} {d : DataMem} (hs : StartStack d rt sp) {u : MachineData}
    (hrsp : rspOf u = sp - 80#64 + 8#64) {q : BitVec 64} (h : callStk u rt.budget q) : StackReg rt sp q := by
  have hnw := hs.noWrap
  unfold NoWrap at hnw
  unfold callStk at h
  unfold StackReg InRange startDepth startFrames at *
  rw [hrsp] at h
  bv_omega

/-- **Stage `2` advances, given the TLS call** (`htls`, `TlsCallRun` at every site): from the call at 14 to its
return at 15 (stage `3`), or the start runs at `M`. -/
theorem adv_at14 (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat} {M : Nat}
    (hy : StartHyp Call Lg R tp (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hstk : StartStackIn L i rt sp) (htls : StartTlsIn L i tb)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hwa : StartWordsApart L i tb box tp dp p wp np nl num) (htbL : tb = (L.tls i).1)
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M) (hcnt : CountOn r i F tp o n M)
    (hnr : StartNoRead r i F L box n M)
    (hown : ∀ k q, InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    (hcall : ∀ k u, Placed ProverX64V3Clmul.Runtime.ThreadStart.code k → ThreadStart.TAt k (sp - 80#64) 14 u →
      reg u.data .rdi = addrOf currentTlsIndexLabel → u.data.df = false →
      StartCommon rt sp tb tp p wp np nl u.data.dmem →
      TlsCallRun lib Call Spawn tb F R Lg Inv L i rt box tp dp p wp np nl num L.errnoOff k u) :
    Advance r i n tb F (StartRd L i box tp dp p wp np nl num) (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o
      M 2 := by
  subst htbL
  intro s m hmM hp hs
  cases hs with
  | @at14 _ _ k hpl common pc rsp rbp rbx r15 rdi df boxW tls record count =>
  obtain ⟨-, hmf, -⟩ := tFrame common.stack
  have hu : ThreadStart.TAt k (sp - 80#64) 14 s := ⟨pc, rsp, rbp, hmf⟩
  rcases spos_keep hsys hsp r i n hy.trans hG
      (F₂ := fun q ↦ F q ∨ (¬ callStk s.data rt.budget q ∧ ¬ InRange ((L.tls i).1 + L.errnoOff) 4 q))
      (fun _ h ↦ .inl h) hy.keep (fun g hg q hq ↦ hy.not_own hg hq) (hcall k s hpl hu rdi df common) hp hmM
      (hnr.mono hp.1.1.1 (Nat.le_refl _)) with
    hrun | ⟨m1, s1, hm1, hm1M, ⟨hpc1, hrsp1, hsv1, hdf1, hrax1, hmap1, hkept1⟩, hp1, hq1, -⟩
  · exact .inl hrun
  refine .inr (.inr ⟨3, s1, m1, by decide, hm1, hm1M, hp1, ?_⟩)
  -- the count: its bytes are neither the call's stack nor the `errno` word
  have htpF : ∀ q, InRange tp 8 q →
      ¬ callStk s.data rt.budget q ∧ ¬ InRange ((L.tls i).1 + L.errnoOff) 4 q := fun q hq ↦
    ⟨fun hc ↦ hap q (off_tp (in_wide hq (by decide))) (callStk_reg common.stack rsp hc),
      fun he ↦ (errno_pairs hwa).2.2 q he (in_wide hq (by decide))⟩
  have hc1 : WordAt ((r.s m1).view (arch lib Call Spawn) i) tp 8 (2 + o m1) := by
    have h := count_keep r i n hcnt (F₂ := fun q ↦ F q ∨ (¬ callStk s.data rt.budget q ∧
      ¬ InRange ((L.tls i).1 + L.errnoOff) 4 q)) (fun q hq ↦ .inr (htpF q hq)) hown hp.1.1.1 2 count (m1 - m)
      (by omega)
    rw [show m + (m1 - m) = m1 by omega] at h
    exact h hp1.1.1.2.1 hq1
  -- the facts: the kept bytes off the stack and off the `errno` word are as at the site
  have hoff : ∀ q, KO L i box tp dp p wp np nl num q → ¬ InRange ((L.tls i).1 + L.errnoOff) 4 q →
      s1.data.dmem.get? q = s.data.dmem.get? q := fun q hq he ↦
    hkept1 q hq.1 (fun hc ↦ hap q hq.2 (callStk_reg common.stack rsp hc)) he
  have hnw := common.stack.noWrap
  unfold NoWrap at hnw
  have hmap3 : Mapped s1.data.dmem (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8) := fun j hj ↦
    hmap1 _ (.inl (hstk _ (inRange_ofNat hj (by omega)))) (common.stack.mapped j hj)
  have hcnt3 : Mapped s1.data.dmem tp 8 := fun j hj ↦
    hmap1 _ (.inr (.inl (inRange_ofNat hj (by decide)))) (common.handle.cnt j hj)
  have hD3 : Mapped s1.data.dmem (addrOf dtorsKeyLabel) 8 := fun j hj ↦
    hmap1 _ (.inr (.inr (inRange_ofNat hj (by decide)))) (common.dtors j hj)
  have hX := factsOff_errno hwa
  have hrax : reg s1.data .rax = (L.tls i).1 := by
    rw [hrax1, rdi]
    have hw := common.image.2.2.2 currentTlsIndexLabel (by simp [threadTlsIndexes])
    rw [hw.2]
    simp
  have hXt := (errno_pairs hwa).1
  have htm : ∀ w ∈ startTlsWords, Mapped s1.data.dmem (blockOf (L.tls i).1 (addrOf w.1)) w.2 := fun w hw ↦
    mp_tr (common.tlsMap w hw).1 (by have := (common.tlsMap w hw).2; unfold NoWrap at this; omega)
      fun q hq ↦ hoff q (ko_tls (htls w hw q hq)) (hXt w hw q hq)
  exact StartAt.at15 hpl (common_trX hX hoff common htm hmap3 hcnt3 hD3) hpc1 (hrsp1.trans rsp)
    ((hsv1 .rbp rfl).trans rbp) ((hsv1 .rbx rfl).trans rbx) ((hsv1 .r15 rfl).trans r15) hrax hdf1
    (box_trX hX hoff (errno_box hwa) boxW) (fresh_trX hoff htls hXt tls) (record_trX hX hoff record) hc1

end

end ProverAsm.Threads.Start
