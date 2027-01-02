import ProverX64V3Clmul.Runtime.Threads.Start.Stage12
import ProverX64V3Clmul.Runtime.Threads.Start.Switch

/-!
# The start's sixteenth stage: the box's `free` (threads, a thread's start)

`adv_atFree`: at `free`'s entry (`StartAt.atFree`, stage `15`), RDI the box, the thread frees the box. This is the
switch of `Start/Switch.lean` (`free_upto`): it waits within `boxRel box R`, the box a live block of 24 bytes of the
library's states there (`StageLib` at its entry, the others keeping it, `BoxOthers`: what `free`'s contract asks);
`free`'s step (`stepAt_free`, `AllocCalls`) is within `boxRel` from those states, and its end, back at 67, is within
`R` (`StartAt.at67`, stage `16`).

After it the box's bytes are the library's, so no fact of the start names them: of the box's facts the closure's
data is carried (`StartClosure`), and every other fact's region is off the box (`factsOff_box`, from `StartBoxApart`
and `StartWordsApart`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Runtime.LibcWitness (inRange_ofNat eq_add_of_inRange)

section
variable [Host] {L : PoolLayout} {i : Nat} {tb box tp dp p wp np : BitVec 64} {nl num : Nat}

/-- **The box is off every fact's region** (`StartBoxApart`: the closure's data, the workers' array, the name and the
image's words; `StartWordsApart.reads`: the record's words and the handle's). -/
theorem factsOff_box (hb : StartBoxApart box dp p np nl) (hw : StartWordsApart L i tb box tp dp p wp np nl num) :
    FactsOff L i box tp dp p wp np nl num (InRange box 24) := by
  have hrec : [(wp + BitVec.ofNat 64 (workerBytes * num + workerThread), 8), (onceAddr wp num, 4)] ∈
      startBlocks L i tb tp wp num := List.mem_cons_of_mem _ List.mem_cons_self
  have htp : [(tp, 40)] ∈ startBlocks L i tb tp wp num :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  exact
    { dp := fun q hq hx ↦ (hb q hx).1 hq
      workers := fun q hq hx ↦ (hb q hx).2.1 hq
      handle := fun q hq ↦ (hw.reads _ hrec _ List.mem_cons_self q hq).1
      once := fun q hq ↦ (hw.reads _ hrec _ (List.mem_cons_of_mem _ List.mem_cons_self) q hq).1
      words := fun q hq ↦
        (hw.reads _ htp _ List.mem_cons_self q (in_sub (o := 16) (N := 40) hq (by decide) (by decide))).1
      name := fun q hq hx ↦ (hb q hx).2.2.1 hq
      image := fun q hq hx ↦ (hb q hx).2.2.2 hq }

/-- The handle's `ArcInner` is off the box (`StartWordsApart.reads`). -/
theorem arc_box (hw : StartWordsApart L i tb box tp dp p wp np nl num) : ∀ q, InRange tp 40 q → ¬ InRange box 24 q :=
  fun q hq ↦ (hw.reads [(tp, 40)]
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    _ List.mem_cons_self q hq).1

/-- std's `DTORS` key is off the box (`StartWordsApart.reads`). -/
theorem dtors_box (hw : StartWordsApart L i tb box tp dp p wp np nl num) :
    ∀ q, InRange (addrOf dtorsKeyLabel) 8 q → ¬ InRange box 24 q :=
  fun q hq ↦ (hw.reads [(addrOf dtorsKeyLabel, 8)] (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    _ List.mem_cons_self q hq).1

omit [Host] in
/-- The call's stack at `free`'s entry (RSP `sp - 80`) lies in the start's stack region. -/
theorem freeStk_reg {rt : Runtime} {sp : BitVec 64} {d : DataMem} (hs : StartStack d rt sp) {m : MachineData}
    (hrsp : rspOf m = sp - 80#64) {q : BitVec 64} (h : scratchRet m rt.budget q) : StackReg rt sp q := by
  have hnw := hs.noWrap
  unfold NoWrap at hnw
  unfold scratchRet at h
  rw [hrsp] at h
  unfold StackReg InRange startDepth startFrames at *
  bv_omega

omit [Host] in
/-- **RSP at `free`'s entry** (`sp - 80`): the call's stack budget below it, 8 modulo 16, its return address in the
start's stack region, and in the 160 bytes below `sp` (`BoxLive`). -/
theorem free_rsp {rt : Runtime} {sp : BitVec 64} {d : DataMem} (hs : StartStack d rt sp) {m : MachineData}
    (hrsp : rspOf m = sp - 80#64) :
    rt.budget ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧ (rspOf m).toNat % 16 = 8 ∧
      (∀ x < 8, StackReg rt sp (rspOf m + BitVec.ofNat 64 x)) ∧ InRange (sp - 160#64) 160 (rspOf m) := by
  have hnw := hs.noWrap
  have hal := hs.align
  unfold NoWrap startDepth startFrames at hnw
  rw [hrsp]
  refine ⟨by bv_omega, by bv_omega, by bv_omega, fun x hx ↦ ?_, ?_⟩
  · unfold StackReg InRange startDepth startFrames
    bv_omega
  · unfold InRange
    bv_omega

omit [Host] in
/-- The stack below RSP is the stack below RSP and the return address. -/
theorem scratch_ret {m : MachineData} {S : Nat} {q : BitVec 64} (h : scratch m S q) : scratchRet m S q := by
  unfold scratch at h
  unfold scratchRet InRange at *
  omega

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

/-- `free`'s entry is none of the allocations' (`StartApart`). -/
theorem StartLibs.free_alloc {rt : Runtime} {off : BitVec 64} {B : G → BitVec 64 → Nat → Prop}
    {K : G → Nat → Prop} (h : StartLibs lib Call Spawn rt off B K Lg) :
    ¬ AllocPc glibcAlloc (Kraken.label! glibcAlloc.free) := by
  have hnd := h.startApart.1
  rintro (e | e | e | e) <;> simp [startHeapAddrs, e] at hnd

/-- **Stage `15` advances**: `free`'s step from its entry, the box the live block at RDI, back to 67 (stage `16`),
or the start runs at `M`. Its rely switches there: stage `15`'s is `boxRel box R`, stage `16`'s `R`. -/
theorem adv_atFree (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : TextOk lib) (hR : RegTail lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat} {M : Nat}
    {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop}
    (hL : StartLibs lib Call Spawn rt L.errnoOff B K Lg)
    (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWrO L i tb box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp) (htls : StartTlsIn L i tb)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num) (hba : StartBoxApart box dp p np nl)
    (hwa : StartWordsApart L i tb box tp dp p wp np nl num) (htbL : tb = (L.tb i))
    (hk : Lift.KeepOn r i F R n n M) (hg : ∀ k, k ≤ M → Lg (r.s k).lib) (hbo : BoxOn r i F sp box n M)
    (hbx : BoxOthers r i F sp box B n M) (hcnt : CountOn r i F tp o n M) (hnr : StartNoRead r i F L box n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    (hstko : ∀ g q, StkOf L i q → ¬ Call.own g q)
    {Rs : Nat → DataMem → DataMem → Prop} (hR15 : Rs 15 = boxRel box R) (hR16 : Rs 16 = R) :
    AdvanceL r i n tb F (StartRd L i box tp dp p wp np nl num) Rs rt sp box tp dp p wp np x0 num nl o K B M 15 := by
  subst htbL
  intro s m hmM hp hs hL0
  rw [hR15] at hp
  cases hs with
  | @atFree _ _ k hpl common pc ret rsp rbp rbx rdi r12 r14 r15 df boxW hooks current record count dtors =>
  have hA := hL.alloc
  have hnw := common.stack.noWrap
  unfold NoWrap at hnw
  have hB : rt.budget + 8 ≤ 2 ^ 64 := by unfold startDepth startFrames at hnw; omega
  have hl : lib s.pc := pc ▸ hL.freeLib
  obtain ⟨hbud, hrnw, hal, hretR, hrlive⟩ := free_rsp common.stack rsp
  -- the box, a live block of a library state in order, is none of its bytes
  have hbown : ∀ g, Lg g → B g box 24 → ∀ q, InRange box 24 q → ¬ Call.own g q := fun g hg hb q hq ↦ by
    obtain ⟨he, hlt⟩ := eq_add_of_inRange hq
    rw [he]; exact (hA.2.1 g (hL.ok g hg)).1 box 24 hb _ hlt
  have hyB : StartHyp Call (fun g ↦ Lg g ∧ B g box 24) (boxRel box R) tp (StartKeptB L i box tp dp p wp np nl num)
      (StartWr L i box tp wp num) := hy.box.mono_lg fun g hg ↦ ⟨hg.1, hbown g hg.1 hg.2⟩
  -- the call's stack is in the start's stack region, which is mapped, kept and apart from the box
  have hreg : ∀ q, scratchRet s.data rt.budget q → StackReg rt sp q := fun q h ↦ freeStk_reg common.stack rsp h
  have hregB : ∀ q, StackReg rt sp q → ¬ InRange box 24 q := fun q hq hb ↦ hap q (.inr (.inr (.inl hb))) hq
  have hsm : ∀ q, StackReg rt sp q → (s.data.dmem.get? q).isSome := fun q hq ↦ by
    obtain ⟨he, hlt⟩ := eq_add_of_inRange hq
    rw [he]; exact common.stack.mapped _ hlt
  have hdm : ∀ d, boxRel box R s.data.dmem d → ∀ q, StackReg rt sp q → d.get? q = s.data.dmem.get? q :=
    fun d hd q hq ↦ hyB.keep _ _ hd q (.inl (hstk q hq))
  -- `free`'s block is the box, of 24 bytes (`AllocCalls`: a block's size is told by its address)
  have hblkB : ∀ g, Lg g ∧ B g box 24 → ∀ (m' : MachineData), reg m' .rdi = box → ∀ q, oldBlk B g m' q →
      InRange box 24 q := fun g hg m' hr q ⟨n', hb, hq⟩ ↦ by
    rw [hr] at hb hq; rwa [hA.1 g box n' 24 hb hg.2] at hq
  have hwrB : ∀ g, Lg g ∧ B g box 24 → ∀ (m' : MachineData), reg m' .rdi = box → ∀ q,
      libWr rt (heapW glibcAlloc B g ((L.tb i) + L.errnoOff) s.pc) m' q → scratch m' rt.budget q ∨ InRange box 24 q :=
    fun g hg m' hr q hq ↦ by
      rcases hq with h | ⟨-, h⟩ | ⟨e, -⟩ | ⟨e, -⟩
      · exact .inl h
      · exact .inr (hblkB g hg m' hr q h)
      · exact absurd (.inr (.inr (.inr (pc.symm.trans e)))) hL.free_alloc
      · exact absurd (pc ▸ e) hL.free_alloc
  -- `free`'s step, within `boxRel`, back to 67
  have hS : Lift.StepAt lib Call Spawn (L.tb i)
      (fun q ↦ F q ∨ (¬ scratchRet s.data rt.budget q ∧ ¬ InRange box 24 q)) (boxRel box R)
      (fun g ↦ Lg g ∧ B g box 24) s (fun st' ↦ st'.pc = Host.addrOf (k + 67) ∧ rspOf st'.data = sp - 80#64 + 8#64 ∧
        (∀ g, calleeSaved g = true → reg st'.data g = reg s.data g) ∧ st'.data.df = false ∧
        (∀ q, StackReg rt sp q → ¬ scratchRet s.data rt.budget q → st'.data.dmem.get? q = s.data.dmem.get? q) ∧
        ∀ q, StackReg rt sp q → (st'.data.dmem.get? q).isSome) := by
    refine stepAt_free (Wr := fun q ↦ scratchRet s.data rt.budget q ∨ InRange box 24 q) (wl := allAddrs) hA hl
      (pc ▸ hL.free_ne_sys) pc (fun g d g' st' o _ _ hS' ↦ (hL.spawnOff _ _ _ _ _ _ hS').2.2 pc)
      (fun g d hg hd ↦ ?_) (fun g hg q hq ↦ ?_) (fun q _ ↦ Site.mem_allAddrs q) (fun q hq hw ↦ ?_)
      (fun g hg q hq ↦ ?_) (fun g d g' st' hg hd hr ↦ ?_) hyB.refl hyB.lib
    · -- the contract's premises: the stack, and the box the live block at RDI
      have hrdi : reg (view s d).data .rdi = box := rdi
      refine ⟨hL.ok g hg.1, ⟨?_, ?_, fun x hx ↦ ?_⟩, df, ?_, fun q hq ↦ ?_, .inr ⟨24, by rw [hrdi]; exact hg.2, ?_, ?_, ?_⟩⟩
      · exact hbud
      · exact hrnw
      · have hq := hreg _ (inRange_ofNat (a := rspOf s.data - BitVec.ofNat 64 rt.budget) hx (by omega))
        show (d.get? (rspOf s.data - BitVec.ofNat 64 rt.budget + BitVec.ofNat 64 x)).isSome
        rw [hdm d hd _ hq]; exact hsm _ hq
      · exact hal
      · rcases hq with h | h | h
        · exact hstko g q (hstk q (hreg q h))
        · exact hbown g hg.1 hg.2 q (hblkB g hg _ hrdi q h)
        · exact hbown g hg.1 hg.2 q (hblkB g hg _ hrdi q h)
      · rw [hrdi]
        intro j hj
        show (d.get? (box + BitVec.ofNat 64 j)).isSome
        rw [hd.2 _ (inRange_ofNat hj (by decide))]; exact boxW.mapped j hj
      · rw [hrdi]; exact boxW.noWrap
      · rw [hrdi]
        exact fun j hj ↦ ⟨fun hsc ↦ hregB _ (hreg _ hsc) (inRange_ofNat hj (by decide)),
          hbown g hg.1 hg.2 _ (inRange_ofNat hj (by decide))⟩
    · -- its writes: the stack below the return address and the box
      exact (hwrB g hg s.data rdi q hq).imp_left scratch_ret
    · rcases hq with hF | ⟨h1, h2⟩
      · rcases hw with h | h
        · exact hFW q (.inl (hstk q (hreg q h))) hF
        · exact hFW q (.inr (.inr (.inl h))) hF
      · exact hw.elim h1 h2
    · exact hq.elim (fun h ↦ hstko g q (hstk q (hreg q h))) (hbown g hg.1 hg.2 q)
    · -- its return, to 67
      obtain ⟨hpc', hrsp', hso, ⟨hsv, hko⟩, -, hdf, -⟩ := hr
      have hret : retOf (view s d).data = retOf s.data :=
        ProverX64V3Clmul.Runtime.retOf_congr rfl fun x hx ↦ hdm d hd _ (hretR x hx)
      refine ⟨hpc'.trans (hret.trans ret), hrsp'.trans (congrArg (· + 8#64) rsp), fun g' hg' ↦ hsv g' hg', hdf,
        fun q hq hnsc ↦ (hso q ?_).trans (hdm d hd q hq), fun q hq ↦ hko q ?_ (by
          show (d.get? q).isSome
          rw [hdm d hd q hq]; exact hsm q hq)⟩
      · rintro ((hsc | hob) | ho | ho)
        · exact hnsc (scratch_ret hsc)
        · exact hregB q hq (hblkB g hg _ rdi q hob)
        · exact hstko g q (hstk q hq) ho
        · exact hstko g' q (hstk q hq) ho
      · exact fun h ↦ h.elim (hstko g' q (hstk q hq)) id
  -- it reads the stack and the box, kept within `boxRel`, and writes them
  have hAt : Lift.AtomAt lib Call (L.tb i) (callW L i box) (StartRd L i box tp dp p wp np nl num) (boxRel box R)
      (fun g ↦ Lg g ∧ B g box 24) s :=
    Lift.AtomAt.mono (fun _ h ↦ h) (fun _ h ↦ .inl h) (atomAt_kept hyB hl
      (fun g d hg _ q hq ↦ (free_rd hA (s := view s d) pc q hq).elim (fun h ↦ .inl (hstk q (hreg q h)))
        fun h ↦ .inr (.inr (.inl (hblkB g hg _ rdi q h))))
      fun g d hg _ q hq _ ↦ by
        rw [(hA.2.2 _ g (view s d) (.inr pc)).2.1] at hq
        exact (hwrB g hg (view s d).data rdi q hq).elim (fun h ↦ .inl (hstk q (hreg q (scratch_ret h))))
          fun h ↦ .inr (.inl h))
  have hlive : BoxLive sp s := .inr (.inr (.inr ⟨.inl fun hc ↦ not_lib_codePc hlib hR hc hl, hrlive⟩))
  rcases free_upto hsys hsp r i n hyB.trans hk hg hbo hbx (fun g hg d₁ d₂ d₃ ↦ hy.lib g d₁ d₂ d₃ hg)
      (F₂ := fun q ↦ F q ∨ (¬ scratchRet s.data rt.budget q ∧ ¬ InRange box 24 q))
      (K := StartKept L i box tp dp p wp np nl num) (fun _ h ↦ .inl h) hy.keep (fun g hg q hq ↦ hy.not_own hg hq)
      (Ok := StartPlace lib) hS hAt (place_lib hl) hlive hp hmM (hL0.2 (by decide))
      (hnr.mono hp.1.1.1 (Nat.le_refl _)) with
    hrun | ⟨m', s', hm', hm'M, hmid, hp', hq1, hK1, hmp1, hst1⟩
  · exact .inl hrun
  have hnm : n ≤ m := hp.1.1.1
  have hp1 := SPos.toView hy.refl hp'
  obtain ⟨⟨⟨-, -, -, -, -, -, -, hR0⟩, -, -⟩, -⟩ := hp
  obtain ⟨⟨⟨-, hq1n, -, -, -, -, -, hR1⟩, -, -⟩, -⟩ := hp'
  -- the facts on the view after the free
  have hstv : ∀ q, StackReg rt sp q → ((r.s (m' + 1)).view (arch lib Call Spawn) i).get? q =
      s'.data.dmem.get? q := fun q hq ↦ hy.keep _ _ hR1 q (.inl (hstk q hq))
  have hmap1 : Mapped ((r.s (m' + 1)).view (arch lib Call Spawn) i) (sp - BitVec.ofNat 64 (startDepth rt))
      (startDepth rt + 8) := fun j hj ↦ by
    have hq := inRange_ofNat (a := sp - BitVec.ofNat 64 (startDepth rt)) hj (by omega)
    rw [hstv _ hq]; exact hmid.2.2.2.2.2 _ hq
  have hoff1 : ∀ q, KO L i box tp dp p wp np nl num q → ¬ InRange box 24 q →
      ((r.s (m' + 1)).view (arch lib Call Spawn) i).get? q = s.data.dmem.get? q := fun q hq hnb ↦ by
    rw [hK1 q (hq.1.cases.resolve_right hnb) (.inr ⟨fun h ↦ hap q hq.2 (hreg q h), hnb⟩), hyB.keep _ _ hR0 q hq.1]
  have hF₂t : ∀ q, InRange tp 8 q → ¬ scratchRet s.data rt.budget q ∧ ¬ InRange box 24 q := fun q hq ↦
    ⟨fun h ↦ hap q (off_tp (in_wide hq (by decide))) (hreg q h), arc_box hwa q (in_wide hq (by decide))⟩
  have hF₂d : ∀ q, InRange (addrOf dtorsKeyLabel) 8 q → ¬ scratchRet s.data rt.budget q ∧ ¬ InRange box 24 q :=
    fun q hq ↦ ⟨fun h ↦ hap q (off_dtors hq) (hreg q h), dtors_box hwa q hq⟩
  have hc1 : WordAt ((r.s (m' + 1)).view (arch lib Call Spawn) i) tp 8 (1 + o (m' + 1)) := by
    have h := count_keep r i n hcnt (F₂ := fun q ↦ F q ∨ (¬ scratchRet s.data rt.budget q ∧ ¬ InRange box 24 q))
      (fun q hq ↦ .inr (hF₂t q hq)) hown hnm 1 count (m' + 1 - m) (by omega)
    rw [show m + (m' + 1 - m) = m' + 1 by omega] at h
    exact h hq1n hq1
  have hd1 : ¬ WordAt ((r.s (m' + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 := by
    have h := dtors_keep r i n hy (Guard.of_all hk hg)
      (F₂ := fun q ↦ F q ∨ (¬ scratchRet s.data rt.budget q ∧ ¬ InRange box 24 q))
      (fun q hq ↦ .inr (hF₂d q hq)) hnm dtors (m' + 1 - m) (by omega)
    rw [show m + (m' + 1 - m) = m' + 1 by omega] at h
    exact h hq1n hq1 fun j h1 h2 ↦ let ⟨t, ht, _⟩ := hst1 j h1 (by omega); ⟨t, ht, trivial⟩
  have hD1 : Mapped ((r.s (m' + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 := fun j hj ↦ by
    have hq := inRange_ofNat (a := addrOf dtorsKeyLabel) hj (by decide)
    refine hmp1 _ (fun d d' hd h ↦ hy.mapped d d' hd _ (.inl hq) h) (fun g hg ↦ hy.not_own_mapped hg (.inl hq))
      (.inr (hF₂d _ hq)) (hy.mapped _ _ hR0.1 _ (.inl hq) (common.dtors j hj))
  have hX := factsOff_box hba hwa
  have htm : ∀ w ∈ startTlsWords, Mapped ((r.s (m' + 1)).view (arch lib Call Spawn) i)
      (blockOf (L.tb i) (addrOf w.1)) w.2 := fun w hw ↦
    mp_tr (common.tlsMap w hw).1 (by have := (common.tlsMap w hw).2; unfold NoWrap at this; omega)
      fun q hq ↦ hoff1 q (ko_tls (htls w hw q hq)) fun hb ↦ tls_box hwa hw q hb hq
  have hh0 : (spawnHooksDtpoffLabel, 9) ∈ startTlsWords :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hc0 : (currentDtpoffLabel, 8) ∈ startTlsWords := List.mem_cons_self
  have common1 := common_trX hX hoff1 common htm hmap1 hc1.1 hD1
  have hooks1 : HooksTls ((r.s (m' + 1)).view (arch lib Call Spawn) i) (L.tb i) :=
    ⟨wa_tr hooks.1 (by decide) fun q hq ↦ hoff1 q (ko_tls (htls _ hh0 q (in_wide hq (by decide))))
        fun hb ↦ tls_box hwa hh0 q hb (in_wide hq (by decide)),
      wa_tr hooks.2 (by decide) fun q hq ↦
        have hq' := in_sub (o := 8) hq (by decide) (by decide)
        hoff1 q (ko_tls (htls _ hh0 q hq')) fun hb ↦ tls_box hwa hh0 q hb hq'⟩
  have current1 := wa_tr current (by decide) fun q hq ↦
    hoff1 q (ko_tls (htls _ hc0 q hq)) fun hb ↦ tls_box hwa hc0 q hb hq
  have hsv : ∀ g, calleeSaved g = true → reg s'.data g = reg s.data g := hmid.2.2.1
  exact .inr (.inr ⟨16, view s' ((r.s (m' + 1)).view (arch lib Call Spawn) i), m' + 1, by decide, by omega,
    by omega, by rw [hR16]; exact hp1, StartAt.at67 hpl common1 hmid.1 hmid.2.1 ((hsv .rbp rfl).trans rbp)
      ((hsv .r12 rfl).trans r12) ((hsv .r14 rfl).trans r14) ((hsv .r15 rfl).trans r15) hmid.2.2.2.1
      (closure_trX hX hoff1 boxW.closure) hooks1 current1 (record_trX hX hoff1 record) hc1 hd1,
    fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩)

end

end ProverAsm.Threads.Start
