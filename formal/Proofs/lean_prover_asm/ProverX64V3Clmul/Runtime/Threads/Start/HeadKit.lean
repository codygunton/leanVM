import ProverX64V3Clmul.Runtime.Threads.Start.Stage22

/-!
# The kit of the loop head's stage (threads, a thread's start)

From the loop head's 12 on, a worker's start writes its `WORKER_ID` and `IN_TASK` words, its frames, and the
record's `Once` and handle words; it reads the pool's two words of the workers' array. What it carries across
these pieces is `LhF`: the stack, the image's words, the thread-local words mapped, `CURRENT`, the pool's words,
the record's handle word and the count mapped. `LhF.off` carries it across a piece whose writes `X` lie in the
stack's region, the record's words (`RecW`) and `WORKER_ID`'s and `IN_TASK`'s words (`IdW`), each written byte
still mapped.

`mix_upto` is `frO_upto` for a walk that reads `Rd` and writes `Wr` of the kept bytes: the frame and the pool's
words, the frame and the `Once` word, the closure's regions and the handle word.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

/-- The record's words: its handle word and its `Once` word. -/
abbrev RecW [Kraken.Labels] (wp : BitVec 64) (num : Nat) (q : BitVec 64) : Prop :=
  InRange (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 q ∨ InRange (onceAddr wp num) 4 q

/-- `WORKER_ID`'s and `IN_TASK`'s words at the block `tb`. -/
abbrev IdW [Kraken.Labels] (tb : BitVec 64) (q : BitVec 64) : Prop :=
  InRange (blockOf tb (addrOf workerIdDtpoffLabel)) 8 q ∨ InRange (blockOf tb (addrOf inTaskDtpoffLabel)) 1 q

theorem workerId_mem : (workerIdDtpoffLabel, 8) ∈ startTlsWords :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem inTask_mem : (inTaskDtpoffLabel, 1) ∈ startTlsWords :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    List.mem_cons_self)))

theorem current_mem : (currentDtpoffLabel, 8) ∈ startTlsWords := List.mem_cons_self

section
variable [Kraken.Labels] {L : PoolLayout} {i : Nat} {tb box tp dp p wp np : BitVec 64} {nl num : Nat}

/-- A thread-local word of the start as a region of its block (`startBlocks`' first). -/
theorem tls_block {l : Label} {n : Nat} (hw : (l, n) ∈ startTlsWords) :
    (blockOf tb (addrOf l), n) ∈ startTlsWords.map (fun w ↦ (blockOf tb (addrOf w.1), w.2)) :=
  List.mem_map_of_mem (f := fun w ↦ (blockOf tb (addrOf w.1), w.2)) hw

/-- **The record's words are apart from the thread-local words** (`StartWordsApart.blocks`, the first two blocks). -/
theorem rec_tls (hwa : StartWordsApart L i tb box tp dp p wp np nl num) {l : Label} {n : Nat}
    (hw : (l, n) ∈ startTlsWords) : ∀ q, InRange (blockOf tb (addrOf l)) n q → ¬ RecW wp num q := by
  have hb := hwa.blocks
  unfold startBlocks at hb
  have h0 := (List.pairwise_cons.1 hb).1 _ List.mem_cons_self _ (tls_block hw)
  exact fun q hq hr ↦ hr.elim (h0 _ List.mem_cons_self q hq) (h0 _ (List.mem_cons_of_mem _ List.mem_cons_self) q hq)

/-- **The record's words are apart from the handle's `ArcInner`** (the second and the last blocks). -/
theorem rec_tp (hwa : StartWordsApart L i tb box tp dp p wp np nl num) :
    ∀ q, RecW wp num q → ¬ InRange tp 40 q := by
  have hb := hwa.blocks
  unfold startBlocks at hb
  have h1 := (List.pairwise_cons.1 (List.pairwise_cons.1 hb).2).1 _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exact fun q hr ↦ hr.elim (fun h ↦ h1 _ List.mem_cons_self _ List.mem_cons_self q h)
    (fun h ↦ h1 _ (List.mem_cons_of_mem _ List.mem_cons_self) _ List.mem_cons_self q h)

/-- **A thread-local word is apart from the handle's `ArcInner`** (the first and the last blocks). -/
theorem tls_tp (hwa : StartWordsApart L i tb box tp dp p wp np nl num) {l : Label} {n : Nat}
    (hw : (l, n) ∈ startTlsWords) : ∀ q, InRange (blockOf tb (addrOf l)) n q → ¬ InRange tp 40 q := by
  have hb := hwa.blocks
  unfold startBlocks at hb
  exact fun q hq ↦ (List.pairwise_cons.1 hb).1 _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) _
    (tls_block hw) (tp, 40) List.mem_cons_self q hq

/-- **The record's words are off the pool's words and the image's** (`StartWordsApart.reads`). -/
theorem rec_reads (hwa : StartWordsApart L i tb box tp dp p wp np nl num) :
    ∀ q, RecW wp num q → ¬ InRange (p + BitVec.ofNat 64 poolWorkers) 16 q ∧ ¬ StartImage q := fun q hr ↦ by
  have hm : [(wp + BitVec.ofNat 64 (workerBytes * num + workerThread), 8), (onceAddr wp num, 4)] ∈
      startBlocks L i tb tp wp num := List.mem_cons_of_mem _ List.mem_cons_self
  rcases hr with hr | hr
  · have h := hwa.reads _ hm _ List.mem_cons_self q hr
    exact ⟨h.2.2.1, h.2.2.2.2⟩
  · have h := hwa.reads _ hm _ (List.mem_cons_of_mem _ List.mem_cons_self) q hr
    exact ⟨h.2.2.1, h.2.2.2.2⟩

/-- **The handle's `ArcInner` is off the pool's words and the image's** (`StartWordsApart.reads`). -/
theorem tp_reads (hwa : StartWordsApart L i tb box tp dp p wp np nl num) :
    ∀ q, InRange tp 40 q → ¬ InRange (p + BitVec.ofNat 64 poolWorkers) 16 q ∧ ¬ StartImage q := fun q hq ↦
  have h := hwa.reads [(tp, 40)]
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)))) (tp, 40) List.mem_cons_self q hq
  ⟨h.2.2.1, h.2.2.2.2⟩

/-- **A thread-local word is off the pool's words and the image's** (`StartWordsApart.reads`). -/
theorem tls_reads (hwa : StartWordsApart L i tb box tp dp p wp np nl num) {l : Label} {n : Nat}
    (hw : (l, n) ∈ startTlsWords) :
    ∀ q, InRange (blockOf tb (addrOf l)) n q → ¬ InRange (p + BitVec.ofNat 64 poolWorkers) 16 q ∧
      ¬ StartImage q := fun q hq ↦
  have h := hwa.reads _ List.mem_cons_self _ (tls_block hw) q hq
  ⟨h.2.2.1, h.2.2.2.2⟩

/-- **The image's words are off `WORKER_ID` and `IN_TASK`.** -/
theorem img_id (hwa : StartWordsApart L i tb box tp dp p wp np nl num) : ∀ q, StartImage q → ¬ IdW tb q :=
  fun q h hx ↦ hx.elim (fun hw ↦ (tls_reads hwa workerId_mem q hw).2 h) fun hw ↦ (tls_reads hwa inTask_mem q hw).2 h

/-- **The pool's words are off `WORKER_ID` and `IN_TASK`.** -/
theorem pool_id (hwa : StartWordsApart L i tb box tp dp p wp np nl num) :
    ∀ q, InRange (p + BitVec.ofNat 64 poolWorkers) 16 q → ¬ IdW tb q :=
  fun q h hx ↦ hx.elim (fun hw ↦ (tls_reads hwa workerId_mem q hw).1 h) fun hw ↦ (tls_reads hwa inTask_mem q hw).1 h

/-- **`CURRENT` is apart from `WORKER_ID` and `IN_TASK`** (`StartWordsApart.std`). -/
theorem current_id (hwa : StartWordsApart L i tb box tp dp p wp np nl num) :
    ∀ q, InRange (blockOf tb (addrOf currentDtpoffLabel)) 8 q → ¬ IdW tb q := fun q hq hx ↦
  hx.elim (hwa.std (currentDtpoffLabel, 8) List.mem_cons_self (workerIdDtpoffLabel, 8) workerId_mem
      (by simp [currentDtpoffLabel, workerIdDtpoffLabel]) q hq)
    (hwa.std (currentDtpoffLabel, 8) List.mem_cons_self (inTaskDtpoffLabel, 1) inTask_mem
      (fun h ↦ absurd (congrArg Prod.snd h) (by decide)) q hq)

/-- **`WORKER_ID` and `IN_TASK` are apart** (`StartWordsApart.cells`). -/
theorem id_inTask (hwa : StartWordsApart L i tb box tp dp p wp np nl num) :
    ∀ q, InRange (blockOf tb (addrOf workerIdDtpoffLabel)) 8 q →
      ¬ InRange (blockOf tb (addrOf inTaskDtpoffLabel)) 1 q :=
  hwa.cells (workerIdDtpoffLabel, 8) (List.mem_cons_of_mem _ List.mem_cons_self) (inTaskDtpoffLabel, 1)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (fun h ↦ absurd (congrArg Prod.snd h) (by decide))

end

/-- **What the loop head's pieces carry** on the memory `d`: the start's stack, the image's words (`ThreadImage`
and the GOT slots of `startRtSyms`), the thread-local words mapped, `CURRENT` the handle's `Thread`, the pool's
words of the workers' array (the array at `wp`, its length above the worker's number), the record's handle word
and the count mapped. -/
structure LhF [Kraken.Labels] (rt : Runtime) (sp tb tp p wp : BitVec 64) (num : Nat) (d : DataMem) : Prop where
  stack : StartStack d rt sp
  image : ThreadImage d
  rtGot : ∀ l ∈ startRtSyms, WordAt d (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat
  tlsMap : StartTls d tb
  current : WordAt d (blockOf tb (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat
  workers : WordAt d (p + BitVec.ofNat 64 poolWorkers) 8 wp.toNat
  len : ∃ n, WordAt d (p + BitVec.ofNat 64 poolWorkersLen) 8 n ∧ num < n
  handle : Mapped d (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8
  cnt : Mapped d tp 8

/-- The loop head's facts from the stage's (`StartCommon`, `StartRecord`, `CURRENT`). -/
theorem LhF.of [Host] {rt : Runtime} {sp tb tp p wp np : BitVec 64} {nl num : Nat} {d : DataMem}
    (common : StartCommon rt sp tb tp p wp np nl d) (record : StartRecord d p wp num)
    (current : WordAt d (blockOf tb (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat) :
    LhF rt sp tb tp p wp num d :=
  ⟨common.stack, common.image, common.rtGot, common.tlsMap, current, common.workers, record.len, record.handle,
    common.handle.cnt⟩

section
variable [Host] {L : PoolLayout} {i : Nat} {rt : Runtime} {sp box tp dp p wp np : BitVec 64} {nl num : Nat}

/-- **The loop head's facts carried across writes `X`** in the stack's region, the record's words, `WORKER_ID`'s and
`IN_TASK`'s words and the count (`hX`), each written byte mapped after (`hmX`), no other byte the others keep
changed (`hso`), the count mapped (`hcnt`). -/
theorem LhF.off (hstk : StartStackIn L i rt sp) (htls : StartTlsIn L i (L.tb i))
    (hwa : StartWordsApart L i (L.tb i) box tp dp p wp np nl num)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num) {X : BitVec 64 → Prop}
    (hX : ∀ q, X q → StackReg rt sp q ∨ RecW wp num q ∨ IdW (L.tb i) q ∨ InRange tp 8 q) {d d' : DataMem}
    (hso : ∀ q, StartKept L i box tp dp p wp np nl num q → ¬ X q → d'.get? q = d.get? q)
    (hmX : ∀ q, X q → (d'.get? q).isSome) (hcnt : Mapped d' tp 8)
    (h : LhF rt sp (L.tb i) tp p wp num d) : LhF rt sp (L.tb i) tp p wp num d' := by
  -- a region off the stack, the record's words, `WORKER_ID`/`IN_TASK` and the count is off `X`
  have off : ∀ (Z : BitVec 64 → Prop), (∀ q, Z q → StartOff L i box tp dp p wp np nl num q) →
      (∀ q, Z q → ¬ RecW wp num q) → (∀ q, Z q → ¬ IdW (L.tb i) q) → (∀ q, Z q → ¬ InRange tp 8 q) →
      ∀ q, Z q → ¬ X q := fun _ ho hr hi ht q hz hx ↦ by
    rcases hX q hx with h | h | h | h
    · exact hap q (ho q hz) h
    · exact hr q hz h
    · exact hi q hz h
    · exact ht q hz h
  have keep : ∀ (Z : BitVec 64 → Prop), (∀ q, Z q → StartKept L i box tp dp p wp np nl num q) →
      (∀ q, Z q → ¬ X q) → ∀ q, Z q → d'.get? q = d.get? q := fun _ hk hZ q hz ↦ hso q (hk q hz) (hZ q hz)
  -- a kept, mapped region stays mapped: its bytes in `X` by `hmX`, the others kept
  have mapped : ∀ (a : BitVec 64) (m : Nat), m ≤ 2 ^ 64 →
      (∀ q, InRange a m q → StartKept L i box tp dp p wp np nl num q) → Mapped d a m → Mapped d' a m :=
    fun a m hm hk hf j hj ↦ by
      by_cases hx : X (a + BitVec.ofNat 64 j)
      · exact hmX _ hx
      · rw [hso _ (hk _ (LibcWitness.inRange_ofNat hj hm)) hx]; exact hf j hj
  have hI : ∀ q, StartImage q → ¬ X q := off StartImage (fun _ h ↦ off_img h)
    (fun q h hr ↦ (rec_reads hwa q hr).2 h) (img_id hwa)
    (fun q h ht ↦ (tp_reads hwa q (in_wide ht (by decide))).2 h)
  have hIm : ∀ q, StartImage q → d'.get? q = d.get? q := keep _ (fun q h ↦ KeptIn.a.img q h) hI
  have hC : ∀ q, InRange (blockOf (L.tb i) (addrOf currentDtpoffLabel)) 8 q → d'.get? q = d.get? q :=
    keep _ (fun q hq ↦ .inr (.inl (htls _ current_mem q hq)))
      (off _ (fun q hq ↦ (ko_tls (htls _ current_mem q hq)).2) (rec_tls hwa current_mem) (current_id hwa)
        fun q hq ht ↦ tls_tp hwa current_mem q hq (in_wide ht (by decide)))
  have hP : ∀ q, InRange (p + BitVec.ofNat 64 poolWorkers) 16 q → d'.get? q = d.get? q :=
    keep _ (fun q hq ↦ .inr (.inr (.inr (.inl hq))))
      (off _ (fun q hq ↦ (ko_workers hq).2) (fun q h hr ↦ (rec_reads hwa q hr).1 h) (pool_id hwa)
        fun q h ht ↦ (tp_reads hwa q (in_wide ht (by decide))).1 h)
  have fStack : StartStack d' rt sp :=
    ⟨mapped _ _ (by have := h.stack.noWrap; unfold NoWrap at this; omega) (fun q hq ↦ .inl (hstk q hq))
      h.stack.mapped, h.stack.noWrap, h.stack.align⟩
  have fGot : ∀ l ∈ threadSyms, WordAt d' (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat := fun l hl ↦
    wa_tr (h.image.1 l hl) (by decide) fun q hq ↦ hIm q (.inl ⟨l, hl, hq⟩)
  have fVt : WordAt d' (addrOf startVtableLabel + 24#64) 8 (addrOf startCallLabel).toNat :=
    wa_tr h.image.2.1 (by decide) fun q hq ↦
      hIm q (.inr (.inr (.inl (in_sub (o := 24) hq (by decide) (by decide)))))
  have fHv : WordAt d' (addrOf handleVtableLabel + 32#64) 8 (addrOf handleClosureLabel).toNat :=
    wa_tr h.image.2.2.1 (by decide) fun q hq ↦ hIm q (.inr (.inr (.inr (.inl hq))))
  have fIdx : ∀ l ∈ threadTlsIndexes, WordAt d' (addrOf l + 8#64) 8 0 := fun l hl ↦
    wa_tr (h.image.2.2.2 l hl) (by decide) fun q hq ↦
      hIm q (.inr (.inr (.inr (.inr (.inl ⟨l, hl, in_sub (o := 8) hq (by decide) (by decide)⟩)))))
  have fRt : ∀ l ∈ startRtSyms, WordAt d' (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat := fun l hl ↦
    wa_tr (h.rtGot l hl) (by decide) fun q hq ↦ hIm q (.inr (.inl ⟨l, hl, hq⟩))
  have fTls : StartTls d' (L.tb i) := fun w hw ↦
    ⟨mapped _ _ (by have := (h.tlsMap w hw).2; unfold NoWrap at this; omega)
      (fun q hq ↦ .inr (.inl (htls w hw q hq))) (h.tlsMap w hw).1, (h.tlsMap w hw).2⟩
  have fLen : ∃ n, WordAt d' (p + BitVec.ofNat 64 poolWorkersLen) 8 n ∧ num < n :=
    let ⟨n, hw, hn⟩ := h.len
    ⟨n, wa_tr hw (by decide) fun q hq ↦ hP q (in_sub2 (o := poolWorkers) hq (by decide) (by decide) (by decide)),
      hn⟩
  exact ⟨fStack, ⟨fGot, fVt, fHv, fIdx⟩, fRt, fTls, wa_tr h.current (by decide) hC,
    wa_tr h.workers (by decide) fun q hq ↦ hP q (in_wide hq (by decide)), fLen,
    mapped _ _ (by decide) (fun q hq ↦ .inr (.inr (.inr (.inr (.inl hq))))) h.handle, hcnt⟩

omit [Host] in
/-- **A word the loop head's pieces do not write is carried**: a word off `X` (`hZ`) is as at `d`. -/
theorem wa_off {X : BitVec 64 → Prop} {d d' : DataMem} (hso : SameOutside d d' X) {a : BitVec 64} {m v : Nat}
    (hm : m ≤ 2 ^ 64) (hZ : ∀ q, InRange a m q → ¬ X q) (h : WordAt d a m v) : WordAt d' a m v :=
  wa_tr h hm fun q hq ↦ hso q (hZ q hq)

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

/-- **A walk on kept bytes, up to `M`** (`frO_upto` for any read set `Rd` and write set `Wr`): its steps read `Rd`
and write `Wr`, both kept (`Kp`), `Wr` the thread's (`StartWr`) and off `DTORS` and the count, each step at a place
`Ok₀` of the program that is a place of the start. The start runs at `M`, or reached the walk's end at a fresh moment
`m'`, the count on the view its `v` plus the others', and `DTORS` still set on the view if it was. -/
theorem mix_upto (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) (hlib : TextOk lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout}
    {tb box tp dp p wp np : BitVec 64} {num nl : Nat} {o : Nat → Nat} {M : Nat} {Kp : BitVec 64 → Prop}
    (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hG : Guard r i F R Lg (fun _ ↦ True) n n M) (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    {Wr₀ : BitVec 64 → Prop} (hFW : ∀ q, Wr₀ q → ¬ F q) {Rd Wr : BitVec 64 → Prop}
    (hK : ∀ q, Rd q ∨ Wr q → Kp q) (hW : ∀ q, Wr q → Wr₀ q)
    (hD : ∀ q, Wr q → ¬ InRange (addrOf dtorsKeyLabel) 8 q) (hT : ∀ q, Wr q → ¬ InRange tp 8 q)
    {Ok₀ : Int64 → Prop} (hpl : ∀ pc, Ok₀ pc → StartPlace lib pc)
    {Q : MachineState → Prop} {s : MachineState} {m : Nat}
    (h : Eventually (fun s P ↦ Sym.step1Acc Rd Wr Host.exe s P ∧ Ok₀ s.pc) Q s)
    (hp : SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s m) (hmM : m ≤ M) {v : Nat}
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (v + o m))
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b)
    (hWr₀ : ∀ q, Wr₀ q → StartWr L i box tp wp num q := by exact fun _ h ↦ StartWrO.wr h) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ Q s' ∧ SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (v + o m') ∧
        (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) := by
  rcases spos_keep hsys hsp r i n hy.trans hG (F₂ := fun q ↦ F q ∨ ¬ Wr q) (fun _ h ↦ .inl h)
      hy.keep (fun g hg q hq ↦ hy.not_own hg hq) (W := fun _ ↦ False)
      (Lift.eventually_rel (fun _ _ h ↦ h.mono (fun _ h ↦ h) (fun _ h ↦ h)
          (fun q h ↦ .inl (hKi.sub q (hK q (.inl h)))) (fun _ h ↦ h))
        (eventually_stepP_ok (W' := fun _ ↦ False) (wl := allAddrs) (Ok := StartPlace lib) hlib hy hK (fun q h ↦ hWr₀ q (hW q h))
          (DtorsWhole.apart hD) (fun q _ ↦ Site.mem_allAddrs q)
          (fun q hq hin ↦ hq.elim (fun hF ↦ hFW q (hW q hin) hF) (· hin)) hpl (fun _ _ ↦ trivial) h))
      hp hmM Lift.noReadOn_none with
    hrun | ⟨m', s', hm, hm', hQ, hp', hq', -, hst⟩
  · exact .inl hrun
  exact .inr ⟨m', s', hm, hm', hQ, hp', carry_upto hy hG hcnt hown
    (fun q hq ↦ .inr fun hin ↦ hT q hin hq) (fun q hq ↦ .inr fun hin ↦ hD q hin hq) hp hm hm' hp' hq' hst hc⟩

end

end ProverAsm.Threads.Start
