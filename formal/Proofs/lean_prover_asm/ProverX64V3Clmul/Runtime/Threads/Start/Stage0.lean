import ProverX64V3Clmul.Runtime.Threads.Start.Safe
import ProverX64V3Clmul.Runtime.Threads.Start.TSegs
import ProverX64V3Clmul.Runtime.Threads.Start.Access

/-!
# The start's first stage: `thread_start`'s prologue (threads, a thread's start)

`adv_entry`: from `thread_start`'s entry (`StartAt.entry`, stage `0`), the prologue (`head_run`, a walk on the 88
bytes of the frame at `sp - 80`) brings the thread to directive 8 (`StartAt.at8`, stage `1`), or it runs at `M`.
The frame lies in the start's stack region, which holds none of the start's bytes off the stack (`StartStackApart`),
so the walk, which writes only the frame, keeps all of them on the thread's own memory (`common_tr`, `box_tr`,
`fresh_tr`, `record_tr`); the count on the view moves only by the others (`count_keep`, the walk's steps keeping
every byte outside the frame).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Runtime.LibcWitness (inRange_ofNat eq_add_of_inRange)

/-! ## Facts of memory carried where it did not change -/

section
variable {d d' : DataMem}

theorem wa_tr {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) (hn : n ≤ 2 ^ 64)
    (hd : ∀ q, InRange a n q → d'.get? q = d.get? q) : WordAt d' a n v :=
  DrainWalk.wordAt_tr h fun _ hi ↦ hd _ (inRange_ofNat hi hn)

theorem mp_tr {a : BitVec 64} {n : Nat} (h : Mapped d a n) (hn : n ≤ 2 ^ 64)
    (hd : ∀ q, InRange a n q → d'.get? q = d.get? q) : Mapped d' a n :=
  fun i hi ↦ by rw [hd _ (inRange_ofNat hi hn)]; exact h i hi

theorem in_wide {a q : BitVec 64} {n N : Nat} (h : InRange a n q) (hN : n ≤ N) : InRange a N q := by
  unfold InRange at *; omega

theorem in_sub {a q : BitVec 64} {o n N : Nat} (h : InRange (a + BitVec.ofNat 64 o) n q) (hon : o + n ≤ N)
    (hN : N < 2 ^ 64) : InRange a N q := by
  unfold InRange at *; bv_omega

theorem in_sub2 {a q : BitVec 64} {o o' n N : Nat} (h : InRange (a + BitVec.ofNat 64 o') n q) (ho : o ≤ o')
    (hon : o' + n ≤ o + N) (hN : o + N < 2 ^ 64) : InRange (a + BitVec.ofNat 64 o) N q := by
  unfold InRange at *; bv_omega

variable [Host] {L : PoolLayout} {i : Nat} {box tp dp p wp np tb : BitVec 64} {nl num : Nat}

/-- The start's kept bytes off its stack (`StartKeptB` and `StartOff`), region by region. -/
abbrev KO (L : PoolLayout) (i : Nat) (box tp dp p wp np : BitVec 64) (nl num : Nat) (q : BitVec 64) : Prop :=
  StartKeptB L i box tp dp p wp np nl num q ∧ StartOff L i box tp dp p wp np nl num q

theorem off_img {q : BitVec 64} (h : StartImage q) : StartOff L i box tp dp p wp np nl num q :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))

theorem off_tp {q : BitVec 64} (h : InRange tp 40 q) : StartOff L i box tp dp p wp np nl num q :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))

theorem off_dtors {q : BitVec 64} (h : InRange (addrOf dtorsKeyLabel) 8 q) :
    StartOff L i box tp dp p wp np nl num q :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))))

/-- **`DTORS`' 8 bytes are apart from the thread-local words, the `errno` word and the handle's `ArcInner`**
(`StartWordsApart.blocks`). -/
theorem dtors_apart (hw : StartWordsApart L i tb box tp dp p wp np nl num) :
    (∀ w ∈ startTlsWords, ∀ q, InRange (blockOf tb (addrOf w.1)) w.2 q → ¬ InRange (addrOf dtorsKeyLabel) 8 q) ∧
    (∀ q, InRange (addrOf dtorsKeyLabel) 8 q → ¬ InRange ((L.tb i) + L.errnoOff) 4 q) ∧
    (∀ q, InRange (addrOf dtorsKeyLabel) 8 q → ¬ InRange tp 40 q) := by
  have hb := hw.blocks
  unfold startBlocks at hb
  have h0 := (List.pairwise_cons.1 hb).1
  have h2 := (List.pairwise_cons.1 (List.pairwise_cons.1 (List.pairwise_cons.1 hb).2).2).1
  refine ⟨fun w hw' q hq ↦ h0 _ (List.mem_cons_of_mem _ List.mem_cons_self) _ (List.mem_map_of_mem hw') _
      List.mem_cons_self q hq,
    fun q hq ↦ h2 _ List.mem_cons_self _ List.mem_cons_self _ List.mem_cons_self q hq,
    fun q hq ↦ h2 _ (List.mem_cons_of_mem _ List.mem_cons_self) _ List.mem_cons_self _ List.mem_cons_self q hq⟩

theorem ko_img {q : BitVec 64} (h : StartImage q) : KO L i box tp dp p wp np nl num q :=
  ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))), off_img h⟩

theorem ko_tls {q : BitVec 64} (h : InRange (L.tls i).1 (L.tls i).2 q) : KO L i box tp dp p wp np nl num q :=
  ⟨.inr (.inl h), .inl h⟩

theorem ko_box {q : BitVec 64} (h : InRange box 24 q) : KO L i box tp dp p wp np nl num q :=
  ⟨.inr (.inr (.inl h)), .inr (.inr (.inl h))⟩

theorem ko_dp {q : BitVec 64} (h : InRange dp 56 q) : KO L i box tp dp p wp np nl num q :=
  ⟨.inr (.inr (.inr (.inl h))), .inr (.inr (.inr (.inl h)))⟩

theorem ko_workers {q : BitVec 64} (h : InRange (p + BitVec.ofNat 64 poolWorkers) 16 q) :
    KO L i box tp dp p wp np nl num q :=
  ⟨.inr (.inr (.inr (.inr (.inl h)))), .inr (.inr (.inr (.inr (.inl h))))⟩

theorem ko_rec {q : BitVec 64} (h : InRange (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 q) :
    KO L i box tp dp p wp np nl num q :=
  ⟨.inr (.inr (.inr (.inr (.inr (.inl h))))), .inr (.inr (.inr (.inr (.inr (.inl h)))))⟩

theorem ko_once {q : BitVec 64} (h : InRange (onceAddr wp num) 4 q) : KO L i box tp dp p wp np nl num q :=
  ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))), .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))⟩

theorem ko_words {q : BitVec 64} (h : InRange (tp + 16#64) 24 q) : KO L i box tp dp p wp np nl num q :=
  ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))), off_tp (in_sub (o := 16) h (by decide) (by decide))⟩

theorem ko_np {q : BitVec 64} (h : InRange np (nameCopy nl) q) : KO L i box tp dp p wp np nl num q :=
  ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))),
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))⟩

/-- **The regions of a stage's facts off bytes `X`** (the start's thread-local words, the closure's data, the
workers' array and its length, the record's words, the handle's words at `tp + 16`, the name's copied bytes and the
image's words; the thread-local words are taken word by word, `common_trX`'s `htm` and `fresh_trX`'s `hXt`; `DTORS`,
not kept, is taken apart, `common_trX`'s `hD`; the box, freed at 66, is taken apart, `box_trX`'s `hXb`, so that `X`
may hold it after the free): where a step may change bytes of `X` too (a library call's `errno` word, a thread-local
word's store, `free`'s block), the facts are carried if none of their regions meets `X` (`factsOff_none`: nothing to
avoid). -/
structure FactsOff (L : PoolLayout) (i : Nat) (box tp dp p wp np : BitVec 64) (nl num : Nat)
    (X : BitVec 64 → Prop) : Prop where
  dp : ∀ q, InRange dp 56 q → ¬ X q
  workers : ∀ q, InRange (p + BitVec.ofNat 64 poolWorkers) 16 q → ¬ X q
  handle : ∀ q, InRange (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 q → ¬ X q
  once : ∀ q, InRange (onceAddr wp num) 4 q → ¬ X q
  words : ∀ q, InRange (tp + 16#64) 24 q → ¬ X q
  name : ∀ q, InRange np (nameCopy nl) q → ¬ X q
  image : ∀ q, StartImage q → ¬ X q

theorem factsOff_none : FactsOff L i box tp dp p wp np nl num fun _ ↦ False :=
  ⟨fun _ _ h ↦ h, fun _ _ h ↦ h, fun _ _ h ↦ h, fun _ _ h ↦ h, fun _ _ h ↦ h, fun _ _ h ↦ h, fun _ _ h ↦ h⟩

section
variable {X : BitVec 64 → Prop} (hX : FactsOff L i box tp dp p wp np nl num X)
  (hoff : ∀ q, KO L i box tp dp p wp np nl num q → ¬ X q → d'.get? q = d.get? q)
include hX hoff

/-- The facts of every place carried to `d'`, which keeps the kept bytes off the stack and off `X` (`hoff`), holds
the stack mapped (`hmap`), the count's word and `DTORS` mapped (`hcnt`, `hD`: they are not kept) and the
thread-local words mapped (`htm`). -/
theorem common_trX {rt : Runtime} {sp : BitVec 64} (h : StartCommon rt sp tb tp p wp np nl d)
    (htm : ∀ w ∈ startTlsWords, Mapped d' (blockOf tb (addrOf w.1)) w.2) (hmap : Mapped d' (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8))
    (hcnt : Mapped d' tp 8) (hD : Mapped d' (addrOf dtorsKeyLabel) 8) :
    StartCommon rt sp tb tp p wp np nl d' where
  image := ⟨fun l hl ↦ wa_tr (h.image.1 l hl) (by decide) fun q hq ↦
      hoff q (ko_img (.inl ⟨l, hl, hq⟩)) (hX.image q (.inl ⟨l, hl, hq⟩)),
    wa_tr h.image.2.1 (by decide) fun q hq ↦
      have hi : StartImage q := .inr (.inr (.inl (in_sub (o := 24) hq (by decide) (by decide))))
      hoff q (ko_img hi) (hX.image q hi),
    wa_tr h.image.2.2.1 (by decide) fun q hq ↦
      have hi : StartImage q := .inr (.inr (.inr (.inl hq)))
      hoff q (ko_img hi) (hX.image q hi),
    fun l hl ↦ wa_tr (h.image.2.2.2 l hl) (by decide) fun q hq ↦
      have hi : StartImage q := .inr (.inr (.inr (.inr (.inl ⟨l, hl, in_sub (o := 8) hq (by decide) (by decide)⟩))))
      hoff q (ko_img hi) (hX.image q hi)⟩
  roMapped := ⟨fun l hl ↦ ⟨mp_tr (h.roMapped.1 l hl).1 (by decide) fun q hq ↦
      have hi : StartImage q := .inr (.inr (.inr (.inr (.inl ⟨l, hl, hq⟩))))
      hoff q (ko_img hi) (hX.image q hi), (h.roMapped.1 l hl).2⟩,
    mp_tr h.roMapped.2.1 (by decide) fun q hq ↦
      have hi : StartImage q := .inr (.inr (.inl hq))
      hoff q (ko_img hi) (hX.image q hi), h.roMapped.2.2⟩
  rtGot := fun l hl ↦ wa_tr (h.rtGot l hl) (by decide) fun q hq ↦
    hoff q (ko_img (.inr (.inl ⟨l, hl, hq⟩))) (hX.image q (.inr (.inl ⟨l, hl, hq⟩)))
  stack := ⟨hmap, h.stack.noWrap, h.stack.align⟩
  tlsMap := fun w hw ↦ ⟨htm w hw, (h.tlsMap w hw).2⟩
  handle :=
    { cnt := hcnt
      words := mp_tr h.handle.words (by decide) fun q hq ↦ hoff q (ko_words hq) (hX.words q hq)
      arcNoWrap := h.handle.arcNoWrap
      align := h.handle.align
      nz := h.handle.nz
      name := wa_tr h.handle.name (by decide) fun q hq ↦
        have hw := in_sub2 (o := 16) (o' := 24) hq (by decide) (by decide) (by decide)
        hoff q (ko_words hw) (hX.words q hw)
      len := wa_tr h.handle.len (by decide) fun q hq ↦
        have hw := in_sub2 (o := 16) (o' := 32) hq (by decide) (by decide) (by decide)
        hoff q (ko_words hw) (hX.words q hw)
      pos := h.handle.pos
      bytes := mp_tr h.handle.bytes (by have := h.handle.bytesNoWrap; unfold NoWrap at this; omega) fun q hq ↦
        hoff q (ko_np hq) (hX.name q hq)
      bytesNoWrap := h.handle.bytesNoWrap }
  workers := wa_tr h.workers (by decide) fun q hq ↦
    have hw := in_wide hq (by decide)
    hoff q (ko_workers hw) (hX.workers q hw)
  dtors := hD
  gotNoWrap := h.gotNoWrap
  vtNoWrap := h.vtNoWrap
  dtorsFn := mp_tr h.dtorsFn (by decide) fun q hq ↦
    have hi : StartImage q := .inr (.inr (.inr (.inr (.inr hq))))
    hoff q (ko_img hi) (hX.image q hi)

/-- The closure's data carried to `d'`. -/
theorem closure_trX (h : StartClosure d dp p num) : StartClosure d' dp p num where
  cap := wa_tr h.cap (by decide) fun q hq ↦
    have hb := in_wide hq (by decide); hoff q (ko_dp hb) (hX.dp q hb)
  len := wa_tr h.len (by decide) fun q hq ↦
    have hb := in_sub (o := 16) hq (by decide) (by decide); hoff q (ko_dp hb) (hX.dp q hb)
  hooks := wa_tr h.hooks (by decide) fun q hq ↦
    have hb := in_sub (o := 24) hq (by decide) (by decide); hoff q (ko_dp hb) (hX.dp q hb)
  pool := wa_tr h.pool (by decide) fun q hq ↦
    have hb := in_sub (o := 32) hq (by decide) (by decide); hoff q (ko_dp hb) (hX.dp q hb)
  num := wa_tr h.num (by decide) fun q hq ↦
    have hb := in_sub (o := 40) hq (by decide) (by decide); hoff q (ko_dp hb) (hX.dp q hb)
  dpMapped := mp_tr h.dpMapped (by decide) fun q hq ↦ hoff q (ko_dp hq) (hX.dp q hq)
  dpNoWrap := h.dpNoWrap

/-- The box carried to `d'`, none of its bytes in `X` (`hXb`). -/
theorem box_trX (hXb : ∀ q, InRange box 24 q → ¬ X q) (h : StartBox d box tp dp p num) :
    StartBox d' box tp dp p num where
  handle := wa_tr h.handle (by decide) fun q hq ↦
    have hb := in_wide hq (by decide); hoff q (ko_box hb) (hXb q hb)
  data := wa_tr h.data (by decide) fun q hq ↦
    have hb := in_sub (o := 8) hq (by decide) (by decide); hoff q (ko_box hb) (hXb q hb)
  vtable := wa_tr h.vtable (by decide) fun q hq ↦
    have hb := in_sub (o := 16) hq (by decide) (by decide); hoff q (ko_box hb) (hXb q hb)
  cap := wa_tr h.cap (by decide) fun q hq ↦
    have hb := in_wide hq (by decide); hoff q (ko_dp hb) (hX.dp q hb)
  len := wa_tr h.len (by decide) fun q hq ↦
    have hb := in_sub (o := 16) hq (by decide) (by decide); hoff q (ko_dp hb) (hX.dp q hb)
  hooks := wa_tr h.hooks (by decide) fun q hq ↦
    have hb := in_sub (o := 24) hq (by decide) (by decide); hoff q (ko_dp hb) (hX.dp q hb)
  pool := wa_tr h.pool (by decide) fun q hq ↦
    have hb := in_sub (o := 32) hq (by decide) (by decide); hoff q (ko_dp hb) (hX.dp q hb)
  num := wa_tr h.num (by decide) fun q hq ↦
    have hb := in_sub (o := 40) hq (by decide) (by decide); hoff q (ko_dp hb) (hX.dp q hb)
  noWrap := h.noWrap
  dpMapped := mp_tr h.dpMapped (by decide) fun q hq ↦ hoff q (ko_dp hq) (hX.dp q hq)
  dpNoWrap := h.dpNoWrap

omit hX in
theorem fresh_trX (htls : StartTlsIn L i tb)
    (hXt : ∀ w ∈ startTlsWords, ∀ q, InRange (blockOf tb (addrOf w.1)) w.2 q → ¬ X q) (h : FreshTls d tb) :
    FreshTls d' tb := by
  have hin : ∀ w ∈ startTlsWords, ∀ q, InRange (blockOf tb (addrOf w.1)) w.2 q → d'.get? q = d.get? q :=
    fun w hw q hq ↦ hoff q (ko_tls (htls w hw q hq)) (hXt w hw q hq)
  have h0 : (currentDtpoffLabel, 8) ∈ startTlsWords := List.mem_cons_self
  have h1 : (startIdDtpoffLabel, 8) ∈ startTlsWords := List.mem_cons_of_mem _ List.mem_cons_self
  have h2 : (spawnHooksDtpoffLabel, 9) ∈ startTlsWords :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨wa_tr h.1 (by decide) (hin (currentDtpoffLabel, 8) h0),
    wa_tr h.2.1 (by decide) (hin (startIdDtpoffLabel, 8) h1),
    wa_tr h.2.2.1 (by decide) fun q hq ↦ hin (spawnHooksDtpoffLabel, 9) h2 q (in_wide hq (by decide)),
    wa_tr h.2.2.2 (by decide) fun q hq ↦
      hin (spawnHooksDtpoffLabel, 9) h2 q (in_sub (o := 8) hq (by decide) (by decide))⟩

theorem record_trX (h : StartRecord d p wp num) : StartRecord d' p wp num where
  len := let ⟨n, hw, hn⟩ := h.len
    ⟨n, wa_tr hw (by decide) fun q hq ↦
      have hb := in_sub2 (o := poolWorkers) hq (by decide) (by decide) (by decide)
      hoff q (ko_workers hb) (hX.workers q hb), hn⟩
  once := wa_tr h.once (by decide) fun q hq ↦ hoff q (ko_once hq) (hX.once q hq)
  handle := mp_tr h.handle (by decide) fun q hq ↦ hoff q (ko_rec hq) (hX.handle q hq)
  poolNoWrap := h.poolNoWrap
  noWrap := h.noWrap

end

variable (hoff : ∀ q, KO L i box tp dp p wp np nl num q → d'.get? q = d.get? q)
include hoff

/-- The facts of every place carried to `d'`, which keeps the kept bytes off the stack (`hoff`), holds the stack
mapped (`hmap`) and the count's word and `DTORS` mapped (`hcnt`, `hD`: they are not kept). -/
theorem common_tr {rt : Runtime} {sp : BitVec 64} (h : StartCommon rt sp tb tp p wp np nl d)
    (htls : StartTlsIn L i tb) (hmap : Mapped d' (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8))
    (hcnt : Mapped d' tp 8) (hD : Mapped d' (addrOf dtorsKeyLabel) 8) :
    StartCommon rt sp tb tp p wp np nl d' :=
  common_trX factsOff_none (fun q hq _ ↦ hoff q hq) h (fun w hw ↦ mp_tr (h.tlsMap w hw).1
    (by have := (h.tlsMap w hw).2; unfold NoWrap at this; omega) fun q hq ↦ hoff q (ko_tls (htls w hw q hq)))
    hmap hcnt hD

theorem box_tr (h : StartBox d box tp dp p num) : StartBox d' box tp dp p num :=
  box_trX factsOff_none (fun q hq _ ↦ hoff q hq) (fun _ _ h ↦ h) h

theorem fresh_tr (htls : StartTlsIn L i tb) (h : FreshTls d tb) : FreshTls d' tb :=
  fresh_trX (X := fun _ ↦ False) (box := box) (tp := tp) (dp := dp) (p := p) (wp := wp) (np := np) (nl := nl)
    (num := num) (fun q hq _ ↦ hoff q hq) htls (fun _ _ _ _ h ↦ h) h

theorem record_tr (h : StartRecord d p wp num) : StartRecord d' p wp num :=
  record_trX factsOff_none (fun q hq _ ↦ hoff q hq) h
end

/-! ## The prologue -/

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

/-- **Stage `0` advances**: from `thread_start`'s entry, the prologue to directive 8 (stage `1`), or the start runs
at `M`; its steps, off the library's places, keep `StageLib`. -/
theorem adv_entry (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : TextOk lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat} {M k : Nat}
    {K : G → Nat → Prop} {B : G → BitVec 64 → Nat → Prop}
    (hpl : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k)
    (hy : StartHyp Call Lg R tp (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWrO L i tb box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp) (htls : StartTlsIn L i tb)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num) {Inv : MachineState → Prop}
    (hG : Guard r i F R Lg Inv n n M) (hI : InvOk lib sp Inv) (hIB : ∀ s, Inv s → BoxLive sp s)
    (hcnt : CountOn r i F tp o n M) (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    (hdo : DtorsOthers r i F K n M) (hbo : BoxOthers r i F sp box B n M) :
    AdvanceL r i n tb F (StartRd L i box tp dp p wp np nl num) (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o
      K B M 0 := by
  intro s m hmM hp hs hL
  cases hs with
  | entry common pc rsp rdi df boxW tls record count =>
  have hnw := common.stack.noWrap
  unfold NoWrap at hnw
  have hD : 80 ≤ startDepth rt := by unfold startDepth startFrames; omega
  have hfb : ∀ j < 88, InRange (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8)
      (sp - 80#64 + BitVec.ofNat 64 j) := by
    intro j hj
    unfold InRange
    bv_omega
  have hfr : ∀ q, InRange (sp - 80#64) 88 q →
      InRange (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8) q := fun q hq ↦ by
    obtain ⟨he, hlt⟩ := eq_add_of_inRange hq
    rw [he]; exact hfb _ hlt
  have hnwf : (sp - 80#64).toNat + 88 ≤ 2 ^ 64 := by bv_omega
  have hmf : Mapped s.data.dmem (sp - 80#64) 88 := fun j hj ↦ by
    obtain ⟨he, hlt⟩ := eq_add_of_inRange (hfb j hj)
    rw [he]; exact common.stack.mapped _ hlt
  have hpc0 : s.pc = Host.addrOf (k + 0) :=
    pc.trans (hpl.label (by decide +kernel :
      ProverX64V3Clmul.Runtime.ThreadStart.code[0]? = some (.label threadStartLabel)))
  have hu : ThreadStart.TEntry k (sp - 80#64) s :=
    ⟨hpc0, by rw [rsp]; exact (BitVec.sub_add_cancel sp 80#64).symm, hmf⟩
  have hw := eventually_keepOk (ThreadStart.head_run hpl hnwf hu)
  rcases frame_keep hsys hsp r i n hlib hy hG.prog (b := sp - 80#64) (len := 88)
      (fun q hq ↦ hstk q (hfr q hq)) (fun q hF hq ↦ hFW q (.inl (hstk q (hfr q hq))) hF)
      (fun q hq hd ↦ hap q (off_dtors hd) (hfr q hq))
      (Ok := StartPlace lib) (fun _ h ↦ .inr (.inl h.code)) (fun s h ↦ ⟨hI.code s h, h.not_lib hlib⟩) hw hp hmM with
    hrun | ⟨m', s', hm, hm', ⟨⟨hT, -, hrdi, hdf⟩, hso⟩, hp2, hq2, -, hst⟩
  · exact .inl hrun
  have hd := dkept_of hy hG.prog (fun q hq ↦ .inr fun hf ↦ hap q (off_dtors hq) (hfr q hf)) hp.1.1.1 hm' hq2 hst
  refine .inr (.inr ⟨1, s', m', by decide, hm, hm', hp2, ?_,
    StageLib.span (fun s h ↦ hIB s h.1) hdo hbo (by decide) hp.1.1.1 hm hm' hp2.1.1.2.1
      (ownOn_pure hsys hsp hst hd) hst hL⟩)
  have hoff : ∀ q, KO L i box tp dp p wp np nl num q → s'.data.dmem.get? q = s.data.dmem.get? q :=
    fun q hq ↦ hso q fun hf ↦ hap q hq.2 (hfr q hf)
  have hcnt' : Mapped s'.data.dmem tp 8 := mp_tr common.handle.cnt (by decide) fun q hq ↦
    hso q fun hf ↦ hap q (off_tp (in_wide hq (by decide))) (hfr q hf)
  have hmap' : Mapped s'.data.dmem (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8) := fun j hj ↦ by
    by_cases hf : InRange (sp - 80#64) 88 (sp - BitVec.ofNat 64 (startDepth rt) + BitVec.ofNat 64 j)
    · obtain ⟨he, hlt⟩ := eq_add_of_inRange hf
      rw [he]; exact hT.mapped _ hlt
    · rw [hso _ hf]; exact common.stack.mapped j hj
  have hcount : WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (1 + o m') := by
    have h := count_keep r i n hcnt (F₂ := fun q ↦ F q ∨ ¬ InRange (sp - 80#64) 88 q)
      (fun q hq ↦ .inr fun hf ↦ hap q (off_tp (in_wide hq (by decide))) (hfr q hf)) hown hp.1.1.1 1 count
      (m' - m) (by omega)
    rw [show m + (m' - m) = m' by omega] at h
    exact h hp2.1.1.2.1 hq2
  have hD' : Mapped s'.data.dmem (addrOf dtorsKeyLabel) 8 := mp_tr common.dtors (by decide) fun q hq ↦
    hso q fun hf ↦ hap q (off_dtors hq) (hfr q hf)
  exact StartAt.at8 hpl (common_tr hoff common htls hmap' hcnt' hD') hT.pc hT.rsp hT.rbp (hrdi.trans rdi)
    (hdf.trans df)
    (box_tr hoff boxW) (fresh_tr hoff htls tls) (record_tr hoff record) hcount

end

end ProverAsm.Threads.Start
