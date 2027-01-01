module

public import ProverAsm.Runtime.DispatchRt

/-!
# A function's heap between its calls

`Heap rt σb mb St old new txt σ d`: a run that began with the runtime at `σb` in `mb` has the runtime at `σ` in `d`.
It took back the blocks `old` that were live at the start, it holds the blocks `new`, and `txt` lists byte strings in
the new blocks. `St` are the bytes that the run writes besides its blocks, as its frame. `Base` are the bytes that the
runtime may change or hand out: its own at the start, the unmapped ones, and those of `old`.

- `Heap.init`: the start. `Heap.write`: the function's own writes. `Heap.call`: a call into the runtime.
- `Heap.malloc`, `.free`, `.take`: the calls of the allocator; `take` frees a block that was live at the start.
- `Heap.mem`: a byte that is neither `Base` nor `St` is as at the start.
- `Heap.dispatchRt`: the run is a call that dispatches and frees `old`, for a pool ready at the start.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (LiveSwap)

@[expose] public section

/-- The bytes that the runtime may change or hand out in a run from `σb`, `mb` that takes back `old`. -/
def HeapBase (σb : RtState) (mb : MachineData) (old : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop :=
  σb.own q ∨ (mb.dmem.get? q).isNone ∨ InRegions old q

/-- The byte string `t` lies in the block `b`. -/
def TxtIn (t : BitVec 64 × List UInt8) (b : BitVec 64 × Nat) : Prop :=
  ∃ o, t.1 = b.1 + BitVec.ofNat 64 o ∧ o + t.2.length ≤ b.2

theorem TxtIn.byte {t : BitVec 64 × List UInt8} {b : BitVec 64 × Nat} (h : TxtIn t b) {i : Nat}
    (hi : i < t.2.length) : InRange b.1 b.2 (t.1 + BitVec.ofNat 64 i) := by
  obtain ⟨o, ho, hl⟩ := h
  rw [ho, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_lt (by omega)

theorem TxtIn.self (b : BitVec 64 × Nat) (bs : List UInt8) (h : bs.length ≤ b.2) : TxtIn (b.1, bs) b :=
  ⟨0, (BitVec.add_zero _).symm, by simpa using h⟩

/-- A byte of a block, by its offset. -/
theorem exists_off {b : BitVec 64 × Nat} {q : BitVec 64} (h : InRange b.1 b.2 q) :
    ∃ i < b.2, q = b.1 + BitVec.ofNat 64 i := ⟨(q - b.1).toNat, h, eq_add_off.symm⟩

section
variable [Kraken.Labels] {rt : Runtime} {σb : RtState} {mb : MachineData} {St : BitVec 64 → Prop}
  {old new : List (BitVec 64 × Nat)} {txt : List (BitVec 64 × List UInt8)} {σ : RtState} {d : MachineData}

/-- **The heap of a run** (the file's header). -/
structure Heap (rt : Runtime) (σb : RtState) (mb : MachineData) (St : BitVec 64 → Prop)
    (old new : List (BitVec 64 × Nat)) (txt : List (BitVec 64 × List UInt8)) (σ : RtState) (d : MachineData) :
    Prop where
  rtAt : RtAt rt σ d.dmem
  thr : SameThreads σb σ
  kept : KeptOff (fun q => σb.own q ∨ InRegions old q) mb.dmem d.dmem
  same : SameOutside mb.dmem d.dmem (fun q => HeapBase σb mb old q ∨ St q)
  own : ∀ q, σ.own q → HeapBase σb mb old q
  live : LiveSwap σb σ old new
  base : ∀ b ∈ new, ∀ q, InRange b.1 b.2 q → HeapBase σb mb old q
  fresh : ∀ b ∈ new, ¬(b ∈ σb.live ∧ b ∉ old)
  txt : ∀ t ∈ txt, (∃ b ∈ new, TxtIn t b) ∧ BytesAt d.dmem t.1 t.2

/-- The run's own bytes besides its blocks: none that the runtime may change or hand out, none of a GOT slot. -/
def StOk (σb : RtState) (mb : MachineData) (old : List (BitVec 64 × Nat)) (St : BitVec 64 → Prop) : Prop :=
  ∀ q, St q → ¬HeapBase σb mb old q ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i

theorem Heap.init (h : RtAt rt σb mb.dmem) : Heap rt σb mb St [] [] [] σb mb where
  rtAt := h
  thr := ⟨rfl, rfl⟩
  kept := fun _ _ hs => hs
  same := fun _ _ => rfl
  own := fun _ hq => .inl hq
  live := fun _ => ⟨fun hb => .inl ⟨hb, List.not_mem_nil⟩, fun hb => hb.elim (·.1) fun hb => absurd hb List.not_mem_nil⟩
  base := fun _ hb => absurd hb List.not_mem_nil
  fresh := fun _ hb => absurd hb List.not_mem_nil
  txt := fun _ ht => absurd ht List.not_mem_nil

/-- A new block is live. -/
theorem Heap.mem_live (h : Heap rt σb mb St old new txt σ d) {b : BitVec 64 × Nat} (hb : b ∈ new) : b ∈ σ.live :=
  (h.live b).mpr (.inr hb)

/-- A byte of a new block is data memory and not the runtime's. -/
theorem Heap.blk (h : Heap rt σb mb St old new txt σ d) {b : BitVec 64 × Nat} (hb : b ∈ new) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) : (d.dmem.get? q).isSome ∧ ¬σ.own q := by
  obtain ⟨i, hi, rfl⟩ := exists_off hq
  exact ⟨(h.rtAt.2.1.2.2 b (h.mem_live hb)).1 i hi, h.rtAt.2.1.1 b (h.mem_live hb) i hi⟩

/-- **A byte that neither the runtime nor the run may change** is as at the start. -/
theorem Heap.mem (h : Heap rt σb mb St old new txt σ d) {q : BitVec 64} (hb : ¬HeapBase σb mb old q)
    (hs : ¬St q) : d.dmem.get? q = mb.dmem.get? q := h.same q fun h' => h'.elim hb hs

/-- **The function's own writes**, on its own bytes (`St`) and in its blocks, that keep data memory. `txt'` are strings
of `txt` that the writes miss, and new ones. -/
theorem Heap.write (h : Heap rt σb mb St old new txt σ d) (hS : StOk σb mb old St) {d' : MachineData}
    {W : BitVec 64 → Prop} (hso : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hW : ∀ q, W q → St q ∨ ∃ b ∈ new, InRange b.1 b.2 q) {txt' : List (BitVec 64 × List UInt8)}
    (ht : ∀ t ∈ txt', (t ∈ txt ∧ ∀ i < t.2.length, ¬W (t.1 + BitVec.ofNat 64 i)) ∨
      (∃ b ∈ new, TxtIn t b) ∧ BytesAt d'.dmem t.1 t.2) : Heap rt σb mb St old new txt' σ d' where
  rtAt := by
    refine ProverX64V3Clmul.Runtime.RtAt.of_same h.rtAt hk hso (fun q hq ho => ?_) fun l hl i hi hq => ?_
    · rcases hW q hq with hq | ⟨b, hb, hq⟩
      · exact (hS q hq).1 (h.own q ho)
      · exact (h.blk hb hq).2 ho
    · rcases hW _ hq with hq | ⟨b, hb, hq⟩
      · exact (hS _ hq).2 l hl i hi rfl
      · exact h.rtAt.2.2.2.1 b (h.mem_live hb) l hl i hi hq
  thr := h.thr
  kept := fun q hq hs => hk q (h.kept q hq hs)
  same := fun q hq => (hso q fun hw => hq ((hW q hw).elim .inr fun ⟨b, hb, hin⟩ => .inl (h.base b hb q hin))).trans
    (h.same q hq)
  own := h.own
  live := h.live
  base := h.base
  fresh := h.fresh
  txt := fun t ht' => by
    rcases ht t ht' with ⟨hm, hn⟩ | h'
    · exact ⟨(h.txt t hm).1, fun i hi => (hso _ (hn i hi)).trans ((h.txt t hm).2 i hi)⟩
    · exact h'

/-- A step that changes no memory. -/
theorem Heap.congr (h : Heap rt σb mb St old new txt σ d) (hS : StOk σb mb old St) {d' : MachineData}
    (he : d'.dmem = d.dmem) : Heap rt σb mb St old new txt σ d' :=
  h.write hS (W := fun _ => False) (fun q _ => by rw [he]) (fun q hq => by rw [he]; exact hq) (fun _ hq => hq.elim)
    fun _ ht => .inl ⟨ht, fun _ _ hq => hq⟩

/-- What is no data memory now is a byte that the runtime may change. -/
theorem Heap.none (h : Heap rt σb mb St old new txt σ d) {q : BitVec 64} (hq : (d.dmem.get? q).isNone) :
    HeapBase σb mb old q := by
  by_cases hb : HeapBase σb mb old q
  · exact hb
  · have hs : (mb.dmem.get? q).isSome := by
      cases he : mb.dmem.get? q with
      | none => exact absurd (.inr (.inl (by rw [he]; rfl))) hb
      | some _ => rfl
    have := h.kept q (fun h' => hb (h'.elim .inl fun h' => .inr (.inr h'))) hs
    rw [Option.isNone_iff_eq_none.mp hq] at this
    cases this

/-- **A call into the runtime.** `old'` are `old` and the blocks of the start that the call takes; what it is given
(`G`) lies in the run's bytes or in bytes that the runtime may change then, and it may unmap only the latter. -/
theorem Heap.call (h : Heap rt σb mb St old new txt σ d) {S : Nat} {σ' : RtState} {G Gr : BitVec 64 → Prop}
    {d' : MachineData} (hp : RtPostRel rt S σ σ' G Gr d d') {old' new' : List (BitVec 64 × Nat)}
    (hold : ∀ b ∈ old, b ∈ old') (hscr : ∀ q, scratch d S q → St q)
    (hG : ∀ q, G q → HeapBase σb mb old' q ∨ St q) (hGr : ∀ q, Gr q → HeapBase σb mb old' q)
    (hGo : ∀ q, G q → σ'.own q → HeapBase σb mb old' q) (hlive : LiveSwap σb σ' old' new')
    (hbase : ∀ b ∈ new', ∀ q, InRange b.1 b.2 q → HeapBase σb mb old' q)
    (hfresh : ∀ b ∈ new', ¬(b ∈ σb.live ∧ b ∉ old')) {txt' : List (BitVec 64 × List UInt8)}
    (ht : ∀ t ∈ txt', (∃ b ∈ new', TxtIn t b) ∧ ((t ∈ txt ∧ ∀ i < t.2.length, ¬scratch d S (t.1 + BitVec.ofNat 64 i) ∧
      ¬G (t.1 + BitVec.ofNat 64 i)) ∨ BytesAt d'.dmem t.1 t.2)) : Heap rt σb mb St old' new' txt' σ' d' := by
  have mono : ∀ {q}, HeapBase σb mb old q → HeapBase σb mb old' q := fun h' =>
    h'.imp_right (Or.imp_right fun ⟨b, hb, hq⟩ => ⟨b, hold b hb, hq⟩)
  have mapped : ∀ {q}, HeapBase σb mb old' q → (mb.dmem.get? q).isSome → σb.own q ∨ InRegions old' q := fun h' hs => by
    rcases h' with h' | h' | h'
    · exact .inl h'
    · exact absurd h' (not_none_of_some hs)
    · exact .inr h'
  refine ⟨⟨hp.2.1, hp.2.2.1, hp.2.2.2.2.2.1⟩,
    ⟨hp.2.2.2.2.2.2.1.trans h.thr.1, hp.2.2.2.2.2.2.2.trans h.thr.2⟩, fun q hq hs => ?_, fun q hq => ?_,
    fun q hq => ?_, hlive, hbase, hfresh, fun t ht' => ?_⟩
  · have hn : ¬HeapBase σb mb old' q := fun hb => hq (mapped hb hs)
    refine hp.1.2 q (fun h' => hn (h'.elim (fun h' => mono (h.own q h')) (hGr q))) (h.kept q (fun h' => ?_) hs)
    exact hn (mono (h'.elim .inl fun h' => .inr (.inr h')))
  · refine (hp.2.2.2.1 q fun h' => hq ?_).trans (h.same q fun h' => hq (h'.imp_left mono))
    rcases h' with h' | h' | h' | h'
    · exact .inl (mono (h.own q h'))
    · exact .inr (hscr q h')
    · exact hG q h'
    · exact .inl (mono (h.none h'))
  · rcases hp.2.2.2.2.1 q hq with h' | h' | h'
    · exact mono (h.own q h')
    · exact mono (h.none h')
    · exact hGo q h' hq
  · obtain ⟨hb, h' | h'⟩ := ht t ht'
    · refine ⟨hb, fun i hi => ?_⟩
      obtain ⟨⟨b, hbn, hin⟩, hby⟩ := h.txt t h'.1
      have hm := h.blk hbn (hin.byte hi)
      refine (hp.2.2.2.1 _ fun hc => ?_).trans (hby i hi)
      rcases hc with hc | hc | hc | hc
      · exact hm.2 hc
      · exact (h'.2 i hi).1 hc
      · exact (h'.2 i hi).2 hc
      · exact absurd hc (not_none_of_some hm.1)
    · exact ⟨hb, h'⟩

/-- A live block is no other block that shares a byte with it. -/
theorem Heap.off_block (h : Heap rt σb mb St old new txt σ d) {b b' : BitVec 64 × Nat} (hb : b ∈ σ.live)
    (hb' : b' ∈ σ.live) (hne : b ≠ b') {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬InRange b'.1 b'.2 q := fun hq' =>
  live_not_both h.rtAt.2.1 hb hb' hne hq hq'

/-- The run's own bytes are in no new block. -/
theorem Heap.st_off (h : Heap rt σb mb St old new txt σ d) (hS : StOk σb mb old St) {b : BitVec 64 × Nat}
    (hb : b ∈ new) {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬St q := fun hs => (hS q hs).1 (h.base b hb q hq)

/-- **`malloc`'s block**, or the null pointer. -/
theorem Heap.malloc (h : Heap rt σb mb St old new txt σ d) (hS : StOk σb mb old St) {S : Nat} {σ' : RtState}
    {d' : MachineData} {p : BitVec 64} {n : Nat} {al : BitVec 64 → Prop} (hn : 0 < n)
    (hp : Allocated rt S σ σ' d d' p n al Host.refuses) (hscr : ∀ q, scratch d S q → St q) :
    p = 0 ∧ Heap rt σb mb St old new txt σ' d' ∨
      p ≠ 0 ∧ al p ∧ Heap rt σb mb St old ((p, n) :: new) txt σ' d' ∧ ∀ q, InRange p n q → ¬St q := by
  obtain ⟨hpost, hc, -⟩ := hp
  have key : ∀ {new'}, (∀ b ∈ new, b ∈ new') → LiveSwap σb σ' old new' →
      (∀ b ∈ new', ∀ q, InRange b.1 b.2 q → HeapBase σb mb old q) → (∀ b ∈ new', ¬(b ∈ σb.live ∧ b ∉ old)) →
      Heap rt σb mb St old new' txt σ' d' := fun hsub hl hb hf =>
    h.call hpost (fun _ hb => hb) hscr (fun _ hq => hq.elim) (fun _ hq => hq.elim) (fun _ hq => hq.elim) hl hb hf
      fun t ht => by
        obtain ⟨⟨b, hbn, hin⟩, -⟩ := h.txt t ht
        exact ⟨⟨b, hsub b hbn, hin⟩, .inl ⟨ht, fun i hi =>
          ⟨fun hs => h.st_off hS hbn (hin.byte hi) (hscr _ hs), fun hq => hq⟩⟩⟩
  rcases hc with ⟨hp0, hl⟩ | ⟨hp0, hh, hal, hl⟩
  · exact .inl ⟨hp0, key (fun _ hb => hb) (fun b => by rw [hl]; exact h.live b) h.base h.fresh⟩
  · have hbyte : ∀ q, InRange p n q → HeapBase σb mb old q := fun q hq => by
      obtain ⟨i, hi, rfl⟩ := exists_off (b := (p, n)) hq
      rcases (hh.2.2 i hi).1 with h' | h' | h'
      · exact h.own _ h'
      · exact h.none h'
      · exact h'.elim
    refine .inr ⟨hp0, hal, key (fun _ hb => List.mem_cons_of_mem _ hb) (fun b => ?_) (fun b hb => ?_)
      (fun b hb => ?_), fun q hq hs => (hS q hs).1 (hbyte q hq)⟩
    · rw [hl, List.mem_cons, List.mem_cons, h.live b]
      tauto
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact hbyte
      · exact h.base b hb
    · rcases List.mem_cons.mp hb with rfl | hb
      · intro hc
        have hlv := (h.live (p, n)).mpr (.inl hc)
        have h0 := (hh.2.2 0 hn).1
        rcases h0 with h' | h' | h'
        · exact h.rtAt.2.1.1 _ hlv 0 hn h'
        · exact not_none_of_some ((h.rtAt.2.1.2.2 _ hlv).1 0 hn) h'
        · exact h'
      · exact h.fresh b hb

omit [Kraken.Labels] in
/-- The live blocks after one is erased. -/
theorem mem_live_erase {l : RtState} {dm : DataMem} (h : LiveApart l dm) {b x : BitVec 64 × Nat} (hb : b ∈ l.live) :
    x ∈ l.live.erase b ↔ x ∈ l.live ∧ x ≠ b := by
  have hp := (h.2.2 b hb).2.2.2.2.1
  have hy : ¬Apart b.1 b.2 b.1 b.2 := by
    unfold Apart
    omega
  by_cases hxy : x = b
  · subst hxy
    refine ⟨fun hm => ?_, fun h' => absurd rfl h'.2⟩
    have hpw : (x :: l.live.erase x).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
      (List.Perm.pairwise_iff (fun {a c} h' => by unfold Apart at *; omega) (List.perm_cons_erase hb)).mp h.2.1
    exact absurd ((List.pairwise_cons.mp hpw).1 x hm) hy
  · rw [List.mem_erase_of_ne hxy]
    exact ⟨fun h' => ⟨h', hxy⟩, fun h' => h'.1⟩

/-- **`free` of a new block** `b`. -/
theorem Heap.free (h : Heap rt σb mb St old new txt σ d) (hS : StOk σb mb old St) {S : Nat} {σ' : RtState}
    {d' : MachineData} {b : BitVec 64 × Nat} (hb : b ∈ new)
    (hp : RtPostRel rt S σ σ' (InRange b.1 b.2) (InRange b.1 b.2) d d') (hl : σ'.live = σ.live.erase b)
    (hscr : ∀ q, scratch d S q → St q) {new' : List (BitVec 64 × Nat)} (hnew : ∀ x, x ∈ new' ↔ x ∈ new ∧ x ≠ b)
    {txt' : List (BitVec 64 × List UInt8)} (ht : ∀ t ∈ txt', t ∈ txt ∧ ∃ x ∈ new', TxtIn t x) :
    Heap rt σb mb St old new' txt' σ' d' :=
  h.call hp (fun _ hb => hb) hscr (fun q hq => .inl (h.base b hb q hq)) (h.base b hb) (fun q hq _ => h.base b hb q hq)
    (fun x => by
      rw [hl, mem_live_erase h.rtAt.2.1 (h.mem_live hb), h.live x, hnew]
      have hf := h.fresh b hb
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact .inl h1
        · exact .inr ⟨h1, h2⟩
      · rintro (h1 | h1)
        · exact ⟨.inl h1, fun he => hf (he ▸ h1)⟩
        · exact ⟨.inr h1.1, h1.2⟩)
    (fun x hx => h.base x ((hnew x).mp hx).1) (fun x hx => h.fresh x ((hnew x).mp hx).1) fun t ht' => by
      obtain ⟨hm, x, hx, hin⟩ := ht t ht'
      have hx' := (hnew x).mp hx
      exact ⟨⟨x, hx, hin⟩, .inl ⟨hm, fun i hi => ⟨fun hs => h.st_off hS hx'.1 (hin.byte hi) (hscr _ hs),
        h.off_block (h.mem_live hx'.1) (h.mem_live hb) hx'.2 (hin.byte hi)⟩⟩⟩

/-- **`free` of a block `b` that was live at the start.** -/
theorem Heap.take (h : Heap rt σb mb St old new txt σ d) (hS : StOk σb mb old St) {S : Nat} {σ' : RtState}
    {d' : MachineData} {b : BitVec 64 × Nat} (hb : b ∈ σb.live) (hbo : b ∉ old)
    (hp : RtPostRel rt S σ σ' (InRange b.1 b.2) (InRange b.1 b.2) d d') (hl : σ'.live = σ.live.erase b)
    (hscr : ∀ q, scratch d S q → St q) : Heap rt σb mb St (b :: old) new txt σ' d' := by
  have hlv : b ∈ σ.live := (h.live b).mpr (.inl ⟨hb, hbo⟩)
  have hne : ∀ x ∈ new, x ≠ b := fun x hx he => h.fresh x hx (he ▸ ⟨hb, hbo⟩)
  have hB : ∀ q, InRange b.1 b.2 q → HeapBase σb mb (b :: old) q := fun q hq =>
    .inr (.inr ⟨b, List.mem_cons_self, hq⟩)
  refine h.call hp (fun _ hb => List.mem_cons_of_mem _ hb) hscr (fun q hq => .inl (hB q hq)) hB (fun q hq _ => hB q hq)
    (fun x => ?_) (fun x hx q hq => (h.base x hx q hq).imp_right (Or.imp_right fun ⟨y, hy, hq⟩ =>
      ⟨y, List.mem_cons_of_mem _ hy, hq⟩)) (fun x hx hc => h.fresh x hx ⟨hc.1,
          fun h' => hc.2 (List.mem_cons_of_mem _ h')⟩)
    fun t ht => ?_
  · rw [hl, mem_live_erase h.rtAt.2.1 hlv, h.live x, List.mem_cons, not_or]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact .inl ⟨h1.1, h2, h1.2⟩
      · exact .inr h1
    · rintro (h1 | h1)
      · exact ⟨.inl ⟨h1.1, h1.2.2⟩, h1.2.1⟩
      · exact ⟨.inr h1, hne x h1⟩
  · obtain ⟨⟨x, hx, hin⟩, -⟩ := h.txt t ht
    exact ⟨⟨x, hx, hin⟩, .inl ⟨ht, fun i hi => ⟨fun hs => h.st_off hS hx (hin.byte hi) (hscr _ hs),
      h.off_block (h.mem_live hx) hlv (hne x hx) (hin.byte hi)⟩⟩⟩

/-- **The run as a call that dispatches** and frees `old`, for a pool that is ready at the start: the bytes that the
pool reads are none of the run's and in no block of `old`, which holds no line of a scratch and no thread's record. -/
theorem Heap.dispatchRt (h : Heap rt σb mb St old new txt σ d) {T : Nat} {pool wp cell : BitVec 64}
    {sc : Scratches} (hr : PoolReady σb T pool wp cell sc mb.dmem)
    (hrd : ∀ q, PoolReads pool wp T cell sc.tbs sc.off mb.dmem q → ¬σb.own q ∧ ¬St q ∧ ¬InRegions old q)
    (hlines : ∀ i < T, 0 < (sc.lines i).2 → lineBlock (sc.lines i) ∉ old)
    (hcells : ∀ i < T, ∀ q, TlsByte sc i q → ¬InRegions old q)
    (hpool : ∀ q, PoolMem pool wp T mb.dmem q → ¬InRegions old q)
    (hrec : ∀ i, 0 < i → i < T → (σb.thr i, threadBytes) ∉ old)
    (hid : ∀ q, IdMem T sc.tbs q → ¬σb.own q ∧ ¬St q ∧ ¬InRegions old q) :
    DispatchRt rt σb σ pool wp cell T sc old sc.lines mb d :=
  DispatchRt.of_swap h.rtAt hr h.thr h.kept (fun q hq hs => h.mem (fun hb => by
      rcases hb with hb | hb | hb
      · exact (hrd q hq).1 hb
      · exact not_none_of_some hs hb
      · exact (hrd q hq).2.2 hb) (hrd q hq).2.1)
    h.live (fun b hb _ q hq => h.base b hb q hq) h.own hlines hcells hpool hrec fun q hq => h.mem (fun hb => by
      have hq0 := hq
      obtain ⟨i, -, hi, hq'⟩ := hq
      rcases hb with hb | hb | hb
      · exact (hid q hq0).1 hb
      · exact not_none_of_some (PoolReady.tlsByte hr hi (.inr (.inl hq'))).1 hb
      · exact (hid q hq0).2.2 hb) (hid q hq).2.1

end

end

end ProverAsm.Runtime
