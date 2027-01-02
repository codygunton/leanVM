module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.Tasks

/-!
# What a table's resize keeps (x86-64)

After the tasks, a table's dispatch resizes the table's chunks to `end.div_ceil(2^14)` (`chunksOf`): `do_reserve_and_handle` if
the chunks' buffer is short, then `malloc` for each new chunk, whose `Vec` it writes in the buffer. This module has the resize's
state (`AState`) and how it goes through each of these calls (`AState.malloc`, `AState.of_reserve`), for any table.

THE OLD BUFFER. `do_reserve_and_handle` may move the chunks' buffer: `realloc` or `free` then takes the old one, and may unmap
it. So `AState.kept` says that a byte of the resize's start is still mapped only if it was neither the runtime's nor in the old
buffer. After that call nothing reads the old buffer: the code reads the new one, and `AState.ents` compares it with the old
buffer's bytes in the START's memory. Bytes that are `Fresh` (the runtime's at the start, unmapped there, or the old buffer's)
are what the runtime may own or hand out since.

These are the forms for all six tables. `Trace.Append.AState`, `RsRt`, `RHyp`, `RInit` and their lemmas, of the same names, are
the `SET` table's: they say nothing of the live blocks, of what may be unmapped or of the threads.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

variable [Host]

/-- **What the resize keeps**, the runtime at `σ`: the runtime's state; the frame and the stack
below it (`low`) and the chunks' header data memory that the runtime does not own and no live block
holds; the bytes `K` as at the dispatch's entry `m0`, data memory, not the runtime's and in no live
block. -/
structure RsRt (rt : Runtime) (S : Nat) (m0 : MachineData) (F : BitVec 64) (K : BitVec 64 → Prop)
    (hb : BitVec 64) (σ : RtState) (d : DataMem) : Prop where
  rt : RtAt rt σ d
  lowOk : ∀ q, low F S q → (d.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InLive σ q
  hdrOk : ∀ q, hdr hb q → (d.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InLive σ q
  keep : ∀ q, K q → d.get? q = m0.dmem.get? q ∧ (m0.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InLive σ q

/-- The resize's facts about its places, none of them memory: the frame's place, the runtime's GOT
slots apart from the frame, the stack and the header, the header apart from the frame, the bytes
`K` apart from both. -/
structure RHyp (S : Nat) (F : BitVec 64) (K : BitVec 64 → Prop) (hb : BitVec 64) : Prop where
  frame : FrameFit S F
  got : GotApart (F - BitVec.ofNat 64 (S + 8)) (S + 176)
  gotHdr : GotApart hb 24
  hdrNw : NoWrap hb 24
  hdrLow : ∀ q, hdr hb q → ¬ low F S q
  keepLow : ∀ q, K q → ¬ low F S q
  keepHdr : ∀ q, K q → ¬ hdr hb q

omit [Host] in
/-- **A byte that the runtime may own or hand out since the resize's start**: its own there, unmapped there, or the old
chunks' buffer's. -/
abbrev _root_.ProverX64V3Clmul.Trace.Append.RCtx.Fresh (X : RCtx) (q : BitVec 64) : Prop :=
  X.σ0.own q ∨ (X.d0.get? q).isNone ∨ InRegions (X.hc0.block 24) q

/-- **The resize's state**, the runtime at `σ`, the chunks' `Vec` `hc`, `j` chunks of pointers `cp`,
the header's length `len`, in memory `d`: what the resize keeps; the frame from `F` as at the start; the
header; room for `end`'s chunks; the buffer live; the chunks below `j`, the new ones (from `c0`)
`{2^14, cp c, 0}`, each a live block of `cb` bytes; every block live at the start but the
buffer still live, apart from the buffer, with its bytes; the new chunks none of those blocks'.
Against the resize's start (the runtime at `X.σ0`, memory `X.d0`): every live block but the buffer still live (`blk`); the runtime
owning only `Fresh` bytes (`ownR`), and a block live since made of them (`growR`); memory changed only in the frame and the
stack below it (`low`), the header, and `Fresh` bytes (`same`); each chunk's bytes none of the buffer's nor another chunk's
(`sep`); the entries of the table's `c0` chunks (capacity, pointer, length) the start's (`ents`); a byte unmapped only if it was
the runtime's or the old buffer's (`kept`); the same threads; the buffer the start's, or not at `0` and 8-byte aligned (`bufAl`);
a new chunk as `malloc` hands it out, not at `0` and aligned (`newAl`). -/
structure AState (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (σ : RtState) (hc : VecHdr) (cp : Nat → BitVec 64) (j len : Nat) (d : DataMem) : Prop where
  rs : RsRt rt S m0 X.F K X.hb σ d
  frame : ∀ q, InRange X.F 168 q → d.get? q = X.d0.get? q
  vec : RawVecAt d (X.hb) hc
  len : WordAt d (X.hb + 16#64) 8 len
  capC : chunksOf X.E ≤ hc.cap.toNat
  jle : j ≤ chunksOf X.E
  cap63 : 24 * hc.cap.toNat < 2 ^ 63
  live : BlocksLive σ d (hc.block 24)
  old : ∀ c < X.c0, cp c = X.cp0 c
  ptrs : ∀ c < j, WordAt d (centry hc.ptr c + 8#64) 8 (cp c).toNat
  fresh : ∀ c, X.c0 ≤ c → c < j →
    WordAt d (centry hc.ptr c) 8 16384 ∧ WordAt d (centry hc.ptr c + 16#64) 8 0
  chunks : ∀ c < j, (cp c, X.cb) ∈ σ.live
  fixed : ∀ q, InLive X.σ0 q → ¬ InRegions (X.hc0.block 24) q →
    InLive σ q ∧ ¬ InRegions (hc.block 24) q ∧ d.get? q = X.d0.get? q
  new : ∀ c, X.c0 ≤ c → c < j → ∀ q, InRange (cp c) X.cb q → InLive X.σ0 q →
    InRegions (X.hc0.block 24) q
  blk : ∀ b ∈ X.σ0.live, b ∉ X.hc0.block 24 → b ∈ σ.live
  ownR : ∀ q, σ.own q → X.Fresh q
  growR : ∀ b ∈ σ.live, b ∉ X.σ0.live → ∀ q, InRange b.1 b.2 q →
    X.Fresh q
  same : SameOutside X.d0 d (fun q ↦ low X.F S q ∨ hdr X.hb q ∨ X.Fresh q)
  sep : ∀ c < j, ∀ q, InRange (cp c) X.cb q → ¬ InRegions (hc.block 24) q ∧
    ∀ c' < j, c' ≠ c → ¬ InRange (cp c') X.cb q
  ents : ∀ c < X.c0, c < chunksOf X.E → ∀ i < 24,
    d.get? (centry hc.ptr c + BitVec.ofNat 64 i) = X.d0.get? (centry X.hc0.ptr c + BitVec.ofNat 64 i)
  kept : KeptOff (fun q ↦ X.σ0.own q ∨ InRegions (X.hc0.block 24) q) X.d0 d
  threads : SameThreads X.σ0 σ
  bufAl : hc = X.hc0 ∨ (hc.ptr ≠ 0 ∧ hc.ptr.toNat % 8 = 0)
  newAl : ∀ c, X.c0 ≤ c → c < j → cp c ≠ 0 ∧ MallocAligned X.cb (cp c)

/-- The resize's start in memory `d`, at `σ0` and `hc0`: what the resize keeps; the chunks' `Vec`'s
header, the table's `c0` chunks within the capacity, its buffer live, the chunks' pointers `cp0`,
each a live block of `2^14` rows other than the buffer. -/
structure RInit (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (d : DataMem) : Prop where
  rs : RsRt rt S m0 X.F K X.hb X.σ0 d
  vec : RawVecAt d (X.hb) X.hc0
  len : WordAt d (X.hb + 16#64) 8 X.c0
  c0cap : X.c0 ≤ X.hc0.cap.toNat
  cap63 : 24 * X.hc0.cap.toNat < 2 ^ 63
  live : BlocksLive X.σ0 d (X.hc0.block 24)
  ptrs : ∀ c < X.c0, WordAt d (centry X.hc0.ptr c + 8#64) 8 (X.cp0 c).toNat
  chunks : ∀ c < X.c0, (X.cp0 c, X.cb) ∈ X.σ0.live
  chunkNe : ∀ c < X.c0, (X.cp0 c, X.cb) ≠ (X.hc0.ptr, 24 * X.hc0.cap.toNat)
  inj : ∀ c c', c < X.c0 → c' < X.c0 → c ≠ c' → X.cp0 c ≠ X.cp0 c'

end

public section

/-- **Fresh bytes across a runtime call**: if the runtime at `σ` owns only bytes `Fr` and every block
live since `σ0` is made of them, and the call from `σ` to `σ'` owns only what `σ` owned or `Fr`, and
hands out only blocks of such bytes, then the same holds at `σ'`. -/
theorem fresh_step {σ0 σ σ' : RtState} {Fr : BitVec 64 → Prop} (hown : ∀ q, σ.own q → Fr q)
    (hgrow : ∀ b ∈ σ.live, b ∉ σ0.live → ∀ q, InRange b.1 b.2 q → Fr q)
    (hown' : ∀ q, σ'.own q → σ.own q ∨ Fr q)
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → σ.own q ∨ Fr q) :
    (∀ q, σ'.own q → Fr q) ∧ ∀ b ∈ σ'.live, b ∉ σ0.live → ∀ q, InRange b.1 b.2 q → Fr q :=
  ⟨fun q h ↦ (hown' q h).elim (hown q) id, fun b hb hb0 q hq ↦ by
    by_cases hbs : b ∈ σ.live
    · exact hgrow b hbs hb0 q hq
    · exact (hnew b hb hbs q hq).elim (hown q) id⟩

/-- A byte unmapped after a change of memory that keeps data memory was unmapped before. -/
theorem kept_isNone {d d' : DataMem} (hk : Kept d d') {q : BitVec 64} (h : (d'.get? q).isNone) :
    (d.get? q).isNone := by
  cases e : d.get? q with
  | none => rfl
  | some v =>
    have := hk q (by rw [e]; rfl)
    rw [Option.isNone_iff_eq_none] at h
    rw [h] at this; cases this

theorem frame_low {S : Nat} {F : BitVec 64} (h : FrameFit S F) {i : Nat} (hi : i < 176) :
    low F S (F - 8#64 + BitVec.ofNat 64 i) := low_of_frame h (inRange_off0 hi (by decide))

section
variable [Host]

/-- **What the resize keeps survives** a change of memory outside the frame and the stack, the
header and the live blocks that keeps data memory mapped. -/
theorem RsRt.of_agree {rt : Runtime} {S : Nat} {m0 : MachineData} {F : BitVec 64}
    {K : BitVec 64 → Prop} {hb : BitVec 64} {σ : RtState} {d d' : DataMem}
    (hr : RsRt rt S m0 F K hb σ d) (hy : RHyp S F K hb) (hk : Kept d d')
    (hag : ∀ q, ¬ low F S q → ¬ hdr hb q → ¬ InLive σ q → d'.get? q = d.get? q) :
    RsRt rt S m0 F K hb σ d' := by
  obtain ⟨⟨hinv, hla, hgs⟩, hlow, hhdr, hkeep⟩ := hr
  have hown : ∀ q, σ.own q → d'.get? q = d.get? q := fun q hq ↦
    hag q (fun h ↦ (hlow q h).2.1 hq) (fun h ↦ (hhdr q h).2.1 hq) fun h ↦ h.not_own hla hq
  refine ⟨⟨rt.inv_frame σ d d' hinv hown, ⟨hla.1, hla.2.1, fun b hb ↦ ?_⟩, ⟨fun l hl ↦ ?_, hgs.2⟩⟩,
    fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hla.2.2 b hb
    exact ⟨fun i hi ↦ hk _ (h1 i hi), h2, h3⟩
  · obtain ⟨hw, hnw, hno⟩ := hgs.1 l hl
    refine ⟨hw.of_agree fun i hi ↦ hag _ (hy.got l hl i hi) (hy.gotHdr l hl i hi) ?_, hnw, hno⟩
    rintro ⟨b, hb, hin⟩
    exact hgs.2.1 b hb l hl i hi hin
  · obtain ⟨h1, h2, h3⟩ := hlow q hq
    exact ⟨hk q h1, h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := hhdr q hq
    exact ⟨hk q h1, h2, h3⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hkeep q hq
    exact ⟨(hag q (hy.keepLow q hq) (hy.keepHdr q hq) h4).trans h1, h2, h3, h4⟩

/-- **A call's runtime precondition**, RSP at the return slot `F - 8`. -/
theorem RsRt.rtPre {rt : Runtime} {S : Nat} {m0 : MachineData} {F : BitVec 64}
    {K : BitVec 64 → Prop} {hb : BitVec 64} {σ : RtState} {m : MachineData}
    (hr : RsRt rt S m0 F K hb σ m.dmem) (hy : RHyp S F K hb) (hrsp : rspOf m = F - 8#64) :
    RtPre rt S σ m := by
  have hF := hy.frame
  have hfb := hF.fb
  have hlo := hF.lo
  have hsl : ∀ q, scratchRet m S q → low F S q := fun q hq ↦ by
    unfold scratchRet at hq
    rw [hrsp] at hq
    exact stack_low hF hq
  refine ⟨⟨by rw [hrsp, hfb]; omega, by rw [hrsp, hfb]; have := hF.hi; omega, fun i hi ↦ ?_⟩,
    hr.rt.1, hr.rt.2.1, fun q hq ↦ (hr.lowOk q (hsl q hq)).2.1, hr.rt.2.2,
    fun l hl i hi hin ↦ hy.got l hl i hi (hsl _ hin)⟩
  rw [hrsp]
  exact (hr.lowOk _ (stack_low hF (inRange_off0 hi (by have := F.isLt; omega)))).1

/-- What an allocation hands out: bytes that were the runtime's or unmapped, so none of them the
frame's, the header's, `K`'s or a live block's. -/
theorem RsRt.not_handed {rt : Runtime} {S : Nat} {m0 : MachineData} {F : BitVec 64}
    {K : BitVec 64 → Prop} {hb : BitVec 64} {σ : RtState} {d : DataMem}
    (hr : RsRt rt S m0 F K hb σ d) {q : BitVec 64}
    (h : σ.own q ∨ (d.get? q).isNone) :
    ¬ low F S q ∧ ¬ hdr hb q ∧ ¬ K q ∧ ¬ InLive σ q := by
  have hn : ∀ {q : BitVec 64}, (d.get? q).isSome → ¬ σ.own q → ¬ (σ.own q ∨ (d.get? q).isNone) :=
    fun hs ho h ↦ h.elim ho (isSome_not_isNone hs)
  refine ⟨fun hl ↦ hn (hr.lowOk q hl).1 (hr.lowOk q hl).2.1 h,
    fun hh ↦ hn (hr.hdrOk q hh).1 (hr.hdrOk q hh).2.1 h, fun hk ↦ ?_, fun hl ↦ ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := hr.keep q hk
    exact hn (by rw [h1]; exact h2) h3 h
  · exact hn (hl.mapped hr.rt.2.1) (hl.not_own hr.rt.2.1) h

/-- **After `malloc`** of `n` bytes at the return slot `F - 8`, which returned `p`: what the resize
keeps, at the runtime's new state; the live blocks' bytes, the frame's and the header's as they were;
the live blocks still live; a block handed out live, and none of the frame's, header's, `K`'s or
an old live block's bytes. -/
theorem RsRt.malloc {rt : Runtime} {S : Nat} {m0 : MachineData} {F : BitVec 64}
    {K : BitVec 64 → Prop} {hb : BitVec 64} {σ σ' : RtState} {m m' : MachineData} {p : BitVec 64}
    {n : Nat} {al : BitVec 64 → Prop} (hr : RsRt rt S m0 F K hb σ m.dmem) (hy : RHyp S F K hb)
    (hrsp : rspOf m = F - 8#64) {why : Prop} (ha : Allocated rt S σ σ' m m' p n al why) :
    RsRt rt S m0 F K hb σ' m'.dmem ∧
      (∀ q, ¬ σ.own q → (m.dmem.get? q).isSome → ¬ low F S q → m'.dmem.get? q = m.dmem.get? q) ∧
      (∀ q, InRange (F - 8#64) 176 q → m'.dmem.get? q = m.dmem.get? q) ∧
      (∀ q, hdr hb q → m'.dmem.get? q = m.dmem.get? q) ∧
      (∀ b ∈ σ.live, b ∈ σ'.live) ∧
      (p ≠ 0 → (p, n) ∈ σ'.live ∧ ∀ i < n, ¬ low F S (p + BitVec.ofNat 64 i) ∧
        ¬ hdr hb (p + BitVec.ofNat 64 i) ∧ ¬ K (p + BitVec.ofNat 64 i) ∧
        ¬ InLive σ (p + BitVec.ofNat 64 i)) := by
  obtain ⟨⟨hsv, hinv', hla', hso, hown', hgs'⟩, hcase⟩ := ha
  have hF := hy.frame
  have hscr : ∀ q, scratch m S q → low F S q := fun q hq ↦
    stack_low hF (by unfold scratch at hq; rw [hrsp] at hq; unfold InRange at hq ⊢; omega)
  -- A byte of data memory that is neither the runtime's nor on the stack is kept.
  have hkeep : ∀ q, ¬ σ.own q → (m.dmem.get? q).isSome → ¬ low F S q →
      m'.dmem.get? q = m.dmem.get? q := fun q h1 h2 h3 ↦
    hso q fun h ↦ by
      rcases h with h | h | h | h
      · exact h1 h
      · exact h3 (hscr q h)
      · exact h
      · exact isSome_not_isNone h2 h
  have hown : ∀ q, (m.dmem.get? q).isSome → ¬ σ.own q → ¬ σ'.own q := fun q h1 h2 h ↦ by
    rcases hown' q h with h | h | h
    · exact h2 h
    · exact isSome_not_isNone h1 h
    · exact h
  -- The live blocks of `σ'`: `σ`'s, and a block handed out.
  have hlive : ∀ q, InLive σ' q → InLive σ q ∨ σ.own q ∨ (m.dmem.get? q).isNone := by
    rintro q ⟨b, hb, hin⟩
    rcases hcase with ⟨-, e⟩ | ⟨-, ⟨-, -, hh⟩, -, e⟩
    · rw [e.1] at hb
      exact .inl ⟨b, hb, hin⟩
    · rw [e] at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [addr_of_sub p q]
        rcases (hh _ hin).1 with h | h | h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
        · exact h.elim
      · exact .inl ⟨b, hb, hin⟩
  have hnl : ∀ q, (m.dmem.get? q).isSome → ¬ σ.own q → ¬ InLive σ q → ¬ InLive σ' q :=
    fun q h1 h2 h3 h ↦ by
      rcases hlive q h with h | h | h
      · exact h3 h
      · exact h2 h
      · exact isSome_not_isNone h1 h
  have hsub : ∀ b ∈ σ.live, b ∈ σ'.live := fun b hb ↦ by
    rcases hcase with ⟨-, e⟩ | ⟨-, -, -, e⟩
    · rw [e.1]; exact hb
    · rw [e]; exact List.mem_cons_of_mem _ hb
  refine ⟨⟨⟨hinv', hla', hgs'.1⟩, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩,
    hkeep, fun q hq ↦ ?_, fun q hq ↦ ?_, hsub, fun hp ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hr.lowOk q hq
    exact ⟨hsv.2 q (fun h ↦ h.elim h2 False.elim) h1, hown q h1 h2, hnl q h1 h2 h3⟩
  · obtain ⟨h1, h2, h3⟩ := hr.hdrOk q hq
    exact ⟨hsv.2 q (fun h ↦ h.elim h2 False.elim) h1, hown q h1 h2, hnl q h1 h2 h3⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hr.keep q hq
    have hm : (m.dmem.get? q).isSome := by rw [h1]; exact h2
    exact ⟨(hkeep q h3 hm (hy.keepLow q hq)).trans h1, h2, hown q hm h3, hnl q hm h3 h4⟩
  · have hl := low_of_frame hF hq
    obtain ⟨h1, h2, -⟩ := hr.lowOk q hl
    refine hso q fun h ↦ ?_
    rcases h with h | h | h | h
    · exact h2 h
    · unfold scratch at h
      rw [hrsp] at h
      have := hF.stack_toNat
      have := hF.fb
      have := hF.hi
      have := hF.lo
      rw [inRange_iff (by omega)] at hq
      rw [inRange_iff (by omega)] at h
      omega
    · exact h
    · exact isSome_not_isNone h1 h
  · obtain ⟨h1, h2, -⟩ := hr.hdrOk q hq
    exact hkeep q h2 h1 (hy.hdrLow q hq)
  · rcases hcase with ⟨e, -⟩ | ⟨-, ⟨-, -, hh⟩, -, e⟩
    · exact absurd e hp
    · refine ⟨by rw [e]; exact List.mem_cons_self, fun i hi ↦ ?_⟩
      rcases (hh i hi).1 with h | h | h
      · exact hr.not_handed (.inl h)
      · exact hr.not_handed (.inr h)
      · exact h.elim

/-! ### The state -/

/-- A frame word of the start, in the state. -/
theorem AState.word {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {j len : Nat} {d : DataMem}
    (hs : AState rt S m0 K X σ hc cp j len d) (hF : FrameFit S X.F) {o v : Nat} (ho : o + 8 ≤ 168)
    (hw : WordAt X.d0 (slot X.F o) 8 v) : WordAt d (slot X.F o) 8 v :=
  hw.of_agree fun i hi ↦ hs.frame _ (slot_inRange (by omega) hF.hi)

/-- **The state survives** a change of memory below the frame (the return slot, the stack) that
keeps data memory mapped. -/
theorem AState.of_low {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {j len : Nat} {m m' : DataMem}
    (hs : AState rt S m0 K X σ hc cp j len m) (hy : RHyp S X.F K X.hb) (hk : Kept m m')
    (hag : ∀ q, ¬ low X.F S q ∨ InRange X.F 168 q → m'.get? q = m.get? q) :
    AState rt S m0 K X σ hc cp j len m' := by
  have hnl : ∀ q, InLive σ q → m'.get? q = m.get? q := fun q h ↦
    hag q (.inl fun hl ↦ (hs.rs.lowOk q hl).2.2 h)
  have hh : ∀ q, hdr X.hb q → m'.get? q = m.get? q := fun q h ↦ hag q (.inl (hy.hdrLow q h))
  have hhw : ∀ {a v}, (∀ i < 8, hdr X.hb (a + BitVec.ofNat 64 i)) → WordAt m a 8 v →
      WordAt m' a 8 v := fun ha hw ↦ hw.of_agree fun i hi ↦ hh _ (ha i hi)
  have hbw : ∀ {a v}, (∀ i < 8, InRegions (hc.block 24) (a + BitVec.ofNat 64 i)) →
      WordAt m a 8 v → WordAt m' a 8 v := fun ha hw ↦
    hw.of_agree fun i hi ↦ hnl _ (inLive_of_block hs.live (ha i hi))
  have hcap := hs.cap63
  have hcC := hs.capC
  have hjl := hs.jle
  have hHd : ∀ {o i : Nat}, o + i < 24 → hdr X.hb (X.hb + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun h ↦ by unfold hdr; rw [add_ofNat_add_ofNat]; exact inRange_off0 h (by decide)
  have e80 : X.hb + 16#64 = X.hb + BitVec.ofNat 64 16 := rfl
  have e72 : X.hb + 8#64 = X.hb + BitVec.ofNat 64 8 := rfl
  refine ⟨hs.rs.of_agree hy hk fun q h1 _ _ ↦ hag q (.inl h1),
    fun q hq ↦ (hag q (.inr hq)).trans (hs.frame q hq),
    ⟨hhw (fun i hi ↦ by simpa only [add_ofNat_zero] using hHd (o := 0) (i := i) (by omega)) hs.vec.1,
      hhw (fun i hi ↦ by rw [e72]; exact hHd (by omega)) hs.vec.2⟩,
    hhw (fun i hi ↦ by rw [e80]; exact hHd (by omega)) hs.len, hs.capC, hs.jle, hs.cap63,
    fun b hb ↦ ⟨(hs.live b hb).1, fun i hi ↦ hk _ ((hs.live b hb).2.1 i hi), (hs.live b hb).2.2⟩,
    hs.old, fun c hcj ↦ hbw (fun i hi ↦ ?_) (hs.ptrs c hcj),
    fun c h0 hcj ↦ ⟨hbw (fun i hi ↦ ?_) (hs.fresh c h0 hcj).1, hbw (fun i hi ↦ ?_) (hs.fresh c h0 hcj).2⟩,
    hs.chunks, fun q h1 h2 ↦ ?_, hs.new, hs.blk, hs.ownR, hs.growR,
    fun q hq ↦ (hag q (.inl fun h ↦ hq (.inl h))).trans (hs.same q hq), hs.sep,
    fun c h1 h2 i hi ↦ (hnl _ (inLive_of_block hs.live (centry_inBlock (by omega) hi hcap))).trans
      (hs.ents c h1 h2 i hi), fun q hn hm ↦ hk q (hs.kept q hn hm), hs.threads, hs.bufAl, hs.newAl⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
    exact centry_inBlock (by omega) (by omega) hcap
  · rw [← add_ofNat_zero (centry hc.ptr c), add_ofNat_add_ofNat]
    exact centry_inBlock (by omega) (by omega) hcap
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat]
    exact centry_inBlock (by omega) (by omega) hcap
  · obtain ⟨h3, h4, h5⟩ := hs.fixed q h1 h2
    exact ⟨h3, h4, (hnl q h3).trans h5⟩

/-- **Chunk `j` added at `p`**, a block whose bytes were in no block live before `malloc` handed it
out: each chunk's bytes are still none of the buffer's nor another chunk's. -/
theorem AState.sep_step {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    {σ σ' : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {j len len' : Nat} {d d' : DataMem}
    (hs1 : AState rt S m0 K X σ hc cp j len d) (hs2 : AState rt S m0 K X σ' hc cp j len' d')
    {p : BitVec 64}
    (hpn : ∀ i < X.cb, ¬ low X.F S (p + BitVec.ofNat 64 i) ∧ ¬ hdr X.hb (p + BitVec.ofNat 64 i) ∧
      ¬ K (p + BitVec.ofNat 64 i) ∧ ¬ InLive σ (p + BitVec.ofNat 64 i))
    {c : Nat} (hcj : c < j + 1) {q : BitVec 64}
    (hq : InRange ((fun c ↦ if c = j then p else cp c) c) X.cb q) :
    ¬ InRegions (hc.block 24) q ∧
      ∀ c' < j + 1, c' ≠ c → ¬ InRange ((fun c ↦ if c = j then p else cp c) c') X.cb q := by
  have hnl : ∀ {q : BitVec 64}, InRange p X.cb q → ¬ InLive σ q := fun {q} h ↦ by
    have := (hpn (q - p).toNat h).2.2.2
    rwa [← addr_of_sub p q] at this
  by_cases hcj' : c = j
  · subst hcj'
    simp only [↓reduceIte] at hq
    refine ⟨fun hb ↦ hnl hq (inLive_of_block hs1.live hb), fun c' hc' hne hin ↦ ?_⟩
    simp only [hne, ↓reduceIte] at hin
    exact hnl hq ⟨_, hs1.chunks c' (by omega), hin⟩
  · simp only [hcj', ↓reduceIte] at hq
    refine ⟨(hs2.sep c (by omega) q hq).1, fun c' hc' hne hin ↦ ?_⟩
    by_cases hc'j : c' = j
    · simp only [hc'j, ↓reduceIte] at hin
      exact hnl hin ⟨_, hs1.chunks c (by omega), hq⟩
    · simp only [hc'j, ↓reduceIte] at hin
      exact (hs2.sep c (by omega) q hq).2 c' (by omega) hne hin

/-- A byte unmapped since the start, or already there, is `Fresh`. -/
theorem AState.none_fresh {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {j len : Nat} {d : DataMem}
    (hs : AState rt S m0 K X σ hc cp j len d) {q : BitVec 64} (h : (d.get? q).isNone) : X.Fresh q := by
  by_contra hn
  refine isSome_not_isNone (hs.kept q (fun hw ↦ hn (hw.imp_right .inr)) ?_) h
  rw [← Option.not_isNone]
  simpa using fun h' ↦ hn (.inr (.inl h'))

/-- A byte outside what the resize may write (`AState.same`) is not the runtime's and data memory. -/
theorem AState.off_same {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {j len : Nat} {d : DataMem}
    (hs : AState rt S m0 K X σ hc cp j len d) {q : BitVec 64}
    (hq : ¬ (low X.F S q ∨ hdr X.hb q ∨ X.Fresh q)) : ¬ σ.own q ∧ (d.get? q).isSome := by
  refine ⟨fun ho ↦ hq (.inr (.inr (hs.ownR q ho))), ?_⟩
  cases e : d.get? q with
  | none => exact absurd (.inr (.inr (hs.none_fresh (by rw [e]; rfl)))) hq
  | some _ => rfl

/-- The chunks' buffer is fresh or the old buffer. -/
theorem AState.buf_w {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {j len : Nat} {d : DataMem}
    (hs : AState rt S m0 K X σ hc cp j len d) {q : BitVec 64} (hq : InRegions (hc.block 24) q) :
    X.Fresh q := by
  obtain ⟨b, hb, hin⟩ := hq
  by_cases hb0 : b ∈ X.σ0.live
  · refine Classical.byContradiction fun hn ↦ ?_
    exact (hs.fixed q ⟨b, hb0, hin⟩ fun h ↦ hn (.inr (.inr h))).2.1 ⟨b, hb, hin⟩
  · exact hs.growR b (hs.live b hb).1 hb0 q hin

/-- A byte of a live block that is none of the start's but the old buffer's is fresh or the old
buffer's. -/
theorem AState.new_w {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {j len : Nat} {d : DataMem}
    (hs : AState rt S m0 K X σ hc cp j len d) {q : BitVec 64} (hl : InLive σ q)
    (hn : ¬ (InLive X.σ0 q ∧ ¬ InRegions (X.hc0.block 24) q)) :
    X.Fresh q := by
  obtain ⟨b, hb, hin⟩ := hl
  by_cases hb0 : b ∈ X.σ0.live
  · by_cases hr : InRegions (X.hc0.block 24) q
    · exact .inr (.inr hr)
    · exact absurd ⟨⟨b, hb0, hin⟩, hr⟩ hn
  · exact hs.growR b hb hb0 q hin

/-- **The state after `malloc`** at the return slot `F - 8` (or any call allocating as `malloc`):
the same at the runtime's new state, and a block handed out live and apart from what the state
holds. -/
theorem AState.malloc {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} {σ σ' : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {j len : Nat}
    {m m' : MachineData} {p : BitVec 64} {n : Nat} {al : BitVec 64 → Prop}
    (hs : AState rt S m0 K X σ hc cp j len m.dmem) (hy : RHyp S X.F K X.hb)
    (hrsp : rspOf m = X.F - 8#64) {why : Prop} (ha : Allocated rt S σ σ' m m' p n al why) :
    AState rt S m0 K X σ' hc cp j len m'.dmem ∧
      (p ≠ 0 → (p, n) ∈ σ'.live ∧ ∀ i < n, ¬ low X.F S (p + BitVec.ofNat 64 i) ∧
        ¬ hdr X.hb (p + BitVec.ofNat 64 i) ∧ ¬ K (p + BitVec.ofNat 64 i) ∧
        ¬ InLive σ (p + BitVec.ofNat 64 i)) := by
  have hsv := ha.1.1
  have hth := ha.1.2.2.2.2.2.2
  have hfs := fresh_step (σ0 := X.σ0) (σ' := σ')
    (Fr := X.Fresh) hs.ownR hs.growR
    (fun q h ↦ by
      rcases ha.1.2.2.2.2.1 q h with h | h | h
      · exact .inl h
      · exact .inr (hs.none_fresh h)
      · exact h.elim)
    (fun b hb hbs q hq ↦ by
      rcases ha.2.1 with ⟨-, e⟩ | ⟨-, hh, -, e⟩
      · rw [e.1] at hb; exact absurd hb hbs
      · rw [e, List.mem_cons] at hb
        rcases hb with rfl | hb
        · rw [addr_of_sub p q]
          rcases (hh.2.2 _ hq).1 with h | h | h
          · exact .inl h
          · exact .inr (hs.none_fresh h)
          · exact h.elim
        · exact absurd hb hbs)
  obtain ⟨hrs', hkeep, hfr, hhd, hsub, hnew⟩ := hs.rs.malloc hy hrsp ha
  have hF := hy.frame
  have hla := hs.rs.rt.2.1
  have hnl : ∀ q, InLive σ q → m'.dmem.get? q = m.dmem.get? q := fun q h ↦
    hkeep q (h.not_own hla) (h.mapped hla) fun hl ↦ (hs.rs.lowOk q hl).2.2 h
  have hbw : ∀ {a v}, (∀ i < 8, InRegions (hc.block 24) (a + BitVec.ofNat 64 i)) →
      WordAt m.dmem a 8 v → WordAt m'.dmem a 8 v := fun ha hw ↦
    hw.of_agree fun i hi ↦ hnl _ (inLive_of_block hs.live (ha i hi))
  have hhw : ∀ {a v}, (∀ i < 8, hdr X.hb (a + BitVec.ofNat 64 i)) → WordAt m.dmem a 8 v →
      WordAt m'.dmem a 8 v := fun ha hw ↦ hw.of_agree fun i hi ↦ hhd _ (ha i hi)
  have hcap := hs.cap63
  have hcC := hs.capC
  have hjl := hs.jle
  have hHd : ∀ {o i : Nat}, o + i < 24 → hdr X.hb (X.hb + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun h ↦ by unfold hdr; rw [add_ofNat_add_ofNat]; exact inRange_off0 h (by decide)
  have e80 : X.hb + 16#64 = X.hb + BitVec.ofNat 64 16 := rfl
  have e72 : X.hb + 8#64 = X.hb + BitVec.ofNat 64 8 := rfl
  refine ⟨⟨hrs', fun q hq ↦ (hfr q (frame_of_inRange hF hq)).trans (hs.frame q hq),
    ⟨hhw (fun i hi ↦ by simpa only [add_ofNat_zero] using hHd (o := 0) (i := i) (by omega)) hs.vec.1,
      hhw (fun i hi ↦ by rw [e72]; exact hHd (by omega)) hs.vec.2⟩,
    hhw (fun i hi ↦ by rw [e80]; exact hHd (by omega)) hs.len, hs.capC, hs.jle, hs.cap63,
    fun b hb ↦ ⟨hsub b (hs.live b hb).1, fun i hi ↦ hsv.2 _ (fun h ↦ h.elim
      (InLive.not_own hla ⟨b, (hs.live b hb).1, NativeRustcX64.inRange_lt hi⟩) False.elim) ((hs.live b hb).2.1 i hi),
      (hs.live b hb).2.2⟩,
    hs.old, fun c hcj ↦ hbw (fun i hi ↦ ?_) (hs.ptrs c hcj),
    fun c h0 hcj ↦ ⟨hbw (fun i hi ↦ ?_) (hs.fresh c h0 hcj).1, hbw (fun i hi ↦ ?_) (hs.fresh c h0 hcj).2⟩,
    fun c hcj ↦ hsub _ (hs.chunks c hcj), fun q h1 h2 ↦ ?_, hs.new, fun b hb hn ↦ hsub _ (hs.blk b hb hn),
    hfs.1, hfs.2, fun q hq ↦ ?_, hs.sep,
    fun c h1 h2 i hi ↦ (hnl _ (inLive_of_block hs.live (centry_inBlock (by omega) hi hcap))).trans
      (hs.ents c h1 h2 i hi), fun q hn hm ↦ ?_, ⟨hth.1.trans hs.threads.1, hth.2.trans hs.threads.2⟩,
    hs.bufAl, hs.newAl⟩, hnew⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
    exact centry_inBlock (by omega) (by omega) hcap
  · rw [← add_ofNat_zero (centry hc.ptr c), add_ofNat_add_ofNat]
    exact centry_inBlock (by omega) (by omega) hcap
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat]
    exact centry_inBlock (by omega) (by omega) hcap
  · obtain ⟨h3, h4, h5⟩ := hs.fixed q h1 h2
    exact ⟨h3.mono hsub, h4, (hnl q h3).trans h5⟩
  · obtain ⟨ho, hm⟩ := hs.off_same hq
    exact (hkeep q ho hm fun h ↦ hq (.inl h)).trans (hs.same q hq)
  · refine hsv.2 q (fun h ↦ h.elim (fun h ↦ ?_) False.elim) (hs.kept q hn hm)
    rcases hs.ownR q h with h | h | h
    · exact hn (.inl h)
    · exact isSome_not_isNone hm h
    · exact hn (.inr h)

/-- At the start, each chunk's bytes are none of the buffer's nor another chunk's. -/
theorem RInit.sep0 {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    {d : DataMem} (h : RInit rt S m0 K X d) :
    ∀ c < X.c0, ∀ q, InRange (X.cp0 c) X.cb q → ¬ InRegions (X.hc0.block 24) q ∧
      ∀ c' < X.c0, c' ≠ c → ¬ InRange (X.cp0 c') X.cb q := fun c hc _ hq ↦
  ⟨fun ⟨b, hb, hin⟩ ↦ inRange_live_apart h.rs.rt.2.1 (h.chunks c hc) (h.live b hb).1
      (fun e ↦ h.chunkNe c hc (e.trans (mem_block24 hb))) hq hin,
    fun c' hc' hne hin ↦ inRange_live_apart h.rs.rt.2.1 (h.chunks c hc) (h.chunks c' hc')
      (fun e ↦ h.inj c' c hc' hc hne (congrArg Prod.fst e).symm) hq hin⟩

/-- The start's state, with room for `end`'s chunks. -/
theorem RInit.astate {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    {T : Tab} (h : RInit rt S m0 K X X.d0) (hx : RFacts T X) (hC : chunksOf X.E ≤ X.hc0.cap.toNat) :
    AState rt S m0 K X X.σ0 X.hc0 X.cp0 X.c0 X.c0 X.d0 :=
  ⟨h.rs, fun _ _ ↦ rfl, h.vec, h.len, hC, hx.c0le, h.cap63, h.live, fun _ _ ↦ rfl, h.ptrs,
    fun _ h1 h2 ↦ absurd h2 (by omega), h.chunks, fun _ h1 h2 ↦ ⟨h1, h2, rfl⟩,
    fun _ h1 h2 ↦ absurd h2 (by omega), fun _ h _ ↦ h, fun _ h ↦ .inl h, fun _ h hn ↦ absurd h hn,
    fun _ _ ↦ rfl, h.sep0, fun _ _ _ _ _ ↦ rfl, fun _ _ h ↦ h, ⟨rfl, rfl⟩, .inl rfl,
    fun _ h1 h2 ↦ absurd h2 (by omega)⟩

/-- **The state with the header's length changed**, its word now `len'`. -/
theorem AState.setLen {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {j len len' : Nat} {m m' : DataMem}
    (hs : AState rt S m0 K X σ hc cp j len m) (hy : RHyp S X.F K X.hb) (hk : Kept m m')
    (hag : ∀ q, ¬ InRange (X.hb + 16#64) 8 q → m'.get? q = m.get? q)
    (hlen : WordAt m' (X.hb + 16#64) 8 len') : AState rt S m0 K X σ hc cp j len' m' := by
  have e80 : X.hb + 16#64 = X.hb + BitVec.ofNat 64 16 := rfl
  have hnw := hy.hdrNw
  unfold NoWrap at hnw
  have hLnw : NoWrap (X.hb + 16#64) 8 := by
    unfold NoWrap
    rw [e80, toNat_add_ofNat _ _ (by omega)]
    omega
  have hnL : ∀ q, ¬ hdr X.hb q → ¬ InRange (X.hb + 16#64) 8 q := fun q hq hin ↦ by
    refine hq ?_
    unfold hdr
    rw [inRange_iff hLnw, e80, toNat_add_ofNat (X.hb) 16 (by omega)] at hin
    rw [inRange_iff (by omega)]
    omega
  have hcap := hs.cap63
  have hcC := hs.capC
  have hjl := hs.jle
  have hbw : ∀ {a v}, (∀ i < 8, InRegions (hc.block 24) (a + BitVec.ofNat 64 i)) →
      WordAt m a 8 v → WordAt m' a 8 v := fun ha hw ↦
    hw.of_agree fun i hi ↦ hag _ (hnL _ fun hh ↦
      (hs.rs.hdrOk _ hh).2.2 (inLive_of_block hs.live (ha i hi)))
  have hvw : ∀ {o v}, o + 8 ≤ 16 → WordAt m (X.hb + BitVec.ofNat 64 o) 8 v →
      WordAt m' (X.hb + BitVec.ofNat 64 o) 8 v := fun {o v} ho hw ↦
    hw.of_agree fun i hi ↦ hag _ fun hin ↦ by
      rw [inRange_iff hLnw, e80, toNat_add_ofNat (X.hb) 16 (by omega), add_ofNat_add_ofNat,
        toNat_add_ofNat (X.hb) (o + i) (by omega)] at hin
      omega
  refine ⟨hs.rs.of_agree hy hk fun q _ hh _ ↦ hag q (hnL q hh),
    fun q hq ↦ (hag q (hnL q fun hh ↦ hy.hdrLow q hh (low_of_frame hy.frame (frame_of_inRange hy.frame hq)))).trans
      (hs.frame q hq),
    ⟨by have := hvw (o := 0) (by omega) (by rw [add_ofNat_zero]; exact hs.vec.1); rwa [add_ofNat_zero] at this,
      hvw (o := 8) (by omega) hs.vec.2⟩, hlen, hs.capC, hs.jle, hs.cap63,
    fun b hb ↦ ⟨(hs.live b hb).1, fun i hi ↦ hk _ ((hs.live b hb).2.1 i hi), (hs.live b hb).2.2⟩,
    hs.old, fun c hcj ↦ hbw (fun i hi ↦ ?_) (hs.ptrs c hcj),
    fun c h0 hcj ↦ ⟨hbw (fun i hi ↦ ?_) (hs.fresh c h0 hcj).1, hbw (fun i hi ↦ ?_) (hs.fresh c h0 hcj).2⟩,
    hs.chunks, fun q h1 h2 ↦ ?_, hs.new, hs.blk, hs.ownR, hs.growR,
    fun q hq ↦ (hag q (hnL q fun hh ↦ hq (.inr (.inl hh)))).trans (hs.same q hq), hs.sep,
    fun c h1 h2 i hi ↦ (hag _ (hnL _ fun hh ↦ (hs.rs.hdrOk _ hh).2.2
      (inLive_of_block hs.live (centry_inBlock (by omega) hi hcap)))).trans (hs.ents c h1 h2 i hi),
    fun q hn hm ↦ hk q (hs.kept q hn hm), hs.threads, hs.bufAl, hs.newAl⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
    exact centry_inBlock (by omega) (by omega) hcap
  · rw [← add_ofNat_zero (centry hc.ptr c), add_ofNat_add_ofNat]
    exact centry_inBlock (by omega) (by omega) hcap
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat]
    exact centry_inBlock (by omega) (by omega) hcap
  · obtain ⟨h3, h4, h5⟩ := hs.fixed q h1 h2
    exact ⟨h3, h4, (hag q (hnL q fun hh ↦ (hs.rs.hdrOk q hh).2.2 h3)).trans h5⟩

/-- **The state after the reserve** (`do_reserve_and_handle` on the chunks' `Vec` at the return slot
`F - 8`, from the start in memory `d`, the frame from `F` as at the start): room for `end`'s chunks,
the table's chunks moved with the buffer. -/
theorem AState.of_reserve {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} {T : Tab} {m m' : MachineData} (hi : RInit rt S m0 K X m.dmem) (hy : RHyp S X.F K X.hb)
    (hk0 : Kept X.d0 m.dmem) (hfr : ∀ q, ¬ low X.F S q ∨ InRange X.F 168 q → m.dmem.get? q = X.d0.get? q)
    (hrsp : rspOf m = X.F - 8#64)
    (hrdi : reg m .rdi = X.hb) (hrsi : (reg m .rsi).toNat = X.c0)
    (hrdx : (reg m .rdx).toNat = chunksOf X.E - X.c0) (hx : RFacts T X)
    (hlt : X.c0 < chunksOf X.E) (hpost : ReservePostFor 24 8 rt S X.σ0 X.hc0 m m') :
    ∃ σ' hc', AState rt S m0 K X σ' hc' X.cp0 X.c0 X.c0 m'.dmem ∧ m'.df = false ∧
      ∀ r, calleeSaved r = true → reg m' r = reg m r := by
  obtain ⟨σ', h', ⟨hsv, hinv, hla, hso, hown, hgs, hth⟩, hraw, hP, hc63, hal, hbl, hbytes, hlive, hmv, hno, -,
    -, hdf⟩ := hpost
  rw [hrdi] at hraw hso hown hno
  have hF := hy.frame
  have hc0 := hx.c0le
  rw [hrsi, hrdx] at hP
  rw [hrsi] at hbytes
  have hcap := hi.cap63
  have hne : h'.ptr ≠ 0 := by
    have hc1 : h'.cap ≠ 0 := cap_ne (show 0 < h'.cap.toNat by omega)
    exact (hla.2.2 (h'.ptr, 24 * h'.cap.toNat) (hbl _ (by simp only [VecHdr.block, hc1, ↓reduceIte, List.mem_singleton])).1).2.2.1
  have hscr : ∀ q, scratch m S q → low X.F S q := fun q hq ↦
    stack_low hF (by unfold scratch at hq; rw [hrsp] at hq; unfold InRange at hq ⊢; omega)
  have hG : ∀ q, (InRange (X.hb) 16 q ∨ InRegions (X.hc0.block 24) q) → hdr X.hb q ∨ InLive X.σ0 q :=
    fun q h ↦ h.elim (fun h ↦ .inl (hdr_of_vec h)) fun h ↦ .inr (inLive_of_block hi.live h)
  -- Memory the runtime does not own, mapped, below no write of the call, is kept.
  have hkeep : ∀ q, ¬ X.σ0.own q → (m.dmem.get? q).isSome → ¬ low X.F S q → ¬ hdr X.hb q →
      ¬ InLive X.σ0 q → m'.dmem.get? q = m.dmem.get? q := fun q h1 h2 h3 h4 h5 ↦
    hso q fun h ↦ by
      rcases h with h | h | h | h
      · exact h1 h
      · exact h3 (hscr q h)
      · exact (hG q h).elim h4 h5
      · exact isSome_not_isNone h2 h
  have hown' : ∀ q, (m.dmem.get? q).isSome → ¬ X.σ0.own q → ¬ hdr X.hb q → ¬ InLive X.σ0 q →
      ¬ σ'.own q := fun q h1 h2 h3 h4 h ↦ by
    rcases hown q h with h | h | h
    · exact h2 h
    · exact isSome_not_isNone h1 h
    · exact (hG q h).elim h3 h4
  -- The live blocks of `σ'`: the new buffer and `σ0`'s but the old buffer.
  have hlv : ∀ q, InLive σ' q → InLive X.σ0 q ∨ X.σ0.own q ∨ (m.dmem.get? q).isNone := by
    rintro q ⟨b, hb, hin⟩
    rw [hlive, List.mem_append] at hb
    rcases hb with hb | hb
    · rcases hmv with e | hh
      · rw [e] at hb; exact .inl (inLive_of_block hi.live ⟨b, hb, hin⟩)
      · obtain ⟨-, -, hby⟩ := hh b hb
        rw [addr_of_sub b.1 q]
        rcases (hby _ hin).1 with h | h | h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
        · exact .inl (inLive_of_block hi.live h)
    · exact .inl ⟨b, mem_of_foldl_erase hb, hin⟩
  have hnl : ∀ q, (m.dmem.get? q).isSome → ¬ X.σ0.own q → ¬ InLive X.σ0 q → ¬ InLive σ' q :=
    fun q h1 h2 h3 h ↦ by
      rcases hlv q h with h | h | h
      · exact h3 h
      · exact h2 h
      · exact isSome_not_isNone h1 h
  have hstay : ∀ b ∈ X.σ0.live, b ∉ X.hc0.block 24 → b ∈ σ'.live := fun b hb hn ↦ by
    rw [hlive]
    exact List.mem_append_right _ (mem_foldl_erase hb hn)
  have hnb : ∀ q, ¬ X.σ0.own q → (m.dmem.get? q).isSome → ¬ InRegions (X.hc0.block 24) q →
      ¬ InRegions (h'.block 24) q := fun q h1 h2 h3 ↦ by
    rcases hmv with e | hh
    · rw [e]; exact h3
    · rintro ⟨b, hb, hin⟩
      obtain ⟨-, -, hby⟩ := hh b hb
      rw [addr_of_sub b.1 q] at h1 h2 h3
      rcases (hby _ hin).1 with h | h | h
      · exact h1 h
      · exact isSome_not_isNone h2 h
      · exact h3 h
  have hHd : ∀ {o i : Nat}, o + i < 24 → hdr X.hb (X.hb + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun h ↦ by unfold hdr; rw [add_ofNat_add_ofNat]; exact inRange_off0 h (by decide)
  have e80 : X.hb + 16#64 = X.hb + BitVec.ofNat 64 16 := rfl
  refine ⟨σ', h', ⟨⟨⟨hinv, hla, hgs⟩, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩, fun q hq ↦ ?_, hraw, ?_, by omega, by omega, hc63, hbl,
    fun _ _ ↦ rfl, fun c hc ↦ ?_, fun _ h1 h2 ↦ absurd h2 (by omega), fun c hc ↦ ?_, fun q h1 h2 ↦ ?_,
    fun _ h1 h2 ↦ absurd h2 (by omega), hstay, fun q ho ↦ ?_, fun b hb hb0 q hq ↦ ?_, fun q hq ↦ ?_,
    fun c hc q hq ↦ ?_, fun c hc _ i hi' ↦ ?_,
    fun q hn hm ↦ hsv.2 q hn (hk0 q hm), hth, .inr ⟨hne, hal⟩, fun _ h1 h2 ↦ absurd h2 (by omega)⟩, hdf, hsv.1⟩
  · obtain ⟨h1, h2, h3⟩ := hi.rs.lowOk q hq
    exact ⟨hsv.2 q (fun h ↦ h.elim h2 fun h' ↦ h3 (inLive_of_block hi.live h')) h1,
       hown' q h1 h2 (fun hh ↦ hy.hdrLow q hh hq) h3, hnl q h1 h2 h3⟩
  · obtain ⟨h1, h2, h3⟩ := hi.rs.hdrOk q hq
    refine ⟨hsv.2 q (fun h ↦ h.elim h2 fun h' ↦ h3 (inLive_of_block hi.live h')) h1, fun ho ↦ ?_, hnl q h1 h2 h3⟩
    by_cases hv : InRange (X.hb) 16 q
    · exact hno q ⟨_, List.mem_singleton_self _, hv⟩ ho
    rcases hown q ho with h | h | h
    · exact h2 h
    · exact isSome_not_isNone h1 h
    · exact h.elim hv fun h ↦ h3 (inLive_of_block hi.live h)
  · obtain ⟨h1, h2, h3, h4⟩ := hi.rs.keep q hq
    have hm : (m.dmem.get? q).isSome := by rw [h1]; exact h2
    exact ⟨(hkeep q h3 hm (hy.keepLow q hq) (hy.keepHdr q hq) h4).trans h1, h2,
      hown' q hm h3 (hy.keepHdr q hq) h4, hnl q hm h3 h4⟩
  · have hl := low_of_frame hF (frame_of_inRange hF hq)
    obtain ⟨h1, h2, h3⟩ := hi.rs.lowOk q hl
    refine (hso q fun h ↦ ?_).trans (hfr q (.inr hq))
    rcases h with h | h | h | h
    · exact h2 h
    · unfold scratch at h
      rw [hrsp] at h
      have := hF.stack_toNat
      have := hF.fb
      have := hF.hi
      have := hF.lo
      rw [inRange_iff (by omega)] at hq
      rw [inRange_iff (by omega)] at h
      omega
    · exact (hG q h).elim (fun hh ↦ hy.hdrLow q hh hl) h3
    · exact isSome_not_isNone h1 h
  · refine hi.len.of_agree fun i hi' ↦ ?_
    have hh : hdr X.hb (X.hb + 16#64 + BitVec.ofNat 64 i) := by rw [e80]; exact hHd (by omega)
    obtain ⟨h1, h2, h3⟩ := hi.rs.hdrOk _ hh
    refine hso _ fun h ↦ ?_
    rcases h with h | h | h | h
    · exact h2 h
    · exact hy.hdrLow _ hh (hscr _ h)
    · rcases h with h | h
      · have hnw := hy.hdrNw
        unfold NoWrap at hnw
        rw [inRange_iff (by omega), e80, add_ofNat_add_ofNat,
          toNat_add_ofNat (X.hb) (16 + i) (by omega)] at h
        omega
      · exact h3 (inLive_of_block hi.live h)
    · exact isSome_not_isNone h1 h
  · -- The table's chunks' pointers, moved with the buffer.
    have hb0 := hi.vec
    have hcne : X.hc0.cap ≠ 0 := cap_ne (show c < X.hc0.cap.toNat by have := hi.c0cap; omega)
    refine WordAt.moved (hi.ptrs c hc) fun i hi' ↦ ?_
    have hj : 24 * c + (8 + i) < 24 * X.c0 := by omega
    unfold centry
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat, add_ofNat_add_ofNat,
      add_ofNat_add_ofNat, add_ofNat_add_ofNat]
    have hin : InRegions (X.hc0.block 24) (X.hc0.ptr + BitVec.ofNat 64 (24 * c + (8 + i))) := by
      have := centry_inBlock (h := X.hc0) (c := c) (o := 8 + i) (by have := hi.c0cap; omega) (by omega) hcap
      unfold centry at this
      rwa [add_ofNat_add_ofNat] at this
    exact get?_moved hbytes hj ((inLive_of_block hi.live hin).mapped hi.rs.rt.2.1)
  · exact hstay _ (hi.chunks c hc) fun hb ↦ hi.chunkNe c hc (by
      have := mem_block24 hb
      exact this)
  · obtain ⟨hl1, hl2⟩ := (⟨h1, h2⟩ : InLive X.σ0 q ∧ ¬ InRegions (X.hc0.block 24) q)
    have hmq := hl1.mapped hi.rs.rt.2.1
    have hno := hl1.not_own hi.rs.rt.2.1
    obtain ⟨b, hb, hin⟩ := hl1
    have hil : InLive X.σ0 q := ⟨b, hb, hin⟩
    have hnlow : ¬ low X.F S q := fun hl ↦ (hi.rs.lowOk q hl).2.2 hil
    refine ⟨⟨b, hstay b hb fun hb' ↦ hl2 ⟨b, hb', hin⟩, hin⟩, hnb q hno hmq hl2, ?_⟩
    refine (hso q fun h ↦ ?_).trans (hfr q (.inl hnlow))
    rcases h with h | h | h | h
    · exact hno h
    · exact hnlow (hscr q h)
    · rcases h with h | h
      · exact (hi.rs.hdrOk q (hdr_of_vec h)).2.2 hil
      · exact hl2 h
    · exact isSome_not_isNone hmq h
  · -- The runtime owns only fresh bytes, the old buffer among them.
    rcases hown q ho with h | h | h | h
    · exact .inl h
    · exact .inr (.inl (kept_isNone hk0 h))
    · exact absurd ho (hno q ⟨_, List.mem_singleton_self _, h⟩)
    · exact .inr (.inr h)
  · -- A block live since the start: the new buffer, of fresh bytes or the old buffer.
    rw [hlive, List.mem_append] at hb
    rcases hb with hb | hb
    · rcases hmv with e | hh
      · rw [e] at hb; exact .inr (.inr ⟨b, hb, hq⟩)
      · obtain ⟨-, -, hby⟩ := hh b hb
        rw [addr_of_sub b.1 q]
        rcases (hby _ hq).1 with h | h | h
        · exact .inl h
        · exact .inr (.inl (kept_isNone hk0 h))
        · exact .inr (.inr h)
    · exact absurd (mem_of_foldl_erase hb) hb0
  · -- What the reserve writes: the runtime's, the stack, the header's `Vec`, the old buffer.
    refine (hso q fun h ↦ ?_).trans (hfr q (.inl fun hl ↦ hq (.inl hl)))
    rcases h with h | h | h | h
    · exact hq (.inr (.inr (.inl h)))
    · exact hq (.inl (hscr q h))
    · rcases h with h | h
      · exact hq (.inr (.inl (hdr_of_vec h)))
      · exact hq (.inr (.inr (.inr (.inr h))))
    · exact hq (.inr (.inr (.inr (.inl (kept_isNone hk0 h)))))
  · -- The chunks, none of the new buffer's: blocks of the start but the old buffer.
    have hl : InLive X.σ0 q := ⟨_, hi.chunks c hc, hq⟩
    exact ⟨hnb q (hl.not_own hi.rs.rt.2.1) (hl.mapped hi.rs.rt.2.1) (hi.sep0 c hc q hq).1,
      (hi.sep0 c hc q hq).2⟩
  · -- The table's chunks' entries, moved with the buffer.
    have hin : InRegions (X.hc0.block 24) (centry X.hc0.ptr c + BitVec.ofNat 64 i) :=
      centry_inBlock (by have := hi.c0cap; omega) hi' hcap
    have hl := inLive_of_block hi.live hin
    refine Eq.trans ?_ (hfr _ (.inl fun h ↦ (hi.rs.lowOk _ h).2.2 hl))
    have hm := hl.mapped hi.rs.rt.2.1
    unfold centry at hm ⊢
    rw [add_ofNat_add_ofNat] at hm
    rw [add_ofNat_add_ofNat, add_ofNat_add_ofNat]
    exact get?_moved hbytes (by omega) hm

/-- **The start survives** a change of memory in the frame and the stack (`low`) that keeps data
memory mapped. -/
theorem RInit.of_low {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    {d d' : DataMem} (hi : RInit rt S m0 K X d) (hy : RHyp S X.F K X.hb) (hk : Kept d d')
    (hag : ∀ q, ¬ low X.F S q → d'.get? q = d.get? q) : RInit rt S m0 K X d' := by
  have hnl : ∀ q, InLive X.σ0 q → d'.get? q = d.get? q := fun q h ↦
    hag q fun hl ↦ (hi.rs.lowOk q hl).2.2 h
  have hh : ∀ q, hdr X.hb q → d'.get? q = d.get? q := fun q h ↦ hag q (hy.hdrLow q h)
  have hcap := hi.cap63
  have hc0 := hi.c0cap
  have hHd : ∀ {o i : Nat}, o + i < 24 → hdr X.hb (X.hb + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun h ↦ by unfold hdr; rw [add_ofNat_add_ofNat]; exact inRange_off0 h (by decide)
  have e80 : X.hb + 16#64 = X.hb + BitVec.ofNat 64 16 := rfl
  have e72 : X.hb + 8#64 = X.hb + BitVec.ofNat 64 8 := rfl
  refine ⟨hi.rs.of_agree hy hk fun q h1 _ _ ↦ hag q h1,
    ⟨hi.vec.1.of_agree fun i hi' ↦ hh _ (by simpa only [add_ofNat_zero] using hHd (o := 0) (i := i) (by omega)),
      hi.vec.2.of_agree fun i hi' ↦ hh _ (by rw [e72]; exact hHd (by omega))⟩,
    hi.len.of_agree fun i hi' ↦ hh _ (by rw [e80]; exact hHd (by omega)), hi.c0cap, hi.cap63,
    fun b hb ↦ ⟨(hi.live b hb).1, fun i hi' ↦ hk _ ((hi.live b hb).2.1 i hi'), (hi.live b hb).2.2⟩,
    fun c hc ↦ (hi.ptrs c hc).of_agree fun i hi' ↦ hnl _ (inLive_of_block hi.live ?_), hi.chunks,
    hi.chunkNe, hi.inj⟩
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
  exact centry_inBlock (by omega) (by omega) hcap

end

section
variable [Host]

/-- A walk from the frame (region 0 at `F - 8`) that only pushed a return address keeps memory
but the return slot. -/
theorem push_only {S : Nat} {F : BitVec 64} (hF : FrameFit S F) {env : Env} {S' : SState} {d : MachineData}
    (hm : Match env S' d) (hwf : env.WF) (hr : env.regions = [(F - 8#64, 176)]) {v : Sym}
    (hmem : S'.mem = [⟨0, 0, 8, v⟩]) (hwi : writesIn [0] S' = true) :
    ∀ q, ¬ low F S q ∨ InRange F 168 q → d.dmem.get? q = env.mem0.get? q := by
  intro q hq
  by_cases hin : InRange (F - 8#64) 176 q
  · rcases hq with hq | hq
    · exact absurd (low_of_frame hF hin) hq
    · have hfb := hF.fb
      have hhi := hF.hi
      have hlo := hF.lo
      have hi8 : 8 ≤ (q - (F - 8#64)).toNat ∧ (q - (F - 8#64)).toNat < 176 := by
        rw [inRange_iff (by omega)] at hq
        have h2 := hin
        rw [inRange_iff (by omega)] at h2
        unfold InRange at hin
        rw [BitVec.toNat_sub] at hin ⊢
        omega
      have := hm.mem 0 _ 176 (by rw [hr]; rfl) _ hi8.2
      unfold memByte at this
      rw [show findWrite 0 (q - (F - 8#64)).toNat S'.mem = none by
        rw [hmem]
        simp only [findWrite]
        split
        · omega
        · rfl, ← addr_of_sub] at this
      exact this
  · refine get?_of_unwritten hm hwf.toWFRo (rs := [0]) hwi
      fun r hr' b sz hb hin' ↦ ?_
    rw [List.mem_singleton] at hr'
    subst hr'
    rw [hr] at hb
    cases hb
    exact hin hin'

/-- `raw_vec::handle_error`'s block (`.LBB507_691`) reaches the stop, RSP the frame's. -/
theorem fail_stop {Stp : MachineState → Prop} [AllocEnds Stp] {T : Tab} {L : Leaf} (hw : run T.fail (jumpTable T.fail) [] 0 frS = some [L])
    (hL : L.stop = .call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" 4) (hD : ∃ v, L.S.reg .rdi = some (.lit v) ∧ BitVec.ofNat 64 v ≠ 0)
    (hl : T.fail[0]? = some (.label T.lFail)) {k : Nat} (hp : Placed T.fail k) {F : BitVec 64}
    {st : MachineState} (hpc : st.pc = Kraken.label! T.lFail) (hrsp : reg st.data .rsp = F)
    (hmap : Mapped st.data.dmem (F - 8#64) 176) (hnw : NoWrap (F - 8#64) 176) (href : Host.refuses) :
    Eventually (step1 Host.exe) Stp st := by
  let env : Env := Env.ofMachine st.data [(F - 8#64, 176)] (fun _ ↦ 0) (Host.addrOf (k + 4)).toBitVec
  have hwf : env.WF := Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env frS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  have hpc0 : st.pc = Host.addrOf (k + 0) := hpc.trans (hp.label hl)
  refine walk_then hp hw hwf.toWFRo ⟨by show L.stop.RetOk env k; rw [hL]; rfl, trivial⟩ hpc0 hm0 ⟨?_, trivial⟩
  rintro st' ⟨hm1, -, hst⟩
  rw [hL] at hst
  obtain ⟨hpc', -⟩ := hst
  obtain ⟨v, hv, h0⟩ := hD
  exact .done _ (AllocEnds.alloc (.of_raw hpc' ((hm1.regs .rdi _ hv).trans_ne h0) href))

end

end

end ProverX64V3Clmul.Trace.Append.Body
