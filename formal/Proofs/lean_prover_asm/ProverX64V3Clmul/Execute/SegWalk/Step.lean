module

public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverX64V3Clmul.KeccakGkr.Blocks
public import ProverX64V3Clmul.Hints.Words

/-!
# A run on a segment's machine (x86-64)

`SegCallPost` (`Execute/SegWalk/Held.lean`) is a call's effect on the segment's machine. A function
on the segment runs pieces of its own code between the calls it makes, each of which steps the
machine, so its proof composes effects. `SegStep` is `SegCallPost` without the registers, the
direction flag and the result, and with the stack's writes as one more write `W`: a run from `m` to
`m'` that takes the machine from `s` in the tables `h` to `s'` in `h'`. It composes
(`SegStep.trans`), a callee's `SegCallPost` is one (`SegStep.of_post`), and a function's
`SegCallPost` is one with its registers (`SegStep.post`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame Frame.of_post apart_of_pairwise not_inRange_of_apart'
  isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Segments (Segment SegMem)
open ProverAsm.Model.Hints (GPow babyTable)

@[expose] public section

/-- **A run on the segment's machine `s` at `sa`**, from `m` to `m'`, the runtime from `σ` to
`σ'`, with `S` bytes of stack: memory changed only in what a call on the segment writes (`SegW`),
in `TABLE`'s memory and in `W`; the runtime owns only what it owned, what was unmapped and the
segment's old blocks; the machine `s'` in the tables `h'` held (`SegHeld`), its g-power table
kept; the segment's blocks swapped for `h'`'s, each new one handed out, and `TABLE`'s, if built; the hole
left alone (`HoleKept`). -/
structure SegStep [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sa : BitVec 64)
    (h : SegHdrs) (s : SegMem GPow) (pg : Nat → BitVec 64) (pgt ga : BitVec 64) (n : Nat)
    (gh : GPowHdr) (tb : Option GPowHdr) (W : BitVec 64 → Prop) (σ' : RtState) (h' : SegHdrs)
    (s' : SegMem GPow) (tb' : Option GPowHdr) (m m' : MachineData) : Prop where
  frame : Frame rt σ σ' (fun p ↦ SegW sa h s.seg pg n p ∨ TableMem tb' p ∨ W p)
    (InRegions h.blocks) m m'
  held : SegHeld σ' m'.dmem sa h' s' pg pgt ga n gh tb'
  g : s'.mem.g = s.mem.g
  table : TableStep tb tb'
  live : LiveSwap σ σ' h.blocks (h'.blocks ++ tableNew tb tb')
  handed : ∀ b ∈ h'.blocks, b ∈ h.blocks ∨ Handed S σ σ' (InRegions h.blocks) m m' b.1 b.2
  tableHanded : ∀ b ∈ tableNew tb tb', Handed S σ σ' (InRegions h.blocks) m m' b.1 b.2
  /-- An empty table stays at its static group or is allocated: the new tables' static groups are
  old ones. -/
  empty : ∀ c ∈ emptyCtrls h', c ∈ emptyCtrls h
  /-- The hole stays unmapped: the machine's own writes are to data memory, and each callee's and
  the runtime's posts leave it alone. -/
  hole : HoleKept m m'

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {sa : BitVec 64}
  {h h' : SegHdrs} {s s' : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat}
  {gh : GPowHdr} {tb tb' : Option GPowHdr} {W : BitVec 64 → Prop} {m m' : MachineData}

omit [Kraken.Labels] in
/-- A segment's block is a byte of what a call on it writes. -/
theorem segW_of_blocks {g : Segment} {p : BitVec 64} (hp : InRegions h.blocks p) :
    SegW sa h g pg n p :=
  .inr (.inl hp)

/-- **A callee's effect is a step**: its `SegCallPost`, with its stack's writes in `W`. -/
theorem SegStep.of_post {ret : SegHdrs → MachineData → Prop}
    (hp : SegCallPost rt S σ sa h s pg pgt ga n gh tb s' W ret m m') :
    ∃ σ' h' tb', (∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) ∧ m'.df = false ∧
      SegStep rt S σ sa h s pg pgt ga n gh tb (fun p ↦ scratch m S p ∨ W p) σ' h' s' tb' m m' ∧
      ret h' m' := by
  obtain ⟨hdf, hhk, σ', h', tb', ⟨hsv, hinv, hla, hso, -, hgs⟩, hown, hheld, hg, hts, hlv, hhd, hth,
    hem, hret⟩ := hp
  refine ⟨σ', h', tb', hsv.1, hdf, ⟨⟨hsv.2, hinv, hla, fun p hp ↦ hso p fun h ↦ hp ?_, hown, hgs⟩,
    hheld, hg, hts, hlv, hhd, hth, hem, hhk⟩, hret⟩
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl (.inr (.inr (.inl h))))
  · rcases h with h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inr (.inr h))))
    · exact .inr (.inl (.inr (.inl h)))
  · exact .inr (.inr (.inr h))

/-- **A step is a call's effect**: with the callee-saved registers kept, the direction flag clear,
the result `ret`, and the step's writes `W` on the stack or in `W'`. -/
theorem SegStep.post {W' : BitVec 64 → Prop} {ret : SegHdrs → MachineData → Prop}
    (hs : SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h' s' tb' m m')
    (hsv : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r)
    (hdf : m'.df = false) (hW : ∀ p, W p → scratch m S p ∨ W' p) (hret : ret h' m') :
    SegCallPost rt S σ sa h s pg pgt ga n gh tb s' W' ret m m' := by
  obtain ⟨⟨hk, hinv, hla, hso, hown, hgs⟩, hheld, hg, hts, hlv, hhd, hth, hem, hhk⟩ := hs
  refine ⟨hdf, hhk, σ', h', tb', ⟨⟨hsv, hk⟩, hinv, hla, fun p hp ↦ hso p fun h ↦ hp ?_, fun p hp ↦ ?_, hgs⟩,
    hown, hheld, hg, hts, hlv, hhd, hth, hem, hret⟩
  · rcases h with h | h | h | h
    · exact .inl h
    · rcases h with h | h | h
      · exact .inr (.inr (.inl (.inl h)))
      · exact .inr (.inr (.inl (.inr (.inr h))))
      · rcases hW p h with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl (.inr (.inl h))))
    · exact .inr (.inr (.inl (.inl (segW_of_blocks h))))
    · exact .inr (.inr (.inr h))
  · rcases hown p hp with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (segW_of_blocks h)))

/-! ## Composing steps -/

omit [Kraken.Labels] in
/-- A byte of a region is the region's base and its offset. -/
theorem base_off (b p : BitVec 64) : b + BitVec.ofNat 64 (p - b).toNat = p := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

omit [Kraken.Labels] in
/-- **A byte of a handed block**: what it was, not the runtime's after, off the stack. -/
theorem handed_byte {S : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop} {m m' : MachineData}
    {b : BitVec 64} {k : Nat} (hd : Handed S σ σ' G m m' b k) {p : BitVec 64} (hp : InRange b k p) :
    (σ.own p ∨ (m.dmem.get? p).isNone ∨ G p) ∧ ¬ σ'.own p ∧ ¬ scratchRet m S p := by
  have := hd.2.2 _ hp
  rwa [base_off] at this

omit [Kraken.Labels] in
/-- `Handed` for a larger gift. -/
theorem _root_.ProverAsm.Runtime.Handed.mono_gift {S : Nat} {σ σ' : RtState}
    {G G' : BitVec 64 → Prop} {m m' : MachineData}
    {b : BitVec 64} {k : Nat} (hd : Handed S σ σ' G m m' b k) (hG : ∀ p, G p → G' p) :
    Handed S σ σ' G' m m' b k :=
  ⟨hd.1, hd.2.1, fun i hi ↦ ⟨(hd.2.2 i hi).1.imp_right (Or.imp_right (hG _)), (hd.2.2 i hi).2⟩⟩

omit [Kraken.Labels] in
/-- **A block handed with no gift** was the runtime's or unmapped. -/
theorem _root_.ProverAsm.Runtime.Handed.fresh {S : Nat} {σ σ' : RtState} {m m' : MachineData}
    {b : BitVec 64} {k : Nat}
    (hd : Handed S σ σ' (fun _ ↦ False) m m' b k) {p : BitVec 64} (hp : InRange b k p) :
    σ.own p ∨ (m.dmem.get? p).isNone :=
  (handed_byte hd hp).1.imp_right (Or.resolve_right · id)

variable {S1 : Nat} {σ1 σ2 : RtState} {h1 h2 : SegHdrs} {s1 s2 : SegMem GPow}
  {tb1 tb2 : Option GPowHdr} {W1 W2 : BitVec 64 → Prop} {m1 m2 : MachineData}

/-- A byte of a step's new tables' blocks was the runtime's, unmapped or the old tables'. -/
theorem SegStep.src (hs : SegStep rt S σ sa h s pg pgt ga n gh tb W σ1 h1 s1 tb1 m m1)
    {p : BitVec 64} (hp : InRegions h1.blocks p) :
    σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions h.blocks p := by
  obtain ⟨c, hc, hin⟩ := hp
  rcases hs.handed c hc with hc' | hd
  · exact .inr (.inr ⟨c, hc', hin⟩)
  · exact (handed_byte hd hin).1

/-- A byte the runtime owns after a step: it owned it, it was unmapped, or the old tables'. -/
theorem SegStep.own (hs : SegStep rt S σ sa h s pg pgt ga n gh tb W σ1 h1 s1 tb1 m m1)
    {p : BitVec 64} (hp : σ1.own p) :
    σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions h.blocks p :=
  hs.frame.2.2.2.2.1 p hp

/-- `TABLE`'s memory grows. -/
theorem tableMem_mono {tb1 tb2 : Option GPowHdr} (ht : TableStep tb1 tb2) {p : BitVec 64}
    (hp : TableMem tb1 p) : TableMem tb2 p := by
  rcases hp with hp | ⟨x, hx, hp⟩
  · exact .inl hp
  · exact .inr ⟨x, ht (by rw [hx]; rfl) ▸ hx, hp⟩

omit [Kraken.Labels] in
theorem tableStep_trans {tb tb1 tb2 : Option GPowHdr} (h1 : TableStep tb tb1)
    (h2 : TableStep tb1 tb2) : TableStep tb tb2 := fun hs ↦ by
  rw [h2 (h1 hs ▸ hs), h1 hs]

omit [Kraken.Labels] in
/-- The table's new blocks across two steps. -/
theorem tableNew_trans {tb tb1 tb2 : Option GPowHdr} (h1 : TableStep tb tb1)
    (h2 : TableStep tb1 tb2) {b : Region} :
    b ∈ tableNew tb tb2 ↔ b ∈ tableNew tb tb1 ∨ b ∈ tableNew tb1 tb2 := by
  cases tb with
  | some x => rw [h2 (by rw [h1 rfl]; rfl), h1 rfl]; simp [tableNew]
  | none =>
    cases tb1 with
    | some y => rw [h2 rfl]; simp [tableNew]
    | none => simp [tableNew]

omit [Kraken.Labels] in
/-- A step's tables' blocks are among the machine's regions. -/
theorem mem_segRegions {t : GPow} {b : Region} (hb : b ∈ h.blocks) :
    b ∈ segRegions sa ga pgt n pg h gh t := by
  simp [segRegions, hb]

omit [Kraken.Labels] in
/-- `TABLE`'s new blocks: the table was not built, and is. -/
theorem mem_tableNew {tb tb' : Option GPowHdr} {b : Region} (hb : b ∈ tableNew tb tb') :
    tb = none ∧ ∃ x, tb' = some x ∧ b ∈ x.blocks babyTable := by
  cases tb <;> cases tb' <;> simp_all [tableNew]

/-- A built table's blocks are live and not the runtime's. -/
theorem SegHeld.table_live {d : DataMem} {x : GPowHdr}
    (hh : SegHeld σ d sa h s pg pgt ga n gh (some x)) {b : Region} (hb : b ∈ x.blocks babyTable) :
    b ∈ σ.live := by
  have := hh.table
  exact (this.2.2.2.2.2.2.2.1 b hb).1

omit [Kraken.Labels] in
/-- A live block's bytes are not the runtime's. -/
theorem not_own_of_live {d : DataMem} (hl : LiveApart σ d) {b : Region} (hb : b ∈ σ.live)
    {p : BitVec 64} (hp : InRange b.1 b.2 p) : ¬ σ.own p := by
  have := hl.1 b hb _ hp
  rwa [base_off] at this

omit [Kraken.Labels] in
/-- **An error's blocks are not empty.** -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.ErrAt.pos {d : DataMem} {a : BitVec 64}
    {eb : List Region} (h : ErrAt d a eb) :
    ∀ b ∈ eb, 0 < b.2 := by
  obtain ⟨cap, ptr, tag, cap', ptr', -, -, -, -, -, -, rfl⟩ := h
  intro b hb
  rcases List.mem_append.1 hb with hb | hb
  · split at hb
    · cases hb
    · rename_i hc
      rw [List.mem_singleton.1 hb]
      exact Nat.pos_of_ne_zero hc
  · split at hb
    · rename_i hc
      rw [List.mem_singleton.1 hb]
      exact Nat.pos_of_ne_zero hc.2
    · cases hb

omit [Kraken.Labels] in
/-- **Blocks of bytes the runtime owned or that were unmapped are no live block.** -/
theorem fresh_not_mem {d : DataMem} (hl : LiveApart σ d) {eb L : List Region}
    (hL : ∀ z ∈ L, z ∈ σ.live) (hpos : ∀ b ∈ eb, 0 < b.2)
    (hf : ∀ b ∈ eb, ∀ p, InRange b.1 b.2 p → σ.own p ∨ (d.get? p).isNone) :
    ∀ b ∈ eb, b ∉ L := fun b hb hbL ↦ by
  have hin := inRange_off0 (b := b.1) (hpos b hb)
  rcases hf b hb _ hin with h | h
  · exact not_own_of_live hl (hL b hbL) hin h
  · exact not_isNone_of_isSome ((hl.2.2 b (hL b hbL)).1 0 (hpos b hb)) h

/-- A live block of the start that a step did not take as the old tables' is not a new one. -/
theorem SegStep.not_new (hs : SegStep rt S σ sa h s pg pgt ga n gh tb W σ1 h1 s1 tb1 m m1)
    (hl : LiveApart σ m.dmem) (hb : BlocksLive σ m.dmem h.blocks)
    {b : Region} (hbl : b ∈ σ.live) (hbh : b ∉ h.blocks) (hpos : 0 < b.2) (hb1 : b ∈ h1.blocks) :
    False := by
  rcases hs.handed b hb1 with h' | hd
  · exact hbh h'
  have h0 : InRange b.1 b.2 b.1 := by
    show (b.1 - b.1).toNat < b.2
    rw [BitVec.sub_self]; exact hpos
  rcases (handed_byte hd h0).1 with ho | hu | ⟨c, hc, hin⟩
  · exact hl.1 b hbl 0 hpos (by rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
  · have := (hl.2.2 b hbl).1 0 hpos
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact not_isNone_of_isSome this hu
  · have hne : b ≠ c := fun e ↦ hbh (e ▸ hc)
    have hap := apart_of_pairwise hl.2.1 hbl (hb c hc).1 hne
    exact not_inRange_of_apart' (hl.2.2 b hbl).2.1 (hb c hc).2.2 hap h0 hin

omit [Kraken.Labels] in
/-- The byte at offset `j < n` of `n` bytes is one of them. -/
theorem inRange_of_lt (b : BitVec 64) {j n : Nat} (h : j < n) :
    InRange b n (b + BitVec.ofNat 64 j) := by
  show (b + BitVec.ofNat 64 j - b).toNat < n
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact lt_of_le_of_lt (Nat.mod_le _ _) h

omit [Kraken.Labels] in
/-- A block handed by a first run stays handed after a second that leaves it mapped and not the
runtime's. -/
theorem handed_later {S : Nat} {σ σ1 σ2 : RtState} {G : BitVec 64 → Prop} {m m1 m2 : MachineData}
    {b : BitVec 64} {k : Nat} (hd : Handed S σ σ1 G m m1 b k) (hm : Mapped m2.dmem b k)
    (hno : ∀ p, InRange b k p → ¬ σ2.own p) : Handed S σ σ2 G m m2 b k :=
  ⟨hm, hd.2.1, fun i hi ↦ ⟨(hd.2.2 i hi).1,
    hno _ (inRange_of_lt b hi), (hd.2.2 i hi).2.2⟩⟩

/-- **A block handed by the second of two steps** was handed from the start. -/
theorem handed_earlier {b : BitVec 64} {k : Nat}
    (hd : Handed S1 σ1 σ2 (InRegions h1.blocks) m1 m2 b k)
    (hs1 : SegStep rt S σ sa h s pg pgt ga n gh tb W1 σ1 h1 s1 tb1 m m1)
    (hfr : ∀ p, scratchRet m S p → ¬ scratchRet m1 S1 p →
      (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ InRegions h.blocks p) :
    Handed S σ σ2 (InRegions h.blocks) m m2 b k := by
  refine ⟨hd.1, hd.2.1, fun i hi ↦ ?_⟩
  obtain ⟨hsrc, hno, hsr⟩ := hd.2.2 i hi
  have hsrc' : σ.own (b + BitVec.ofNat 64 i) ∨ (m.dmem.get? (b + BitVec.ofNat 64 i)).isNone ∨
      InRegions h.blocks (b + BitVec.ofNat 64 i) := by
    rcases hsrc with h' | h' | h'
    · exact hs1.own h'
    · exact (hs1.frame.none_at h').elim (·.imp_right .inr) (.inr ∘ .inl)
    · exact hs1.src h'
  refine ⟨hsrc', hno, fun hs ↦ ?_⟩
  by_cases h1 : scratchRet m1 S1 (b + BitVec.ofNat 64 i)
  · exact hsr h1
  · obtain ⟨hm, ho, hr⟩ := hfr _ hs h1
    rcases hsrc' with h' | h' | h'
    · exact ho h'
    · exact not_isNone_of_isSome hm h'
    · exact hr h'

/-- **Two steps are one**, the second's stack `S1` at `m1` inside the first's (`hfr`: a byte of the
first's stack outside the second's is data memory at the start, neither the runtime's nor the
old tables'). The machine's own cells stay (`hown`). -/
theorem SegStep.trans (hl : LiveApart σ m.dmem) (hb : BlocksLive σ m.dmem h.blocks)
    (hs1 : SegStep rt S σ sa h s pg pgt ga n gh tb W1 σ1 h1 s1 tb1 m m1)
    (hs2 : SegStep rt S1 σ1 sa h1 s1 pg pgt ga n gh tb1 W2 σ2 h2 s2 tb2 m1 m2)
    (hown : s1.seg.own = s.seg.own)
    (hfr : ∀ p, scratchRet m S p → ¬ scratchRet m1 S1 p →
      (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ InRegions h.blocks p) :
    SegStep rt S σ sa h s pg pgt ga n gh tb (fun p ↦ W1 p ∨ W2 p) σ2 h2 s2 tb2 m m2 := by
  have hunm : ∀ p, (m1.dmem.get? p).isNone → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions h.blocks p :=
    fun p hp ↦ (hs1.frame.none_at hp).elim (·.imp_right .inr) (.inr ∘ .inl)
  have hts := tableStep_trans hs1.table hs2.table
  -- What the middle state's writes and gifts were at the start.
  have hseg1 : ∀ p, SegW sa h1 s1.seg pg n p →
      SegW sa h s.seg pg n p ∨ σ.own p ∨ (m.dmem.get? p).isNone := fun p hp ↦ by
    rcases hp with hp | hp | hp
    · exact .inl (.inl hp)
    · rcases hs1.src hp with h' | h' | h'
      · exact .inr (.inl h')
      · exact .inr (.inr h')
      · exact .inl (segW_of_blocks h')
    · exact .inl (.inr (.inr (by unfold OwnCells segOwn at hp ⊢; rw [← hown]; exact hp)))
  have hsrc : ∀ p, σ1.own p ∨ (m1.dmem.get? p).isNone ∨ InRegions h1.blocks p →
      σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions h.blocks p := fun p hp ↦ by
    rcases hp with hp | hp | hp
    · exact hs1.own hp
    · exact hunm p hp
    · exact hs1.src hp
  refine ⟨⟨fun p hp hm ↦ ?_, hs2.frame.2.1, hs2.frame.2.2.1, ?_, ?_,
    hs2.frame.2.2.2.2.2.1, hs2.frame.2.2.2.2.2.2.1.trans hs1.frame.2.2.2.2.2.2.1,
    hs2.frame.2.2.2.2.2.2.2.trans hs1.frame.2.2.2.2.2.2.2⟩, hs2.held, hs2.g.trans hs1.g, hts, ?_, ?_, ?_,
    fun c hc ↦ hs1.empty c (hs2.empty c hc), hs1.hole.trans hs2.hole⟩
  · -- what stays mapped
    refine hs2.frame.1 p (fun h' ↦ ?_) (hs1.frame.1 p hp hm)
    rcases h' with h' | h'
    · exact (hs1.own h').elim (hp ∘ .inl) (·.elim (not_isNone_of_isSome hm) (hp ∘ .inr))
    · exact (hs1.src h').elim (hp ∘ .inl) (·.elim (not_isNone_of_isSome hm) (hp ∘ .inr))
  · -- memory
    intro p hp
    have hp' : ¬ (σ.own p ∨ (SegW sa h s.seg pg n p ∨ TableMem tb2 p ∨ W1 p ∨ W2 p) ∨
        InRegions h.blocks p ∨ (m.dmem.get? p).isNone) := hp
    have hno : ¬ (σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions h.blocks p) := fun h' ↦ by
      rcases h' with h' | h' | h'
      · exact hp' (.inl h')
      · exact hp' (.inr (.inr (.inr h')))
      · exact hp' (.inr (.inr (.inl h')))
    rw [hs2.frame.2.2.2.1 p fun h' ↦ ?_, hs1.frame.2.2.2.1 p fun h' ↦ ?_]
    · rcases h' with h' | h' | h' | h'
      · exact hp' (.inl h')
      · rcases h' with h' | h' | h'
        · exact hp' (.inr (.inl (.inl h')))
        · exact hp' (.inr (.inl (.inr (.inl (tableMem_mono hs2.table h')))))
        · exact hp' (.inr (.inl (.inr (.inr (.inl h')))))
      · exact hp' (.inr (.inr (.inl h')))
      · exact hp' (.inr (.inr (.inr h')))
    · rcases h' with h' | h' | h' | h'
      · exact hno (hs1.own h')
      · rcases h' with h' | h' | h'
        · rcases hseg1 p h' with h' | h' | h'
          · exact hp' (.inr (.inl (.inl h')))
          · exact hp' (.inl h')
          · exact hp' (.inr (.inr (.inr h')))
        · exact hp' (.inr (.inl (.inr (.inl h'))))
        · exact hp' (.inr (.inl (.inr (.inr (.inr h')))))
      · exact hno (hs1.src h')
      · exact hno (hunm p h')
  · -- the runtime's memory
    intro p hp
    exact hsrc p (hs2.own hp)
  · -- the live blocks
    intro b
    rw [hs2.live b, hs1.live b]
    simp only [List.mem_append]
    constructor
    · rintro (⟨(⟨hbl, hbh⟩ | hb1 | hbt), hb1'⟩ | hb2 | hbt)
      · exact .inl ⟨hbl, hbh⟩
      · exact absurd hb1 hb1'
      · exact .inr (.inr ((tableNew_trans hs1.table hs2.table).2 (.inl hbt)))
      · exact .inr (.inl hb2)
      · exact .inr (.inr ((tableNew_trans hs1.table hs2.table).2 (.inr hbt)))
    · rintro (⟨hbl, hbh⟩ | hb2 | hbt)
      · by_cases hb1 : b ∈ h1.blocks
        · exact absurd (hs1.not_new hl hb hbl hbh (hs1.held.pos b hb1) hb1) id
        · exact .inl ⟨.inl ⟨hbl, hbh⟩, hb1⟩
      · exact .inr (.inl hb2)
      · rcases (tableNew_trans hs1.table hs2.table).1 hbt with hbt | hbt
        · refine .inl ⟨.inr (.inr hbt), fun hb1 ↦ ?_⟩
          obtain ⟨-, x, hx, hbx⟩ := mem_tableNew hbt
          have hap := (hs1.held.offTable b (mem_segRegions hb1)).2 x hx b hbx
          have := hs1.held.pos b hb1
          unfold Apart at hap; omega
        · exact .inr (.inr hbt)
  · -- the new blocks
    intro b hb2
    rcases hs2.handed b hb2 with hb1 | hd
    · rcases hs1.handed b hb1 with hb0 | hd
      · exact .inl hb0
      · exact .inr (handed_later hd (hs2.frame.2.2.1.2.2 b (hs2.held.live b hb2).1).1 fun p hp ↦
          not_own_of_live hs2.frame.2.2.1 (hs2.held.live b hb2).1 hp)
    · exact .inr (handed_earlier hd hs1 hfr)
  · intro b hbt
    rcases (tableNew_trans hs1.table hs2.table).1 hbt with hbt1 | hbt2
    · obtain ⟨-, x, hx, hbx⟩ := mem_tableNew hbt1
      have hx2 : tb2 = some x := hs2.table (by rw [hx]; rfl) ▸ hx
      have hbl := SegHeld.table_live (hx2 ▸ hs2.held) hbx
      exact handed_later (hs1.tableHanded b hbt1) (hs2.frame.2.2.1.2.2 b hbl).1 fun p hp ↦
        not_own_of_live hs2.frame.2.2.1 hbl hp
    · exact handed_earlier (hs2.tableHanded b hbt2) hs1 hfr

end

end ProverX64V3Clmul.Execute.SegWalk
