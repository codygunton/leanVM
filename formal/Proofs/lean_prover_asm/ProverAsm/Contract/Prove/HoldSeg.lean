module

public import ProverAsm.Contract.Prove.ImageStages
public import ProverAsm.Contract.Prove.HoldProve
public import ProverAsm.Contract.Prove.HoldAlloc
public import ProverAsm.Contract.Prove.ExecutionFreed
public import ProverAsm.Runtime.Ranges
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# A runtime whose invariant says `RunSeg`

`RunSeg Z σ0 m0 σ m` says what the run from `m0` (the runtime at `σ0`) to `m` (at `σ`) keeps. The contracts of
`execute_with` and `cpu::prove` do not say it. They hold for each runtime, and a runtime can say it: `segRt rt Z σ0 m0`
is `rt` that holds (`Runtime.hold`)

- the bytes that the run must keep (`SegKeep`): data memory at `m0` that is no `HeapByte` and in no GOT slot, and
- the hole, which is unmapped at `m0`,

and whose live blocks are of `SrcByte`s of `m0` (`LiveSrc`, `Runtime.watch`).

**`rtPre_unseg`**: at each call from `segRt rt Z σ0 m0`, the state holds this. A byte of the call's own memory `Z` is
not held, so the runtime cannot say that it stays mapped and none of the runtime's. The walk says it (`FromEntry`,
`Shim/CpuProve.lean`), and with it the state has `RunSeg` from `m0` (`runSeg_of_held`). The GOT slots need no
hold: `GotSlots` fixes their bytes, and says that they are none of the runtime's and in no live block.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Model.End ProverX64V3Clmul.Shim

@[expose] public section

/-- A byte of the runtime's GOT slots. -/
def GotByte [Kraken.Labels] (q : BitVec 64) : Prop := ∃ l ∈ runtimeSyms, InRange (gotAddr l) 8 q

/-- **The bytes that a run from `m0` must keep** (`RunSeg.same`), without the GOT slots. -/
def SegKeep [Kraken.Labels] (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) (q : BitVec 64) : Prop :=
  (m0.dmem.get? q).isSome ∧ ¬ HeapByte Z σ0 m0 q ∧ ¬ GotByte q

/-- **What the run from `m0` holds**: `SegKeep`'s bytes and the hole, no block hidden, the threads of `m0`. -/
def segSet [Kraken.Labels] (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) : HoldSet where
  F q := SegKeep Z σ0 m0 q ∨ InHole q
  L := []
  d₀ := m0.dmem
  tls := σ0.tls
  thr := σ0.thr

/-- The live blocks of `σ` are of `SrcByte`s of the start `m0`. -/
def LiveSrc (σ0 : RtState) (m0 : MachineData) (σ : RtState) : Prop :=
  ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → SrcByte σ0 m0 q

/-- **The runtime `rt` whose invariant also says what a run from `m0` holds**, and where its live blocks come from. -/
def segRt [Kraken.Labels] (rt : Runtime) (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) : Runtime :=
  (rt.hold (segSet Z σ0 m0)).watch (LiveSrc σ0 m0)

/-- The state `σ` at the runtime `segRt rt Z σ0 m0`. -/
def segSt [Kraken.Labels] (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) (σ : RtState) : RtState :=
  σ.hold (segSet Z σ0 m0)

/-- The state `σ` at `m` holds it, at a call with `S` bytes of stack. -/
abbrev SegHeld [Kraken.Labels] (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) (S : Nat) (σ : RtState)
    (m : MachineData) : Prop := HeldAt (segSet Z σ0 m0) S σ m

section
variable [Kraken.Labels] {rt : Runtime} {Z W : BitVec 64 → Prop} {σ0 σ σ' : RtState} {m0 m m' : MachineData}
  {S : Nat} {G Rel : BitVec 64 → Prop} {L : List (BitVec 64 × Nat)} {bl : List HeapBlock}

/-- **A call at a watched runtime** is one at the runtime itself, in a state that meets `X`. -/
theorem rtPre_watch {X : RtState → Prop} : RtPre (rt.watch X) S σ m ↔ RtPre rt S σ m ∧ X σ :=
  ⟨fun ⟨h1, ⟨h2, hX⟩, h3⟩ ↦ ⟨⟨h1, h2, h3⟩, hX⟩, fun ⟨⟨h1, h2, h3⟩, hX⟩ ↦ ⟨h1, ⟨h2, hX⟩, h3⟩⟩

theorem rtPostRel_watch {X : RtState → Prop} :
    RtPostRel (rt.watch X) S σ σ' G Rel m m' ↔ RtPostRel rt S σ σ' G Rel m m' ∧ X σ' :=
  ⟨fun ⟨h1, ⟨h2, hX⟩, h3⟩ ↦ ⟨⟨h1, h2, h3⟩, hX⟩, fun ⟨⟨h1, h2, h3⟩, hX⟩ ↦ ⟨h1, ⟨h2, hX⟩, h3⟩⟩

theorem byte_cases (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) (q : BitVec 64) :
    HeapByte Z σ0 m0 q ∨ GotByte q ∨ SegKeep Z σ0 m0 q := by
  by_cases h1 : HeapByte Z σ0 m0 q
  · exact .inl h1
  by_cases h2 : GotByte q
  · exact .inr (.inl h2)
  refine .inr (.inr ⟨?_, h1, h2⟩)
  cases h : m0.dmem.get? q with
  | none => exact absurd (.inr (.inl (by rw [h]; rfl))) h1
  | some _ => rfl

/-- What `GotSlots` says of a GOT slot's byte. -/
theorem gotByte_facts {d : DataMem} (h : GotSlots σ d) {q : BitVec 64} (hq : GotByte q) :
    (d.get? q).isSome ∧ ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := by
  obtain ⟨l, hl, hin⟩ := hq
  obtain ⟨i, hi, rfl⟩ := range_offset hin
  exact ⟨(h.1 l hl).1.1 i hi, (h.1 l hl).2.2 i hi, fun b hb ↦ h.2.1 b hb l hl i hi⟩

theorem gotByte_same {d d' : DataMem} (h : GotSlots σ d) (h' : GotSlots σ' d') {q : BitVec 64} (hq : GotByte q) :
    d'.get? q = d.get? q := by
  obtain ⟨l, hl, hin⟩ := hq
  obtain ⟨i, hi, rfl⟩ := range_offset hin
  exact ((h'.1 l hl).1.byte hi).trans ((h.1 l hl).1.byte hi).symm

omit [Kraken.Labels] in
theorem not_none_of_some {d : DataMem} {q : BitVec 64} (h : (d.get? q).isSome) : ¬ (d.get? q).isNone := fun hn ↦ by
  rw [Option.isNone_iff_eq_none.mp hn] at h
  cases h

/-- The bytes that the run must keep are none of the hole's. -/
theorem SegKeep.not_hole (hu : HoleUnmapped m0.dmem) {q : BitVec 64} (h : SegKeep Z σ0 m0 q) : ¬ InHole q :=
  fun hh ↦ not_none_of_some h.1 (hu q hh)

/-- A live block that the state shows is one of `rt`'s, and the reverse: no block is hidden. -/
theorem mem_seg {b : HeapBlock} : b ∈ (segSt Z σ0 m0 σ).live ↔ b ∈ σ.live :=
  mem_hold.trans (and_iff_left List.not_mem_nil)

/-- A held byte that the runtime owns or that is not data memory was not data memory at the start. -/
theorem held_none (hu : HoleUnmapped m0.dmem) (hH : Held (segSet Z σ0 m0) σ m.dmem) {q : BitVec 64}
    (hq : (segSet Z σ0 m0).F q) (h : σ.own q ∨ (m.dmem.get? q).isNone) : (m0.dmem.get? q).isNone := by
  refine Classical.byContradiction fun hn ↦ ?_
  have hh : ¬ InHole q := fun hh ↦ hn (hu q hh)
  exact h.elim (hH.own q hq hh) (not_none_of_some (hH.isSome hq hh))

/-- **`RunSeg` from the held bytes, the GOT slots, the live blocks' source and the walk's facts since the start** (`hk`,
`ho`, at the runtime's state `segSt`). -/
theorem runSeg_of_held (hu : HoleUnmapped m0.dmem) (hg0 : GotSlots σ0 m0.dmem) (hg : GotSlots σ m.dmem)
    (hH : Held (segSet Z σ0 m0) σ m.dmem) (hl : LiveSrc σ0 m0 σ) (hk : KeptOff (segSt Z σ0 m0 σ0).own m0.dmem m.dmem)
    (ho : ∀ q, (segSt Z σ0 m0 σ).own q → (segSt Z σ0 m0 σ0).own q ∨ (m0.dmem.get? q).isNone) : RunSeg Z σ0 m0 σ m where
  own q hq := (ho q (.inl hq)).elim (fun h ↦ h.elim .inl fun h ↦ .inr (.inl (held_none hu hH h (.inl hq)))) fun h ↦
      .inr (.inl h)
  live := hl
  gone q hq := by
    by_cases h0 : (m0.dmem.get? q).isNone
    · exact .inr (.inl h0)
    by_cases h1 : (segSt Z σ0 m0 σ0).own q
    · exact h1.elim .inl fun h ↦ .inr (.inl (held_none hu hH h (.inr hq)))
    · exact absurd hq (not_none_of_some (hk q h1 (by simpa using h0)))
  same q hq := ((byte_cases Z σ0 m0 q).resolve_left hq).elim (gotByte_same hg0 hg) fun h ↦ hH.same q (.inl h)
  hole _ hh _ := hH.isNone (.inr hh) hh

omit [Kraken.Labels] in
/-- **A call whose run has `RunSeg` gives the two clauses.** -/
theorem RunSeg.clauses (h : RunSeg Z σ m σ' m') : NewLiveFrom σ m σ' ∧ HoleKept m m' :=
  ⟨fun b hb ↦ .inr (h.live b hb), h.hole⟩

/-! ## A call's precondition -/

/-- **At the start** the bytes are held, if the call's stack is in `Z`. -/
theorem segHeld_start (hpre : RtPre rt S σ0 m0) (hu : HoleUnmapped m0.dmem) (hZ : ∀ q, scratchRet m0 S q → Z q) :
    SegHeld Z σ0 m0 S σ0 m0 := by
  obtain ⟨⟨-, -, hst⟩, -, hla, -, hg, -⟩ := hpre
  exact {
    same := fun _ _ ↦ rfl
    mapped := fun _ hq hh ↦ hq.elim (·.1) fun h ↦ absurd h hh
    hole := fun _ _ hh ↦ hu _ hh
    own := fun _ hq hh ho ↦ hq.elim (fun h ↦ h.2.1 (.inl ho)) hh
    vis := fun b hb _ i hi hq ↦ hq.elim
      (fun h ↦ h.2.1 (.inr (.inr (.inl ⟨b, hb, ProverAsm.Runtime.inRange_add hi⟩))))
      fun h ↦ not_none_of_some ((hla.2.2 b hb).1 i hi) (hu _ h)
    hid := fun _ h ↦ absurd h List.not_mem_nil
    disj := hla.2.1
    threads := ⟨rfl, rfl⟩
    stack := fun q hq hs ↦ hq.elim (fun h ↦ h.2.1 (.inr (.inr (.inr (hZ q hs))))) fun h ↦ by
      obtain ⟨i, hi, rfl⟩ := range_offset hs
      exact not_none_of_some (hst i hi) (hu _ h)
    got := fun l hl i hi hq ↦ hq.elim (fun h ↦ h.2.2 ⟨l, hl, ProverAsm.Runtime.inRange_add hi⟩) fun h ↦
      not_none_of_some ((hg.1 l hl).1.1 i hi) (hu _ h) }

/-- **The start of the run is a call from `segRt rt Z σ0 m0`.** -/
theorem rtPre_seg (hpre : RtPre rt S σ0 m0) (hu : HoleUnmapped m0.dmem) (hZ : ∀ q, scratchRet m0 S q → Z q) :
    RtPre (segRt rt Z σ0 m0) S (segSt Z σ0 m0 σ0) m0 :=
  rtPre_watch.mpr ⟨hpre.hold (segHeld_start hpre hu hZ), fun b hb _ hq ↦ .inr (.inr ⟨b, mem_seg.mp hb, hq⟩)⟩

/-- **At each call from `segRt rt Z σ0 m0`, the run from `m0` has `RunSeg`**, if the walk knows `KeptOff` and the source
of the runtime's memory since `m0`. -/
theorem rtPre_unseg (hu : HoleUnmapped m0.dmem) (hg0 : GotSlots σ0 m0.dmem) (h : RtPre (segRt rt Z σ0 m0) S σ m)
    (hk : KeptOff (segSt Z σ0 m0 σ0).own m0.dmem m.dmem)
    (ho : ∀ q, σ.own q → (segSt Z σ0 m0 σ0).own q ∨ (m0.dmem.get? q).isNone) :
    ∃ r : RtState, σ = segSt Z σ0 m0 r ∧ RtPre rt S r m ∧ SegHeld Z σ0 m0 S r m ∧ RunSeg Z σ0 m0 r m := by
  obtain ⟨h, hl⟩ := rtPre_watch.mp h
  obtain ⟨r, rfl, hr, hF⟩ := h.unhold
  exact ⟨r, rfl, hr, hF, runSeg_of_held hu hg0 hr.2.2.2.2.1 hF.toHeld (fun b hb ↦ hl b (mem_seg.mpr hb)) hk ho⟩

/-! ## A call's postcondition -/

/-- **A call whose new blocks are `HeapByte`s and that leaves the hole alone ends with the bytes held.** -/
theorem holdEnd_seg (h : RtPostRel rt S σ σ' G Rel m m') (hH : SegHeld Z σ0 m0 S σ m) (hs : RunSeg Z σ0 m0 σ m)
    (hl : NewLiveFrom σ m σ') (hk : HoleKept m m') : HoldEnd (segSet Z σ0 m0) σ' m'.dmem where
  hole q hq hh := hk q hh (hH.isNone hq hh)
  hid _ hb := absurd hb List.not_mem_nil
  vis b hb _ i hi hq := hq.elim
    (fun hq ↦ hq.2.1 (hs.back (hl.live b hb _ (ProverAsm.Runtime.inRange_add hi)).heap))
    fun hq ↦ not_none_of_some ((h.2.2.1.2.2 b hb).1 i hi) (hk _ hq (hH.isNone (.inr hq) hq))

/-- **What a call leaves at `rt`, at `segRt`**: from the two clauses of the call. `hG`: the caller gives data memory,
none of the bytes that the run must keep. -/
theorem rtPostRel_seg (h : RtPostRel rt S σ σ' G Rel m m') (hH : SegHeld Z σ0 m0 S σ m) (hs : RunSeg Z σ0 m0 σ m)
    (hG : ∀ q, G q → (m.dmem.get? q).isSome ∧ ¬ SegKeep Z σ0 m0 q) (hl : NewLiveFrom σ m σ') (hk : HoleKept m m') :
    RtPostRel (segRt rt Z σ0 m0) S (segSt Z σ0 m0 σ) (segSt Z σ0 m0 σ') G Rel m m' :=
  rtPostRel_watch.mpr ⟨RtPostRel.hold h hH (fun q hq hx ↦ hq.elim (hG q hx).2 fun hq ↦
    not_none_of_some (hG q hx).1 (hH.isNone (.inr hq) hq)) (holdEnd_seg h hH hs hl hk),
    fun b hb q hq ↦ hs.src (hl.live b (mem_seg.mp hb) q hq)⟩

theorem rtPostW_seg (h : RtPostW rt S σ σ' W m m') (hH : SegHeld Z σ0 m0 S σ m) (hs : RunSeg Z σ0 m0 σ m)
    (hW : ∀ q, W q → (m.dmem.get? q).isSome ∧ ¬ SegKeep Z σ0 m0 q) (hl : NewLiveFrom σ m σ') (hk : HoleKept m m') :
    RtPostW (segRt rt Z σ0 m0) S (segSt Z σ0 m0 σ) (segSt Z σ0 m0 σ') W m m' :=
  ⟨rtPostRel_seg h.1 hH hs hW hl hk, fun p hp ↦ hp.elim (fun hp ↦ (h.2 p hp).imp_left .inl) fun hp ↦ .inl (.inr hp)⟩

/-- `rtPostW_unseg` with the facts at the entry for another runtime `rt0`. -/
theorem rtPostW_unseg_at {rt0 : Runtime} (hpre : RtPre rt0 S σ0 m0) (hu : HoleUnmapped m0.dmem) (hZ : ∀ q, scratchRet m0 S q → Z q)
    (h : RtPostW (segRt rt Z σ0 m0) S (segSt Z σ0 m0 σ0) σ' W m0 m') :
    ∃ r : RtState, σ' = segSt Z σ0 m0 r ∧ RtPostW rt S σ0 r W m0 m' ∧ RunSeg Z σ0 m0 r m' := by
  obtain ⟨h1, hl⟩ := rtPostRel_watch.mp h.1
  obtain ⟨r, rfl, hp, hH⟩ := RtPostW.unhold ⟨h1, h.2⟩ (segHeld_start hpre hu hZ)
  exact ⟨r, rfl, hp, runSeg_of_held hu hpre.2.2.2.2.1 (RtPostRel.got hp.1) hH (fun b hb ↦ hl b (mem_seg.mpr hb))
    (fun q hq ↦ h1.1.2 q fun hx ↦ hx.elim hq id) h.2⟩

/-- **What a call from the start leaves at `segRt`, at `rt`**, with `RunSeg` over the call. -/
theorem rtPostW_unseg (hpre : RtPre rt S σ0 m0) (hu : HoleUnmapped m0.dmem) (hZ : ∀ q, scratchRet m0 S q → Z q)
    (h : RtPostW (segRt rt Z σ0 m0) S (segSt Z σ0 m0 σ0) σ' W m0 m') :
    ∃ r : RtState, σ' = segSt Z σ0 m0 r ∧ RtPostW rt S σ0 r W m0 m' ∧ RunSeg Z σ0 m0 r m' :=
  rtPostW_unseg_at hpre hu hZ h

/-! ## The clauses on objects and blocks -/

/-- A byte of a caller's object is data memory. -/
theorem callerObjs_some (h : CallerObjs σ m S L) {o : BitVec 64 × Nat} (ho : o ∈ L) {q : BitVec 64}
    (hq : InRange o.1 o.2 q) : (m.dmem.get? q).isSome := by
  obtain ⟨i, hi, rfl⟩ := range_offset hq
  exact (h o ho).1 i hi

theorem callerObjs_seg (h : CallerObjs σ0 m0 S L) (hu : HoleUnmapped m0.dmem)
    (hL : ∀ q, (∃ o ∈ L, InRange o.1 o.2 q) → Z q) : CallerObjs (segSt Z σ0 m0 σ0) m0 S L :=
  h.hold fun o ho i hi hq ↦ hq.elim
    (fun hq ↦ hq.2.1 (.inr (.inr (.inr (hL _ ⟨o, ho, ProverAsm.Runtime.inRange_add hi⟩)))))
    fun hq ↦ not_none_of_some ((h o ho).1 i hi) (hu _ hq)

theorem callerObjs_unseg (h : CallerObjs (segSt Z σ0 m0 σ) m S L) :
    CallerObjs σ m S L ∧ OffObjs (SegKeep Z σ0 m0) L :=
  ⟨h.unhold.1, fun o ho i hi hq ↦ h.unhold.2 o ho i hi (.inl hq)⟩

/-- The caller's slots `L'`, among its objects `L`, are not the runtime's at `segRt`. -/
theorem slotsKept_seg {L' : List (BitVec 64 × Nat)} (h : SlotsKept σ' L') (hc : CallerObjs σ m S L)
    (hL : OffObjs (SegKeep Z σ0 m0) L) (hH : SegHeld Z σ0 m0 S σ m) (hsub : ∀ o ∈ L', o ∈ L) :
    SlotsKept (segSt Z σ0 m0 σ') L' := fun o ho i hi hx ↦
  hx.elim (h o ho i hi) fun hx ↦ hx.elim (hL o (hsub o ho) i hi) fun hx ↦
    not_none_of_some ((hc o (hsub o ho)).1 i hi) (hH.isNone (.inr hx) hx)

theorem owned_seg (h : Owned σ m σ' bl) : Owned (segSt Z σ0 m0 σ) m (segSt Z σ0 m0 σ') bl :=
  ⟨h.1, fun b hb ↦ ⟨(h.2 b hb).1, mem_seg.mpr (h.2 b hb).2.1, fun i hi ↦ ((h.2 b hb).2.2 i hi).imp_left .inl⟩⟩

theorem owned_unseg (hu : HoleUnmapped m0.dmem) (h : Owned (segSt Z σ0 m0 σ0) m0 (segSt Z σ0 m0 σ') bl)
    (hs : RunSeg Z σ0 m0 σ' m') : Owned σ0 m0 σ' bl :=
  ⟨h.1, fun b hb ↦ ⟨(h.2 b hb).1, mem_seg.mp (h.2 b hb).2.1, fun i hi ↦ by
    rcases (h.2 b hb).2.2 i hi with (hx | hx | hx) | hx
    · exact .inl hx
    · exact absurd (hs.live b (mem_seg.mp (h.2 b hb).2.1) _ (ProverAsm.Runtime.inRange_add hi)).heap hx.2.1
    · exact .inr (hu _ hx)
    · exact .inr hx⟩⟩

theorem source_seg {Fd : HeapBlock → Prop} {q : BitVec 64} (h : Source σ m Fd q) :
    Source (segSt Z σ0 m0 σ) m Fd q := h.imp_left .inl

end

section
variable [Host] {rt : Runtime} {Z : BitVec 64 → Prop} {σ0 : RtState} {m0 : MachineData} {S : Nat}

/-- `memcpy`'s contract at the segment's runtime, which has the fixed bytes of `rt`. -/
theorem memcpySpec_seg (h : MemcpySpec rt S) : MemcpySpec (segRt rt Z σ0 m0) S :=
  h.of_inv fun _ d ⟨⟨r, e, hi, _⟩, _⟩ ↦ ⟨r, d, hi, fun _ hq ↦ ⟨e ▸ .inl hq, rfl⟩⟩

/-- `free`'s contract at `segRt`: it makes no new live block. -/
theorem freeSpec_seg (h : FreeSpec rt S) : FreeSpec (segRt rt Z σ0 m0) S := fun σ n m ⟨⟨hp, hb⟩, h1⟩ ↦ by
  obtain ⟨hp, hl⟩ := rtPre_watch.mp hp
  refine (h.hold (H := segSet Z σ0 m0) σ n m ⟨⟨hp, hb⟩, h1⟩).mono fun _ ⟨a, b, ⟨σ', hA, hh⟩, c⟩ ↦
      ⟨a, b, ⟨σ', ?_, hh⟩, c⟩
  rcases hA with ⟨e, hA, hl'⟩ | ⟨e, hA, hl'⟩
  · exact .inl ⟨e, rtPostRel_watch.mpr ⟨hA, fun b hb ↦ hl b (hl' ▸ hb)⟩, hl'⟩
  · exact .inr ⟨e, rtPostRel_watch.mpr ⟨hA, fun b hb ↦ hl b (List.mem_of_mem_erase (hl' ▸ hb))⟩, hl'⟩

end

end

#guard_axioms runSeg_of_held
#guard_axioms rtPre_seg
#guard_axioms rtPre_unseg
#guard_axioms rtPostRel_seg
#guard_axioms freeSpec_seg
#guard_axioms rtPostW_unseg

end ProverAsm.Contract.Prove.EntryImage
