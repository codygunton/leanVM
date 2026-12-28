module

public import ProverAsm.Contract.Prove.ExecuteOnceShared
public import ProverAsm.Runtime.SharedAlloc
public import ProverX64V3Clmul.Runtime.Publish
import ProverAsm.Heavy

/-!
# The shared memory with its history since the entry

A function that calls the C library and dispatches jobs is walked at the runtime that owns the shared memory (`sharedRt`, `view`). This view forgets
what `SharedStep` asks at the function's return: which held bytes were written, which held blocks are still live, and what the shared state is now. The
history is a part of the shared state here, so the walk carries it.

- `VStable`: the names `writes` and `frees` of a vocabulary do not grow over a step that leaves the held memory alone;
- `HistAt`: the state of the shared memory at `r` in `d`, since the entry `m0` with the runtime at `σ0`, the shared memory `H0` and the function's
  own blocks `F0`, which it may free. It holds each byte of the held blocks, and each byte that was held at the entry and that the function
  could not take (`Limbo`);
- `histShared`: `HistAt` as a `Shared`, closed under its `step`: each `free` and each allocation keeps it;
- **`histVocab`**: the vocabulary for the walk, the names wide. It is one for each dispatch of the function and for its calls of the C library;
- `topoShared`: the shared memory with `TOPOLOGY` set up;
- `hist_entry`: it holds at the entry; `hist_step`: a dispatch's `SharedStep` for `V` is one for `histVocab`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End

@[expose] public section

section
variable [Kraken.Labels]

/-- **The names of `V` do not grow over a quiet step**: from `σ` in `d` to `σ'` in `d'`, the threads the same, the held bytes `H` and the blocks that have one
left alone. -/
structure VStable (V : ExecVocab) : Prop where
  sets : ∀ {σ σ' : RtState} {d d' : DataMem} {H : BitVec 64 → Prop}, V.Sh.At σ d H → LiveApart σ d → SameThreads σ σ' → LiveApart σ' d' →
    (∀ p, H p → d'.get? p = d.get? p) → (∀ p, H p → ¬ σ'.own p) → (∀ b ∈ σ.live, Meets H b → b ∈ σ'.live) →
    (∀ b ∈ σ'.live, b ∈ σ.live ∨ ¬ Meets H b) →
    (∀ p, V.writes σ' d' H p → V.writes σ d H p) ∧ ∀ b, V.frees σ' d' H b → V.frees σ d H b

/-- **The blocks that the function may free**: its own at the entry, `F0`, and those that `V` names. -/
def frees0 (V : ExecVocab) (σ0 : RtState) (H0 : BitVec 64 → Prop) (m0 : MachineData) (F0 : HeapBlock → Prop) (b : HeapBlock) : Prop :=
  F0 b ∨ V.frees σ0 m0.dmem H0 b

/-- A byte that the function may get from the runtime: the runtime's at the entry, unmapped, or in a block that it may free. -/
def Src0 (V : ExecVocab) (σ0 : RtState) (H0 : BitVec 64 → Prop) (m0 : MachineData) (F0 : HeapBlock → Prop) (p : BitVec 64) : Prop :=
  Source σ0 m0 (frees0 V σ0 H0 m0 F0) p

/-- A byte held at the entry that the function cannot get. -/
def Limbo (V : ExecVocab) (σ0 : RtState) (H0 : BitVec 64 → Prop) (m0 : MachineData) (F0 : HeapBlock → Prop) (p : BitVec 64) : Prop :=
  HeldMem σ0 H0 p ∧ ¬ Src0 V σ0 H0 m0 F0 p

/-- **What happened to the shared memory since the entry**, the runtime at `r` in `d` and the shared memory `H`; `Hq` the bytes that the walk holds.

- `held`: `Hq` is the held memory and `Limbo`;
- `same`: a byte of `Limbo` that `V` does not name has its value of the entry;
- `grow`, `live`: where the held bytes and the live blocks that have one come from;
- `keeps`: a held block of the entry that the function cannot free is live;
- `writes`, `frees`: what a later call may write or free is what the function may, or comes from `Src0`. -/
structure Since (V : ExecVocab) (σ0 : RtState) (H0 : BitVec 64 → Prop) (m0 : MachineData) (F0 : HeapBlock → Prop) (r : RtState) (d : DataMem)
    (H Hq : BitVec 64 → Prop) : Prop where
  held : ∀ p, Hq p ↔ HeldMem r H p ∨ Limbo V σ0 H0 m0 F0 p
  same : ∀ p, Limbo V σ0 H0 m0 F0 p → ¬ V.writes σ0 m0.dmem H0 p → d.get? p = m0.dmem.get? p
  grow : ∀ p, HeldMem r H p → HeldMem σ0 H0 p ∨ Src0 V σ0 H0 m0 F0 p
  live : ∀ b ∈ r.live, Meets Hq b → b ∈ σ0.live ∨ ∀ i < b.2, Src0 V σ0 H0 m0 F0 (b.1 + BitVec.ofNat 64 i)
  keeps : ∀ b ∈ σ0.live, Meets H0 b → ¬ frees0 V σ0 H0 m0 F0 b → b ∈ r.live
  writes : ∀ p, V.writes r d H p → V.writes σ0 m0.dmem H0 p ∨ Src0 V σ0 H0 m0 F0 p
  frees : ∀ b, V.frees r d H b → frees0 V σ0 H0 m0 F0 b ∨ ∀ i < b.2, Src0 V σ0 H0 m0 F0 (b.1 + BitVec.ofNat 64 i)

/-- **The shared memory with its history**: the state of `V` with some held memory `H`, and `Since`. -/
def HistAt (V : ExecVocab) (σ0 : RtState) (H0 : BitVec 64 → Prop) (m0 : MachineData) (F0 : HeapBlock → Prop) (r : RtState) (d : DataMem)
    (Hq : BitVec 64 → Prop) : Prop :=
  ∃ H, V.Sh.At r d H ∧ LiveApart r d ∧ (∀ p, Hq p → (d.get? p).isSome ∧ ¬ r.own p ∧ GotApart p 1) ∧ Since V σ0 H0 m0 F0 r d H Hq

/-- **What the entry owes for the history**: the function's own blocks are live and hold no shared byte. -/
structure HistPre (V : ExecVocab) (σ0 : RtState) (H0 : BitVec 64 → Prop) (m0 : MachineData) (F0 : HeapBlock → Prop) : Prop where
  at' : V.Sh.At σ0 m0.dmem H0
  apart : LiveApart σ0 m0.dmem
  own : ∀ b, F0 b → b ∈ σ0.live ∧ ¬ Meets H0 b

end

end

public section

section
variable [Kraken.Labels] {V : ExecVocab} {σ0 r r' : RtState} {H0 H H' Hq : BitVec 64 → Prop} {m0 d d' : MachineData} {F0 : HeapBlock → Prop}

/-- A block that the function may free was live at the entry. -/
theorem HistPre.freed (h : HistPre V σ0 H0 m0 F0) {b : HeapBlock} (hb : frees0 V σ0 H0 m0 F0 b) (hp : 0 < b.2) : b ∈ σ0.live :=
  hb.elim (fun hb ↦ (h.own b hb).1) fun hb ↦ (V.frees_held h.at' hb hp).1

/-- **A block of the entry that the function cannot free** has no byte that the function may get. -/
theorem HistPre.not_src (h : HistPre V σ0 H0 m0 F0) {b : HeapBlock} (hb : b ∈ σ0.live) (hn : ¬ frees0 V σ0 H0 m0 F0 b) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) : ¬ Src0 V σ0 H0 m0 F0 p := by
  obtain ⟨i, hi, rfl⟩ := range_exists hp
  rintro (hx | hx | ⟨b', hb', hx⟩)
  · exact h.apart.1 b hb i hi hx
  · exact isNone_absurd ((h.apart.2.2 b hb).1 i hi) hx
  · exact hn (liveApart_eq h.apart hb (h.freed hb' (Nat.zero_lt_of_lt hx)) hp hx ▸ hb')

/-- **At the entry.** -/
theorem hist_entry (h : HistPre V σ0 H0 m0 F0) (hg : ∀ b ∈ σ0.live, GotApart b.1 b.2) : HistAt V σ0 H0 m0 F0 σ0 m0.dmem (HeldMem σ0 H0) := by
  refine ⟨H0, h.at', h.apart, fun p hp ↦ ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := heldMem_off h.at' h.apart hg hp
    refine ⟨h1, h2, fun l hl i hi hin ↦ h3 l hl ?_⟩
    have e : gotAddr l + BitVec.ofNat 64 i = p := by
      unfold InRange at hin
      have h0 : (gotAddr l + BitVec.ofNat 64 i - p).toNat = 0 := by omega
      have h0 : gotAddr l + BitVec.ofNat 64 i - p = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
      have := congrArg (· + p) h0
      simpa [BitVec.sub_add_cancel] using this
    rw [← e]
    exact inRange_add hi
  · exact {
      held := fun p ↦ ⟨.inl, fun hp ↦ hp.elim id (·.1)⟩
      same := fun _ _ _ ↦ rfl
      grow := fun _ hp ↦ .inl hp
      live := fun _ hb _ ↦ .inl hb
      keeps := fun _ hb _ _ ↦ hb
      writes := fun _ hp ↦ .inl hp
      frees := fun _ hb ↦ .inl (.inr hb) }

/-- A block that is live and has a byte of `Hq`, in `Limbo`, was live at the entry. -/
theorem Since.held_mono (h : Since V σ0 H0 m0 F0 r d.dmem H Hq) {p : BitVec 64} (hp : HeldMem r H p) : Hq p := (h.held p).mpr (.inl hp)

/-- **The history over a quiet step.** -/
theorem hist_quiet (hV : VStable V) (h : HistAt V σ0 H0 m0 F0 r d.dmem Hq) (ht : SameThreads r r') (hla : LiveApart r' d'.dmem)
    (hs : ∀ p, Hq p → d'.dmem.get? p = d.dmem.get? p) (ho : ∀ p, Hq p → ¬ r'.own p) (hk : ∀ b ∈ r.live, Meets Hq b → b ∈ r'.live)
    (hn : ∀ b ∈ r'.live, b ∈ r.live ∨ ¬ Meets Hq b) (hp0 : HistPre V σ0 H0 m0 F0) : HistAt V σ0 H0 m0 F0 r' d'.dmem Hq := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  have sub : ∀ p, H p → Hq p := fun p hp ↦ h4.held_mono (d := d) (.inl hp)
  have mt : ∀ {b}, Meets H b → Meets Hq b := fun ⟨q, hq, hin⟩ ↦ ⟨q, sub q hq, hin⟩
  have hs' := fun p hp ↦ hs p (sub p hp)
  have ho' := fun p hp ↦ ho p (sub p hp)
  have hk' : ∀ b ∈ r.live, Meets H b → b ∈ r'.live := fun b hb hm ↦ hk b hb (mt hm)
  have hn' : ∀ b ∈ r'.live, b ∈ r.live ∨ ¬ Meets H b := fun b hb ↦ (hn b hb).imp_right fun h hm ↦ h (mt hm)
  have e : ∀ p, HeldMem r' H p ↔ HeldMem r H p := fun p ↦ by
    refine ⟨fun hp ↦ heldMem_sub hn' hp, fun hp ↦ hp.imp_right fun ⟨b, hb, hm, hin⟩ ↦ ⟨b, hk' b hb hm, hm, hin⟩⟩
  obtain ⟨v1, v2⟩ := hV.sets h1 h2 ht hla hs' ho' hk' hn'
  refine ⟨H, V.Sh.step h1 ht hla hs' ho' hk' hn', hla, fun p hp ↦ ⟨by rw [hs p hp]; exact (h3 p hp).1, ho p hp, (h3 p hp).2.2⟩, {
    held := fun p ↦ (h4.held p).trans (or_congr_left (e p).symm)
    same := fun p hp hw ↦ (hs p ((h4.held p).mpr (.inr hp))).trans (h4.same p hp hw)
    grow := fun p hp ↦ h4.grow p ((e p).mp hp)
    live := fun b hb hm ↦ (hn b hb).elim (fun hb ↦ h4.live b hb hm) fun hx ↦ absurd hm hx
    keeps := fun b hb hm hf ↦ hk b (h4.keeps b hb hm hf) ?_
    writes := fun p hp ↦ h4.writes p (v1 p hp)
    frees := fun b hb ↦ h4.frees b (v2 b hb) }⟩
  have hin : InRange b.1 b.2 b.1 := inRange_self (hp0.apart.2.2 b hb).2.2.2.2.1
  exact ⟨b.1, (h4.held _).mpr (.inr ⟨.inr ⟨b, hb, hm, hin⟩, hp0.not_src hb hf hin⟩), hin⟩

end

end

@[expose] public section

section
variable [Kraken.Labels]

/-- **`HistAt` as a state of the shared memory.** -/
def histShared (V : ExecVocab) (hV : VStable V) (σ0 : RtState) (H0 : BitVec 64 → Prop) (m0 : MachineData) (F0 : HeapBlock → Prop)
    (h0 : HistPre V σ0 H0 m0 F0) : Shared where
  At := HistAt V σ0 H0 m0 F0
  off h p hp := h.elim fun _ h ↦ h.2.2.1 p hp
  step {_ _ d d' _} h ht hla hs ho hk hn :=
    hist_quiet (d := { m0 with dmem := d }) (d' := { m0 with dmem := d' }) hV h ht hla hs ho hk hn h0

/-- **The vocabulary for the walk of the function**: the shared memory with its history. Its names are wide (each held byte, each live block that has one): the history
says what `V`'s names are. -/
def histVocab (V : ExecVocab) (hV : VStable V) (σ0 : RtState) (H0 : BitVec 64 → Prop) (m0 : MachineData) (F0 : HeapBlock → Prop)
    (h0 : HistPre V σ0 H0 m0 F0) : ExecVocab where
  Sh := histShared V hV σ0 H0 m0 F0 h0
  writes σ _ H p := HeldMem σ H p
  frees σ _ H b := b ∈ σ.live ∧ Meets H b
  topology := fun {_ d _} ⟨_, h1, _, _, h4⟩ p hp ↦ h4.held_mono (d := { m0 with dmem := d }) (.inl (V.topology h1 p hp))
  writes_held _ h := h
  frees_held _ h _ := h
  congr _ _ _ := ⟨fun _ h ↦ h, fun _ h ↦ h⟩

/-- **The shared memory of `V` with `TOPOLOGY` set up**, for the part of the function after the first dispatch. -/
def topoShared (V : ExecVocab) : Shared where
  At r d H := V.Sh.At r d H ∧ ∃ T, TopologyAt T d
  off h := V.Sh.off h.1
  step := fun ⟨h, T, hT⟩ ht hl hs ho hk hn ↦ ⟨V.Sh.step h ht hl hs ho hk hn, T, ProverX64V3Clmul.Runtime.TopologyAt.of_agree hT fun i hi ↦
    hs _ (V.topology h _ (inRange_add (Nat.lt_of_lt_of_le hi (by decide))))⟩

end

end

public section

section
variable [Kraken.Labels] {V : ExecVocab} {hV : VStable V} {σ0 r r' : RtState} {H0 H H' Hq W : BitVec 64 → Prop} {m0 d d' : MachineData}
  {F0 : HeapBlock → Prop} {h0 : HistPre V σ0 H0 m0 F0} {F : List HeapBlock} {rt : Runtime} {S : Nat}

/-- **The wide names are stable**, of any vocabulary. -/
theorem whole_stable (V : ExecVocab) : VStable V.whole where
  sets _ _ _ _ _ _ _ hn := ⟨fun _ hp ↦ heldMem_sub hn hp, fun b hb ↦ ⟨(hn b hb.1).resolve_right fun hx ↦ hx hb.2, hb.2⟩⟩

/-- **A byte that the walk sees as heap** (`own` of the entry's view, or unmapped there) and that is not held now is one that the function may get. -/
theorem src0_of_heap (h : Since V σ0 H0 m0 F0 r d.dmem H Hq) {p : BitVec 64}
    (hp : (view σ0 (HeldMem σ0 H0) fun _ ↦ False).own p ∨ (m0.dmem.get? p).isNone) (h0 : LiveApart σ0 m0.dmem) (hn : ¬ Hq p) : Src0 V σ0 H0 m0 F0 p := by
  refine Classical.byContradiction fun hs ↦ ?_
  rcases hp with (hp | hp | hp) | hp
  · exact hs (.inl hp)
  · refine hn ((h.held p).mpr (.inr ⟨?_, hs⟩))
    rcases hp with hp | ⟨b, hb, ⟨q, hq, hqb⟩, hin⟩
    · exact hp
    · rcases hq with hq | ⟨b', hb', hm, hin'⟩
      · exact .inr ⟨b, hb, ⟨q, hq, hqb⟩, hin⟩
      · exact .inr ⟨b, hb, liveApart_eq h0 hb hb' hqb hin' ▸ hm, hin⟩
  · exact hp
  · exact hs (.inr (.inl hp))

/-- **A dispatch's step, with the history.** `hsv`: `V`'s step from the state that the history has at the call; `hown`, `hnone`: what the walk knows of the
runtime's memory there; `hF`: the blocks `F` that the call takes are of bytes that the function may get, and hold no shared byte; `hW`: what the call writes of its
objects is not held. After it the history holds with the memory `Hq'`, and the step is one for `histVocab`. -/
theorem hist_step (h1 : V.Sh.At r d.dmem H) (h2 : LiveApart r d.dmem) (h3 : ∀ p, Hq p → (d.dmem.get? p).isSome ∧ ¬ r.own p ∧ GotApart p 1)
    (h4 : Since V σ0 H0 m0 F0 r d.dmem H Hq)
    (hs : SharedStep V rt S r r' H H' W (fun b ↦ b ∈ F ∨ V.frees r d.dmem H b) d d')
    (hown : ∀ p, r.own p → Src0 V σ0 H0 m0 F0 p) (hnone : ∀ p, (d.dmem.get? p).isNone → Src0 V σ0 H0 m0 F0 p)
    (hF : ∀ b ∈ F, b ∈ r.live ∧ ∀ i < b.2, Src0 V σ0 H0 m0 F0 (b.1 + BitVec.ofNat 64 i)) (hW : ∀ p, W p → ¬ Hq p)
    (hsc : ∀ p, Hq p → ¬ scratch d S p) :
    ∃ Hq', HistAt V σ0 H0 m0 F0 r' d'.dmem Hq' ∧ (∀ p, Hq' p ↔ HeldMem r' H' p ∨ Limbo V σ0 H0 m0 F0 p) ∧
      (∀ p, Limbo V σ0 H0 m0 F0 p → Hq p ∧ ¬ Source r d (fun b ↦ b ∈ F ∨ V.frees r d.dmem H b) p) ∧
      SharedStep (histVocab V hV σ0 H0 m0 F0 h0) rt S r r' Hq Hq' W
        (fun b ↦ b ∈ F ∨ (histVocab V hV σ0 H0 m0 F0 h0).frees r d.dmem Hq b) d d' := by
  -- what the call may take, the function may get
  have src : ∀ p, Source r d (fun b ↦ b ∈ F ∨ V.frees r d.dmem H b) p → Src0 V σ0 H0 m0 F0 p := fun p hp ↦ by
    rcases hp with hp | hp | ⟨b, hb | hb, hin⟩
    · exact hown p hp
    · exact hnone p hp
    · obtain ⟨i, hi, rfl⟩ := range_exists hin
      exact (hF b hb).2 i hi
    · rcases h4.frees b hb with hx | hx
      · exact .inr (.inr ⟨b, hx, hin⟩)
      · obtain ⟨i, hi, rfl⟩ := range_exists hin
        exact hx i hi
  have hla := hs.post.2.2.1
  have hgot := hs.post.2.2.2.2.2
  have lim : ∀ p, Limbo V σ0 H0 m0 F0 p → Hq p := fun p hp ↦ (h4.held p).mpr (.inr hp)
  have mono : ∀ p, HeldMem r H p → Hq p := fun p hp ↦ h4.held_mono hp
  have hfree : ∀ b, b ∈ F ∨ V.frees r d.dmem H b → 0 < b.2 → b ∈ F ∨ b ∈ r.live ∧ Meets Hq b := fun b hb hp ↦
    hb.imp_right fun hb ↦ by
      obtain ⟨g1, q, g2, g3⟩ := V.frees_held h1 hb hp
      exact ⟨g1, q, mono q (.inl g2), g3⟩
  have srcq : ∀ p, Source r d (fun b ↦ b ∈ F ∨ V.frees r d.dmem H b) p → Source r d (fun b ↦ b ∈ F ∨ b ∈ r.live ∧ Meets Hq b) p := fun p hp ↦
    hp.imp_right (·.imp_right fun ⟨b, hb, hin⟩ ↦ ⟨b, hfree b hb (Nat.zero_lt_of_lt hin), hin⟩)
  -- a live block that shares a byte with what the call may take is all of it
  have whole : ∀ b ∈ r.live, ∀ q, InRange b.1 b.2 q → Source r d (fun b ↦ b ∈ F ∨ V.frees r d.dmem H b) q → b ∈ F ∨ V.frees r d.dmem H b :=
    fun b hb q hin hq ↦ by
      obtain ⟨i, hi, rfl⟩ := range_exists hin
      rcases hq with hq | hq | ⟨b', hb', hin'⟩
      · exact absurd hq (h2.1 b hb i hi)
      · exact absurd hq (isNone_absurd ((h2.2.2 b hb).1 i hi))
      · have hl' : b' ∈ r.live := hb'.elim (fun hx ↦ (hF b' hx).1) fun hx ↦ (V.frees_held h1 hx (Nat.zero_lt_of_lt hin')).1
        exact liveApart_eq h2 hb hl' hin hin' ▸ hb'
  let Hq' : BitVec 64 → Prop := fun p ↦ HeldMem r' H' p ∨ Limbo V σ0 H0 m0 F0 p
  -- a live block with a held byte after the call
  have blk : ∀ b ∈ r'.live, Meets Hq' b → (b ∈ F ∨ b ∈ r.live ∧ Meets Hq b) ∨
      ∀ i < b.2, Source r d (fun b ↦ b ∈ F ∨ V.frees r d.dmem H b) (b.1 + BitVec.ofNat 64 i) := fun b hb ⟨q, hq, hin⟩ ↦ by
    rcases hs.live b hb with hl | hl
    · have key : Hq q ∨ Source r d (fun b ↦ b ∈ F ∨ V.frees r d.dmem H b) q :=
        hq.elim (fun hq ↦ (hs.grow q hq).imp_left (mono q)) fun hq ↦ .inl (lim q hq)
      rcases key with hx | hx
      · exact .inl (.inr ⟨hl, q, hx, hin⟩)
      · exact .inl (hfree b (whole b hl q hin hx) (Nat.zero_lt_of_lt hin))
    · exact .inr hl
  have off : ∀ p, Hq' p → (d'.dmem.get? p).isSome ∧ ¬ r'.own p ∧ GotApart p 1 := fun p hp ↦ by
    rcases hp with hp | hp
    · obtain ⟨g1, g2, g3⟩ := heldMem_off hs.state hla hgot.2.1 hp
      refine ⟨g1, g2, fun l hl i hi hin ↦ g3 l hl ?_⟩
      have e : gotAddr l + BitVec.ofNat 64 i = p := by
        unfold InRange at hin
        have h0 : gotAddr l + BitVec.ofNat 64 i - p = 0#64 := BitVec.eq_of_toNat_eq (by
          have : (gotAddr l + BitVec.ofNat 64 i - p).toNat = 0 := by omega
          simpa using this)
        have := congrArg (· + p) h0
        simpa [BitVec.sub_add_cancel] using this
      rw [← e]
      exact inRange_add hi
    · have hn : ¬ Source r d (fun b ↦ b ∈ F ∨ V.frees r d.dmem H b) p := fun hx ↦ hp.2 (src p hx)
      obtain ⟨g1, g2, g3⟩ := h3 p (lim p hp)
      refine ⟨hs.post.1.2 p (fun hx ↦ hn (hx.elim .inl fun hx ↦ .inr (.inr hx))) g1, fun hx ↦ hn (hs.own p hx), g3⟩
  have hgrow : ∀ p, HeldMem r' Hq' p → HeldMem r Hq p ∨ Source r d (fun b ↦ b ∈ F ∨ b ∈ r.live ∧ Meets Hq b) p := fun p hp ↦ by
    rcases hp with (hp | hp) | ⟨b, hb, hm, hin⟩
    · exact (hs.grow p hp).imp (fun hx ↦ .inl (mono p hx)) (srcq p)
    · exact .inl (.inl (lim p hp))
    · rcases blk b hb hm with (hx | hx) | hx
      · exact .inr (.inr (.inr ⟨b, .inl hx, hin⟩))
      · exact .inl (.inr ⟨b, hx.1, hx.2, hin⟩)
      · obtain ⟨i, hi, rfl⟩ := range_exists hin
        exact .inr (srcq _ (hx i hi))
  have hat : HistAt V σ0 H0 m0 F0 r' d'.dmem Hq' := ⟨H', hs.state, hla, off, {
      held := fun _ ↦ Iff.rfl
      same := fun p hp hw ↦ by
        have hn : ¬ Source r d (fun b ↦ b ∈ F ∨ V.frees r d.dmem H b) p := fun hx ↦ hp.2 (src p hx)
        refine (hs.post.2.2.2.1 p fun hx ↦ ?_).trans (h4.same p hp hw)
        rcases hx with hx | hx | (hx | hx | hx) | hx
        · exact hn (.inl hx)
        · exact hsc p (lim p hp) hx
        · exact hW p hx (lim p hp)
        · exact (h4.writes p hx).elim hw hp.2
        · exact hn (.inr (.inr hx))
        · exact hn (.inr (.inl hx))
      grow := fun p hp ↦ (hs.grow p hp).elim (h4.grow p) fun hx ↦ .inr (src p hx)
      live := fun b hb hm ↦ by
        rcases blk b hb hm with (hx | hx) | hx
        · exact .inr (hF b hx).2
        · exact h4.live b hx.1 hx.2
        · exact .inr fun i hi ↦ src _ (hx i hi)
      keeps := fun b hb hm hf ↦ by
        refine hs.keeps b (h4.keeps b hb hm hf) fun hx ↦ ?_
        have hpos := (h0.apart.2.2 b hb).2.2.2.2.1
        have hin : InRange b.1 b.2 b.1 := inRange_self hpos
        exact h0.not_src hb hf hin (src _ (.inr (.inr ⟨b, hx, hin⟩)))
      writes := fun p hp ↦ (hs.next p hp).elim (h4.writes p) fun hx ↦ .inr (src p hx)
      frees := fun b hb ↦ by
        rcases hs.nextFrees b hb with (hx | hx) | hx
        · exact .inr (hF b hx).2
        · exact h4.frees b hx
        · exact .inr fun i hi ↦ src _ (hx i hi) }⟩
  refine ⟨Hq', hat, fun _ ↦ Iff.rfl, fun p hp ↦ ⟨lim p hp, fun hx ↦ hp.2 (src p hx)⟩, {
    post := ⟨⟨hs.post.1.1, fun p hp ↦ hs.post.1.2 p fun hx ↦ hp (hx.imp_right fun ⟨b, hb, hin⟩ ↦
        ⟨b, hfree b hb (Nat.zero_lt_of_lt hin), hin⟩)⟩, hs.post.2.1, hla, hs.post.2.2.2.1.mono fun p hp ↦ ?_, fun p hp ↦ ?_, hgot⟩
    own := fun p hp ↦ srcq p (hs.own p hp)
    live := fun b hb ↦ (hs.live b hb).imp_right fun hx i hi ↦ srcq _ (hx i hi)
    keeps := fun b hb hn ↦ hs.keeps b hb fun hx ↦ hn (hfree b hx (h2.2.2 b hb).2.2.2.2.1)
    df := hs.df
    hole := hs.hole
    state := hat
    grow := hgrow
    next := fun p hp ↦ hgrow p hp
    nextFrees := fun b hb ↦ (blk b hb.1 hb.2).imp_right fun hx i hi ↦ srcq _ (hx i hi) }⟩
  · rcases hp with hp | hp | (hp | hp | ⟨b, hb, hin⟩) | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inl (.inl hp)))
    · exact .inr (.inr (.inl (.inr (.inl (.inl (mono p (V.writes_held h1 hp)))))))
    · exact .inr (.inr (.inl (.inr (.inr ⟨b, hfree b hb (Nat.zero_lt_of_lt hin), hin⟩))))
    · exact .inr (.inr (.inr hp))
  · rcases srcq p (hs.own p hp) with hx | hx | hx
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inr (.inr hx)))

#guard_axioms hist_entry
#guard_axioms hist_quiet
#guard_axioms hist_step

end

end

end ProverAsm.Contract.Prove.EntryImage
