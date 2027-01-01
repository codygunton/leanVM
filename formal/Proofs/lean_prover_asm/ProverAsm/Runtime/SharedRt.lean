module

public import ProverAsm.Runtime.CallPost
public import ProverAsm.Runtime.Ranges
import ProverAsm.Runtime.Mono
public import Bridge.ProverAsm.Statement.Runtime
import ProverAsm.Heavy

/-!
# A runtime that owns the shared state of the prover's calls

A call that dispatches writes memory that is not its caller's: the pool's memory, and at the first call `TOPOLOGY`,
`POOL` and std's statics. The contracts of the shim's functions (`RtPostW`) have no place for these writes. But they
hold for each runtime, and a call may write the runtime's own memory. So here is a runtime that also owns this memory.

- `Shared`: a state of the shared memory, `At σ d H`: with the runtime at `σ` in the memory `d`, it holds the bytes `H`.
  `step`: it stays across a call of the library that leaves these bytes alone.
- `HeldMem σ H`: the bytes `H`, and the whole of each live block that has one of them.
- `Fixed K P r d`: the bytes `K` are data memory, none of the runtime's and of no live block; the live blocks are of the
  bytes `P`. `K` is the shared memory of a start that no heap block had: the runtime cannot get it.
- `sharedRt rt Sh K P`: the runtime `rt` that owns `HeldMem` and `K` too, its state `view r H K`. The blocks of
`HeldMem` are none of
  its live blocks, and it names no threads, because a dispatch may create the pool's threads. Its invariant says that
  the shared state and `Fixed` hold.
- `rtPre_view`, `rtPre_unview`: a call's precondition at the two runtimes.
- `rtPostRel_view`: what a call that dispatches leaves (`CallPost`) is what a plain call leaves at `sharedRt`.
- `FreeSpec.shared`: `free`'s contract there.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- The block `b` has a byte of `H`. -/
def Meets (H : BitVec 64 → Prop) (b : BitVec 64 × Nat) : Prop := ∃ q, H q ∧ InRange b.1 b.2 q

/-- **The bytes `H`, with the live blocks that have one of them.** -/
def HeldMem (σ : RtState) (H : BitVec 64 → Prop) (p : BitVec 64) : Prop :=
  H p ∨ ∃ b ∈ σ.live, Meets H b ∧ InRange b.1 b.2 p

/-- **A state of the memory that the prover's calls share.**

- `off`: the bytes that it holds are data memory, none of the runtime's and in no GOT slot;
- `step`: it stays in another memory and at another state of the runtime with the same threads, if the held bytes keep
  their values and stay off the runtime's memory, each live block that has one stays live, and no new block has one. -/
structure Shared [Kraken.Labels] where
  At : RtState → DataMem → (BitVec 64 → Prop) → Prop
  off : ∀ {σ d H}, At σ d H → ∀ p, H p → (d.get? p).isSome ∧ ¬ σ.own p ∧ GotApart p 1
  step : ∀ {σ σ' d d' H}, At σ d H → SameThreads σ σ' → LiveApart σ' d' → (∀ p, H p → d'.get? p = d.get? p) →
    (∀ p, H p → ¬ σ'.own p) → (∀ b ∈ σ.live, Meets H b → b ∈ σ'.live) →
    (∀ b ∈ σ'.live, b ∈ σ.live ∨ ¬ Meets H b) → At σ' d' H

/-- **The bytes `K` stay the program's, and each live block is of bytes of `P`.** -/
structure Fixed [Kraken.Labels] (K P : BitVec 64 → Prop) (r : RtState) (d : DataMem) : Prop where
  bytes : ∀ p, K p → (d.get? p).isSome ∧ ¬ r.own p ∧ GotApart p 1 ∧ ¬ P p
  live : ∀ b ∈ r.live, ∀ p, InRange b.1 b.2 p → P p

open Classical in
/-- **The state `r` as `sharedRt` sees it**: the held memory and `K` are its own, the held blocks are none of its live
blocks, and it names no threads. -/
noncomputable def view (r : RtState) (H K : BitVec 64 → Prop) : RtState where
  own p := r.own p ∨ HeldMem r H p ∨ K p
  live := r.live.filter fun b ↦ decide (¬ Meets H b)
  tls _ := 0
  thr _ := 0
  arg _ := 0

/-- **The runtime `rt` that also owns the shared state's memory.** `d₁` is a memory with the same owned bytes, where
`rt`'s own facts hold: the invariant speaks of the owned bytes only. -/
noncomputable def sharedRt [Kraken.Labels] (rt : Runtime) (Sh : Shared) (K P : BitVec 64 → Prop) : Runtime where
  budget := rt.budget
  current := rt.current
  pre _ := False
  Inv σ d := ∃ r H d₁, σ = view r H K ∧ rt.Inv r d₁ ∧ LiveApart r d₁ ∧ (Sh.At r d₁ H ∧ Fixed K P r d₁) ∧
    ∀ p, σ.own p → d.get? p = d₁.get? p
  inv_frame := by
    rintro σ d d' ⟨r, H, d₁, h1, h2, h3, h4, h5⟩ hd
    exact ⟨r, H, d₁, h1, h2, h3, h4, fun p hp ↦ (hd p hp).trans (h5 p hp)⟩
  inv_rec := by
    rintro _ d ⟨r, H, d₁, rfl, -⟩ i - ht
    exact absurd rfl ht
  inv_tls := by
    rintro _ _ d ⟨r, H, d₁, rfl, -⟩ - i ht
    exact absurd rfl ht

end

public section

section
variable {σ : RtState} {H K : BitVec 64 → Prop} {b : BitVec 64 × Nat} {p : BitVec 64} {d : DataMem}

theorem mem_view : b ∈ (view σ H K).live ↔ b ∈ σ.live ∧ ¬ Meets H b := by
  simp [view]

theorem own_view : (view σ H K).own p ↔ σ.own p ∨ HeldMem σ H p ∨ K p := Iff.rfl

/-- The base and offset of a byte of a range. -/
theorem range_exists {a q : BitVec 64} {n : Nat} (h : InRange a n q) : ∃ i < n, q = a + BitVec.ofNat 64 i :=
  ⟨(q - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-- Two live blocks that share a byte are one. -/
theorem liveApart_eq (hl : LiveApart σ d) {c : BitVec 64 × Nat} (hb : b ∈ σ.live) (hc : c ∈ σ.live)
    (h1 : InRange b.1 b.2 p) (h2 : InRange c.1 c.2 p) : b = c := by
  refine Classical.byContradiction fun hne ↦ ?_
  have hap : Apart b.1 b.2 c.1 c.2 ∨ Apart c.1 c.2 b.1 b.2 := by
    have hp := hl.2.1
    unfold LiveDisjoint at hp
    rw [List.pairwise_iff_getElem] at hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact .inl (hp i j hi hj h)
    · subst h; exact absurd rfl hne
    · exact .inr (hp j i hj hi h)
  have hb' := (hl.2.2 b hb).2.1
  have hc' := (hl.2.2 c hc).2.1
  unfold Apart at hap
  unfold NoWrap at hb' hc'
  unfold InRange at h1 h2
  rw [BitVec.toNat_sub] at h1 h2
  have := b.1.isLt
  have := c.1.isLt
  have := p.isLt
  omega

/-- A block with no held byte has no byte of the held memory. -/
theorem free_off (hl : LiveApart σ d) (hb : b ∈ σ.live) (hm : ¬ Meets H b) (hp : InRange b.1 b.2 p) :
    ¬ HeldMem σ H p := by
  rintro (h | ⟨c, hc, hmc, hin⟩)
  · exact hm ⟨p, h, hp⟩
  · exact hm (liveApart_eq hl hb hc hp hin ▸ hmc)

theorem isNone_absurd {q : BitVec 64} (h : (d.get? q).isSome) : ¬ (d.get? q).isNone := fun hn ↦ by
  rw [Option.isNone_iff_eq_none.mp hn] at h
  cases h

end

section
variable [Kraken.Labels] {rt : Runtime} {Sh : Shared} {S : Nat} {σ r r' : RtState} {H H' : BitVec 64 → Prop}
  {m m' : MachineData} {d : DataMem} {G G' Rel Rel' K P : BitVec 64 → Prop}

/-- The held memory is data memory, none of the runtime's and in no GOT slot. -/
theorem heldMem_off (h : Sh.At r d H) (hl : LiveApart r d) (hg : ∀ b ∈ r.live, GotApart b.1 b.2)
    {p : BitVec 64} (hp : HeldMem r H p) :
    (d.get? p).isSome ∧ ¬ r.own p ∧ ∀ l ∈ runtimeSyms, ¬ InRange (gotAddr l) 8 p := by
  rcases hp with hp | ⟨b, hb, -, hin⟩
  · obtain ⟨h1, h2, h3⟩ := Sh.off h p hp
    refine ⟨h1, h2, fun l hl' hq ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := range_exists hq
    exact h3 l hl' i hi (by unfold InRange; simp)
  · obtain ⟨i, hi, rfl⟩ := range_exists hin
    refine ⟨(hl.2.2 b hb).1 i hi, hl.1 b hb i hi, fun l hl' hq ↦ ?_⟩
    obtain ⟨j, hj, he⟩ := range_exists hq
    exact hg b hb l hl' j hj (he ▸ inRange_add hi)

/-- A byte of `K` is in no live block. -/
theorem Fixed.off_live (h : Fixed K P r d) {p : BitVec 64} (hp : K p) {b : BitVec 64 × Nat} (hb : b ∈ r.live) :
    ¬ InRange b.1 b.2 p := fun hin ↦ (h.bytes p hp).2.2.2 (h.live b hb p hin)

theorem liveApart_view (hl : LiveApart r d) (hx : Fixed K P r d) : LiveApart (view r H K) d :=
  ⟨fun b hb i hi ho ↦ by
      obtain ⟨hb, hm⟩ := mem_view.mp hb
      exact ho.elim (hl.1 b hb i hi) fun ho ↦ ho.elim (free_off hl hb hm (inRange_add hi)) fun hk ↦
        hx.off_live hk hb (inRange_add hi),
    hl.2.1.sublist List.filter_sublist, fun b hb ↦ hl.2.2 b (mem_view.mp hb).1⟩

theorem gotSlots_view (h : Sh.At r d H) (hl : LiveApart r d) (hx : Fixed K P r d) (hg : GotSlots r d) :
    GotSlots (view r H K) d :=
  ⟨fun l hl' ↦ ⟨(hg.1 l hl').1, (hg.1 l hl').2.1, fun i hi ho ↦ ho.elim ((hg.1 l hl').2.2 i hi) fun ho ↦ ho.elim
    (fun hp ↦ (heldMem_off h hl hg.2.1 hp).2.2 l hl' (inRange_add hi)) fun hk ↦
      (hx.bytes _ hk).2.2.1 l hl' i hi (by unfold InRange; simp)⟩, fun b hb ↦ hg.2.1 b (mem_view.mp hb).1, hg.2.2⟩

/-- **A call's precondition at `sharedRt`**: the held memory off the call's stack. -/
theorem rtPre_view (h : RtPre rt S r m) (hs : Sh.At r m.dmem H) (hx : Fixed K P r m.dmem)
    (hst : ∀ p, HeldMem r H p ∨ K p → ¬ scratchRet m S p) : RtPre (sharedRt rt Sh K P) S (view r H K) m := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, ⟨r, H, m.dmem, rfl, h2, h3, ⟨hs, hx⟩, fun _ _ ↦ rfl⟩, liveApart_view h3 hx,
    fun p hp ho ↦ ho.elim (h4 p hp) fun hx ↦ hst p hx hp, gotSlots_view hs h3 hx h5, h6⟩

/-- **At a call from `sharedRt`, the shared state holds**, off the call's stack. -/
theorem rtPre_unview (h : RtPre (sharedRt rt Sh K P) S σ m) : ∃ r H, σ = view r H K ∧ RtPre rt S r m ∧
    Sh.At r m.dmem H ∧ Fixed K P r m.dmem ∧ ∀ p, HeldMem r H p ∨ K p → ¬ scratchRet m S p := by
  obtain ⟨h1, ⟨r, H, d₁, rfl, h2, h3, ⟨hs, hx⟩, hag⟩, h4, h5, h6, h7⟩ := h
  have hla : LiveApart r m.dmem := by
    refine ⟨h3.1, h3.2.1, fun b hb ↦ ⟨fun i hi ↦ ?_, (h3.2.2 b hb).2⟩⟩
    by_cases hm : Meets H b
    · rw [hag _ (.inr (.inl (.inr ⟨b, hb, hm, inRange_add hi⟩)))]
      exact (h3.2.2 b hb).1 i hi
    · exact (h4.2.2 b (mem_view.mpr ⟨hb, hm⟩)).1 i hi
  refine ⟨r, H, rfl, ⟨h1, rt.inv_frame r d₁ _ h2 fun p hp ↦ hag p (.inl hp), hla, fun p hp ho ↦ h5 p hp (.inl ho),
    ⟨fun l hl ↦ ⟨(h6.1 l hl).1, (h6.1 l hl).2.1, fun i hi ho ↦ (h6.1 l hl).2.2 i hi (.inl ho)⟩, fun b hb ↦ ?_, h6.2.2⟩,
    h7⟩, Sh.step hs ⟨rfl, rfl⟩ hla (fun p hp ↦ hag p (.inr (.inl (.inl hp)))) (fun p hp ↦ (Sh.off hs p hp).2.1)
      (fun _ hb _ ↦ hb) fun _ hb ↦ .inl hb,
    ⟨fun p hp ↦ by rw [hag p (.inr (.inr hp))]; exact hx.bytes p hp, hx.live⟩, fun p hp hq ↦ h5 p hq (.inr hp)⟩
  by_cases hm : Meets H b
  · exact fun l hl i hi hin ↦ (h6.1 l hl).2.2 i hi (.inr (.inl (.inr ⟨b, hb, hm, hin⟩)))
  · exact h6.2.1 b (mem_view.mpr ⟨hb, hm⟩)

/-- **What a call that dispatches leaves, at `sharedRt`**: its writes and what it releases outside `G` and `Rel` are in
the held memory, and the held memory at the end comes from the held memory, the runtime's or unmapped memory. -/
theorem rtPostRel_view (h : CallPost rt S r r' G' Rel' m m') (hs' : Sh.At r' m'.dmem H') (hx' : Fixed K P r' m'.dmem)
    (hG : ∀ p, G' p → G p ∨ HeldMem r H p) (hR : ∀ p, Rel' p → Rel p ∨ HeldMem r H p)
    (hgrow : ∀ p, HeldMem r' H' p → r.own p ∨ (m.dmem.get? p).isNone ∨ HeldMem r H p ∨ G p) :
    RtPostRel (sharedRt rt Sh K P) S (view r H K) (view r' H' K) G Rel m m' := by
  obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6, h7⟩ := h
  refine ⟨⟨h1, fun p hp ↦ h2 p fun hx ↦ hp ?_⟩, ⟨r', H', m'.dmem, rfl, h3, h4, ⟨hs', hx'⟩, fun _ _ ↦ rfl⟩,
      liveApart_view h4 hx',
    fun p hp ↦ h5 p fun hx ↦ hp ?_, fun p hp ↦ ?_, gotSlots_view hs' h4 hx' h7, rfl, rfl⟩
  · rcases hx with hx | hx
    · exact .inl (.inl hx)
    · exact (hR p hx).elim .inr fun hx ↦ .inl (.inr (.inl hx))
  · rcases hx with hx | hx | hx | hx
    · exact .inl (.inl hx)
    · exact .inr (.inl hx)
    · exact (hG p hx).elim (fun hx ↦ .inr (.inr (.inl hx))) fun hx ↦ .inl (.inr (.inl hx))
    · exact .inr (.inr (.inr hx))
  · rcases hp with hp | hp | hp
    · rcases h6 p hp with hx | hx | hx
      · exact .inl (.inl hx)
      · exact .inr (.inl hx)
      · exact (hG p hx).elim (fun hx ↦ .inr (.inr hx)) fun hx ↦ .inl (.inr (.inl hx))
    · rcases hgrow p hp with hx | hx | hx | hx
      · exact .inl (.inl hx)
      · exact .inr (.inl hx)
      · exact .inl (.inr (.inl hx))
      · exact .inr (.inr hx)
    · exact .inl (.inr (.inr hp))

/-- **What a call from `sharedRt` leaves, at `rt`**: the shared state holds, and the call wrote only what it says and
the held memory. -/
theorem rtPostRel_unview (h : RtPostRel (sharedRt rt Sh K P) S (view r H K) σ G Rel m m') : ∃ r' H',
    σ = view r' H' K ∧ CallPost rt S r r' (fun p ↦ G p ∨ HeldMem r H p ∨ K p)
        (fun p ↦ Rel p ∨ HeldMem r H p ∨ K p) m m' ∧
    Sh.At r' m'.dmem H' ∧ Fixed K P r' m'.dmem := by
  obtain ⟨⟨h1, h2⟩, ⟨r', H', d₁, rfl, h3, h4, ⟨hs, hx⟩, hag⟩, h5, h6, h7, h8, -⟩ := h
  have hla : LiveApart r' m'.dmem := by
    refine ⟨h4.1, h4.2.1, fun b hb ↦ ⟨fun i hi ↦ ?_, (h4.2.2 b hb).2⟩⟩
    by_cases hm : Meets H' b
    · rw [hag _ (.inr (.inl (.inr ⟨b, hb, hm, inRange_add hi⟩)))]
      exact (h4.2.2 b hb).1 i hi
    · exact (h5.2.2 b (mem_view.mpr ⟨hb, hm⟩)).1 i hi
  refine ⟨r', H', rfl, ⟨⟨h1, fun p hp ↦ h2 p fun hx ↦ hp ?_⟩, rt.inv_frame r' d₁ _ h3 fun p hp ↦ hag p (.inl hp), hla,
    fun p hp ↦ h6 p fun hx ↦ hp ?_, fun p hp ↦ ?_,
    ⟨fun l hl ↦ ⟨(h8.1 l hl).1, (h8.1 l hl).2.1, fun i hi ho ↦ (h8.1 l hl).2.2 i hi (.inl ho)⟩, fun b hb ↦ ?_, h8.2.2⟩⟩,
    Sh.step hs ⟨rfl, rfl⟩ hla (fun p hp ↦ hag p (.inr (.inl (.inl hp)))) (fun p hp ↦ (Sh.off hs p hp).2.1)
      (fun _ hb _ ↦ hb) (fun _ hb ↦ .inl hb),
    ⟨fun p hp ↦ by rw [hag p (.inr (.inr hp))]; exact hx.bytes p hp, hx.live⟩⟩
  · rcases hx with (hx | hx | hx) | hx
    · exact .inl hx
    · exact .inr (.inr (.inl hx))
    · exact .inr (.inr (.inr hx))
    · exact .inr (.inl hx)
  · rcases hx with (hx | hx | hx) | hx | hx | hx
    · exact .inl hx
    · exact .inr (.inr (.inl (.inr (.inl hx))))
    · exact .inr (.inr (.inl (.inr (.inr hx))))
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inl (.inl hx)))
    · exact .inr (.inr (.inr hx))
  · rcases h7 p (.inl hp) with (hx | hx) | hx | hx
    · exact .inl hx
    · exact .inr (.inr (.inr hx))
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inl hx))
  · by_cases hm : Meets H' b
    · exact fun l hl i hi hin ↦ (h8.1 l hl).2.2 i hi (.inr (.inl (.inr ⟨b, hb, hm, hin⟩)))
    · exact h8.2.1 b (mem_view.mpr ⟨hb, hm⟩)

/-- **`K` after a call** that takes from blocks that are live at its start only: each byte that comes to the runtime was
its own, not data memory, or in a live block (`hown`, `hrel`), and each new live block is of bytes of `P`. -/
theorem Fixed.step (hx : Fixed K P r m.dmem) (h : CallPost rt S r r' G Rel m m')
    (hown : ∀ p, r'.own p → r.own p ∨ (m.dmem.get? p).isNone ∨ ∃ b ∈ r.live, InRange b.1 b.2 p)
    (hrel : ∀ p, Rel p → ∃ b ∈ r.live, InRange b.1 b.2 p) (hlive : ∀ b ∈ r'.live, ∀ p, InRange b.1 b.2 p → P p) :
    Fixed K P r' m'.dmem where
  bytes p hp := by
    obtain ⟨h1, h2, h3, h4⟩ := hx.bytes p hp
    have hl : ¬ ∃ b ∈ r.live, InRange b.1 b.2 p := fun ⟨b, hb, hin⟩ ↦ hx.off_live hp hb hin
    exact ⟨h.mapped h1 h2 fun hr ↦ hl (hrel p hr), fun ho ↦ (hown p ho).elim h2 fun ho ↦ ho.elim (isNone_absurd h1) hl,
      h3, h4⟩
  live := hlive

/-- **The shared state after a call of the library** that keeps the threads, gives back no held byte and leaves the held
blocks. -/
theorem shared_of_post (hs : Sh.At r m.dmem H) (h : RtPostRel rt S r r' G Rel m m')
    (hst : ∀ p, HeldMem r H p → ¬ scratchRet m S p) (hG : ∀ p, H p → ¬ G p)
    (hlive : ∀ b ∈ r.live, Meets H b → b ∈ r'.live) (hnew : ∀ b ∈ r'.live, b ∈ r.live ∨ ¬ Meets H b) :
    Sh.At r' m'.dmem H := by
  obtain ⟨-, -, h3, h4, h5, -, h7⟩ := h
  refine Sh.step hs h7 h3 (fun p hp ↦ h4 p fun hx ↦ ?_) (fun p hp ho ↦ ?_) hlive hnew
  · obtain ⟨h1, h2, -⟩ := Sh.off hs p hp
    rcases hx with hx | hx | hx | hx
    · exact h2 hx
    · exact hst p (.inl hp) (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
    · exact hG p hp hx
    · exact isNone_absurd h1 hx
  · obtain ⟨h1, h2, -⟩ := Sh.off hs p hp
    rcases h5 p ho with hx | hx | hx
    · exact h2 hx
    · exact isNone_absurd h1 hx
    · exact hG p hp hx

omit [Kraken.Labels] in
theorem heldMem_sub (h : ∀ b ∈ r'.live, b ∈ r.live ∨ ¬ Meets H b) {p : BitVec 64} (hp : HeldMem r' H p) :
    HeldMem r H p :=
  hp.imp_right fun ⟨b, hb, hm, hin⟩ ↦ ⟨b, (h b hb).resolve_right fun hn ↦ hn hm, hm, hin⟩

theorem RtPostRel.toCall (h : RtPostRel rt S r r' G Rel m m') : CallPost rt S r r' G Rel m m' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

end

/-- **`memcpy`'s contract at `sharedRt`**: its fixed bytes are the runtime's own. -/
theorem MemcpySpec.shared [Host] {rt : Runtime} {S : Nat} (h : MemcpySpec rt S) (Sh : Shared) (K P : BitVec 64 → Prop) :
    MemcpySpec (sharedRt rt Sh K P) S :=
  h.of_inv fun _ _ hi ↦ let ⟨r, _, d1, e, h1, _, _, h2⟩ := hi; ⟨r, d1, h1, fun q hq ↦ have h' := e ▸ .inl hq; ⟨h', h2 q h'⟩⟩

/-- **`free`'s contract at `sharedRt`.** -/
theorem FreeSpec.shared [Host] {rt : Runtime} {S : Nat} (h : FreeSpec rt S) (Sh : Shared) (K P : BitVec 64 → Prop) :
    FreeSpec (sharedRt rt Sh K P) S := by
  rintro σ n m ⟨⟨hp, hb⟩, hdf⟩
  obtain ⟨r, H, rfl, hr, hs, hx, hst⟩ := rtPre_unview hp
  have hst' : ∀ p, HeldMem r H p → ¬ scratchRet m S p := fun p hp ↦ hst p (.inl hp)
  have hb' : reg m .rdi = 0 ∨ ((reg m .rdi, n) ∈ r.live ∧ ¬ Meets H (reg m .rdi, n)) :=
    hb.imp_right fun hb ↦ mem_view.mp hb.1
  refine (h r n m ⟨⟨hr, hb.imp_right fun hb ↦ ⟨(mem_view.mp hb.1).1, hb.2⟩⟩, hdf⟩).mono
    fun _ ⟨a, b, ⟨r', hA, hh⟩, c⟩ ↦ ⟨a, b, ⟨view r' H K, ?_, hh⟩, c⟩
  rcases hA with ⟨e, hA, hl⟩ | ⟨e, hA, hl⟩
  · have hnew : ∀ b ∈ r'.live, b ∈ r.live ∨ ¬ Meets H b := fun b hb ↦ .inl (hl ▸ hb)
    have hs' := shared_of_post hs hA hst' (fun _ _ h ↦ h) (fun b hb _ ↦ hl ▸ hb) hnew
    have hx' := hx.step hA.toCall (fun p hp ↦ (hA.toCall.2.2.2.2.1 p hp).imp_right fun h ↦ .inl (h.resolve_right id))
      (fun _ h ↦ h.elim) fun b hb ↦ hx.live b (hl ▸ hb)
    exact .inl ⟨e, rtPostRel_view hA.toCall hs' hx' (fun _ ↦ .inl) (fun _ ↦ .inl)
      (fun p hp ↦ .inr (.inr (.inl (heldMem_sub hnew hp)))), by simp only [view, hl]⟩
  · obtain ⟨hbl, hm⟩ := hb'.resolve_left e
    have hnew : ∀ b ∈ r'.live, b ∈ r.live ∨ ¬ Meets H b := fun b hb ↦ .inl (List.mem_of_mem_erase (hl ▸ hb))
    have hs' := shared_of_post hs hA hst' (fun p hp hin ↦ hm ⟨p, hp, hin⟩)
      (fun b hb hmb ↦ hl ▸ (List.mem_erase_of_ne fun he ↦ hm (by rw [he] at hmb; exact hmb)).mpr hb) hnew
    have hx' := hx.step hA.toCall (fun p hp ↦ (hA.toCall.2.2.2.2.1 p hp).imp_right fun h ↦
      h.imp_right fun h ↦ ⟨_, hbl, h⟩) (fun _ h ↦ ⟨_, hbl, h⟩) fun b hb ↦ hx.live b (List.mem_of_mem_erase (hl ▸ hb))
    exact .inr ⟨e, rtPostRel_view hA.toCall hs' hx' (fun _ ↦ .inl) (fun _ ↦ .inl)
      (fun p hp ↦ .inr (.inr (.inl (heldMem_sub hnew hp)))), by simp only [view, hl]; exact List.erase_filter.symm⟩

end

#guard_axioms rtPre_view
#guard_axioms rtPre_unview
#guard_axioms rtPostRel_view
#guard_axioms rtPostRel_unview
#guard_axioms FreeSpec.shared

end ProverAsm.Runtime
