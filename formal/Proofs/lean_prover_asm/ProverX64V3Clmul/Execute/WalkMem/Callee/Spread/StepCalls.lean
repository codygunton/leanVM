module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Step

/-!
# `Mem::spread` (x86-64): the calls as steps

Each call `Mem::spread` makes is a `BStep` on the blocks it holds:

- `BStep.of_memPost`: a call on the `Mem` (`MemCallPost`), the other blocks `O` untouched;
- `BStep.of_alloc`: `malloc`'s new block; `BStep.of_free`: `free` of a held block;
- `BStep.of_moved`: `grow_one`'s block for the old one;
- `BStep.post`: a step from the start to the end is `Mem::spread`'s `MemCallPost`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame apart_of_pairwise not_inRange_of_apart' isNone_of_kept
  not_isNone_of_isSome)
open ProverX64V3Clmul.Execute.SegWalk (base_off handed_byte not_own_of_live inRange_of_lt)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow babyTable)

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {B B' : List Region}
  {tb tb' : Option GPowHdr} {W : BitVec 64 → Prop} {m m' : MachineData}

omit [Kraken.Labels] in
/-- A block appears once among live blocks that are pairwise apart. -/
theorem not_mem_erase_self {l : List Region} (hl : l.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)
    {a : Region} (ha : 0 < a.2) : a ∉ l.erase a := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.pairwise_cons] at hl
    by_cases hx : x = a
    · subst hx
      rw [List.erase_cons_head]
      exact fun h ↦ by
        have := hl.1 _ h
        unfold Apart at this
        omega
    · rw [List.erase_cons_tail (by simpa using hx)]
      intro h
      rcases List.mem_cons.mp h with h | h
      · exact hx h.symm
      · exact ih hl.2 h

/-- **A run's frame, its writes moved to the gifts.** -/
theorem frame_shift {W' G G' : BitVec 64 → Prop} (h : Frame rt σ σ' W G m m')
    (hW : ∀ p, W p → W' p ∨ G' p) (hG : ∀ p, G p → G' p) : Frame rt σ σ' W' G' m m' := by
  obtain ⟨hk, hinv, hla, hs, ho, hgs⟩ := h
  refine ⟨hk, hinv, hla, fun p hp ↦ hs p fun h ↦ hp ?_, fun p hp ↦ ?_, hgs⟩
  · rcases h with h | h | h | h
    · exact .inl h
    · rcases hW p h with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inl (hG p h)))
    · exact .inr (.inr (.inr h))
  · rcases ho p hp with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (hG p h))

/-- **A call on the `Mem`** is a step on its blocks and the untouched blocks `O`; its new blocks and
`TABLE`'s, handed out of the runtime's, unmapped memory or the `Mem`'s blocks only. -/
theorem BStep.of_memPost {ma : BitVec 64} {hm : MemHdrs} {x x' : Mem GPow} {Wc : BitVec 64 → Prop}
    {eb : List Region} {ret : MemHdrs → MachineData → Prop} {O : List Region}
    (hO : ∀ b ∈ O, b ∈ σ.live ∧ b ∉ hm.blocks x)
    (hp : MemCallPost rt S σ ma hm x tb x' Wc eb ret m m') :
    ∃ σ' hm' tb', BStep rt S σ (hm.blocks x ++ O) tb
      (fun p ↦ InRange ma memBytes p ∨ scratch m S p ∨ Wc p) σ' (hm'.blocks x' ++ O ++ eb) tb' m m' ∧
      Saved m m' ∧ m'.df = false ∧ MemKept ma m m' ∧ MemHeld σ' m'.dmem ma hm' x' tb' ∧
      (hm'.t.mask = 0 → hm.t.mask = 0 ∧ hm'.ctrl = hm.ctrl) ∧ ret hm' m' ∧
      (∀ b ∈ hm'.blocks x' ++ eb, b ∈ hm.blocks x ∨
        Handed S σ σ' (InRegions (hm.blocks x)) m m' b.1 b.2) ∧
      (∀ b ∈ tableNew tb tb', Handed S σ σ' (InRegions (hm.blocks x)) m m' b.1 b.2) ∧
      RtPost rt S σ σ' (fun p ↦ MemW ma hm x p ∨ Wc p ∨ TableMem tb' p) m m' := by
  obtain ⟨hdf, σ', hm', tb', hrp, hkept, hown, hheld, hts, hmask, hls, hhand, hthand, hret⟩ := hp
  have hB : ∀ {p}, InRegions (hm.blocks x) p → InRegions (hm.blocks x ++ O) p := fun ⟨b, hb, hp⟩ ↦
    ⟨b, List.mem_append_left _ hb, hp⟩
  have hfr : Frame rt σ σ' (scratch m S) _ m m' := Frame.of_post hrp
  refine ⟨σ', hm', tb', ⟨⟨hfr.1, hfr.2.1, hfr.2.2.1, fun p hp ↦ hfr.2.2.2.1 p fun h ↦ hp ?_,
    fun p hp ↦ ?_, hfr.2.2.2.2.2⟩, hts, fun b ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_⟩, hrp.1, hdf,
    hkept, hheld, hmask, hret, hhand, hthand, hrp⟩
  · rcases h with h | h | (⟨r, hr, hpr⟩ | h | h) | h
    · exact .inl h
    · exact .inr (.inl (.inr (.inr (.inr (.inl h)))))
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact .inr (.inl (.inr (.inr (.inl hpr))))
      · exact .inr (.inl (.inl (hB ⟨r, hr, hpr⟩)))
    · exact .inr (.inl (.inr (.inr (.inr (.inr h)))))
    · exact .inr (.inl (.inr (.inl h)))
    · exact .inr (.inr (.inr h))
  · rcases hown p hp with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (hB h))
  · rw [hls b]
    simp only [List.mem_append]
    constructor
    · rintro (⟨hl, hn⟩ | (hn | ht) | he)
      · by_cases hbO : b ∈ O
        · exact .inr (.inl (.inl (.inr hbO)))
        · exact .inl ⟨hl, by tauto⟩
      · exact .inr (.inl (.inl (.inl hn)))
      · exact .inr (.inr ht)
      · exact .inr (.inl (.inr he))
    · rintro (⟨hl, hn⟩ | ((hn | hbO) | he) | ht)
      · exact .inl ⟨hl, fun h ↦ hn (.inl h)⟩
      · exact .inr (.inl (.inl hn))
      · exact .inl ⟨(hO b hbO).1, (hO b hbO).2⟩
      · exact .inr (.inr he)
      · exact .inr (.inl (.inr ht))
  · simp only [List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · rcases hhand b (List.mem_append_left _ hb) with h | h
      · exact .inl (List.mem_append_left _ h)
      · exact .inr ⟨h.1, h.2.1, fun i hi ↦ ⟨(h.2.2 i hi).1.imp_right (Or.imp_right hB),
          (h.2.2 i hi).2⟩⟩
    · exact .inl (List.mem_append_right _ hb)
    · rcases hhand b (List.mem_append_right _ hb) with h | h
      · exact .inl (List.mem_append_left _ h)
      · exact .inr ⟨h.1, h.2.1, fun i hi ↦ ⟨(h.2.2 i hi).1.imp_right (Or.imp_right hB),
          (h.2.2 i hi).2⟩⟩
  · have h := hthand b hb
    exact ⟨h.1, h.2.1, fun i hi ↦ ⟨(h.2.2 i hi).1.imp_right (Or.imp_right hB), (h.2.2 i hi).2⟩⟩

/-- **`malloc`'s new block**, handed out and now live. -/
theorem BStep.of_alloc {p : BitVec 64} {n : Nat} (hBl : ∀ b ∈ B, b ∈ σ.live)
    (hp : RtPost rt S σ σ' (fun _ ↦ False) m m') (hh : Handed S σ σ' (fun _ ↦ False) m m' p n)
    (hl : σ'.live = (p, n) :: σ.live) :
    BStep rt S σ B tb (scratch m S) σ' (B ++ [(p, n)]) tb m m' := by
  have hfr : Frame rt σ σ' (scratch m S) _ m m' := Frame.of_post hp
  refine ⟨frame_shift hfr (fun _ h ↦ .inl (.inr (.inr h))) fun _ h ↦ h.elim, fun _ ↦ rfl,
    fun b ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rw [ProverX64V3Clmul.Execute.WalkMem.tableNew_self, hl]
    simp only [List.mem_cons, List.append_nil, List.mem_append, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h)
      · exact .inr (.inr h)
      · by_cases hb : b ∈ B
        · exact .inr (.inl hb)
        · exact .inl ⟨h, hb⟩
    · rintro (⟨h, -⟩ | h | h)
      · exact .inr h
      · exact .inr (hBl b h)
      · exact .inl h
  · rcases List.mem_append.mp hb with hb | hb
    · exact .inl hb
    · rw [List.mem_singleton.mp hb]
      exact .inr ⟨hh.1, hh.2.1, fun i hi ↦ ⟨(hh.2.2 i hi).1.imp_right (Or.imp_right False.elim),
        (hh.2.2 i hi).2⟩⟩
  · rw [ProverX64V3Clmul.Execute.WalkMem.tableNew_self] at hb
    exact absurd hb List.not_mem_nil

/-- **`free` of a held block**, taken back. -/
theorem BStep.of_free {p : BitVec 64} {n : Nat} (hBl : ∀ b ∈ B, b ∈ σ.live)
    (hp : RtPost rt S σ σ' (InRange p n) m m') (hl : σ'.live = σ.live.erase (p, n))
    (hpB : (p, n) ∈ B) (hnd : (p, n) ∉ σ.live.erase (p, n))
    (hB' : ∀ b, b ∈ B' ↔ b ∈ B ∧ b ≠ (p, n)) :
    BStep rt S σ B tb (scratch m S) σ' B' tb m m' := by
  have hfr : Frame rt σ σ' (scratch m S) _ m m' := Frame.of_post hp
  have hin : ∀ q, InRange p n q → InRegions B q := fun q hq ↦ ⟨_, hpB, hq⟩
  refine ⟨frame_shift hfr (fun _ h ↦ .inl (.inr (.inr h))) hin, fun _ ↦ rfl,
    fun b ↦ ?_, fun b hb ↦ .inl ((hB' b).1 hb).1, fun b hb ↦ ?_⟩
  · rw [ProverX64V3Clmul.Execute.WalkMem.tableNew_self, hl, List.append_nil, hB' b]
    by_cases hb : b = (p, n)
    · subst hb
      simp only [hnd, ne_eq, not_true_eq_false, and_false, or_false, false_iff, not_and,
        not_not]
      exact fun _ ↦ hpB
    · rw [List.mem_erase_of_ne hb]
      constructor
      · intro h
        by_cases hbB : b ∈ B
        · exact .inr ⟨hbB, hb⟩
        · exact .inl ⟨h, hbB⟩
      · rintro (⟨h, -⟩ | ⟨h, -⟩)
        · exact h
        · exact hBl b h
  · rw [ProverX64V3Clmul.Execute.WalkMem.tableNew_self] at hb
    exact absurd hb List.not_mem_nil

/-- **A held block moved** (`grow_one`): the new block live for the old, the old's bytes and the
`n` bytes at `a` (off the runtime after) given. -/
theorem BStep.of_moved {a : BitVec 64} {k : Nat} {o b' : Region} (hBl : ∀ b ∈ B, b ∈ σ.live)
    (hp : RtPost rt S σ σ' (fun q ↦ InRange a k q ∨ InRegions [o] q) m m')
    (hno : NotOwned σ' [(a, k)]) (hl : σ'.live = b' :: σ.live.erase o)
    (hoB : o ∈ B) (hnd : o ∉ σ.live.erase o)
    (hmv : b' = o ∨ Handed S σ σ' (InRegions [o]) m m' b'.1 b'.2)
    (hB' : ∀ b, b ∈ B' ↔ (b ∈ B ∧ b ≠ o) ∨ b = b') :
    BStep rt S σ B tb (fun q ↦ scratch m S q ∨ InRange a k q) σ' B' tb m m' := by
  have hfr : Frame rt σ σ' (scratch m S) _ m m' := Frame.of_post hp
  have hin : ∀ q, InRegions [o] q → InRegions B q := fun q ⟨r, hr, hq⟩ ↦
    ⟨r, (List.mem_singleton.mp hr) ▸ hoB, hq⟩
  refine ⟨⟨hfr.1, hfr.2.1, hfr.2.2.1, fun q hq ↦ hfr.2.2.2.1 q fun h ↦ hq ?_, fun q hq ↦ ?_,
    hfr.2.2.2.2.2⟩, fun _ ↦ rfl, fun b ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rcases h with h | h | (h | h) | h
    · exact .inl h
    · exact .inr (.inl (.inr (.inr (.inl h))))
    · exact .inr (.inl (.inr (.inr (.inr h))))
    · exact .inr (.inl (.inl (hin q h)))
    · exact .inr (.inr (.inr h))
  · rcases hfr.2.2.2.2.1 q hq with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact absurd hq (hno q ⟨_, List.mem_singleton_self _, h⟩)
    · exact .inr (.inr (hin q h))
  · rw [ProverX64V3Clmul.Execute.WalkMem.tableNew_self, hl, List.append_nil, hB' b]
    simp only [List.mem_cons]
    by_cases hbo : b = o
    · subst hbo
      constructor
      · rintro (h | h)
        · exact .inr (.inr h)
        · exact absurd h hnd
      · rintro (⟨-, h⟩ | ⟨-, h⟩ | h)
        · exact absurd hoB h
        · exact absurd rfl h
        · exact .inl h
    · rw [List.mem_erase_of_ne hbo]
      constructor
      · rintro (h | h)
        · exact .inr (.inr h)
        · by_cases hbB : b ∈ B
          · exact .inr (.inl ⟨hbB, hbo⟩)
          · exact .inl ⟨h, hbB⟩
      · rintro (⟨h, -⟩ | ⟨h, -⟩ | h)
        · exact .inr h
        · exact .inr (hBl b h)
        · exact .inl h
  · rcases (hB' b).1 hb with ⟨h, -⟩ | rfl
    · exact .inl h
    · rcases hmv with h | h
      · exact .inl (h ▸ hoB)
      · exact .inr ⟨h.1, h.2.1, fun i hi ↦ ⟨(h.2.2 i hi).1.imp_right (Or.imp_right (hin _)),
          (h.2.2 i hi).2⟩⟩
  · rw [ProverX64V3Clmul.Execute.WalkMem.tableNew_self] at hb
    exact absurd hb List.not_mem_nil

/-- **A step from a call on the `Mem` to its return** is the call's `MemCallPost`: its writes on
the stack, in the `Mem`'s bytes or in `Wo`. -/
theorem BStep.post {ma : BitVec 64} {hm hm' : MemHdrs} {x x' : Mem GPow} {eb : List Region}
    {Wo : BitVec 64 → Prop} {ret : MemHdrs → MachineData → Prop}
    (hs : BStep rt S σ (hm.blocks x) tb W σ' (hm'.blocks x' ++ eb) tb' m m')
    (hW : ∀ p, W p → scratch m S p ∨ InRange ma memBytes p ∨ Wo p) (hsv : Saved m m')
    (hdf : m'.df = false) (hkept : MemKept ma m m') (hheld : MemHeld σ' m'.dmem ma hm' x' tb')
    (hmask : hm'.t.mask = 0 → hm.t.mask = 0 ∧ hm'.ctrl = hm.ctrl) (hret : ret hm' m') :
    MemCallPost rt S σ ma hm x tb x' Wo eb ret m m' := by
  have hM : ∀ {p}, InRegions (hm.blocks x) p → MemW ma hm x p := fun ⟨b, hb, hp⟩ ↦
    ⟨b, List.mem_cons_of_mem _ hb, hp⟩
  have hfr : Frame rt σ σ' (scratch m S) (fun p ↦ MemW ma hm x p ∨ Wo p ∨ TableMem tb' p) m m' :=
    frame_shift hs.frame (fun p h ↦ by
      rcases h with h | h | h
      · exact .inr (.inl (hM h))
      · exact .inr (.inr (.inr h))
      · rcases hW p h with h | h | h
        · exact .inl h
        · exact .inr (.inl ⟨_, List.mem_cons_self, h⟩)
        · exact .inr (.inr (.inl h))) fun p h ↦ .inl (hM h)
  refine ⟨hdf, σ', hm', tb', ProverX64V3Clmul.KeccakGkr.RtPost.of_frame hsv.1 hfr fun _ h ↦ h,
    hkept, fun p hp ↦ hs.own hp, hheld, hs.table, hmask, fun b ↦ ?_, hs.handed, hs.tableHanded,
    hret⟩
  rw [hs.live b]
  simp only [List.mem_append]
  tauto

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
