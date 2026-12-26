module

public import Bridge.ProverAsm.Statement.RawVec
public import ProverAsm.EntryChain
public import ProverAsm.Heavy

/-!
# The scratch lines that a call releases, from the allocator's step

`LeftForNext` lets the runtime own, after a call, bytes of the scratch lines held at the entry that the call released
(`ReleasedLine`). A scratch grows in `with_scratch` (`crates/prover/pcs/src/ntt/scratch.rs`): `Vec::resize` calls
`do_reserve_and_handle`, whose post `GrownPost` covers `realloc` in place, `realloc` that moves the block, and a new
block followed by `free`. This file derives the clause from that post:

- `grown_line`: one growth. Each byte of the old block is either in the new block, and then not the runtime's (growth in
  place, or a new block that takes some of the old bytes), or in no live block at all: nobody holds it any more. What
  the runtime owns and the new block came from the runtime's memory, unmapped memory or the old block.
- `FromLines` is the invariant of repeated growths, from the entry: a byte was the runtime's, unmapped, or of an entry
  line. `grown_line` keeps it for one worker, `rtStep_fromLines` for a dispatch on the pool, so any number of
  either does.
- `left_own`: at the return, a `FromLines` byte that the runtime owns meets the clause on the runtime's memory.
- `left_live`: a `FromLines` byte of a live block meets the clause on the live blocks as it stands. A released line may
  be handed out again as a new block; its bytes were a live block's at the entry, so they are in `Lv`.
- `held_next`: repeated calls. The bytes that a return may leave to the runtime, the statics and the live blocks after a
  second call are among those after the first (`Held`), so a caller's memory that avoids them once avoids them always.
- `released_free`: nobody holds a released byte. `ReleasedLine` tests only the scratches of the entry. At the return no
  live block, no scratch in `L'` (the cells and lines of the workers that this call started among them,
  `StaticsOk.workers`) and no byte of the statics' memory is one that the runtime owns. It follows from the return's
  `RtAt`, `StaticsOk` and `StaticsMemSafe`, so from `LeftForNext` (`LeftForNext.released_free`).

What a proof of `LeftForNext` still owes is `StaticsOk` at the return with the new workers in it. The steps are here:
`workersFresh_free` at the pool's setup (`PoolInitSpec`'s `WorkersFresh`), `tls_free` after a dispatch (`RtStep` gives
`TlsScratch` again), `cell_free_of_rtPost` across a call into the runtime. Open, with its producers: carrying them from
the setup to the return, by the posts of `execute_once`, `execute_with`, `prove_execution` and `cpu::prove`, and then by
the entry points, which conclude `StaticsOk`.
-/

namespace ProverAsm.Statement.X64

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr BlocksLive InRegions Moved)
open ProverAsm.Statement.RawVec (GrownPost RawVecAt)

public section

/-- A byte was, at the entry (the runtime at `σ0`, memory `d0`), the runtime's, unmapped, or of a line in `L`. -/
@[expose] def FromLines (σ0 : RtState) (d0 : DataMem) (L : ScratchList) (p : BitVec 64) : Prop :=
  σ0.own p ∨ (d0.get? p).isNone ∨ ∃ s ∈ L, InRange (lineBlock s.2).1 (lineBlock s.2).2 p

/-- What is unmapped after a call that keeps the mapped bytes was unmapped before it. -/
theorem not_mapped {d d' : DataMem} (hk : Kept d d') {p : BitVec 64} (h : (d'.get? p).isNone) : (d.get? p).isNone := by
  refine Option.isNone_iff_eq_none.mpr (Option.eq_none_iff_forall_ne_some.mpr fun v hv ↦ ?_)
  have hm := hk p (by rw [hv]; rfl)
  rw [Option.isNone_iff_eq_none.mp h] at hm
  exact Bool.false_ne_true hm

/-- A byte unmapped now was unmapped at the entry. -/
theorem FromLines.of_none {σ0 : RtState} {d0 d : DataMem} {L : ScratchList} (hk : Kept d0 d) {p : BitVec 64}
    (h : (d.get? p).isNone) : FromLines σ0 d0 L p :=
  .inr (.inl (not_mapped hk h))

/-- The runtime owns no byte of a live block. -/
theorem not_own_of_live {σ : RtState} {d : DataMem} (hla : LiveApart σ d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live)
    {p : BitVec 64} (hp : InRange b.1 b.2 p) : ¬ σ.own p := by
  have h := hla.1 b hb (p - b.1).toNat hp
  rwa [ProverAsm.Runtime.eq_add_off] at h

/-- The live blocks are distinct: each holds a byte and they are pairwise apart. -/
theorem live_nodup {σ : RtState} {d : DataMem} (hla : LiveApart σ d) : σ.live.Nodup :=
  List.Pairwise.imp_of_mem (fun ha _ hap he ↦ by
    subst he
    have := (hla.2.2 _ ha).2.2.2.2.1
    rcases hap with h | h <;> omega) hla.2.1

/-- A `Vec`'s block, where it has one, is its only one. -/
theorem block_eq {h : VecHdr} {size : Nat} {o : BitVec 64 × Nat} (ho : o ∈ h.block size) : h.block size = [o] := by
  unfold VecHdr.block at ho ⊢
  split at ho
  · exact absurd ho List.not_mem_nil
  · rename_i hc
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc), List.mem_singleton.mp ho]

/-- **One growth of a scratch's line** (`GrownPost`, with the old block live at `σ`), from a state whose memory
`FromLines` describes:
- a byte of the old block is in the new block and not the runtime's, or in no live block: the bytes released are those
  the new block does not take, and no other block holds one;
- what the runtime owns after it, and the new block, are `FromLines` again. -/
theorem grown_line [Kraken.Labels] {size align S keep : Nat} {rt : Runtime} {σ σ0 : RtState} {h : VecHdr}
    {P : Nat → Prop} {m m' : MachineData} {d0 : DataMem} {L : ScratchList}
    (hg : GrownPost size align rt S σ h P keep m m') (hla : LiveApart σ m.dmem)
    (hold : BlocksLive σ m.dmem (h.block size)) (hk : Kept d0 m.dmem) (hO : ∀ p, σ.own p → FromLines σ0 d0 L p)
    (hB : ∀ p, InRegions (h.block size) p → FromLines σ0 d0 L p) :
    ∃ σ' h', RtPost rt S σ σ' (fun p ↦ InRange (reg m .rdi) 16 p ∨ InRegions (h.block size) p) m m' ∧
      RawVecAt m'.dmem (reg m .rdi) h' ∧ P h'.cap.toNat ∧ BlocksLive σ' m'.dmem (h'.block size) ∧
      (∀ p, InRegions (h.block size) p → (InRegions (h'.block size) p ∧ ¬ σ'.own p) ∨
        (¬ InRegions (h'.block size) p ∧ ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 p)) ∧
      (∀ p, σ'.own p → FromLines σ0 d0 L p) ∧ ∀ p, InRegions (h'.block size) p → FromLines σ0 d0 L p := by
  obtain ⟨σ', h', hp, hr, hP, -, -, hbl, -, hlv, hmv, hno, -⟩ := hg
  refine ⟨σ', h', hp, hr, hP, hbl, fun p hpo ↦ ?_, fun p ho ↦ ?_, fun p hpn ↦ ?_⟩
  · by_cases hn : InRegions (h'.block size) p
    · obtain ⟨b, hb, hq⟩ := id hn
      exact .inl ⟨hn, not_own_of_live hp.2.2.1 (hbl b hb).1 hq⟩
    · refine .inr ⟨hn, fun b hb hq ↦ ?_⟩
      rw [hlv] at hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hn ⟨b, hb, hq⟩
      · obtain ⟨o, ho, hqo⟩ := hpo
        rw [block_eq ho] at hb
        have hb' : b ∈ σ.live.erase o := hb
        exact ProverAsm.Runtime.live_not_both hla (List.mem_of_mem_erase hb') (hold o ho).1
          ((live_nodup hla).mem_erase_iff.mp hb').1 hq hqo
  · rcases hp.2.2.2.2.1 p ho with h1 | h1 | h1 | h1
    · exact hO p h1
    · exact .of_none hk h1
    · exact absurd ho (hno p ⟨_, List.mem_singleton_self _, h1⟩)
    · exact hB p h1
  · rcases hmv with he | hH
    · exact hB p (he ▸ hpn)
    · obtain ⟨b, hb, hq⟩ := hpn
      have h1 := ((hH b hb).2.2 (p - b.1).toNat hq).1
      rw [ProverAsm.Runtime.eq_add_off] at h1
      rcases h1 with h1 | h1 | h1
      · exact hO p h1
      · exact .of_none hk h1
      · exact hB p h1

/-- **A dispatch on the pool** (`RtStep`), whose workers may each grow their line any number of times, keeps `FromLines`
for the runtime's memory, for the lines, and gives it for every new live block. -/
theorem rtStep_fromLines [Kraken.Labels] {rt : Runtime} {σ0 σ σ' : RtState} {d0 : DataMem} {L : ScratchList}
    {T off : Nat} {tbs : Nat → BitVec 64} {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (h : RtStep rt T tbs off σ lines σ' lines' m m') (hk : Kept d0 m.dmem) (hO : ∀ p, σ.own p → FromLines σ0 d0 L p)
    (hB : ∀ i < T, ∀ p, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p → FromLines σ0 d0 L p) :
    (∀ p, σ'.own p → FromLines σ0 d0 L p) ∧
      (∀ i < T, ∀ p, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p → FromLines σ0 d0 L p) ∧
      ∀ b ∈ σ'.live, b ∉ σ.live → ∀ p, InRange b.1 b.2 p → FromLines σ0 d0 L p := by
  have key : ∀ p, RtMem σ T lines m.dmem p → FromLines σ0 d0 L p := fun p hp ↦ by
    rcases hp with h1 | h1 | ⟨i, hi, h1⟩
    · exact hO p h1
    · exact .of_none hk h1
    · exact hB i hi p h1
  obtain ⟨-, -, hl, -, ho, hn, -⟩ := h
  exact ⟨fun p hp ↦ key p (ho p hp), fun i hi p hp ↦ key p (hl i hi p hp), fun b hb hb0 p hp ↦ key p (hn b hb hb0 p hp)⟩

/-! ## Nobody holds what the runtime owns -/

/-- **The runtime owns no byte of a worker's scratch**, cell or line, where the scratches are in place. -/
theorem tls_free [Kraken.Labels] {σ : RtState} {T off : Nat}
    {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {d : DataMem}
    (hla : LiveApart σ d) (h : TlsScratch σ T tbs off lines d) {i : Nat} (hi : i < T) {p : BitVec 64} (ho : σ.own p) :
    ¬ InScratch (scratchCell (tbs i) off) (lines i) p := by
  obtain ⟨-, hl, -, hc, -⟩ := h i hi
  rintro (hp | hp)
  · exact (hc p hp).1 ho
  · exact not_own_of_live hla (hl (line_pos hp)) hp ho

/-- **The workers that the pool's setup starts**: the runtime owns no byte of their scratches after it. -/
theorem workersFresh_free [Kraken.Labels] {S T off : Nat} {σ σ' : RtState} {pool wp : BitVec 64} {tbs : Nat → BitVec 64}
    {m m' : MachineData} (h : WorkersFresh S σ σ' pool wp T tbs off m m') {i : Nat} (h0 : 0 < i) (hi : i < T)
    {p : BitVec 64} (ho : σ'.own p) : ¬ InScratch (scratchCell (tbs i) off) scratchEmpty p := by
  rintro (hp | hp)
  · exact ((h i h0 hi).2.1 p hp).2.1 ho
  · exact Nat.not_lt_zero _ hp

/-- **A `SCRATCH` cell stays off the runtime's memory across a call into the runtime**, if the call is given none of its
bytes: the cell is mapped and was not the runtime's. -/
theorem cell_free_of_rtPost [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop}
    {m m' : MachineData} (h : RtPost rt S σ σ' G m m') {c : BitVec 64} (hm : Mapped m.dmem c scratchCellBytes)
    (hc : ∀ p, InRange c scratchCellBytes p → ¬ σ.own p ∧ ¬ G p) {p : BitVec 64}
    (hp : InRange c scratchCellBytes p) : ¬ σ'.own p := fun ho ↦ by
  rcases h.2.2.2.2.1 p ho with h1 | h1 | h1
  · exact (hc p hp).1 h1
  · have h2 := hm _ hp
    rw [ProverAsm.Runtime.eq_add_off, Option.isNone_iff_eq_none.mp h1] at h2
    exact Bool.false_ne_true h2
  · exact (hc p hp).2 h1

section
variable [Kraken.Labels] {rt : Runtime} {σ : RtState} {tb cell : BitVec 64} {off : Nat} {L : ScratchList}
  {M : BitVec 64 → Prop} {d : DataMem}

/-- **Where the pool is set up, `L` has every worker**: as many scratches as `TOPOLOGY` counts threads, those that the
call started among them. -/
theorem StaticsOk.workers (h : StaticsOk σ tb cell off L M d) (hp : ¬ PoolUninit d) :
    ∃ T sc, TopologyAt T d ∧ sc.off = off ∧ L = scratchedOf sc T := by
  rcases h.2.1 with ⟨hu, -⟩ | ⟨T, _, _, sc, -, hoff, hr, -, -, hL, -⟩
  · exact absurd hu hp
  · exact ⟨T, sc, hr.1, hoff, hL⟩

/-- The runtime owns no byte of a scratch in `L`. -/
theorem StaticsOk.scratch_free (h : StaticsOk σ tb cell off L M d) (hla : LiveApart σ d)
    {s : BitVec 64 × BitVec 64 × Nat} (hs : s ∈ L) {p : BitVec 64} (ho : σ.own p) :
    ¬ InScratch (scratchCell s.1 off) s.2 p := by
  rcases h.2.1 with ⟨-, -, -, -, -, -, -, -, line, htl, -, hL⟩ | ⟨T, _, _, sc, -, hoff, hr, -, -, hL, -⟩
  · rw [hL] at hs
    obtain rfl := List.mem_singleton.mp hs
    exact tls_free (tbs := fun _ ↦ tb) (lines := fun _ ↦ line) (i := 0) hla htl Nat.zero_lt_one ho
  · rw [hL] at hs
    unfold scratchedOf at hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    rw [← hoff]
    exact tls_free hla hr.2.2.2.1 (List.mem_range.mp hi) ho

/-- **Nobody holds a byte that the runtime owns**, in a state with its data in memory (`RtAt`) and the statics in place
(`StaticsOk`, `StaticsMemSafe`): no live block, no worker's scratch and no static. -/
theorem released_free (hrt : RtAt rt σ d) (hS : StaticsOk σ tb cell off L M d) (hMS : StaticsMemSafe σ M)
    {p : BitVec 64} (ho : σ.own p) :
    (∀ b ∈ σ.live, ¬ InRange b.1 b.2 p) ∧ (∀ s ∈ L, ¬ InScratch (scratchCell s.1 off) s.2 p) ∧ ¬ M p :=
  ⟨fun _ hb hp ↦ not_own_of_live hrt.2.1 hb hp ho, fun _ hs ↦ hS.scratch_free hrt.2.1 hs ho, fun h ↦ (hMS p h).1 ho⟩

/-- **`released_free` at a return**: a byte that the runtime owns, that it did not own at the entry `m0` and that was
mapped there, was released (`ReleasedLine`), and nobody holds it: no live block, no scratch of any worker, those that
the call started among them, and no static. -/
theorem LeftForNext.released_free {own Lv : BitVec 64 → Prop} {m0 : MachineData}
    (h : LeftForNext rt tb cell off L own M Lv m0 d) :
    ∃ σ' L' M', RtAt rt σ' d ∧ StaticsOk σ' tb cell off L' M' d ∧
      ∀ p, σ'.own p → ¬ own p → (m0.dmem.get? p).isSome → ReleasedLine off L d p ∧
        (∀ b ∈ σ'.live, ¬ InRange b.1 b.2 p) ∧ (∀ s ∈ L', ¬ InScratch (scratchCell s.1 off) s.2 p) ∧ ¬ M' p := by
  obtain ⟨σ', L', M', hrt, -, hS, hMS, hown, -⟩ := h
  refine ⟨σ', L', M', hrt, hS, fun p ho hno hm ↦ ⟨?_, ProverAsm.Statement.X64.released_free hrt hS hMS ho⟩⟩
  rcases hown p ho with h1 | h1 | h1
  · exact absurd h1 hno
  · rw [Option.isNone_iff_eq_none.mp h1] at hm
    exact absurd hm Bool.false_ne_true
  · exact h1.2

end

/-! ## `LeftForNext`'s clauses -/

section
variable [Kraken.Labels] {σ σ' : RtState} {tb cell buf : BitVec 64} {off stackSize unit cap : Nat} {L : ScratchList}
  {M Lv R : BitVec 64 → Prop} {m : MachineData} {d : DataMem} {p : BitVec 64}

/-- **`LeftForNext`'s clause on the runtime's memory**, for a byte that the runtime owns at the return (`σ'`, memory
`d`) and that is `FromLines` of the entry: each of the entry's scratches holds a line that is live or empty (`hsc`, the
return's `TlsScratch`), so the byte is in none of them. -/
theorem left_own (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m) (hla : LiveApart σ' d)
    (hsc : ∀ s ∈ L, ∃ line, ScratchAt d (scratchCell s.1 off) line ∧ (0 < line.2 → lineBlock line ∈ σ'.live))
    (h : FromLines σ m.dmem L p) (ho : σ'.own p) :
    σ.own p ∨ (m.dmem.get? p).isNone ∨ (M p ∧ ReleasedLine off L d p) := by
  rcases h with h | h | ⟨s, hs, hp⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ⟨(hE.2.1.line hs).1 p hp, ⟨s, hs, hp⟩, fun s' hs' line hh hq ↦ ?_⟩)
    obtain ⟨line', h1, h2⟩ := hsc s' hs'
    exact not_own_of_holdsLine hla h1 h2 hh hq ho

/-- **`LeftForNext`'s clause on the live blocks**, for a byte of a block handed out in the call, also one made of a line
that the call released: an entry line that holds a byte was a live block, so the byte is in `Lv`. -/
theorem left_live (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m) (h : FromLines σ m.dmem L p) :
    Lv p ∨ σ.own p ∨ (m.dmem.get? p).isNone := by
  rcases h with h | h | ⟨s, hs, hp⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exact .inl (hE.line_off hs hp).2.2

/-- **Repeated calls**: what a next call, entered at `m1`, may leave to the runtime, the statics and the live blocks
(`Held` of the memory `own'`, `M'`, `Lv'` that `entryPre_of_left` gives) is within what the first one may (`Held` at its
entry `m`). -/
theorem held_next {own own' M' Lv' X : BitVec 64 → Prop} {m1 : MachineData} (hk : Kept m.dmem m1.dmem)
    (hown : ∀ p, own' p → own p ∨ (m.dmem.get? p).isNone ∨ (M p ∧ X p))
    (hM : ∀ p, M' p → M p ∨ own p ∨ (m.dmem.get? p).isNone)
    (hLv : ∀ p, Lv' p → Lv p ∨ own p ∨ (m.dmem.get? p).isNone) (h : Held own' M' Lv' m1 p) : Held own M Lv m p := by
  rcases h with h | h | h | h | h | h | h
  · rcases hown p h with h | h | h
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h.1))]
  · exact .inr (.inl (not_mapped hk h))
  · rcases hM p h with h | h | h
    exacts [.inr (.inr (.inl h)), .inl h, .inr (.inl h)]
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · rcases hLv p h with h | h | h
    exacts [.inr (.inr (.inr (.inr (.inr (.inr h))))), .inl h, .inr (.inl h)]

end

end

#guard_axioms grown_line
#guard_axioms rtStep_fromLines
#guard_axioms left_own
#guard_axioms left_live
#guard_axioms held_next
#guard_axioms workersFresh_free
#guard_axioms cell_free_of_rtPost
#guard_axioms StaticsOk.workers
#guard_axioms LeftForNext.released_free

end ProverAsm.Statement.X64
