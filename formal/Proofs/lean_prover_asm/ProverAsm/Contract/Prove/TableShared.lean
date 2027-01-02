module

public import ProverAsm.Contract.Prove.ReadyShared
public import ProverX64V3Clmul.Hints.Words
import ProverAsm.Heavy

/-!
# `bounded_dlog`'s `TABLE`, and the words of `execute_with`'s contract for the pinned prover

`tableShared`: the table as a state of the shared memory, not built or built. The code builds it at the first call of
`bounded_dlog` (assembly line 225479 calls the set-up, 226833) and never frees it. `readyVocab` joins it with
`readyShared` and gives the names `writes` and `frees` for the pinned prover: `ExecWrites` and `ExecFrees`, and
`TABLE`'s bytes, only when its `Once` word says at the entry that it is not built.

The ready state's own memory (`ReadyState`) does not have the table, so the table's memory is stated apart.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints (babyTable babyTable_def GPow.dense_spec maxIndex_eq)
open ProverX64V3Clmul.Hints (DlogTableAt GPowHdr TableMem tableLabel tableBytes onceOff)

public section

section
variable [Host]

/-- **Two states of the shared memory at the same time**, their bytes apart: a call may write one and leave the other. -/
@[expose] def _root_.ProverAsm.Runtime.Shared.and (S₁ S₂ : Shared) : Shared where
  At σ d H := ∃ H₁ H₂, S₁.At σ d H₁ ∧ S₂.At σ d H₂ ∧ (∀ p, H₁ p → ¬ H₂ p) ∧ ∀ p, H p ↔ H₁ p ∨ H₂ p
  off := by
    rintro σ d H ⟨H₁, H₂, h1, h2, -, hH⟩ p hp
    exact ((hH p).mp hp).elim (S₁.off h1 p) (S₂.off h2 p)
  step := by
    rintro σ σ' d d' H ⟨H₁, H₂, h1, h2, ha, hH⟩ ht hl hs ho hk hn
    have sub : ∀ {G : BitVec 64 → Prop}, (∀ p, G p → H p) → ∀ {b : BitVec 64 × Nat}, Meets G b → Meets H b :=
      fun hG _ ⟨q, hq, hb⟩ ↦ ⟨q, hG q hq, hb⟩
    have i1 : ∀ p, H₁ p → H p := fun p hp ↦ (hH p).mpr (.inl hp)
    have i2 : ∀ p, H₂ p → H p := fun p hp ↦ (hH p).mpr (.inr hp)
    exact ⟨H₁, H₂, S₁.step h1 ht hl (fun p hp ↦ hs p (i1 p hp)) (fun p hp ↦ ho p (i1 p hp))
        (fun b hb hm ↦ hk b hb (sub i1 hm)) fun b hb ↦ (hn b hb).imp_right fun h hm ↦ h (sub i1 hm),
      S₂.step h2 ht hl (fun p hp ↦ hs p (i2 p hp)) (fun p hp ↦ ho p (i2 p hp))
        (fun b hb hm ↦ hk b hb (sub i2 hm)) fun b hb ↦ (hn b hb).imp_right fun h hm ↦ h (sub i2 hm), ha, hH⟩

omit [Host] in
theorem babyTable_inv : babyTable.Inv := by
  rw [babyTable_def]
  exact (GPow.dense_spec (by rw [maxIndex_eq]; omega)).1

/-- **`TABLE` as a state of the shared memory**: its 664 bytes, and its blocks once it is built. -/
@[expose] def tableShared : Shared where
  At σ d H := ∃ tb, DlogTableAt σ d tb ∧ (∀ p, H p ↔ TableMem tb p) ∧
    ∀ p, H p → (d.get? p).isSome ∧ ¬ σ.own p ∧ GotApart p 1
  off := fun ⟨_, _, _, h⟩ p hp ↦ h p hp
  step := by
    rintro σ σ' d d' H ⟨tb, ht, hH, hoff⟩ - - hs ho hk -
    have hmap : ∀ p, H p → (d'.get? p).isSome := fun p hp ↦ by rw [hs p hp]; exact (hoff p hp).1
    refine ⟨tb, ?_, hH, fun p hp ↦ ⟨hmap p hp, ho p hp, (hoff p hp).2.2⟩⟩
    have hT : ∀ p, InRange (addrOf tableLabel) tableBytes p → H p := fun p hp ↦ (hH p).mpr (.inl hp)
    obtain ⟨-, hnw, -, hgot, hw⟩ := ht
    refine ⟨fun i hi ↦ hmap _ (hT _ (inRange_add hi)), hnw, fun p ⟨r, hr, hp⟩ ↦ ?_, hgot, ?_⟩
    · obtain rfl := List.mem_singleton.mp hr
      exact ho p (hT p hp)
    have hag : ∀ p, TableMem tb p → d'.get? p = d.get? p := fun p hp ↦ hs p ((hH p).mpr hp)
    cases tb with
    | none => exact ProverX64V3Clmul.Hints.WordAt.of_agreeIn hw (by decide) fun p hp ↦ hs p (hT p hp)
    | some g =>
      obtain ⟨hw0, hg, hgi, hbl, hdj⟩ := hw
      have hB : ∀ b ∈ g.blocks babyTable, ∀ p, InRange b.1 b.2 p → H p := fun b hb p hp ↦
        (hH p).mpr (.inr ⟨g, rfl, b, hb, hp⟩)
      refine ⟨ProverX64V3Clmul.Hints.WordAt.of_agreeIn hw0 (by decide) fun p hp ↦ hs p (hT p hp),
        hg.of_agree fun p hp ↦ ?_, ProverX64V3Clmul.Hints.WordAt.of_agreeIn hgi (by decide) fun p hp ↦ hs p (hT p hp),
        fun b hb ↦ ⟨?_, fun i hi ↦ hmap _ (hB b hb _ (inRange_add hi)), (hbl b hb).2.2⟩, hdj⟩
      · rcases hp with hp | hp
        · exact hs p (hT p (Nat.lt_of_lt_of_le hp (by decide)))
        · exact hag p (.inr ⟨g, rfl, hp⟩)
      · have hin : InRange b.1 b.2 b.1 := inRange_self (hg.blocks_pos babyTable_inv hb)
        exact hk b (hbl b hb).1 ⟨b.1, hB b hb _ hin, hin⟩

omit [Host] in
/-- `TABLE` is not built: its `Once` word is `3`. -/
@[expose] def TableCold [Kraken.Labels] (d : DataMem) : Prop :=
  ProverAsm.Runtime.WordAt d (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4 3

/-- **The names of `execute_with`'s contract for the pinned prover**, since the start `ms` with the runtime at `σs`: the
ready state and `TABLE`; what the call changes of them, each part with its condition; what it may free. -/
@[expose] def readyVocab (tb cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) : ExecVocab where
  Sh := (readyShared tb cell off σs ms).and tableShared
  writes σ d H p := ExecWrites tb cell off σ d H p ∨ TableCold d ∧ InRange (addrOf tableLabel) tableBytes p
  frees := ExecFrees tb cell off
  topology := by
    rintro σ d H ⟨H₁, H₂, ⟨⟨M, -, hH₁⟩, -⟩, -, -, hH⟩ p hp
    exact (hH p).mpr (.inl ((hH₁ p).mpr (.inr (stat_ready (l := (topologyLabel, 24)) (by decide +kernel) hp))))
  writes_held := by
    rintro σ d H p ⟨H₁, H₂, ⟨⟨M, -, hH₁⟩, -⟩, ⟨t, -, hH₂, -⟩, -, hH⟩ (hw | ⟨-, hp⟩)
    · exact hw.held fun p hp ↦ (hH p).mpr (.inl ((hH₁ p).mpr (.inr hp)))
    · exact .inl ((hH p).mpr (.inr ((hH₂ p).mpr (.inl hp))))
  frees_held _ h hpos := h.held hpos
  congr := by
    rintro σ d d' H ⟨H₁, H₂, ⟨⟨M, hr, hH₁⟩, ho₁, hcw, -⟩, ⟨t, -, hH₂, ho₂⟩, -, hH⟩ hl hs
    have hm : ∀ p, M p ∨ StatByte tb p → H p := fun p hp ↦ (hH p).mpr (.inl ((hH₁ p).mpr hp))
    obtain ⟨h1, h2⟩ := execSets_congr hr hcw hm
      (fun p hp ↦ ((hH p).mp hp).elim (fun h ↦ (ho₁ p h).2.1) fun h ↦ (ho₂ p h).2.1) hl hs
    exact ⟨fun p hw ↦ hw.imp (h1 p) fun ⟨hc, hp⟩ ↦ ⟨hc.of_agree fun i hi ↦ by
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact (hs _ ((hH _).mpr (.inr ((hH₂ _).mpr (.inl (inRange_add (by show 656 + i < 664; omega))))))).symm, hp⟩, h2⟩

variable {σ : RtState} {tb cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {H : BitVec 64 → Prop}
  {d : DataMem}

omit [Host] in
/-- **The ready state at a call**, with `TABLE`: `ReadyState` with the memory `M`, and `TABLE` built (`some`) or not, none of its bytes and of its blocks' in `M`. A first call
has it (`ReadyCall.first`); an earlier call leaves it (`ReadyCall.of_shared`), since each call keeps the two memories apart (`Shared.and`). -/
structure ReadyCall [Kraken.Labels] (σ : RtState) (tb cell : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (t : Option GPowHdr) (d : DataMem) : Prop extends
    ReadyState σ tb cell off M d where
  table : DlogTableAt σ d t
  tableApart : ∀ p, M p → ¬ TableMem t p

/-- **What an earlier call left**: the shared memory's state at its end is the ready state of the next call. -/
theorem ReadyCall.of_shared (h : (readyVocab tb cell off σs ms).Sh.At σ d H) :
    ∃ M t, ReadyCall σ tb cell off M t d ∧ ∀ p, H p ↔ (M p ∨ StatByte tb p) ∨ TableMem t p := by
  obtain ⟨H₁, H₂, ⟨⟨M, hr, hH₁⟩, -⟩, ⟨t, ht, hH₂, -⟩, ha, hH⟩ := h
  exact ⟨M, t, { hr with table := ht, tableApart := fun p hp hx ↦ ha p ((hH₁ p).2 (.inl hp)) ((hH₂ p).2 hx) }, fun p ↦ (hH p).trans (or_congr (hH₁ p) (hH₂ p))⟩

/-- **What the callers of `execute_with` have at its return**: `IN_TASK` is clear; and a pool that was set up at the
start is set up, with the same threads. -/
theorem readyVocab_at (h : (readyVocab tb cell off σs ms).Sh.At σ d H) :
    ProverAsm.Runtime.WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0 ∧
      (¬ PoolUninit ms.dmem → ∃ M, PoolWarm σ tb cell off M d ∧ SameThreads σs σ) := by
  obtain ⟨H₁, H₂, h1, -, -⟩ := h
  exact ⟨readyShared_inTask h1, readyShared_warm h1⟩

/-- **With one thread and the table built, a call changes nothing of the shared memory**: no part of `readyVocab.writes`
has its condition. -/
theorem readyVocab_writes_one (ht : TopologyAt 1 d) (hb : ¬ TableCold d) (p : BitVec 64) :
    ¬ (readyVocab tb cell off σs ms).writes σ d H p := by
  rintro ((⟨hn, -⟩ | ⟨⟨-, hn⟩, -⟩ | ⟨T, pool, wp, sc, h2, ⟨-, -, hr, -⟩, -⟩) | ⟨hn, -⟩)
  · exact hn ⟨1, ht⟩
  · exact hn ht
  · obtain ⟨a, b, h1, h3, -, h5, -⟩ := ht
    obtain ⟨a', b', h1', h3', -, h5', -⟩ := hr.1.1
    have ea : a = a' := h1.2.symm.trans h1'.2
    have eb : b = b' := h3.2.symm.trans h3'.2
    omega
  · exact hb hn

end

end

#guard_axioms Shared.and
#guard_axioms tableShared
#guard_axioms readyVocab
#guard_axioms readyVocab_at
#guard_axioms ReadyCall.of_shared
#guard_axioms readyVocab_writes_one

end ProverAsm.Contract.Prove.EntryImage
