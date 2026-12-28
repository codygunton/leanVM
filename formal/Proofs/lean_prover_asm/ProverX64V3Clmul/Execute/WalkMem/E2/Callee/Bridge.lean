module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Full
public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.RegionsLk

/-!
# From a `GPow` callee's contract to a call on the `Mem` (x86-64)

The `GPow` callees (`GPow::log_miss`, `GPow::extend`, `heap_base::<Mem>`) state their effect on the
g-power table (`GPowPost`, `HeapRun`): the table from `t` to `t'` in the blocks `h'`, memory changed
in the table, its old blocks, `W` and `TABLE`'s memory. `walk::<Mem>`'s handlers take them as calls on
the `Mem` (`MemCallPost`). The bridge:

- `GPowStep`: what such a contract gives, for the table at `ma + 48` (`GPowStep.of_post`);
- `MemCallPost.of_gpow`: from a call on the `Mem` (`MemCallPre`) and a `GPowStep` with extra writes
  `Wo` off the `Mem`'s footprint, `MemCallPost` into the `Mem` with the new table, in the headers
  with the table's blocks `h'`.

The precondition's way (`MemCallPre` to `GPowPre`) is `Pre.lean`'s.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Callee

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome not_inRange_of_apart')

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange wAgree0)

open ProverAsm.Model.Execute (Mem)

open ProverAsm.Model.Hints (GPow)

public section

section

variable [Kraken.Labels] {rt : Runtime} {n : Nat} {σ σ' : RtState} {m m' : MachineData}

/-- `RtPostRel` with more given to the runtime, and more that it may release. -/
theorem rtPost_mono {G G' R R' : BitVec 64 → Prop} (h : RtPostRel rt n σ σ' G R m m')
    (hG : ∀ p, G p → G' p) (hR : ∀ p, R p → R' p) : RtPostRel rt n σ σ' G' R' m m' := by
  obtain ⟨⟨hs, hk⟩, hinv, hla, hso, ho, hgs⟩ := h
  refine ⟨⟨hs, fun p hp ↦ hk p fun h ↦ hp (h.imp_right (hR p))⟩, hinv, hla, fun p hp ↦ hso p fun h ↦ hp ?_,
    fun p hp ↦ ?_, hgs⟩
  · rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (hG p h)))
    · exact .inr (.inr (.inr h))
  · rcases ho p hp with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (hG p h))

end

variable [Kraken.Labels] {rt : Runtime} {n : Nat} {σ σ' : RtState} {ma : BitVec 64}
  {hm : MemHdrs} {x : Mem GPow} {tb tb' : Option GPowHdr} {h' : GPowHdr} {t' : GPow}
  {Wo : BitVec 64 → Prop} {m m' : MachineData}

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Callee
