module

public import ProverAsm.Contract.Prove.PoolPlacesFrozen
public import ProverAsm.Contract.Prove.ColdStatics
import ProverAsm.Contract.Prove.ColdTopology
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Heavy

/-!
# `SetupWordsOff` for a pool that was set up before the call

`ReadyStateFrozen` does not say that the workers' thread-locals are off the statics that a set-up writes (`SetupWordsOff`). With `MemSafe` it says it of each of these objects but one:

- the statics are the image's, and the memory `M`, which has the workers' thread-locals, is off the image's statics;
- the dispatcher's `SPAWN_HOOKS` is in `Still`, which the workers' thread-locals are off;
- **the dispatcher's `KEYS`** is in none of the clauses. `KeysOff` says it of the workers.

**`setupWordsOff_iff_keys`**: so `SetupWordsOff` is `KeysOff`. **`setupWordsOff_of_safe`**: it holds if no byte of `KEYS` is in `M`, which each legal call of the prover has as a clause of its own
(`LegalCall.keys`), and each return that leaves a later call legal keeps (`KeptState.keys`). **`ReadyStateFrozen.ready`**: then the two forms of the state are the same.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady)

@[expose] public section

variable [Kraken.Labels]

/-- **The workers' thread-locals are off the dispatcher's `KEYS`**, at each name of a pool with two threads or more that the memory `d` shows. -/
def KeysOff (σ : RtState) (tb cell : BitVec 64) (off : Nat) (d : DataMem) : Prop :=
  ∀ T pool wp (sc : Scratches), sc.tbs 0 = tb → sc.off = off → PoolReady σ T pool wp cell sc d → 2 ≤ T →
    ∀ i, 0 < i → i < T → ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q ∨ ThreadWord sc.tbs i q → ¬ InRange (tb + addrOf keysDtpoffLabel) 24 q

end

public section

variable [Kraken.Labels] {I : Image} {σ : RtState} {tb cell : BitVec 64} {off : Nat} {M : BitVec 64 → Prop} {d : DataMem}

/-- The workers' thread-locals of a warm pool are in `M` and off `Still`, at each of the pool's names. -/
theorem PoolWarmFrozen.worker (h : PoolWarmFrozen σ tb cell off M d) {T : Nat} {pool wp : BitVec 64} {sc : Scratches} (ho : sc.off = off) (hr : PoolReady σ T pool wp cell sc d) {i : Nat} (hi : i < T)
    {q : BitVec 64} (hq : InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q ∨ ThreadWord sc.tbs i q) : M q ∧ ¬ Still tb d q := by
  obtain ⟨T', p', wp', sc', f1, f2, h3, -, h5⟩ := h
  obtain rfl := topologyAt_unique h3.1.1 hr.1.1
  have et : sc'.tbs i = sc.tbs i := (h3.1.2.2.2.1 i hi).2.2.2.2.1.symm.trans (hr.1.2.2.2.1 i hi).2.2.2.2.1
  have hq' : InRange (scratchCell (sc'.tbs i) sc'.off) scratchCellBytes q ∨ ThreadWord sc'.tbs i q := by
    unfold ThreadWord at hq ⊢
    rwa [et, f2, ← ho]
  exact h5 q (hq'.elim (fun hx ↦ .inr (.inl ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hx⟩)) fun hx ↦ .inr (.inr (.inl ⟨i, hi, hx⟩)))

/-- **In a state whose memory is off the image's statics, `SetupWordsOff` is `KeysOff`.** -/
theorem setupWordsOff_iff_keys (h : ReadyStateFrozen σ tb cell off M d) (hs : MemSafe I σ M) (hI : setupImage.Sub I) : SetupWordsOff σ tb cell off d ↔ KeysOff σ tb cell off d := by
  refine ⟨fun hw T pool wp sc e1 e2 hr h2 i h0 hi q hq hk ↦ hw T pool wp sc e1 e2 hr h2 i h0 hi q hq (.inl ⟨(tb + addrOf keysDtpoffLabel, 24), by simp [topoStatics, e1], hk⟩),
    fun hk T pool wp sc e1 e2 hr h2 i h0 hi q hq hx ↦ ?_⟩
  rcases h.pool with hc | hp
  · exact SetupWordsOff.of_uninit hc.once T pool wp sc e1 e2 hr h2 i h0 hi q hq hx
  obtain ⟨hM, hS⟩ := hp.worker e2 hr hi hq
  have stat : ∀ {l}, Obj.static l ∈ setupObjs → ¬ InRange (addrOf l.1) l.2 q := fun {l} hl hx ↦
    (hs q hM).2.2 ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨l, setupObj_in hI hl, rfl⟩), hx⟩
  rw [e1] at hx
  rcases hx with hx | hx
  · obtain ⟨o, ho, hin⟩ := inStatics_objs (topoStatics_eq (tb := tb) ▸ hx)
    cases o with
    | static l => exact stat ((by decide +kernel : ∀ o ∈ topoObjs, o ∈ setupObjs) _ ho) hin
    | cell l =>
      obtain rfl : l = (keysDtpoffLabel, 24) := by simpa [topoObjs] using ho
      exact hk T pool wp sc e1 e2 hr h2 i h0 hi q hq hin
  · obtain ⟨o, ho, hin⟩ := inStatics_objs (spawnStatics_eq (tb := tb) ▸ hx)
    cases o with
    | static l => exact stat ((by decide +kernel : ∀ o ∈ spawnObjs, o ∈ setupObjs) _ ho) hin
    | cell l =>
      obtain rfl : l = (spawnHooksDtpoffLabel, 16) := by simpa [spawnObjs] using ho
      exact hS (.inr (.inr hin))

/-- **`SetupWordsOff` for a pool that was set up before**, if the memory that the statics hold is off the image's statics and off `KEYS`. -/
theorem setupWordsOff_of_safe (h : ReadyStateFrozen σ tb cell off M d) (hs : MemSafe I σ M) (hI : setupImage.Sub I) (hk : ∀ p, M p → ¬ InRange (tb + addrOf keysDtpoffLabel) 24 p) :
    SetupWordsOff σ tb cell off d := by
  refine (setupWordsOff_iff_keys h hs hI).2 fun T pool wp sc _ e2 hr h2 i _ hi q hq ↦ ?_
  rcases h.pool with hc | hp
  · exact absurd (hc.once.2.symm.trans (hr.1.2.1 h2).pool.2.1.2) (by decide)
  · exact hk q (hp.worker e2 hr hi hq).1

/-- **`ReadyState` from `ReadyStateFrozen`**, in the same case. -/
theorem ReadyStateFrozen.ready (h : ReadyStateFrozen σ tb cell off M d) (hs : MemSafe I σ M) (hI : setupImage.Sub I) (hk : ∀ p, M p → ¬ InRange (tb + addrOf keysDtpoffLabel) 24 p) :
    ReadyState σ tb cell off M d :=
  readyState_iff.mpr ⟨h, setupWordsOff_of_safe h hs hI hk⟩

end

#guard_axioms setupWordsOff_iff_keys
#guard_axioms ReadyStateFrozen.ready

end ProverAsm.Contract.Prove.EntryImage
