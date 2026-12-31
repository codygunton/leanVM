module

public import ProverAsm.Contract.Prove.Handoff.Window118
public import ProverAsm.Contract.Prove.PoolOf
import ProverAsm.Contract.Prove.EntryRest
import ProverAsm.Contract.Prove.ReadyVocab
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Contract.Prove.WarmRestart
import ProverAsm.Heavy

/-!
# Where the pool at the build's start comes from: the names, and the last leg (x86-64)

- `PoolWords`: the words of the memory that name a pool: `POOL`'s address and its `Once`, and the workers' address in the pool; **`PoolWords.eq`**: a ready pool in such a memory is that one, whatever the runtime state is;
- **`SharedEntry.poolWords118`**: from `prove_execution`'s entry to 118 the pool stays the same one; **`SharedEntry.poolOf118`**: the same for `PoolOf`, also with no pool at the entry.

The legs before the entry are in `SegRunPool`, `OncePoolTail` and `PublishPoolMid`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverX64V3Clmul.Shim.ProveExec (hF)
open LeanVM LeanVM.Prover

@[expose] public section

/-- **The words that name the pool `p` with the workers `wp`.** -/
def PoolWords [Kraken.Labels] (p wp : BitVec 64) (d : DataMem) : Prop :=
  ProverAsm.Runtime.WordAt d (addrOf poolLabel) 8 p.toNat ∧ ProverAsm.Runtime.WordAt d (addrOf poolLabel + 8#64) 4 0 ∧ ProverAsm.Runtime.WordAt d (p + BitVec.ofNat 64 poolWorkers) 8 wp.toNat

end

public section

section
variable [Kraken.Labels] {σ : RtState} {T : Nat} {p p' wp wp' cell : BitVec 64} {sc : Scratches} {d : DataMem}

theorem PoolWords.of_ready (h : PoolReady σ T p wp cell sc d) (h2 : 2 ≤ T) : PoolWords p wp d := by
  obtain ⟨a1, a2, -, -, -, -, -, a3, -⟩ := (h.1.2.1 h2).pool
  exact ⟨a1, a2, a3⟩

/-- **A ready pool in a memory with the words of `p`, `wp` is this one.** -/
theorem PoolWords.eq (h : PoolWords p wp d) (h' : PoolReady σ T p' wp' cell sc d) (h2 : 2 ≤ T) : p' = p ∧ wp' = wp := by
  obtain ⟨b1, -, b3⟩ := PoolWords.of_ready h' h2
  obtain rfl : p' = p := BitVec.eq_of_toNat_eq (b1.2.symm.trans h.1.2)
  exact ⟨rfl, BitVec.eq_of_toNat_eq (b3.2.symm.trans h.2.2.2)⟩

end

variable [Host] {Block : Type} {cold : Option Nat} {rt : Runtime} {Z : BitVec 64 → Prop} {σ0 σs σ σ1 σe : RtState} {m0 ms mx me d m1 : MachineData} {H : BitVec 64 → Prop}
  {HS : HoldSet} {S T Te : Nat} {tb cell cell' ce pool wp p w : BitVec 64} {off : Nat} {sc se : Scratches} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock}
  {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks} {ρ : Nat}

/-- **The pool that is ready at `prove_execution`'s entry `mx` is the one at 118** (`m1`), for two threads or more. -/
theorem SharedEntry.poolWords118 (h : SharedEntry (runRepr Block) rt tb cell' off σs ms Z σ0 m0 (S + hF.P + 8) σ H x program bl e ks ebl kbl ρ mx) (h1 : At118At cold rt HS me (S + 8) σ T pool wp cell tb sc mx d σ1 m1)
    (hp : PoolReady σe Te p w ce se mx.dmem) (h2 : 2 ≤ Te) : PoolWords p w m1.dmem := by
  obtain ⟨M, t, hv, hH⟩ := vocab_iff.1 (show (readyVocab tb cell' off σs ms).Sh.At σ mx.dmem H from h.2.1.1)
  obtain ⟨T', p', w', s', -, -, hr, -, hin⟩ := hv.ready.pool.resolve_left fun hc ↦ ready_not_uninit hp h2 hc.once
  obtain rfl := topologyAt_unique hp.1.1 hr.1.1
  have hw := PoolWords.of_ready hp h2
  obtain ⟨rfl, rfl⟩ := hw.eq hr h2
  have Q := h1.quiet_mem (X := fun q ↦ M q ∨ StatByte tb q) h.1 fun q hq ↦ ⟨(hv.off q hq).1, (hv.off q hq).2.1, (h.2.1.2 q (.inl ((hH q).2 (.inl hq)))).1⟩
  have hs : ∀ i < 16, m1.dmem.get? (addrOf poolLabel + BitVec.ofNat 64 i) = mx.dmem.get? (addrOf poolLabel + BitVec.ofNat 64 i) := fun i hi ↦
    Q.same _ (.inr (stat_ready (l := (poolLabel, 16)) (by decide +kernel) (inRange_add hi)))
  refine ⟨hw.1.of_agree fun i hi ↦ hs i (by omega), hw.2.1.of_agree fun i hi ↦ ?_, hw.2.2.of_agree fun i hi ↦ ?_⟩
  · rw [ProverAsm.Runtime.add_ofNat_add]
    exact hs _ (by omega)
  · rw [ProverAsm.Runtime.add_ofNat_add]
    exact Q.same _ (.inl (hin _ (.inl ⟨h2, .inl (inRange_add (show poolWorkers + i < poolBytes by unfold poolWorkers poolBytes; omega))⟩)).1)

/-- **The pool at 118 is in `W`**, if so is the one at `prove_execution`'s entry. -/
theorem SharedEntry.poolOf118 {W : BitVec 64 → Prop} (h : SharedEntry (runRepr Block) rt tb cell' off σs ms Z σ0 m0 (S + hF.P + 8) σ H x program bl e ks ebl kbl ρ mx)
    (h1 : At118At cold rt HS me (S + 8) σ T pool wp cell tb sc mx d σ1 m1) (hW : PoolOf W mx.dmem) : PoolOf W m1.dmem := by
  have hA : (readyVocab tb cell' off σs ms).Sh.At σ mx.dmem H := h.2.1.1
  exact hW.step (h1.quiet_mem (X := InPool) h.1 fun q hq ↦
    have hq := readyVocab_pool hA q hq
    have o := (readyVocab tb cell' off σs ms).Sh.off hA q hq
    ⟨o.1, o.2.1, (h.2.1.2 q (.inl hq)).1⟩).same

/-- **`POOL` is not set up at the call `ms`, if it is not at the build's start `m1`**: its bytes are those of `prove_execution`'s entry, where the shared memory has the history since the call (`ThreadsStep`). -/
theorem SharedEntry.uninit118 (h : SharedEntry (runRepr Block) rt tb cell' off σs ms Z σ0 m0 (S + hF.P + 8) σ H x program bl e ks ebl kbl ρ mx)
    (h1 : At118At cold rt HS me (S + 8) σ T pool wp cell tb sc mx d σ1 m1) (hu : PoolUninit m1.dmem) : PoolUninit ms.dmem := by
  have hA : (readyVocab tb cell' off σs ms).Sh.At σ mx.dmem H := h.2.1.1
  have Q := h1.quiet_mem (X := InPool) h.1 fun q hq ↦
    have hq := readyVocab_pool hA q hq
    have o := (readyVocab tb cell' off σs ms).Sh.off hA q hq
    ⟨o.1, o.2.1, (h.2.1.2 q (.inl hq)).1⟩
  have hx : PoolUninit mx.dmem := ProverAsm.Runtime.WordAt.of_agree hu fun i hi ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact (Q.same _ (inRange_add (by omega))).symm
  obtain ⟨M, t, hv, -⟩ := vocab_iff.1 hA
  exact Classical.byContradiction fun hn ↦ (hv.thr.2 hn).2 hx

end

#guard_axioms SharedEntry.uninit118
#guard_axioms SharedEntry.poolOf118
#guard_axioms PoolWords.eq
#guard_axioms SharedEntry.poolWords118

end ProverAsm.Contract.Prove.EntryImage
