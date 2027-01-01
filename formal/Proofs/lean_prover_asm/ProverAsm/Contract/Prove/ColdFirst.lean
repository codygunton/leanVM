module

public import ProverAsm.Contract.Prove.ColdPool
import ProverAsm.Heavy

/-!
# Into and out of the cold state

- `ColdAt.of_left`: what a call returned with no pool leaves (`LeftReady`, `PoolCold`) is the cold state again.
- `SetupStack.after`: the stack of the second setup's call, from the first one's.
- `ColdAt.ready_one`: with one thread a dispatch sets no pool up, and the cold state is `PoolReady`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady)

public section

section
variable [Kraken.Labels] {I : Image} {rt : Runtime} {σ σ' : RtState} {tb : BitVec 64} {off S : Nat}
  {line : BitVec 64 × Nat} {m m' m2 : MachineData}

/-- **The stack at the next setup's call**, at the same RSP, after a setup from `m` to `m'`. -/
theorem SetupStack.after {os : List Obj} (hs : SetupStack I S σ tb line m) (k : SetupKept S σ σ' tb os m m')
    (hr : rspOf m2 = rspOf m) (hst : StackOk m2 S) (hdf : m2.df = false) : SetupStack I S σ' tb line m2 := by
  have e : ∀ q, scratchRet m2 S q → scratchRet m S q := fun q hq => by
    unfold scratchRet at hq ⊢
    rwa [hr] at hq
  refine ⟨hst, fun q hq => ⟨fun hx => ?_, (hs.off q (e q hq)).2⟩,
    fun l hl i hi hq => hs.got l hl i hi (e _ hq), hdf, ?_⟩
  · exact not_taken (BarFix.mapped hs.stack.2.2 (e q hq)) (hs.off q (e q hq)).1 (k.own q hx)
  · rw [hr]
    exact hs.align

/-- **With one thread the cold state is ready for a dispatch**, whatever the pool's addresses: it sets no pool up. -/
theorem ColdAt.ready_one (h : ColdAt I rt σ tb off line m) (hl : ImageLink I tb) (hs : SetupStack I S σ tb line m)
    (hI : setupImage.Sub I) (ht : TopologyAt 1 m.dmem) (p wp : BitVec 64) :
    PoolReady σ 1 p wp (tb + addrOf workerIdDtpoffLabel) ⟨fun _ ↦ tb, off, fun _ ↦ line⟩ m.dmem := by
  have hc := coldPool_of h hl hs hI ht
  have n2 : ¬ 2 ≤ 1 := by decide
  have hp : Mapped m.dmem (addrOf poolLabel) 16 := (h.image _ (Obj.region (setupObj_in hI pool_obj))).1
  exact ⟨⟨ht, fun h2 => absurd h2 n2, h.worker, h.scratch, rfl, hc.cellNoWrap, fun h2 => absurd h2 n2,
    fun i hi => hp i (Nat.lt_of_lt_of_le hi (by decide)), h.panic⟩, hc.cells, fun h2 => absurd h2 n2,
    fun h2 => absurd h2 n2, fun i h0 hi _ => absurd hi (by omega)⟩

end

section
variable [Host] {I : Image} {rt : Runtime} {σ : RtState} {tb : BitVec 64} {off : Nat} {m : MachineData}

/-- **A call that set no pool up leaves the cold state** to the next one. -/
theorem ColdAt.of_left {M : BitVec 64 → Prop}
    (h : LeftReady I rt σ tb (tb + addrOf workerIdDtpoffLabel) off M m)
    (hc : PoolCold σ tb (tb + addrOf workerIdDtpoffLabel) off M m.dmem) :
    ∃ line, ColdAt I rt σ tb off line m ∧ ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → M q := by
  obtain ⟨line, hsc, hM⟩ := hc.scratch
  exact ⟨line, ⟨h.run, hc.once, hc.std, hc.worker, hc.threads, hsc, h.ready.panic, h.ready.random, h.file, h.loader,
    h.image, h.hole⟩, fun q hq => (hM q hq).1⟩

end

end

#guard_axioms SetupStack.after
#guard_axioms ColdAt.ready_one
#guard_axioms ColdAt.of_left

end ProverAsm.Contract.Prove.EntryImage
