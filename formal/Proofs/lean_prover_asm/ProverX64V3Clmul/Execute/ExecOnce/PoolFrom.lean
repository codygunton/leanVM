module

public import ProverX64V3Clmul.Execute.ExecOnce.CallReady
public import ProverX64V3Clmul.Execute.ExecOnce.EntryFrom
public import ProverX64V3Clmul.Execute.ExecOnce.PoolEnv
public import ProverX64V3Clmul.Execute.ExecOnce.TopoKnown
import ProverAsm.Heavy

/-!
# The pool's environment at the call of `segments::run` (x86-64)

`poolIn_of`: `PoolIn` with `topoEnv W`, from the shared memory's state at the call, which has the bytes that
`Plan::new`'s dispatch left in `TOPOLOGY` (`ExecVocab.withTopo`). `TOPOLOGY` is shared memory: so it is none of the
runtime's, off the stack, and none of what the run writes. `topoRo_of`: the read-only data has no byte that a dispatch
writes, and none of `TOPOLOGY`'s, from the entry's precondition.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End (ProgramRepr HeapBlock)
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Execute.WalkMem (WalkW)

public section

variable [Host] {V : ExecVocab} {K W : BitVec 64 → Prop}

/-- **The pool's environment at the call.** `r` is the real runtime's state and `Hc` the shared memory; `σ'` the walk's
runtime, which owns the shared memory (`hs`, as `rtOpen_call` gives it) and none of what the run writes (`hw`). -/
theorem poolIn_of {w : DataMem} {r σ' : RtState} {Hc : BitVec 64 → Prop} {d : MachineData} {n T : Nat}
    {bl : List Region} (hat : (V.withTopo K w).Sh.At r d.dmem Hc) (hT : TopologyAt T w)
    (hs : ∀ q, Hc q → ¬ scratchRet d n q ∧ σ'.own q) (hw : ∀ a, WalkW d bl a → ¬ σ'.own a)
    (hro : ∀ p, InRegions segRunImageRegions p → ¬ W p ∧ ¬ InRange (addrOf topologyLabel) topoBytes p) :
    PoolIn (topoEnv W) r n T bl d := by
  have ht : ∀ p, InRange (addrOf topologyLabel) topoBytes p → Hc p := fun p hp ↦
    V.topology hat.1 p (Nat.lt_of_lt_of_le hp (show topoBytes ≤ 24 by decide))
  exact {
    ok := ⟨topoIs_at hat.2.1 hT, fun q hq ↦ (V.Sh.off hat.1 q (ht q hq)).2.1⟩
    reads := fun p hp ↦ ⟨fun hx ↦ hw p hx (hs p (ht p hp)).2, (hs p (ht p hp)).1⟩
    needs := fun _ _ h ↦ h
    ro := hro }

/-- **The read-only data is off the dispatches' writes `W` and off `TOPOLOGY`**: these are bytes that the run may
write. -/
theorem topoRo_of {Z : BitVec 64 → Prop} {σ0 σ : RtState} {m0 m : MachineData} {PR : ProgramRepr} {rt : Runtime}
    {S : Nat} {H : BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}
    {bl : List HeapBlock} {seg : Bool} (h : ExecuteOncePre V Z σ0 m0 PR rt S σ H x program bl seg m)
    (hC : SegConsts Z σ0 m0) (hW : ∀ p, W p → HeapByte Z σ0 m0 p) :
    ∀ p, InRegions segRunImageRegions p → ¬ W p ∧ ¬ InRange (addrOf topologyLabel) topoBytes p :=
  fun p ⟨r, hr, hp⟩ ↦ ⟨fun hx ↦ hC.off r hr p hp (hW p hx), fun hx ↦ hC.off r hr p hp (h.held p (.inl
    (V.topology h.shared.1 p (Nat.lt_of_lt_of_le hx (show topoBytes ≤ 24 by decide)))))⟩

end

#guard_axioms poolIn_of
#guard_axioms topoRo_of

end ProverX64V3Clmul.Execute.ExecOnce
