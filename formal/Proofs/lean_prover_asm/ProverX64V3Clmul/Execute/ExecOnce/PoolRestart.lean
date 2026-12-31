module

public import ProverX64V3Clmul.Execute.ExecOnce.TopoHist
public import ProverAsm.Contract.Prove.PoolOf
import ProverAsm.Heavy

/-!
# The pool at the restated entry of `execute_once` (x86-64)

After `Plan::new`'s dispatch the walk goes on from the entry `m2`, which is the entry with the `TOPOLOGY` of 381 (`hist_restart`). `POOL` is that of the entry there, and so it can be cold where the dispatch has set it up. `PoolOf W` speaks only of a `POOL` that is set up. So it holds at `m2` too, and the walk's names can have it: neither the runtime's invariant at `m2` nor `Entry.ok` changes.

- `topoVocab_pool`: the walk's names after 381 have `POOL`'s bytes; `poolOf_topo`: `PoolOf W` at the entry gives it at `m2`;
- **`pool_restart`**: the three facts of `hist_restart` (the precondition, `PlanDone`, `PlanParts`) for the names with `PoolOf W`, from `PoolOf W` at `m2` and at 381.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.End (HeapBlock ProgramRepr)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (PartHdr)

public section

/-- The walk's names after the dispatch have `POOL`'s bytes. -/
theorem topoVocab_pool [Kraken.Labels] {V : ExecVocab} (hV : HasPool V.whole) {σ : RtState} {H : BitVec 64 → Prop} {m : MachineData} {F0 : HeapBlock → Prop} {h0 : HistPre V.whole σ H m F0} {X : BitVec 64 → Prop} {w : DataMem} :
    HasPool (topoVocab V σ H m F0 h0 X w) := fun h q hq ↦
  let ⟨⟨_, h1, _, _, h4⟩, _, _⟩ := h
  (h4.held q).2 (.inl (.inl (hV h1 q hq)))

/-- **`PoolOf W` at the entry gives it at the entry with another `TOPOLOGY`.** -/
theorem poolOf_topo [Kraken.Labels] {W : BitVec 64 → Prop} {d d2 : DataMem} (h : PoolOf W d) (hout : SameOutside d d2 InTopo) (hd : ∀ q, InPool q → ¬ InTopo q) : PoolOf W d2 := h.step fun q hq ↦ hout q (hd q hq)

variable [Host] {V : ExecVocab} {hV : HasPool V} {W : BitVec 64 → Prop} {Z : BitVec 64 → Prop} {σ0 σ : RtState} {m0 m : MachineData} {PR : ProgramRepr} {rt : Runtime} {S : Nat} {H : BitVec 64 → Prop}
  {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool} {k nc : Nat} {hs : List (Nat × List RHint)} {M F : DataMem → Prop} {D R : BitVec 64 → Prop} {bl' E : List Region}
  {g : Nat → BitVec 64} {ph : Nat → PartHdr} {st : MachineState}

/-- **The state at 381 for the names with the pool.** `V`: the names of `hist_restart`; `m`: its entry `m2`. -/
theorem pool_restart (h : ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m) (hP : PlanDone k (onceCall V rt S σ H program m) nc hs M D bl' g st)
    (hx : PlanParts R (onceCall V rt S σ H program m) nc hs M D bl' g E F ph) (hm : PoolOf W m.dmem) (hst : PoolOf W st.data.dmem) :
    ExecuteOncePre (V.pooled hV W) Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m ∧ PlanDone k (onceCall (V.pooled hV W) rt S σ H program m) nc hs M D bl' g st ∧
      PlanParts R (onceCall (V.pooled hV W) rt S σ H program m) nc hs M D bl' g E F ph := by
  have hs : SameEntry (onceCall V rt S σ H program m) m.dmem := ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  refine ⟨h.pooled hm, hs.planDone (rt' := plainRt rt (V.pooled hV W).Sh) (fun q hq ho ↦ ?_) hP fun σ' hr ↦ ?_, hs.planParts (rt' := plainRt rt (V.pooled hV W).Sh) hx⟩
  · have hq : InRange (rspOf m) 8 q := hq
    have hsc : scratchRet m (S + frameSize) q := by
      obtain ⟨s1, s2, -⟩ := h.rt.1
      unfold scratchRet InRange at *
      unfold frameSize at *
      bv_omega
    exact ho.elim (h.rt.2.2.2.1 q hsc) fun hx ↦ (h.shared.2 q (hx.resolve_right id)).1 hsc
  · obtain ⟨⟨r, H', e, rfl, h1, h2, ⟨h3, h4⟩, h5⟩, h6⟩ := hr
    exact ⟨⟨r, H', e, rfl, h1, h2, ⟨⟨h3, hst.step fun q hq ↦ (h5 q (.inr (.inl (.inl (hV h3 q hq))))).symm⟩, h4⟩, h5⟩, h6⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.pool_restart
