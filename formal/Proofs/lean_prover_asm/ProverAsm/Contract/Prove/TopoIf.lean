module

public import ProverAsm.Contract.Prove.ExecuteOnceShared
public import ProverAsm.Contract.Prove.PublishShared
import ProverAsm.Heavy

/-!
# The shared memory of `cpu::prove`'s calls, with or without the fact that `TOPOLOGY` is set

`ExecVocab.topoIf V b` is `V` for `b = false`, and `V` with `TOPOLOGY` detected (`ExecVocab.topoed`) for `b = true`. A walk that is proved for each `b` gives two contracts from one text: the one for each entry, and
the one for an entry where `TOPOLOGY` is set, which then holds at each return too.

- `ExecVocab.topoIf_at`, `topoIf_entry`, `topoIf_base`, `topoIf_set`: the state of one from that of the other;
- `ExecuteOncePre.base`, `SharedReturn.base`: `execute_once`'s precondition and `execute_with`'s return without the fact.

**Not said**: that some caller has set `TOPOLOGY`. `b = true` comes with a premise on the state at the entry; no caller is shown to meet it.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.End (HeapBlock ProgramRepr)

@[expose] public section

/-- **The shared memory of `V`, for `b = true` with `TOPOLOGY` detected.** -/
def ExecVocab.topoIf [Kraken.Labels] (V : ExecVocab) : Bool → ExecVocab
  | true => V.topoed
  | false => V

end

public section

variable [Kraken.Labels] {V : ExecVocab} {b : Bool} {σ : RtState} {d : DataMem} {H : BitVec 64 → Prop} {T : Nat}

/-- With `TOPOLOGY` detected, the state of `V` is enough. -/
theorem ExecVocab.topoIf_at (h : V.Sh.At σ d H) (hT : TopologyAt T d) : (V.topoIf b).Sh.At σ d H := by
  cases b with
  | false => exact h
  | true => exact ⟨h, T, hT⟩

/-- At an entry with `TOPOLOGY` detected if `b = true`. -/
theorem ExecVocab.topoIf_entry (h : V.Sh.At σ d H) (hT : b = true → ∃ T, TopologyAt T d) : (V.topoIf b).Sh.At σ d H := by
  cases b with
  | false => exact h
  | true => exact ⟨h, hT rfl⟩

/-- The state of `V`. -/
theorem ExecVocab.topoIf_base (h : (V.topoIf b).Sh.At σ d H) : V.Sh.At σ d H := by
  cases b with
  | false => exact h
  | true => exact h.1

/-- **For `b = true`, `TOPOLOGY` is detected.** -/
theorem ExecVocab.topoIf_set (h : (V.topoIf b).Sh.At σ d H) (hb : b = true) : ∃ T, TopologyAt T d := by
  subst hb
  exact h.2

/-- **`execute_once`'s precondition without the fact.** -/
theorem ExecuteOncePre.base {Z : BitVec 64 → Prop} {σ0 : RtState} {m0 m : MachineData} {PR : ProgramRepr} {rt : Runtime} {S : Nat} {x : ProverAsm.Statement.Input}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool} (h : ExecuteOncePre (V.topoIf b) Z σ0 m0 PR rt S σ H x program bl seg m) :
    ExecuteOncePre V Z σ0 m0 PR rt S σ H x program bl seg m :=
  { h with shared := ⟨ExecVocab.topoIf_base h.shared.1, h.shared.2⟩ }

/-- **A return of `execute_with` without the fact.** -/
theorem SharedReturn.base {Trace Block : Type} {XR : ExecRepr Trace Block} {rt : Runtime} {S : Nat} {Z : BitVec 64 → Prop} {σ0 σ σ' : RtState} {m0 m m' : MachineData}
    {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes Trace Block)} {ks : ProverAsm.Model.Orch.Blocks} {bl ebl kbl : List HeapBlock} {H H' : BitVec 64 → Prop}
    (h : SharedReturn (V.topoIf b) XR rt S Z σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) : SharedReturn V XR rt S Z σ0 m0 e ks bl σ H σ' H' m m' ebl kbl := by
  cases b with
  | false => exact h
  | true =>
    have s := h.step
    exact ⟨h.pre, ⟨h.shared.1.1, h.shared.2⟩, h.objs, h.live, h.run, ⟨s.post, s.own, s.live, s.keeps, s.df, s.hole, s.state.1, s.grow, s.next, s.nextFrees⟩, h.vec, h.out, h.tag, h.exec, h.topo⟩

end

end ProverAsm.Contract.Prove.EntryImage

#guard_axioms ProverAsm.Contract.Prove.EntryImage.ExecuteOncePre.base
