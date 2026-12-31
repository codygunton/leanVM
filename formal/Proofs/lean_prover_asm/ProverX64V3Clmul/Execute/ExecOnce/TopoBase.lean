module

public import ProverAsm.Contract.Prove.TopoIf
public import ProverX64V3Clmul.Shim.ExecuteWithSecond
import ProverAsm.Heavy

/-!
# Returns without the fact that `TOPOLOGY` is set (x86-64)

As `ExecuteOncePre.base` and `SharedReturn.base` (`Contract/Prove/TopoIf.lean`), for a return of `execute_once` (`OnceLeft.base`, `ExecuteOncePost.base`) and of `execute_with` (`ExecuteWithSharedPost.base`), also with an error: a return of the calls with `ExecVocab.topoIf V b` is one of the calls with `V`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverX64V3Clmul.Shim.ExecuteWith (OnceLeft)

public section

variable [Kraken.Labels] {V : ExecVocab} {b : Bool} {Trace Block : Type} {R : OnceRel Trace Block} {XR : ExecRepr Trace Block} {rt : Runtime} {S : Nat} {σ σ' : RtState} {H H' : BitVec 64 → Prop}
  {program : ProverAsm.Model.Shim.Program} {seg : Bool} {m m' : MachineData}

/-- **What a call of `execute_once` left, without the fact.** -/
theorem _root_.ProverX64V3Clmul.Shim.ExecuteWith.OnceLeft.base (h : OnceLeft (V.topoIf b) R XR rt S σ H program seg m m' σ' H') : OnceLeft V R XR rt S σ H program seg m m' σ' H' := by
  cases b with
  | false => exact h
  | true =>
    obtain ⟨s, h⟩ := h
    exact ⟨⟨s.post, s.own, s.live, s.keeps, s.df, s.hole, s.state.1, s.grow, s.next, s.nextFrees⟩, h⟩

/-- **A return of `execute_once` without the fact.** -/
theorem ExecuteOncePost.base (h : ExecuteOncePost (V.topoIf b) R XR rt S σ H program seg m m') : ExecuteOncePost V R XR rt S σ H program seg m m' := by
  obtain ⟨σ', H', h⟩ := h
  exact ⟨σ', H', ProverX64V3Clmul.Shim.ExecuteWith.OnceLeft.base (b := b) h⟩

/-- **A return of `execute_with`, with the run or an error, without the fact.** -/
theorem ExecuteWithSharedPost.base {C : ProverAsm.Model.Orch.Callees (EntryTypes Trace Block)} {x : ProverAsm.Statement.Input} (h : ExecuteWithSharedPost (V.topoIf b) C XR rt S σ H x program m m') :
    ExecuteWithSharedPost V C XR rt S σ H x program m m' := by
  cases b with
  | false => exact h
  | true =>
    obtain ⟨σ', H', s, h⟩ := h
    exact ⟨σ', H', ⟨s.post, s.own, s.live, s.keeps, s.df, s.hole, s.state.1, s.grow, s.next, s.nextFrees⟩, h⟩

end

end ProverAsm.Contract.Prove.EntryImage

#guard_axioms ProverAsm.Contract.Prove.EntryImage.ExecuteOncePost.base
#guard_axioms ProverAsm.Contract.Prove.EntryImage.ExecuteWithSharedPost.base
