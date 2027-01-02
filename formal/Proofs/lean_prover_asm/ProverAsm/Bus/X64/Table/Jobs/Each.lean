module

public import ProverAsm.Bus.X64.Table.Jobs.Evals
public import ProverAsm.Bus.X64.Table.Jobs.Expand
public import ProverAsm.Bus.X64.Table.Jobs.Fold
public import ProverAsm.Runtime.X64.CauseDispatch
import ProverAsm.Bus.X64.Table.Jobs.EvalsClaims
import ProverAsm.Bus.X64.Table.Jobs.ExpClaims
import ProverAsm.Bus.X64.Table.Jobs.FoldClaims

/-!
# The claims of the three jobs of `table_sumcheck::prove`, for each cause of a refused request

`fold_each`, `expand_each`, `evals_each`: the contracts `FoldClaims`, `ExpandClaims`, `EvalsClaims` as a dispatch takes them (`EachCause`), with the function's own stops.
-/

namespace ProverAsm.Bus.X64.Table

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Model.Table

public section

variable [H : Host]

theorem Entered.because {rt : Runtime} {k : Nat} {job : Job} {data : BitVec 64} {tasks frame S S' : Nat} (h : Entered rt k job data tasks frame S S') (short : Prop) :
    @Entered (Host.because short) rt k job data tasks frame S S' := by
  because_of h at short

theorem Places.because {T n : Nat} {J : BitVec 64 → Prop} {objs : List (BitVec 64 × Nat)} {V : Nat → BitVec 64 → Prop} {P : Claim → BitVec 64 → Prop} (h : Places T n J objs V P) (short : Prop) :
    @Places (Host.because short) T n J objs V P := by
  because_of h at short

/-- The exit of `expand`'s call is the allocator's failure. -/
theorem expandCalls_exits {k : Nat} : AllocExits (expandCalls k) := fun s hs _ he ↦ by
  rw [List.mem_singleton.mp hs] at he
  exact fun _ ↦ FailStop.alloc he

/-- So are those of the calls of `mle_eval` and `packed_eq`. -/
theorem evalsCalls_exits {km kp : Nat} : AllocExits (evalsCalls km kp) := fun s hs _ he ↦ by
  simp only [evalsCalls, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> exact fun _ ↦ FailStop.alloc he

/-- **`FoldClaims` for each cause**: the claims have no stop. -/
theorem fold_each {k : Nat} (hp : Placed ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1.code k) {y : FoldJob} {rt : Runtime} {S S' : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell : BitVec 64}
    {J : BitVec 64 → Prop} {e : DataMem} {stop : MachineState → Prop} (hE : Entered rt k job y.data (taskCount y.blocks foldBlocks) foldFrame S S') (hi : y.In e) (hpl : Places y.T job.tasks J y.objs y.slotV y.own) :
    EachCause (fun h s ↦ @ClaimRunSlots h rt S y.T tbs True job cell J y.K (fun _ ↦ InRegions y.objs) y.W y.Q (fun _ ↦ 1) s e) stop :=
  ⟨fun _ _ ↦ False, .none, fun short ↦ by
    have t := @fold_claims (Host.because short) k
    exact t hp y rt S S' tbs job cell J e _ (hE.because short) hi (hpl.because short)⟩

/-- **`ExpandClaims` for each cause**: a claim stops where the allocation of its scratch was refused. -/
theorem expand_each {k ke : Nat} (hp : Placed ProverX64V3Clmul.Bus.Closure6Closure0Closure1.code k) (hpe : Placed ProverX64V3Clmul.Bus.ExpandClosure2.code ke) {y : ExpandJob} {rt : Runtime} {S S' : Nat}
    {tbs : Nat → BitVec 64} {job : Job} {cell : BitVec 64} {J : BitVec 64 → Prop} {e : DataMem} (h40 : 40 ≤ S') (hE : Entered rt k job y.data (taskCount y.blocks taskBlocks) expandFrame S S') (hi : y.In e)
    (hpl : Places y.T job.tasks J y.objs y.slotV y.own) :
    EachCause (fun h s ↦ @ClaimRunSlots h rt S y.T tbs True job cell J y.K (fun _ ↦ InRegions y.objs) y.W y.Q (fun _ ↦ 2) s e) (ClaimNull (expandCalls k)) :=
  ⟨_, .null (calls := fun h ↦ @expandCalls h k) (fun h ↦ @expandCalls_exits h k) fun _ hs ↦ .cons ⟨rfl, fun _ h ↦ h, fun _ h ↦ ⟨h.1, h.2.1, hs h.2.2⟩⟩ .nil, fun short ↦ by
    have t := @expand_claims (Host.because short) k ke
    exact t hp hpe y rt S S' tbs job cell J e _ h40 (fun _ h ↦ h) (hE.because short) hi (hpl.because short)⟩

/-- **`EvalsClaims` for each cause**: a claim stops where an allocation of `mle_eval` or `packed_eq` was refused. -/
theorem evals_each {k km kp kl kf kd : Nat} (hp : Placed ProverX64V3Clmul.Bus.Closure0Closure0Closure02.code k) (hpe : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code km)
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp) (hpl : Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl) (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd) {y : EvalsJob} {rt : Runtime} {S S' T : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell : BitVec 64} {J : BitVec 64 → Prop} {e : DataMem}
    (hE : Entered rt k job y.data y.cols.length (evalsFrame + mleFrame) S S') (hi : y.In e) (hP : Places T job.tasks J y.objs (fun _ _ ↦ False) y.own) (hg : GotClear J) :
    EachCause (fun h s ↦ ∃ N, @ClaimRunSlots h rt S T tbs False job cell J Slots.none (fun _ ↦ InRegions y.objs) y.own y.Q N s e) (ClaimNull (evalsCalls km kp)) :=
  ⟨_, .null (calls := fun h ↦ @evalsCalls h km kp) (fun h ↦ @evalsCalls_exits h km kp)
      fun short hs ↦ .cons (LibSite.vecTo short hs) (.cons (LibSite.vecTo short hs) (.cons (LibSite.vecTo short hs) (.cons ⟨rfl, fun _ h ↦ h, fun _ h ↦ ⟨h.1, h.2.1, hs h.2.2⟩⟩ .nil))), fun short ↦ by
    have t := @evals_claims (Host.because short) k km kp kl kf kd
    exact t hp hpe hpp hpl hpf hpd y rt S S' T tbs job cell J e _ (fun _ h ↦ h) (hE.because short) hi (hP.because short) hg⟩

end

end ProverAsm.Bus.X64.Table

#guard_axioms ProverAsm.Bus.X64.Table.fold_each
#guard_axioms ProverAsm.Bus.X64.Table.expand_each
#guard_axioms ProverAsm.Bus.X64.Table.evals_each
