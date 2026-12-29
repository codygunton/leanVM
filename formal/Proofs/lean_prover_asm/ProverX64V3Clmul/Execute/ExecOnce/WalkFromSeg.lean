module

public import ProverX64V3Clmul.Execute.ExecOnce.Contract
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s precondition from `segments::run`'s (x86-64)

`execute_once` calls `segments::run` (1229) or, with the flag `segments` clear, `walk::<Mem>` (1249) on the same
objects.
`SegRunPre.walkMem`: at one state, `SegRunPre` gives all of `WalkMemPre` but the stop's 24 bytes at R9. The two take the
same stack: `segRunFrame` is `2448` and `walkFrame`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.WalkMem
open ProverAsm.Model.Execute (Plan WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr)
open LeanVM.Semantics (LeanIsaProgram)

public section

/-- **`walk::<Mem>`'s precondition at a state with `segments::run`'s**, for the stop at R9. -/
theorem SegRunPre.walkMem [Host] {K : MemWalkKit} {Ev : DispatchEnv} {rt : Runtime} {S threads : Nat} {σ : RtState}
    {plan : Plan} {prog : LeanIsaProgram} {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {bl : List Region} {tb : Option GPowHdr} {m : MachineData} {stop : ProverAsm.Model.Execute.Stop}
    (h : SegRunPre K Ev rt S σ plan prog threads x es bl tb m) (hs : StopAtE m.dmem (reg m .r9) stop)
    (hso : Mapped m.dmem (reg m .r9) 24 ∧ NoWrap (reg m .r9) 24 ∧
      ∀ p, InRange (reg m .r9) 24 p → ¬ WalkW m bl p ∧ ¬ scratchRet m (S + segRunFrame) p) :
    WalkMemPre K rt (S + 2448) σ plan prog x es stop bl tb m := by
  have e : S + 2448 + walkFrame = S + segRunFrame := Nat.add_assoc _ _ _
  constructor <;> try rw [e]
  · exact h.rt
  · exact h.df
  · exact h.align
  · exact hs
  · exact h.shared
  · exact h.planWF
  · exact h.ins
  · exact h.readsOk
  · exact h.counts
  · exact h.empty
  · exact h.objs
  · exact h.live
  · exact h.disj
  · exact h.res
  · exact h.jt
  · exact h.wconsts
  · exact h.roTable
  · exact h.constsTable
  · exact h.ro
  · exact hso
  · exact h.objsMapped
  · exact h.countsLen
  · exact h.streamsLen
  · exact h.fpLt
  · exact h.pos
  · exact h.consts
  · exact h.cnts
  · exact h.table
  · exact fun p hp ↦
      let ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _⟩ := h.wOk p hp
      ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  · exact h.wGot
  · exact h.errConsts

end

#guard_axioms SegRunPre.walkMem

end ProverX64V3Clmul.Execute.ExecOnce
