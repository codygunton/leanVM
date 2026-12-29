module

public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.OpOk
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Ok
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Step
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Ok
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): `OpOk 3` from the callees' contracts

`opOk3`: `opOk_deref` on the three segments, `prefixOk`, `Modes.modesOk` and `Tail.tailOk`, from
the contracts of the callees the handler calls.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverAsm.Runtime.X64.GrowOneCopies (drowVecGrowOneSym)

public section

variable [Host]

/-- **`Deref`'s handler meets `OpOk 3`**, from its callees' contracts. -/
theorem opOk3 {K : MemWalkKit} {rt : Runtime} {S : Nat} (hS : ExecErrorNewAllocSpec rt S)
    (hg : MemGrowSpec rt S) (hgo : ReadsGrowOneSpec rt S) (hlm : MemLogMissSpec rt S)
    (hlink : MemLinkSpec rt S) (hspread : MemSpreadSpec rt S) (hconf : MemConflictSpec rt S)
    (hext : MemExtendSpec rt S) (hnote : MemNoteSpec rt S) (hmal : MallocSpec rt S)
    (hgoD : GrowOneAbortFor drowVecGrowOneSym 24 8 rt S) : OpOk K rt S 3 :=
  opOk_deref (prefixOk hS hg hgo hlm) (Modes.modesOk hlink hg hspread hconf hext hnote)
    (Tail.tailOk hg hmal hgoD)

end

#guard_axioms opOk3

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
