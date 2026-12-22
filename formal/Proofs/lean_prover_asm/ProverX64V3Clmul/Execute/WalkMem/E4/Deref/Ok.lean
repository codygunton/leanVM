module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.OpOk
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Ok
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Step
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Ok
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): `OpOk 3` from the callees' contracts

`opOk3`: `opOk_deref` on the three segments, `prefixOk`, `Modes.modesOk` and `Tail.tailOk`, from
the contracts of the callees the handler calls and `Pc`/`Fp`'s `PowOk`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewSpec)
open ProverAsm.Statement.RawVec (GrowOneSpecFor)
open ProverAsm.Runtime.X64.GrowOneDrowVec (drowVecGrowOneSym)

public section

variable [Host]

/-- **`Deref`'s handler meets `OpOk 3`**, from its callees' contracts and `PowOk`. -/
theorem opOk3 {K : MemWalkKit} {rt : Runtime} {S : Nat} (hS : ExecErrorNewSpec rt S)
    (hg : MemGrowSpec rt S) (hgo : ReadsGrowOneSpec rt S) (hlm : MemLogMissSpec rt S)
    (hlink : MemLinkSpec rt S) (hspread : MemSpreadSpec rt S) (hconf : MemConflictSpec rt S)
    (hext : MemExtendSpec rt S) (hmal : MallocSpec rt S)
    (hgoD : GrowOneSpecFor drowVecGrowOneSym 24 8 rt S)
    (hpow : ∀ c : Ctx, c.K = K → c.rt = rt → c.S = S → Modes.PowOk c) : OpOk K rt S 3 :=
  opOk_deref (prefixOk hS hg hgo hlm)
    (Modes.modesOk hlink hg hspread hconf hext babyBlocksPos hpow) (Tail.tailOk hg hmal hgoD)

end

#guard_axioms opOk3

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
