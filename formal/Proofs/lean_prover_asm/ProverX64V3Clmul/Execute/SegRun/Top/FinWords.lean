module

public import ProverX64V3Clmul.Execute.SegRun.Top.FinVals
public import ProverX64V3Clmul.Pool.FinishCall.TraceForm
public import ProverX64V3Clmul.Pool.FinishCall.Unhole
import ProverAsm.Heavy

/-!
# The facts at `finish`'s end (x86-64)

`FinishWords`: at 4690, for `finish`'s values read from the memory at its entry (`finG`): the fixups' end (`FixOut`), the counts' end (`CntOut`), the call of `RowSet::append` (`Here`), what it and the drops
left (`Left`), the program's rows with the six appended parts, and the lanes. These are the words of `P08AppendCountFixup`. `AtFin.finish_drops_words` (`FinDone.lean`) gives them.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Trace (RowSet)
open ProverX64V3Clmul.Pool.FinishCall

/-- **At `finish`'s end** `st'` (4690), for its values `F` read from the memory `d` at its entry. -/
@[expose] public def FinishWords [Host] (c : Ctx) (P : PoolPlace) (σ : RtState) (l0 : Nat → BitVec 64 × Nat) (obl : Nat → List Region) (fx : Nat → List (BitVec 64 × Nat)) (z : StackParts) (d : DataMem)
    (st' : MachineState) : Prop :=
  let F : FinG := finG c P σ l0 d obl fx z
  F.RowSetForm F.d ∧
        ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem)
          (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (b : BitVec 64)
          (σ' : RtState) (pp : BitVec 64) (m : MachineData) (σE : RtState) (l : Nat → BitVec 64 × Nat),
          F.FixOut c.rt σ1 l1 m1 ∧ F.CntOut c.rt σ1 l1 m1 σ2 l2 m2 b ∧ AtR c.k 4690 F.R st' ∧
          F.Left c.rt l2 m2 σ' pp m (F.dropped obl pp b F.L) F.cntW σE l st'.data.dmem ∧
          (∀ r : RowSet, r.WF → RowSetIn F.d F.rows r.toTables →
            RowSetIn st'.data.dmem F.rows (r.append (F.readParts m2)).toTables) ∧
          ∃ (d1 dS : DataMem) (hh : VecHdr), F.Here c.rt σ2 l2 m2 d1 dS σ' hh pp m ∧
            (∀ b0 ∈ hh.block 200, b0 ∈ σE.live) ∧ BytesAt st'.data.dmem hh.ptr ((F.C σ2 m2).at d1).BE

end ProverX64V3Clmul.Execute.SegRun.Top
