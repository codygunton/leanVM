module

public import ProverX64V3Clmul.Trace.Append.Body.DrowWait
public import ProverAsm.Runtime.LibcWitness.DrainStep
import ProverAsm.Heavy

/-! # An experiment: all that a dispatch inlined beside other dispatches (`RowSet::append`'s `MUL` table) needs more beside an abstract `drain` -/

namespace ProverX64V3Clmul.Runtime.Witness.SiteEnds.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.DrainStep

public section

open Trace.Append.Body

theorem checks : endChecks stopEntries Execute.RowSetAppend.code mulDP.oWait 19 18 = true := by decide +kernel

theorem claims : (apart Execute.TraceRowsClosure0.code Execute.RowSetAppend.code && noLabels stopEntries Execute.TraceRowsClosure0.code) = true := by decide +kernel

variable [Host] {k : Nat} {p : BitVec 64} {m : MachineData}

theorem ends (hs : LabelsAlone stopEntries) (hp : Placed Execute.RowSetAppend.code k) (hdi : reg m .rdi = p) :
    SiteEnds stopEntries (Host.addrOf (k + (mulDP.oWait + 18))) (Quiet.Inv (xwaitCtx p m) (k + mulDP.oWait) mulDP.waitTable) (fun _ ↦ False) m :=
  site_ends (C := xwaitCtx p m) hs hp checks hdi mulDP_ok.waitCheck mulDP_ok.waitLast fun _ h ↦ h.elim

#guard_axioms ends

end

end ProverX64V3Clmul.Runtime.Witness.SiteEnds.Append
