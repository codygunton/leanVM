module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rt
public import ProverX64V3Clmul.Shim.C12.GotAllocStatement
public import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew
public import ProverAsm.Runtime.X64.CallRule

/-!
# C12.02: a call of `malloc` through its GOT slot

`mallocGotReturn rt S k σ m`, at one call in `isa::Program::new`. `S` is free in the theorem: the row takes 2048. `σ` is the state that `Stop.σ` makes of the record; `rt` is free, and its
invariant is not checked: `rtPre_of` gives `RtPre` from the check and that invariant.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def mallocRow : Row :=
  gotRow "C12.02:malloc" "Deployment.C12.Target.mallocGotReturn_holds" "malloc" "_RNvMs0_NtCsd8h9mZOP97a_3isa7programNtB5_7Program3new" ProverX64V3Clmul.Isa.ProgramNew.code 909
      "MallocSpec" fun e ↦ [
    { name := "c2:RtPre.StackOk & c2:RtPre.LiveApart & c2:RtPre.forall & c2:RtPre.GotSlots & c2:RtPre.GotOffStack", stops := [e], check := fun c ↦ c.at e fun a ↦ c.onHost fun h ↦ letI : Host := h
        (verdictOf (rtPreB c.rcd a 2048) (argsText a), s!"S = 2048; {a.σText c.rcd}") },
    .notChecked "c2:RtPre.Inv" "the runtime's invariant is a free predicate",
    atStop e "c2:lt" (fun a ↦ decide (0 < (a.reg .rdi).toNat)) argsText,
    atStop e "c2:CallRule" callRuleB argsText]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
