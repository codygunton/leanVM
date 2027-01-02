module

public import ProverX64V3Clmul.KeccakGkr.Prove.MidB.EqStep
public import ProverX64V3Clmul.KeccakGkr.Prove.MidB.Val
public import ProverX64V3Clmul.KeccakGkr.Prove.MidB.S2
public import ProverX64V3Clmul.KeccakGkr.Prove.MidB.S3
public import ProverX64V3Clmul.KeccakGkr.Prove.MidB.S4
public import ProverX64V3Clmul.KeccakGkr.Prove.TailLoopRun
public import ProverAsm.Heavy

/-!
# `Witness::prove` from `1658` to the return (x86-64)

`mid_1658`: from the cut before the segment's `eq_table` (`At1658`) to the layer loop's head
(`c1992`, `LoopH`, step `0`) or a stop, through the steps of `MidState`: `eq_table(&segment)`
(`eq_step`), the first claim's value and `eq`'s drop (`s2_step`, with `val_ok`), the claim's
clone (`s3_step`) and `Scratch::new` (`s4_step`), the allocations' runs by `alloc_run` and
`alloc_null`. `mid_to_return`: then the tail (`tail_1992`) to the return.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile

public section

variable [Host] {k : Nat} {c : Call}
  {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
    LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}

/-- **From `1658` to the layer loop's head**, step `0`, or a stop. -/
theorem mid_1658 (hp : Placed WitnessProve.code k) (he : Entry c)
    (heq : Mle.EqTab.EqTableIn ProverX64V3Clmul.Runtime.AllocAbort c.rt c.Sc c.X) (hfree : FreeSpec c.rt c.S)
    (hmal : MallocSpec c.rt c.S) (hmc : MemcpySpec c.rt c.S) (hra : RustAllocSpec c.rt c.S)
    (hraz : RustAllocZeroedSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At1658 k c pl g st) :
    Eventually (step1 Host.exe) (fun st' ↦ Refused k st st' ∨
      ∃ g', At2 k c.m0 2008 (OutT c) NoH c1992 (LoopH c pl) g' st' (rtRel (RelC c))) st :=
  andThen (eq_step hp he heq hA) fun _ ⟨_, h⟩ ↦ thenRun (s2_step hp he hfree val_ok h) fun _ ⟨_, h⟩ ↦
    andThen (s3_step hp he hmal hmc alloc_run alloc_null h) fun _ ⟨_, h⟩ ↦ s4_step hp he hra hraz alloc_run alloc_null h

/-- **From `1658` to the return**: `mid_1658`, then the layer loop, `open`, the drops and the
return (`tail_1992`). -/
theorem mid_to_return (hp : Placed WitnessProve.code k) (he : Entry c) (hI : EntryImage c)
    (heq : Mle.EqTab.EqTableIn ProverX64V3Clmul.Runtime.AllocAbort c.rt c.Sc c.X) (hfree : FreeSpec c.rt c.S)
    (hmal : MallocSpec c.rt c.S) (hmc : MemcpySpec c.rt c.S) (hra : RustAllocSpec c.rt c.S)
    (hraz : RustAllocZeroedSpec c.rt c.S) (hpl : LayerAt c pl)
    (hopen : OpenAt c pl) (hspan : SpanDropSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At1658 k c pl g st) :
    Eventually (step1 Host.exe) (fun st' ↦ Refused k st st' ∨ Done c pl st') st :=
  andThen (mid_1658 hp he heq hfree hmal hmc hra hraz hA) fun _ ⟨_, h⟩ ↦ tail_1992 hp he hI hpl hfree hmc hopen hspan h

end

#guard_axioms mid_to_return

end ProverX64V3Clmul.KeccakGkr.Prove
