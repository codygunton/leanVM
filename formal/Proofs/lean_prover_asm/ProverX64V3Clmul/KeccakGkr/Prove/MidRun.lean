module

public import ProverX64V3Clmul.KeccakGkr.Prove.MidState
public import ProverX64V3Clmul.KeccakGkr.Prove.TailLoopRun
public import ProverAsm.Heavy

/-!
# `Witness::prove` from `1658` to the return (x86-64)

`mid_1658`: from the cut before the segment's `eq_table` (`At1658`) to the layer loop's head
(`c1992`, `LoopH`, step `0`) or a stop, through the steps of `MidState`: `eq_table(&segment)`
(`EqStepStmt`), the first claim's value and `eq`'s drop (`S2Stmt`), the claim's clone (`S3Stmt`)
and `Scratch::new` (`S4Stmt`). `mid_to_return`: then the tail (`tail_1992`) to the return.

The steps are hypotheses here so that each lands in its own module; the composition of the whole
function instantiates them.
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
    (heq : Mle.EqTab.EqTableSpec c.rt c.Sc c.X) (hfree : FreeSpec c.rt c.S)
    (hmal : MallocSpec c.rt c.S) (hmc : MemcpySpec c.S) (hra : RustAllocSpec c.rt c.S)
    (hraz : RustAllocZeroedSpec c.rt c.S)
    (hEq : EqStepStmt) (hval : ValStmt) (hal : AllocStmt) (hnull : AllocNullStmt)
    (hs2 : S2Stmt) (hs3 : S3Stmt) (hs4 : S4Stmt)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At1658 k c pl g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (OutT c) NoH c1992 (LoopH c pl) g' st') st :=
  (hEq hp he heq hA).bind fun _ h ↦ h.elim (fun h ↦ .done _ (.inl h)) fun ⟨_, h⟩ ↦
    (hs2 hp he hfree hval h).bind fun _ h ↦ h.elim (fun h ↦ .done _ (.inl h)) fun ⟨_, h⟩ ↦
      (hs3 hp he hmal hmc hal hnull h).bind fun _ h ↦ h.elim (fun h ↦ .done _ (.inl h))
        fun ⟨_, h⟩ ↦ hs4 hp he hra hraz hal hnull h

/-- **From `1658` to the return**: `mid_1658`, then the layer loop, `open`, the drops and the
return (`tail_1992`). -/
theorem mid_to_return (hp : Placed WitnessProve.code k) (he : Entry c)
    (heq : Mle.EqTab.EqTableSpec c.rt c.Sc c.X) (hfree : FreeSpec c.rt c.S)
    (hmal : MallocSpec c.rt c.S) (hmc : MemcpySpec c.S) (hra : RustAllocSpec c.rt c.S)
    (hraz : RustAllocZeroedSpec c.rt c.S) (hpl : ProveLayerSpec c.rt c.S c.X pl)
    (hopen : OpenKSpec c.rt (c.S - 32) c.X) (hspan : SpanDropSpec c.rt c.S)
    (hEq : EqStepStmt) (hval : ValStmt) (hal : AllocStmt) (hnull : AllocNullStmt)
    (hs2 : S2Stmt) (hs3 : S3Stmt) (hs4 : S4Stmt)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At1658 k c pl g st) :
    Eventually (step1 Host.exe) (fun st' ↦ Done c pl st' ∨ AtStop st') st :=
  (mid_1658 hp he heq hfree hmal hmc hra hraz hEq hval hal hnull hs2 hs3 hs4 hA).bind fun _ h ↦
    h.elim (fun h ↦ .done _ (.inr h)) fun ⟨_, h⟩ ↦ tail_1992 hp he hpl hfree hmc hopen hspan h

end

#guard_axioms mid_to_return

end ProverX64V3Clmul.KeccakGkr.Prove
