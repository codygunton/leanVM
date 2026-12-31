module

public import ProverX64V3Clmul.Execute.ExecOnce.RunIn
public import ProverX64V3Clmul.Execute.ExecOnce.FaultFull
public import ProverX64V3Clmul.Execute.SegRun.Top.PassesCut
import ProverAsm.Heavy

/-!
# `cpu::prove`'s calls of `execute_once`, cut at directive 23 (x86-64)

`RunCallsIn` and `FaultCallsIn` end at a state with `A`, which is directive 23 of `cpu::prove`. **`RunCallsIn.cut`**, **`FaultCallsIn.cut`**: with no stop in the chain that state is one state `p` of the list, and the chain holds up to `p` with `p` itself at its end (`CutAt`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.Execute (WalkState ExecError)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul.DispKit (namedLeg)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsFullOf CutAt CutAt.last CutAt.back sub_init)
open scoped List

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off S k ks ke : Nat} {Block : Type} {A : MachineState → Prop} {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {σ0 : RtState} {m0 m : MachineData}
  {L D : List MachineState} {r : MachineState}

section
variable {H0 : BitVec 64 → Prop} {y : WalkState GPow} {es : List Emit}

theorem RunSecondIn.cut [ProverAsm.Model.End.Repr.CallShape] (h : RunSecondIn namedLeg (fun _ ↦ False) A Block b tb off S k ke H0 x program y es bl0 σ0 m0 m r L D) :
    CutAt A L D fun L' q ↦ RunSecondIn namedLeg (fun _ ↦ False) (fun p ↦ p = q) Block b tb off S k ke H0 x program y es bl0 σ0 m0 m r L' D := by
  obtain ⟨m2, σ1, H1, -, h2, h3, w, -, h | ⟨w1, K, σ, bl, t, w2, w3, e, -, h | ⟨e1, r2, -, hb, p, hp, ha⟩⟩⟩ := h
  · exact h.elim
  · exact h.elim
  · exact (CutAt.last hp ha).back (sub_init (sub_init (sub_init (sub_init (sub_init (.refl _)))))) fun _ _ g j ↦
      ⟨m2, σ1, H1, sub_init (sub_init (sub_init (sub_init g))), h2, h3, w, sub_init (sub_init (sub_init g)), .inr ⟨w1, K, σ, bl, t, w2, w3, e, sub_init (sub_init g), .inr ⟨e1, r2, sub_init g, hb, p, g, j⟩⟩⟩

theorem RunReturnedIn.cut [ProverAsm.Model.End.Repr.CallShape] (h : RunReturnedIn namedLeg (fun _ ↦ False) A Block b tb off S k ke H0 x program y es bl0 σ0 m0 m L D) :
    CutAt A L D fun L' q ↦ RunReturnedIn namedLeg (fun _ ↦ False) (fun p ↦ p = q) Block b tb off S k ke H0 x program y es bl0 σ0 m0 m L' D := by
  obtain ⟨r, -, h | ⟨a, ⟨b1, p, hp, ha⟩ | ⟨b1, h⟩⟩⟩ := h
  · exact h.elim
  · exact (CutAt.last hp ha).back (sub_init (sub_init (.refl _))) fun _ _ g j ↦ ⟨r, sub_init g, .inr ⟨a, .inl ⟨b1, p, g, j⟩⟩⟩
  · exact h.cut.back (sub_init (.refl _)) fun _ _ g j ↦ ⟨r, g, .inr ⟨a, .inr ⟨b1, j⟩⟩⟩

/-- **All calls of a run that halts, with no stop, cut at 23.** -/
theorem RunCallsIn.cut [ProverAsm.Model.End.Repr.CallShape] (h : RunCallsIn namedLeg (fun _ ↦ False) A Block b tb off S k ks ke H0 x program y es bl0 σ0 m0 L D) :
    CutAt A L D fun L' q ↦ RunCallsIn namedLeg (fun _ ↦ False) (fun p ↦ p = q) Block b tb off S k ks ke H0 x program y es bl0 σ0 m0 L' D := by
  obtain ⟨m, -, h2, q, -, h | ⟨c, h4, h5, h⟩⟩ := h
  · exact h.elim
  · exact (h.cut fun _ g ↦ g.cut).back (sub_init (sub_init (.refl _))) fun _ _ g j ↦ ⟨m, sub_init g, h2, q, g, .inr ⟨c, h4, h5, j⟩⟩

end

section
variable {Hm : DataMem → BitVec 64 → Prop} {e : ExecError}

theorem FaultSecondOf.cut [ProverAsm.Model.End.Repr.CallShape] (h : FaultSecondOf (fun _ ↦ False) A Block b tb off S k ke Hm x program e bl0 σ0 m0 m r L D) :
    CutAt A L D fun L' q ↦ FaultSecondOf (fun _ ↦ False) (fun p ↦ p = q) Block b tb off S k ke Hm x program e bl0 σ0 m0 m r L' D := by
  obtain ⟨m2, σ1, H1, -, h2, h3, w, -, h | ⟨w1, r2, -, h | ⟨hb, p, hp, ha⟩⟩⟩ := h
  · exact h.elim
  · exact h.elim
  · exact (CutAt.last hp ha).back (sub_init (sub_init (sub_init (sub_init (.refl _))))) fun _ _ g j ↦
      ⟨m2, σ1, H1, sub_init (sub_init (sub_init g)), h2, h3, w, sub_init (sub_init g), .inr ⟨w1, r2, sub_init g, .inr ⟨hb, p, g, j⟩⟩⟩

theorem FaultReturnedOf.cut [ProverAsm.Model.End.Repr.CallShape] (h : FaultReturnedOf (fun _ ↦ False) A Block b tb off S k ke Hm x program e bl0 σ0 m0 m L D) :
    CutAt A L D fun L' q ↦ FaultReturnedOf (fun _ ↦ False) (fun p ↦ p = q) Block b tb off S k ke Hm x program e bl0 σ0 m0 m L' D := by
  obtain ⟨r, -, h | ⟨a, ⟨b1, p, hp, ha⟩ | ⟨b1, h⟩⟩⟩ := h
  · exact h.elim
  · exact (CutAt.last hp ha).back (sub_init (sub_init (.refl _))) fun _ _ g j ↦ ⟨r, sub_init g, .inr ⟨a, .inl ⟨b1, p, g, j⟩⟩⟩
  · exact h.cut.back (sub_init (.refl _)) fun _ _ g j ↦ ⟨r, g, .inr ⟨a, .inr ⟨b1, j⟩⟩⟩

/-- **All calls of a run that fails, with no stop, cut at 23.** -/
theorem FaultCallsIn.cut [ProverAsm.Model.End.Repr.CallShape] (h : FaultCallsIn (fun End L c D ↦ HeadsFullOf namedLeg (fun _ ↦ False) off (End L) L c D) (fun _ ↦ False) A Block b tb off S k ks ke Hm x program e bl0 σ0 m0 L D) :
    CutAt A L D fun L' q ↦ FaultCallsIn (fun End L c D ↦ HeadsFullOf namedLeg (fun _ ↦ False) off (End L) L c D) (fun _ ↦ False) (fun p ↦ p = q) Block b tb off S k ks ke Hm x program e bl0 σ0 m0 L' D := by
  obtain ⟨m, -, h2, q, -, h | ⟨c, h4, h5, h⟩⟩ := h
  · exact h.elim
  · exact (h.cut fun _ g ↦ g.cut).back (sub_init (sub_init (.refl _))) fun _ _ g j ↦ ⟨m, sub_init g, h2, q, g, .inr ⟨c, h4, h5, j⟩⟩

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.RunCallsIn.cut
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.FaultCallsIn.cut
