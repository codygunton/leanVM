module

public import ProverAsm.Bus.X64.Products.Chunks.FoldScalar.Spec
public import ProverAsm.Bus.X64.Products.Chunks.Runs
import ProverAsm.Heavy

/-!
# `fold_scalar`'s job, confined

`foldScalar_runIn`: the trampoline with its window placed meets `FoldScalarRunIn`, for the stacks of `foldScalarJob_spec`.
-/

namespace ProverAsm.Bus.X64.Products.FoldScalarTramp

open NativeRustcX64 LeanVM.Parameters ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Bus.GkrQuaternaryLayerStateClosure0
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Model.Gkr

public section

/-- **`fold_scalar`'s job, confined.** A call of `memcpy` is one step of a claim, so no contract of it is asked. -/
theorem foldScalar_runIn [Host] {k kw S S' : Nat} {rt : Runtime} {cell : BitVec 64} (hp : Placed code k)
    (hpw : Placed ProverX64V3Clmul.Bus.FoldScalarClosure2.code kw) (hb : rt.budget + 448 ≤ S') (hS : S' + 32 ≤ S) : FoldScalarRunIn rt S cell := by
  intro y vt a b p c e R fullRows identity values r inputs hch hnwb hw hl hd8 hsrt hR hvr hvs
  refine .of_claim (fits hw hl hsrt values r) fun Wr cl m hlt hle _ h ↦ ?_
  have hx : Hyp rt.loose S S' y a b p c e R fullRows identity values r inputs cl m :=
    { hS := hS, st := h.st, al := h.al, rdi := h.rdi, rsi := h.rsi, rdx := h.rdx, lt := hlt, le := hle, inv := h.inv, J := h.J, df := h.df
      chain := hch, hw := hw, R0 := hR, hl := hl, dst8 := hd8, sorted := hsrt, vrows := hvr, vsz := hvs, nwb := hnwb, ro := h.ro
      reads := h.reads, ap := h.ap, got := h.got, gotSep := h.gotSep, gotOff := fun q hq ↦ h.gotOff q (hq.imp_right fun h ↦ .inl (.inl h))
      data := fun _ _ hf ↦ absurd hf (Runtime.loose_fixes m.dmem) }
  rw [show Kraken.label! (trampoline 4) = Host.addrOf (k + b0Offset) from hp.label entry_at]
  exact claim_run (C := .claim rt Wr) hp (FoldWindow.foldWindowSpecW hpw (memcpyW_claim (Nat.le_refl _)) hb) hx

end

#guard_axioms foldScalar_runIn

end ProverAsm.Bus.X64.Products.FoldScalarTramp
