module

public import ProverX64V3Clmul.Execute.SegRun.Outs.Steps

/-!
# The outputs' drop on x86-64 meets its contract

`outs_drop_spec`: placed anywhere, with `drop_glue::<Out>` meeting `OutDropSpec` and the runtime's
`free` meeting its contract, `drop_glue::<Vec<Option<Out>>>` returns as `OutsDropPost` says or stops
(`OutsDropSpec`). The proof walks the table of cuts (`node`, `fact`, `heap`) by `Cfg.spec2`, each
step lowering the measure `μ`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Outs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.ExecuteRunVec (code)

public section

variable [Host] {k : Nat}

/-- **Every cut's step.** -/
theorem step (hp : Placed code k) {T : Type} {c : Call T} (he : c.Entry)
    (hdrop : OutDropSpec c.K c.rt c.S) (hfree : FreeSpec c.rt (c.S + outsFrame)) (j : Nat)
    (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k c.m0 frameSize c.Out (heap j) (node j) (fact c j) g st) : Goal k c j g st :=
  match j, hA with
  | 0, hA => entry_step hp he hfree hA
  | 1, hA => loop_step hp he hfree hdrop hA
  | _ + 2, hA => after_step hp he hfree hA

/-- **The outputs' drop meets its contract**, `drop_glue::<Out>` and the runtime's `free` meeting
theirs. -/
theorem outs_drop_spec (hp : Placed code k) {T : Type} {K : WalkKit T} {rt : Runtime} {S : Nat}
    (hdrop : OutDropSpec K rt S) (hfree : FreeSpec rt (S + outsFrame)) : OutsDropSpec K rt S := by
  intro σ os h bl m0 hpre
  let c : Call T := ⟨K, rt, S, σ, os, h, bl, m0⟩
  have he : c.Entry := hpre
  rw [hp.label (j := 0) (by rfl), Nat.add_zero]
  exact Cfg.spec2 node heap (fact c) μ (step hp he hdrop hfree) (j := 0) (entry_at he)

end

end ProverX64V3Clmul.Execute.SegRun.Outs
