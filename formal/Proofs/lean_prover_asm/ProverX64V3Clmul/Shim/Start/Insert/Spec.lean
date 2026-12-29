module

public import ProverX64V3Clmul.Shim.Start.Insert.Entry
public import ProverX64V3Clmul.Shim.Start.Insert.Step116
public import ProverX64V3Clmul.Shim.Start.Insert.Step163

import ProverAsm.Heavy

/-!
# The hint map's `insert` meets its contract

`hintsInsert_spec`: placed anywhere, with a stack of at least the frame's 88 bytes,
`HashMap<u32, Vec<RHint>, RandomState>::insert` meets `StartK.HintsInsertSpec` at `sipU32`. The proof
walks the table of cuts (`node`, `fact`) by `Cfg.spec2`, each step lowering the measure `μ`: the
groups left to probe, then the probe's cut and the matching bytes left, then the slot's cuts in
order.

The panics are dead (decision 14 (c)). `reserve_rehash` (188) runs only when `growth_left` is
zero, but the precondition has room to grow into (`1 ≤ growth`, `step0`). The key found (139)
needs a full bucket holding the key, which the map does not hold (`Rep.full`, `step102`). The
landing pad (204, `drop_glue` then `_Unwind_Resume`) is reached only by unwinding out of the
`reserve_rehash` call, which never runs: no walk reaches it.
-/

namespace ProverX64V3Clmul.Shim.Start.Insert

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.SipHash (sipU32)
open ProverX64V3Clmul.Isa.IsaRHintInsert (code)

public section

variable [Host] {k : Nat}

/-- **Every cut's step.** -/
theorem step (hp : Placed code k) {c : Ctx} (he : Facts c) (j : Nat) (g : Nat → BitVec 64)
    (st : MachineState) (hA : At2 k c.m0 frameSize (Out c) (Hp c) (node j) (fact c j) g st) :
    Goal k c j g st :=
  match j, hA with
  | 0, hA => step0 hp he hA
  | 1, hA => step95 hp he hA
  | 2, hA => step102 hp he hA
  | 3, hA => step116 hp he hA
  | 4, hA => step149 hp he hA
  | 5, hA => step198 hp he hA
  | 6, hA => step202 hp he hA
  | 7, hA => step153 hp he hA
  | _ + 8, hA => step163 hp he hA

/-- **The hint map's `insert` meets its contract** at `sipU32`, on a stack of at least its frame. -/
theorem hintsInsert_spec (hp : Placed code k) {rt : Runtime} {S : Nat} (hS : frameSize ≤ S) :
    StartK.HintsInsertSpec sipU32 rt S := by
  intro σ k0 k1 ctrl t mp v m0 hpre
  let c : Ctx := ⟨rt, S, σ, k0, k1, ctrl, t, mp, v, m0⟩
  have he : Facts c := Facts.of hpre hS
  rw [hp.label (j := 0) (by rfl), Nat.add_zero]
  exact Cfg.spec2 node (fun _ ↦ Hp c) (fact c) (μ c) (step hp he) (j := 0) (entry_at he)

end

#guard_axioms hintsInsert_spec

end ProverX64V3Clmul.Shim.Start.Insert
