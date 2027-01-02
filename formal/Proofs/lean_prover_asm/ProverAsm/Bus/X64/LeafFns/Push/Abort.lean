module

public import ProverAsm.Bus.X64.LeafFns.Push.Main
public import ProverAsm.Bus.X64.LeafFns.AddSpec
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafSourceGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafSourceGrowOne
public import ProverX64V3Clmul.Execute.ExecOnce.LoopGrow
public meta import ProverAsm.Runtime.X64.GrowOne
import ProverAsm.Heavy

/-!
# `leaf::push_terms` ends at its return or at a refused allocation

- `termGrowTo`: `grow_one` for the terms, whose only stop is a refused allocation;
- `push_abort`: `PushTermsAbort` from the code of the four functions and the contracts of `malloc` and `realloc`.
-/

namespace ProverAsm.Bus.X64.LeafFns.Push

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.RawVec ProverAsm.Runtime.X64.FinishGrow ProverAsm.Runtime.X64.GrowOne
open ProverAsm.Bus.X64.LeafFns.Add (GrowTo AddTo addTo termGrowSym)
open ProverX64V3Clmul.Bus
open ProverX64V3Clmul.Runtime (AllocAbort)

set_option Elab.async false

sym_walk termWE := run LeafSourceGrowOne.code (jumpTable LeafSourceGrowOne.code) [] (X64.GrowOne.entry 16).i (X64.GrowOne.entry 16).S
sym_walk termWP := run LeafSourceGrowOne.code (jumpTable LeafSourceGrowOne.code) [] (X64.GrowOne.post 16).i (X64.GrowOne.post 16).S

public section

variable [Host] {rt : Runtime} {Sr S k ka kg kf : Nat}

/-- **`grow_one` for the terms**: its only stop is a refused allocation. -/
theorem termGrowTo (hp : Placed LeafSourceGrowOne.code kg) (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) (hmal : MallocSpec rt Sr)
    (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) : GrowTo AllocAbort rt S := fun σ h hfit m hm ↦
  ProverX64V3Clmul.Execute.ExecOnce.grow_one_alloc (sym := termGrowSym) hp rfl (termWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 48) 16])) (termWP.trans rfl)
    (ProverAsm.Runtime.X64.FinishGrow.fg_spec hpf hmal hre (S := Sr + 80) (Nat.le_refl _)) hS (by decide) (by decide) rfl σ h m
    ⟨hm, by rw [Nat.mul_comm]; exact hfit⟩

/-- **`PushTermsAbort` from the code.** -/
theorem push_abort (hp : Placed LeafPushTerms.code k) (hpa : Placed LeafAddTerm.code ka) (hpg : Placed LeafSourceGrowOne.code kg)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 272 ≤ S) : PushTermsAbort rt S :=
  fun _ _ _ _ _ _ _ _ _ ↦ push_to hp (addTo (Sc := Sr + 128) (S := Sr + 160) hpa (by omega) (termGrowTo hpg hpf hmal hre (Nat.le_refl _))) (by omega)

end

#guard_axioms push_abort

end ProverAsm.Bus.X64.LeafFns.Push
