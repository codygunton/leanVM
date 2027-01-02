module

public import ProverAsm.Bus.X64.Fams.Msg.Loops
public import ProverAsm.Bus.X64.Fams.Msg.Ret
public import ProverAsm.Heavy
public import ProverAsm.Bus.X64.Products.SpecsW

/-!
# `fold_and_message_scalar`'s task meets its contract

`fams_spec`: from the entry to the final store (`to_store`: the first search, the fold, the message
part's loops), then the published rows' copy and the return (`f1243_ret`); no run panics. The message
the code stores, `rmsWindow` over the stage's pairs' scalars (`famsV`), is `foldAndMessageTask`'s
(`famsMsg`).
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0 (code)

set_option Elab.async false

public section
variable [Host] {rt : Runtime} {S Sm k : Nat}

/-- **`fold_and_message_scalar`'s task meets `FamsSpec`**, with `memcpy`'s contract for `Sm` bytes of
stack and `Sm + 3840` bytes for the task, under every run that bounds its writes. -/
theorem fams_specW {C : WConf} (hp : Placed code k) (hcpy : MemcpyW C rt Sm) (hSm : Sm + 3840 ≤ S) : FamsSpecW C rt S := by
  intro pairs rows identity values r identityPairs eq dst index inputs m0 ⟨hpre, hW⟩
  have : WIn C (TaskW S (outs pairs rows identity values r identityPairs eq dst index m0) m0) := ⟨hW⟩
  have hS : 3840 ≤ S := by omega
  have hl : Kraken.label! famsLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine (to_store hp hpre hS).bindR fun _ ⟨g, hA⟩ => ?_
  rw [famsMsg hpre.2.2.2.2.1 hpre.2.2.2.2.2.1] at hA
  exact f1243_ret hp hpre hS hcpy hSm hA

/-- The sequential contract. -/
theorem fams_spec (hp : Placed code k) (hcpy : MemcpySpec rt Sm) (hSm : Sm + 3840 ≤ S) : FamsSpec rt S :=
  fun pairs rows identity values r identityPairs eq dst index inputs =>
    (fams_specW hp hcpy.toW hSm pairs rows identity values r identityPairs eq dst index inputs).spec

end

#guard_axioms fams_spec

end ProverAsm.Bus.X64.Fams
