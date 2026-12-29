module

public import ProverX64V3Clmul.DropGlue.ExecResult.Spec
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvErr
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MergePlacedDef

/-!
# The callees that give an error's block back, from the C library's contracts (x86-64)

`EvDrops.of_lib`: `free` and the drop glue of `Result<(), ExecError>` (`DropGlue.ExecResult.execResultDropH_spec`), at the
merge's `c.S + walkFrame` bytes of stack, from `free`'s contract at `S0 ≤ c.S` bytes and the placed drop glue.
`EvDrops.of_contracts`: the same from `RuntimeContracts`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Execute

public section

variable [Host] {c : Ctx} {S0 : Nat}

/-- **The callees that give an error's block back.** -/
theorem EvDrops.of_lib {k : Nat} (hp : Placed ProverX64V3Clmul.Execute.ExecuteExecErrorResult2.code k)
    (hdk : DfKept) (hc : LibSpecs c.rt S0) (hS : S0 ≤ c.S) : EvDrops c :=
  ⟨hc.free.up (by omega),
    DropGlue.ExecResult.execResultDropH_spec hp hdk hc.free (by show S0 + 16 ≤ c.S + 2688; omega)⟩

/-- **The callees that give an error's block back, from `RuntimeContracts`.** -/
theorem EvDrops.of_contracts {k Sw off : Nat} {tb cell : BitVec 64}
    (hp : Placed ProverX64V3Clmul.Execute.ExecuteExecErrorResult2.code k) (hdk : DfKept)
    (hR : RuntimeContracts c.rt S0 Sw tb cell off) (hS : S0 ≤ c.S) : EvDrops c :=
  EvDrops.of_lib hp hdk (LibSpecs.of_contracts hR) hS

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
