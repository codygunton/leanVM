module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import Bridge.ProverX64V3Clmul.Code.Bus.ProductsIntoClosure0
public import Bridge.ProverAsm.Statement.Bus.X64

/-!
# C8.03: 

`Deployment.C8.Target.C803`. The entry of `vertical::products_into`'s closure.

The variables, and how each is read from the record:

- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `Sk : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `a : Fin 8 → E`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `b : Fin 8 → E`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `c : Fin 8 → E`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `d : Fin 8 → E`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):



-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64

@[expose] public section

def rowC8_03 : Row :=
  let c_f := symOf (ProverX64V3Clmul.Bus.ProductsIntoClosure0.code)
  let s_f := c_f
  { id := "C8.03", thm := "Deployment.C8.Target.C803", work := ["C8.03"]
    stops := [{ id := s_f, sym := some c_f }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Bus.ProductsIntoClosure0.code),
      .notChecked "le" "free: the stacks of the model (Sk): chosen, no run fixes them",
      callRuleK s_f "pre.KPre.CallRule",
      .notChecked "pre.KPre.StackOk" "open: StackOk m Sk",
      atStop s_f "pre.KPre.eq_hMod" (fun s ↦ decide ((s.reg .rsp).toNat % 32 = 24)) fun s ↦ s!"rsp {s.reg .rsp}",
      .notChecked "pre.KPre.TableAt" "open: TableAt m Sk kernelTable",
      .notChecked "pre.KPre.X8At" "open: X8At m.dmem (reg m rsi) a",
      .notChecked "pre.KPre.X8At#2" "open: X8At m.dmem (reg m rdx) b",
      .notChecked "pre.KPre.X8At#3" "open: X8At m.dmem (reg m rcx) c",
      .notChecked "pre.KPre.X8At#4" "open: X8At m.dmem (reg m r8) d",
      atStop s_f "pre.KPre.Mapped" (fun s ↦ mappedAtB s ((s.reg .rdi)) (192)) fun s ↦ s!"rsp {s.reg .rsp}",
      .notChecked "pre.KPre.forall" "open: ∀ r ∈ [rdi, rsi, rdx, rcx, r8], (reg m r).toNat % 32 = 0 ∧ OffStack m ",
      .notChecked "pre.KPre.forall#2" "open: ∀ r ∈ [rsi, rdx, rcx, r8], Apart (reg m rdi) 192 (reg m r) 192",
      .notChecked "pre.KPre.Apart" "open: Apart (reg m rdi) 192 (label! kernelTable.1).toBitVec 32",
{ codeAt (symOf (ProverX64V3Clmul.Bus.ProductsIntoClosure0.code)) s_f with name := "+ the code of placement 1 in memory" }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
