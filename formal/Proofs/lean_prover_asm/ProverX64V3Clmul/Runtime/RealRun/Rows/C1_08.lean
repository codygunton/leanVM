module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import Bridge.ProverX64V3Clmul.Code.Field.FieldPowers
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearEqEval
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqDoubling
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEval

/-!
# C1.08: 

`Deployment.C1.Target.C108FieldSites`. No state: four placements.

The variables, and how each is read from the record:

- `ke : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `kd : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `km : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `kp : ℕ`: the directive where the code is placed on the record's host (`placeOf`)

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):

- claim c1:IsInfixAt mulProg prog (ke + 20)
- claim c2:IsInfixAt kProg prog (km + 199)
- claim c3:IsInfixAt rowTailProg prog (km + 139)
- claim c4:(take 96 (drop 64 code)).IsInfixAt prog (kd + 64)
- claim c5:(take 10 (drop 85 code)).IsInfixAt prog (kp + 85)


-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC1_08 : Row :=
  { id := "C1.08", thm := "Deployment.C1.Target.C108FieldSites", work := ["C1.08"]
    stops := []
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Field.MultilinearEqEval.code),
      placedPremise "Placed#2" (ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code),
      placedPremise "Placed#3" (ProverX64V3Clmul.Field.MultilinearMleEval.code),
      placedPremise "Placed#4" (ProverX64V3Clmul.Field.FieldPowers.code)
] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
