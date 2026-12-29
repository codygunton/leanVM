module

public import ProverX64V3Clmul.Execute.WalkMem.HandlerDef
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.AllocA

/-!
# Part of `Call` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Prep.Call`:
`leaf_rsp`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

public section

variable [Host] {c : Ctx}

/-- **RSP at a call leaf**: `R - 8`. -/
theorem leaf_rsp {A : Cut2} {g : Nat → BitVec 64} {st : MachineState}
    (h0 : (A.regions g)[0]? = some (c.R - 8#64, 2456)) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt c.k g st.data) S st1.data) (hrsp : S.reg .rsp = some (.ptr 0 0)) :
    rspOf st1.data = c.R - 8#64 := by
  show st1.data.regs.get64 .rsp = _
  rw [hm.regs .rsp _ hrsp]
  show (A.envAt c.k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [Env.base_eq (show (A.envAt c.k g st.data).regions[0]? = _ from h0),
    show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
