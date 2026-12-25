module

public import ProverAsm.Layout.TableFill.Head
public import ProverAsm.Runtime.PoolFresh

/-!
# A table fill's dispatch with one thread and the pool never set up

`headInv_fresh_one`: with one thread and `POOL` not set up (`PoolFresh`), the head of a fill's dispatch has the kit's
facts (`HeadInv`), as with the pool ready: `PoolReady` states no pool for one thread (`PoolReady.of_fresh_one`). The
other clauses of the fill's precondition are taken as they are (`he`).
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverX64V3Clmul.DispKit

public section

/-- **The kit's facts at a fill's dispatch's head**, one thread, `POOL` not set up. -/
theorem headInv_fresh_one [Host] {c : Call} (hT : c.T = 1) (ht : TopologyAt 1 c.m0.dmem)
    (hf : PoolFresh c.σ c.cell c.sc c.m0.dmem)
    (he : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem → Entry c) {O : Offs} {K : DispSite}
    (hO : FrameNums O c) (hK : K.fsz = O.fsz + 16) (htb : c.sc.tbs 0 = c.tb)
    (hvt : (K.vt, K.tramp) ∈ tableFillVtables) {d : MachineData} {σc : RtState} (hd : HeadMem c σc d.dmem) :
    HeadInv K (kctx O c 0) σc c.sc.lines d :=
  headInv_of (he (hT ▸ PoolReady.of_fresh_one ht hf)) hO hK htb hvt hd hf.2.2.2.2.2.2.2.1 (hT ▸ Nat.one_pos)

end

#guard_axioms headInv_fresh_one

end ProverAsm.Layout.TableFill
