module

public import ProverAsm.Bus.X64.Products.RL.Step
public import ProverAsm.Bus.X64.Products.RL.E.Cuts

/-!
# `gkr::prove_products_with`: `RL`'s part e, from cut to cut

Part e's cuts with no region past the `ProverState` (`RL.EPlain`): `sl`, `sf`, the setup, `ti`, the
dispatch's cuts before `POOL`'s load, `j969`, part f's `cutF`. The others (the slots' tags, the
`Pool`, a sleeper, a slot) take `RL.e_step` and `RL.e_call` with their regions.
-/

namespace ProverAsm.Bus.X64.Products.RL.E

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open R BIN RL

@[expose] public section

theorem sl_plain : EPlain sl := cutL_ePlain.withRet _
theorem sf_plain : EPlain sf := cutL_ePlain
theorem ti0_plain : EPlain ti0 := cutL_ePlain
theorem tq_plain : EPlain tq := cutL_ePlain.withRet _
theorem pm_plain : EPlain pm := cutL_ePlain
theorem zs_plain : EPlain zs := cutL_ePlain
theorem zj_plain : EPlain zj := cutL_ePlain.withRet _
theorem ti_plain (i : Nat) : EPlain (ti i) := cutL_ePlain.withRet _
theorem c944_plain : EPlain c944 := cutL_ePlain.withRet _
theorem c967_plain : EPlain c967 := cutL_ePlain.withRet _
theorem c947_plain : EPlain c947 := cutL_ePlain.withRet _
theorem j969_plain : EPlain j969 := cutL_ePlain.withRet _
theorem cutF_plain : EPlain (cutF 8350) := cutL_ePlain

end

end ProverAsm.Bus.X64.Products.RL.E
