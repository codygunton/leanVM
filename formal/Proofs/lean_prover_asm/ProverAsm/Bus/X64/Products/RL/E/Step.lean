module

public import ProverAsm.Bus.X64.Products.RL.Step
public import ProverAsm.Bus.X64.Products.RL.E.Cuts

/-!
# `gkr::prove_products_with`: `RL`'s part e, from cut to cut

Part e's cuts with no region past the `ProverState` (`RL.EPlain`): `sl`, `sf`, the setup, `ti`, the
dispatch's cuts before `POOL`'s load, `j969`, part f's `cutF`. The others (the slots' tags, the
`Pool`, a sleeper, a slot) take `RL.e_step` and `RL.e_call` with their regions. `eOk`: a walk's
check, `walkOk` and `limsOk` with the regions `hsOf` the caller shows in the heap part.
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

/-- The regions of a cut of part e whose bytes a leaf from it writes or leaves dirty past the next
cut: the slots' tags (`z4`, `z1`: the slots' block, from `posix_memalign`), the `Pool` (`c965`,
`fw2`: the mutex released, into `j969`), a sleeper's thread (`sk`: its futex word). -/
def hsOf : Nat → List Nat
  | 7971 | 7989 | 8113 | 8588 => [own 1]
  | 8508 => [own 3]
  | _ => []

/-- A walk of part e from `A`: `walkOk`, and its leaves' ranges `limsOk` with `hsOf`. -/
def eOk (A : Cut2) (w : Option (List Leaf)) : Bool :=
  walkOk callee eStops A eTgts w && limsOk callee A eTgts (hsOf A.i) w

theorem eOk.walk {A : Cut2} {w : Option (List Leaf)} (h : eOk A w = true) :
    walkOk callee eStops A eTgts w = true :=
  (Bool.and_eq_true _ _ ▸ h).1

theorem eOk.lims {A : Cut2} {w : Option (List Leaf)} (h : eOk A w = true) :
    limsOk callee A eTgts (hsOf A.i) w = true :=
  (Bool.and_eq_true _ _ ▸ h).2

end

end ProverAsm.Bus.X64.Products.RL.E
