module

public import ProverAsm.Runtime.X64.Spawn.Contract
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.GotSlots
import ProverAsm.Runtime.X64.Spawn.Kit
import ProverX64V3Clmul.Runtime.Register
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `register` at the spawn loop

`ProverX64V3Clmul/Runtime/Register.lean` proves the function; this is its contract in the spawn loop's form.
-/

namespace ProverAsm.Runtime.Spawn

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo

public section

/-- **`register` meets the spawn loop's contract**, `S0` bytes of stack left to `__cxa_thread_atexit_impl`. -/
theorem register_dtor_spec [Host] {rt : Runtime} {S0 k : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code k) (hcxa : CxaThreadAtexitSpec rt S0) :
    RegisterDtorSpec rt (S0 + 56) := by
  rintro E hE σ m ⟨⟨⟨h1, h2, h16⟩, -, -⟩, hl⟩
  have hs : (["__cxa_thread_atexit_impl"] : List Label).Sublist runtimeSyms := by decide
  refine (ProverX64V3Clmul.Runtime.Register.register_specR hp (C := ProverAsm.Runtime.X64.Conf.all) hcxa.toR hE σ m
    ⟨⟨h1, (by call_rule h2), (h1.gotAt hs (areas := []) fun _ h ↦ nomatch h).1, hl⟩, .all⟩).mono fun st ↦ .imp_left fun ⟨h3, h4, h5⟩ ↦ ⟨h3, h4, ?_⟩
  obtain ⟨⟨σ', h6, h7, h8⟩, h9⟩ := h5
  exact ⟨σ', Eff.of_same h6 (fun p hp ↦ (h6.2.2.2.2.1 p hp).imp id fun h ↦ h.elim id False.elim) h7 h8 h9, h7⟩

end

end ProverAsm.Runtime.Spawn
