module

public import ProverX64V3Clmul.Shim.ProgramNew.All
public import ProverAsm.Runtime.X64.OfContracts
import ProverAsm.Heavy

/-!
# `Program::new` from the runtime's contracts

`program_new_spec_of_contracts`: `program_new_spec_all` with the C library's functions and
`__rust_alloc` from `Contracts rt S0 tb cell off`. The contracts of `keccak_hash`, the compiled
program's drop glue, `drift::sort` (lazy) and `TABLES`' initializer with the hole left alone
(`GPowInitSpecH`, at `Program::new`'s and at `g_pow`'s calls) stay.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Shim.ProgramNew.Enc (GPowInitSpecH)

public section

/-- **`Program::new` meets its contract**, from the runtime's contracts at `S0` and its other
callees': the callees' budget `Sc` holds `grow_one`'s and `finish_grow`'s 128 bytes above `S0`,
`driftsort_main`'s `Sd` its own 4176. -/
theorem program_new_spec_of_contracts [Host] {rt : Runtime} {S0 S Sc Sd Sg Ss : Nat}
    {tb cell : BitVec 64} {off : Nat} {k kg kc ku kf kd ka : Nat}
    (hp : Placed ProverX64V3Clmul.Isa.ProgramNew.code k)
    (hpg : Placed ProverX64V3Clmul.Isa.ProgramGPow.code kg)
    (hpc : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kc)
    (hpu : Placed ProverX64V3Clmul.Isa.RawVecGrowOne2.code ku)
    (hpf : Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code kf)
    (hpd : Placed ProverX64V3Clmul.Isa.FieldKVec2.code kd)
    (hpa : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka)
    (hc : Contracts rt S0 tb cell off)
    (hkh : KeccakHashSpec rt Sc) (hdrop : CompiledDropSpec rt Sc)
    (hsort : Drift.DriftSpec rt Ss false)
    (hgi : GPowInitSpecH rt Sc) (hgi' : GPowInitSpecH rt Sg)
    (hS : Sc + fsz ≤ S) (hSd : Sd + fsz ≤ S) (hSg : Sg + GPow.fsz ≤ Sc) (hSg48 : 48 ≤ Sg)
    (hSc : S0 + 128 ≤ Sc) (hSm : S0 + 4176 ≤ Sd) (hSs : Ss + 4176 ≤ Sd) :
    ProgramNewSpec rt S := by
  have h0 : S0 ≤ Sc := by omega
  have hra : RustAllocSpec rt Sc :=
    ProverAsm.Runtime.X64.OfContracts.rustAlloc_of_contracts hpa hc (by omega)
  obtain ⟨hcpy, hmove, -, -, hmal, hcal, hre, -, hfree, -⟩ := hc
  exact program_new_spec_all (Sf := S0 + 80) hp hpg hpc hpu hpf hpd (hcal.up h0) (hmal.up h0) hra
    (hfree.up h0) (hcpy.up h0) (hmove.up h0) hmal hre hkh hdrop hmal hfree hsort hgi hgi' hS hSd
    hSg hSg48 (by omega) (Nat.le_refl _) hSm hSs

end

#guard_axioms program_new_spec_of_contracts

end ProverX64V3Clmul.Shim.ProgramNew
