module

public import ProverX64V3Clmul.Shim.ProgramNew.All
public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sorts
public import ProverX64V3Clmul.Shim.ProgramNew.KeccakHash.Spec
public import ProverX64V3Clmul.Shim.Drop.Compiled.Spec
public import ProverAsm.Layout.X64.GPowInit.Fail
public import ProverAsm.Runtime.X64.RustAlloc
import ProverAsm.Heavy

/-!
# `Program::new` from the runtime's contracts

`program_new_to_of_contracts`: `program_new_to_all` with the C library's functions,
`__rust_alloc`, `TABLES`' initializer (at `Program::new`'s and at `g_pow`'s calls,
`gpow_init_to_of_contracts`) and the compiled program's drop glue (`compiledDrop_spec`) from
`RuntimeContracts rt S0 Sw tb cell off`, `keccak_hash` from its code and `keccak_f`'s (`keccakHash_spec`), and
lazy `drift::sort` from its code, `quicksort`'s and `median3_rec`'s (`Drift.lazy_spec`). What stays: `DfKept`, the
host's direction flag kept by every step (`dfKept_stripZmmsDf`, `dfKept_of_all`). `program_new_spec_of_contracts`: `ProgramNewSpec` from it. With
`TABLES` not at address `0`, `ProgramNewTo.alloc` leaves only failed allocations as its stops.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Layout.X64.GPowInit (GPowInitTo)

public section

variable [Host] {rt : Runtime} {S0 Sw S Sc Sd Sg : Nat}
    {tb cell : BitVec 64} {off : Nat} {k kg kc ku kf kd km ks kq ka kI kC kF kr kG kD kh kp : Nat}
    (hp : Placed ProverX64V3Clmul.Isa.ProgramNew.code k)
    (hpg : Placed ProverX64V3Clmul.Isa.ProgramGPow.code kg)
    (hpc : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kc)
    (hpu : Placed ProverX64V3Clmul.Isa.RawVecGrowOne2.code ku)
    (hpf : Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code kf)
    (hpd : Placed ProverX64V3Clmul.Isa.FieldKVec2.code kd)
    (hpm3 : Placed ProverX64V3Clmul.Isa.FieldKClosure02.code km)
    (hps : Placed ProverX64V3Clmul.Isa.FieldKClosure03.code ks)
    (hpq : Placed ProverX64V3Clmul.Isa.FieldKClosure04.code kq)
    (hpa : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka)
    (hpI : Placed ProverX64V3Clmul.Isa.FieldKClosure0.code kI)
    (hpC : Placed ProverX64V3Clmul.Isa.FieldKClosure05.code kC)
    (hpF : Placed ProverX64V3Clmul.Isa.FieldKFromIter.code kF)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveIsa.code kr)
    (hpG : Placed ProverX64V3Clmul.Runtime.FinishGrowIsa.code kG)
    (hpD : Placed ProverX64V3Clmul.Isa.IsaCompiledProgramCompiledProgram.code kD)
    (hph : Placed ProverX64V3Clmul.Isa.HashKeccakHash.code kh)
    (hpp : Placed ProverX64V3Clmul.Verifier.HashKeccakF.code kp) (hdk : DfKept)
    (h : RuntimeContracts rt S0 Sw tb cell off)
    (hS : Sc + fsz ≤ S) (hSd : Sd + fsz ≤ S) (hSg : Sg + GPow.fsz ≤ Sc) (hSi : S0 + 512 ≤ Sg)
    (hSs : S0 + 144 + driftsortBcFrames ≤ Sd) (hSk : 1008 ≤ Sc)

include hp hpg hpc hpu hpf hpd hpm3 hps hpq hpa hpI hpC hpF hpr hpG hpD hph hpp hdk h hS hSd hSg hSi hSs hSk

/-- **`Program::new` meets its contract, its stops named** (`PnStop`), from the runtime's contracts at `S0` and its other
callees' code: `g_pow`'s callees' budget `Sg` holds `TABLES`' initializer's 512 bytes above `S0`, the
callees' `Sc` those and `g_pow`'s frame, and `keccak_hash`'s 1008 with `keccak_f`'s, `driftsort_main`'s `Sd` the sorts' frames
(`driftsortBcFrames`) above `S0` and `memcpy`'s 144. -/
theorem program_new_to_of_contracts : ProgramNewTo rt S := by
  have h0 : S0 ≤ Sc := by omega
  have hgi : ∀ S', S0 + 512 ≤ S' → GPowInitTo FailStop rt S' := fun S' hS' => by
    have hi := ProverAsm.Layout.X64.GPowInit.gpow_init_to_of_contracts (Sc := S' - 384) hpI hpC hpF hpc
      hpr hpG hdk h (by omega)
    have he :
        S' - 384 + 96 + ProverAsm.Layout.X64.GPowInit.Closure.gFrame + onceFrame + 48 = S' := by
      have hg : ProverAsm.Layout.X64.GPowInit.Closure.gFrame = 128 := rfl
      have ho : onceFrame = 112 := rfl
      omega
    rwa [he] at hi
  obtain ⟨hc, -⟩ := h
  obtain ⟨-, -, hcpy, hmove, -, -, hmal, hcal, hre, hpm, hfree, -⟩ := hc
  have hra : RustAllocSpec rt Sc :=
    ProverAsm.Runtime.X64.RustAlloc.rust_alloc_spec hpa (hmal.up h0) hpm (by omega)
  have hfs : GPow.fsz = 16 := rfl
  have hfd : driftsortBcFrames = 9920 := rfl
  have hsort : Drift.DriftSpec rt (S0 + 5888) false :=
    Drift.lazy_spec (M := S0 + 144) hps hpq hpm3 (hcpy.up (by omega)) (by omega) (by omega)
  have hdrop : CompiledDropSpec rt Sc :=
    ProverX64V3Clmul.Shim.Drop.Compiled.compiledDrop_spec hpD hdk hfree (by omega)
  exact program_new_to_all (Sf := S0 + 80) hp hpg hpc hpu hpf hpd (hcal.up h0) (hmal.up h0) hra
    (hfree.up h0) (hcpy.up h0) (hmove.up h0) hmal hre
    (KeccakHash.keccakHash_spec hph hpp hcpy (by omega) hSk) hdrop hmal hfree hsort (hgi Sc (by omega))
    (hgi Sg hSi) hS hSd hSg (by omega) (by omega) (Nat.le_refl _) (by omega) (by omega)

/-- **`Program::new` meets `ProgramNewSpec`.** -/
theorem program_new_spec_of_contracts : ProgramNewSpec rt S :=
  (program_new_to_of_contracts hp hpg hpc hpu hpf hpd hpm3 hps hpq hpa hpI hpC hpF hpr hpG hpD hph hpp hdk h hS hSd hSg hSi hSs hSk).spec

end

#guard_axioms program_new_to_of_contracts
#guard_axioms program_new_spec_of_contracts

end ProverX64V3Clmul.Shim.ProgramNew
