module

public import ProverAsm.Runtime.X64.Reserve
public meta import ProverAsm.Runtime.X64.Reserve
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowIsa
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowIsa
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveIsa
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveIsa
import ProverAsm.Heavy

/-!
# `isa`'s `do_reserve_and_handle`

`g_pow`'s tables grow through `isa`'s copy of `do_reserve_and_handle`, which calls `isa`'s copy of `finish_grow`. Both
are `lean_vm_core`'s code with its labels renamed (`fg_copy`, `reserve_copy`), so `reserve_isa_spec` is the contract of
`Reserve.lean` for them.
-/

namespace ProverAsm.Runtime.X64.ReserveIsa

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.RawVec
open ProverAsm.Runtime.X64.FinishGrow (FgSpec fgSym fg_spec_relabel)
open ProverAsm.Runtime.X64.Reserve (reserve_spec_relabel handleErrorSym)

public section

/-- `finish_grow`'s symbol in `isa`. -/
@[expose] def isaFgSym : Label :=
  "_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsd8h9mZOP97a_3isa"

/-- `do_reserve_and_handle`'s symbol in `isa`. -/
@[expose] def isaReserveSym : Label :=
  "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsd8h9mZOP97a_3isa"

/-- **`isa`'s `finish_grow` is `lean_vm_core`'s**, its labels renamed. -/
theorem fg_copy :
    ProverX64V3Clmul.Runtime.FinishGrowIsa.code =
        ProverX64V3Clmul.Runtime.FinishGrowCore.code.map
          (relabel (relabelOf ProverX64V3Clmul.Runtime.FinishGrowCore.code ProverX64V3Clmul.Runtime.FinishGrowIsa.code)) ∧
      relabelOf ProverX64V3Clmul.Runtime.FinishGrowCore.code ProverX64V3Clmul.Runtime.FinishGrowIsa.code fgSym =
        isaFgSym := by
  heavy_decide

/-- **`isa`'s `do_reserve_and_handle` is `lean_vm_core`'s**, its labels renamed: its symbol, its `finish_grow`'s, and the
same `handle_error`. -/
theorem reserve_copy :
    ProverX64V3Clmul.Runtime.ReserveIsa.code =
        ProverX64V3Clmul.Runtime.ReserveCore.code.map
          (relabel (relabelOf ProverX64V3Clmul.Runtime.ReserveCore.code ProverX64V3Clmul.Runtime.ReserveIsa.code)) ∧
      relabelOf ProverX64V3Clmul.Runtime.ReserveCore.code ProverX64V3Clmul.Runtime.ReserveIsa.code coreReserveSym =
        isaReserveSym ∧
      relabelOf ProverX64V3Clmul.Runtime.ReserveCore.code ProverX64V3Clmul.Runtime.ReserveIsa.code fgSym = isaFgSym ∧
      relabelOf ProverX64V3Clmul.Runtime.ReserveCore.code ProverX64V3Clmul.Runtime.ReserveIsa.code handleErrorSym =
        handleErrorSym := by
  heavy_decide

/-- **`isa`'s `do_reserve_and_handle`**, from the allocator's contracts: `finish_grow` takes 80 bytes of stack and the
allocator `Sr`, `do_reserve_and_handle` 48 more. -/
theorem reserve_isa_spec [Host] {k kf : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.ReserveIsa.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowIsa.code kf) {rt : Runtime} {S Sr size : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) (hsize : 0 < size)
    {align : Nat} (hdvd : align ∣ 8) (h0 : 0 < align) : ReserveSpecFor isaReserveSym size align true rt S := by
  obtain ⟨hc, hr, hf, hh⟩ := reserve_copy
  have hfg : FgSpec isaFgSym rt (Sr + 80) size := by
    rw [← fg_copy.2]
    exact fg_spec_relabel _ (fg_copy.1 ▸ hpf) hmal hre (Nat.le_refl _)
  rw [← hr]
  exact reserve_spec_relabel _ (hc ▸ hp) (hf ▸ hfg) hh (by omega) hsize hdvd h0

end

#guard_axioms reserve_isa_spec

end ProverAsm.Runtime.X64.ReserveIsa
