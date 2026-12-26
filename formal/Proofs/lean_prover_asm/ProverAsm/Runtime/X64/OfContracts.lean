module

public import ProverAsm.Runtime.Mono
public import ProverAsm.Runtime.X64.FinishGrowPrim
public import ProverAsm.Runtime.X64.GrowOneCopies
public import ProverAsm.Runtime.X64.GrowOneKg
public import ProverAsm.Runtime.X64.Reserve
public import ProverAsm.Runtime.X64.ReserveFs
public import ProverAsm.Runtime.X64.ReserveKg
public import ProverAsm.Runtime.X64.ReservePcs
public import ProverAsm.Runtime.X64.RustAlloc
import ProverAsm.Heavy

/-!
# Rust's allocation functions from the runtime's contracts

A caller of `__rust_alloc`, `do_reserve_and_handle` or `RawVec<T>::grow_one` takes the callee's
contract as a hypothesis (`RustAllocSpec`, `ReserveSpecFor`, `GrowOneSpecFor`). Each theorem here
gives one of them from the C library's contracts, `Contracts rt S0 tb cell off`, the callee's code
placed on the host, and the stack budget `S` the caller gives the callee:

| Callee | Budget | Frames above the C library's `S0` |
|---|---|---|
| `__rust_alloc` | `S0 + 16 ≤ S` | its own 16 (`malloc` is a tail call, on the whole of `S`) |
| `finish_grow` (`lean_vm_core`, `leanvm_prover_pin`) | `S0 + 80 ≤ S` | its own 80 |
| `do_reserve_and_handle` (`lean_vm_core`, `isa`), `grow_one` | `S0 + 128 ≤ S` | its own 48, `finish_grow`'s 80 |
| `do_reserve_and_handle` (`pcs`, on `Vec<Line>`) | `S0 + 128 ≤ S` | its own 48, `finish_grow`'s 80 |
| `do_reserve_and_handle` (`fiat_shamir_prover`) | `S0 + 80 ≤ S` | its own 48, `finish_grow`'s 32 |
| `do_reserve_and_handle` (`keccak_gkr`), `grow_one` (`keccak_gkr`, `primitives`) | `S0 + 96 ≤ S` | its own 48, `finish_grow`'s 48 |

`lean_vm_core`'s and `isa`'s `do_reserve_and_handle` serve every element of positive size aligned
to a divisor of `8`.
-/

namespace ProverAsm.Runtime.X64.OfContracts

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.RawVec
open ProverAsm.Runtime.X64.FinishGrow (FgSpec)

public section

variable [Host] {k kf : Nat} {rt : Runtime} {S0 S : Nat} {tb cell : BitVec 64} {off : Nat}

/-! ## `__rust_alloc` -/

/-- **`__rust_alloc`** from the runtime's contracts: `malloc`'s at the function's budget and
`posix_memalign`'s with 16 bytes less. -/
theorem rustAlloc_of_contracts (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code k)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 16 ≤ S) : RustAllocSpec rt S := by
  obtain ⟨-, -, -, -, -, -, hmal, -, -, hpm, -⟩ := hc
  exact RustAlloc.rust_alloc_spec hp (hmal.up (by omega)) hpm hS

/-! ## `finish_grow` -/

/-- **`lean_vm_core`'s `finish_grow`** from the runtime's contracts. -/
theorem fgCore_of_contracts {size : Nat}
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 80 ≤ S) : FgSpec FinishGrow.fgSym rt S size := by
  obtain ⟨-, -, -, -, -, -, hmal, -, hre, -⟩ := hc
  exact FinishGrow.fg_spec hpf hmal hre hS

/-- **`leanvm_prover_pin`'s `finish_grow`** from the runtime's contracts. -/
theorem fgPin_of_contracts {size : Nat}
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow3.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 80 ≤ S) :
    FgSpec GrowOneCopies.pinFgSym rt S size := by
  obtain ⟨-, -, -, -, -, -, hmal, -, hre, -⟩ := hc
  exact GrowOneCopies.fg_spec_pin hpf hmal hre hS

/-! ## `do_reserve_and_handle` -/

/-- **`lean_vm_core`'s `do_reserve_and_handle`** from the runtime's contracts. -/
theorem reserveCore_of_contracts {size align : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.ReserveCore.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) (hsize : 0 < size) (hdvd : align ∣ 8)
    (h0 : 0 < align) : ReserveSpecFor coreReserveSym size align true rt S := by
  obtain ⟨-, -, -, -, -, -, hmal, -, hre, -⟩ := hc
  exact Reserve.reserve_core_spec hp hpf hmal hre hS hsize hdvd h0

/-- **`isa`'s `do_reserve_and_handle`** from the runtime's contracts. -/
theorem reserveIsa_of_contracts {size align : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.ReserveIsa.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowIsa.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) (hsize : 0 < size) (hdvd : align ∣ 8)
    (h0 : 0 < align) : ReserveSpecFor Reserve.isaReserveSym size align true rt S := by
  obtain ⟨-, -, -, -, -, -, hmal, -, hre, -⟩ := hc
  exact Reserve.reserve_isa_spec hp hpf hmal hre hS hsize hdvd h0

/-- **The transcript's `do_reserve_and_handle`** (`fiat_shamir_prover`'s, on `Vec<u8>`) from the
runtime's contracts. -/
theorem reserveFs_of_contracts (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 80 ≤ S) :
    ProverAsm.Statement.TranscriptTier.ReserveSpec rt S := by
  obtain ⟨-, -, -, -, -, -, hmal, -, hre, -⟩ := hc
  exact ReserveFs.reserve_fs_spec hp hpf hmal hre hS

/-- **`keccak_gkr`'s `do_reserve_and_handle`** (24-byte elements) from the runtime's contracts. -/
theorem reserveKg_of_contracts (hp : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal4.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow4.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 96 ≤ S) :
    ReserveSpecFor ReserveKg.reserveSym 24 8 false rt S := by
  obtain ⟨-, -, -, -, -, -, hmal, -, hre, -⟩ := hc
  exact ReserveKg.reserve_kg_spec hp hpf hmal hre hS

/-- **`pcs`'s `do_reserve_and_handle` on `Vec<Line>`** (64-byte elements aligned to 64) from the
runtime's contracts: its allocator is `posix_memalign`, `memcpy` and `free`. -/
theorem reservePcs_of_contracts (hp : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) :
    ReserveSpecFor ReservePcs.reserveSym lineBytes lineBytes true rt S := by
  obtain ⟨-, -, hcpy, -, -, -, -, -, -, hpm, hfree, -⟩ := hc
  exact ReservePcs.reserve_pcs_spec hp hpf hpm hcpy hfree hS

/-! ## `grow_one` -/

/-- **`RawVec<segments::Event>::grow_one`** from the runtime's contracts. -/
theorem eventGrowOne_of_contracts
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Execute.SegmentsEventGrowOne.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) :
    GrowOneSpecFor eventGrowOneSym 32 8 rt S :=
  GrowOneCopies.event_spec hp (fgCore_of_contracts hpf hc (Nat.le_refl _)) (by omega)

/-- **`RawVec<segments::Fixup>::grow_one`** from the runtime's contracts. -/
theorem fixupGrowOne_of_contracts
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Execute.SegmentsFixupGrowOne.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) :
    GrowOneSpecFor GrowOneCopies.fixupGrowOneSym 12 4 rt S :=
  GrowOneCopies.fixup_spec hp (fgCore_of_contracts hpf hc (Nat.le_refl _)) (by omega)

/-- **`RawVec<Vec<trace::Drow>>::grow_one`**, the copy of every `Vec<Vec<_>>` of `lean_vm_core`,
from the runtime's contracts. -/
theorem drowVecGrowOne_of_contracts
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Execute.TraceDrowGrowOne.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) :
    GrowOneSpecFor GrowOneCopies.drowVecGrowOneSym 24 8 rt S :=
  GrowOneCopies.drowVec_spec hp (fgCore_of_contracts hpf hc (Nat.le_refl _)) (by omega)

/-- **`RawVec<trace::Drow>::grow_one`** from the runtime's contracts. -/
theorem drowGrowOne_of_contracts
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Execute.TraceDrowGrowOne2.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) :
    GrowOneSpecFor GrowOneCopies.drowGrowOneSym 24 4 rt S :=
  GrowOneCopies.drow_spec hp (fgCore_of_contracts hpf hc (Nat.le_refl _)) (by omega)

/-- **`RawVec<trace::Krow>::grow_one`** from the runtime's contracts. -/
theorem krowGrowOne_of_contracts
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Execute.TraceKrowGrowOne.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) :
    GrowOneSpecFor GrowOneCopies.krowGrowOneSym 176 8 rt S :=
  GrowOneCopies.krow_spec hp (fgCore_of_contracts hpf hc (Nat.le_refl _)) (by omega)

/-- **`RawVec<trace::Srow>::grow_one`** from the runtime's contracts. -/
theorem srowGrowOne_of_contracts
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Execute.TraceSrowGrowOne.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) :
    GrowOneSpecFor GrowOneCopies.srowGrowOneSym 16 4 rt S :=
  GrowOneCopies.srow_spec hp (fgCore_of_contracts hpf hc (Nat.le_refl _)) (by omega)

/-- **`RawVec<Box<[Cell; PAGE]>>::grow_one`** from the runtime's contracts. -/
theorem cellGrowOne_of_contracts
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Execute.ExecuteCellGrowOne.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) :
    GrowOneSpecFor GrowOneCopies.cellGrowOneSym 8 8 rt S :=
  GrowOneCopies.cell_spec hp (fgCore_of_contracts hpf hc (Nat.le_refl _)) (by omega)

/-- **`RawVec<[u64; 25]>::grow_one`**, the KECCAK handler's lanes, from the runtime's contracts. -/
theorem lanesGrowOne_of_contracts (hp : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecGrowOne2.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) :
    GrowOneSpecFor GrowOneCopies.lanesGrowOneSym 200 8 rt S :=
  GrowOneCopies.lanes_spec hp (fgCore_of_contracts hpf hc (Nat.le_refl _)) (by omega)

/-- **`RawVec<Vec<F192>>::grow_one`** (`leanvm_prover_pin`) from the runtime's contracts. -/
theorem f192VecGrowOne_of_contracts
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Field.Gf264x3F192GrowOne2.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow3.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) :
    GrowOneSpecFor GrowOneCopies.f192VecGrowOneSym 24 8 rt S :=
  GrowOneCopies.f192Vec_spec hp (fgPin_of_contracts hpf hc (Nat.le_refl _)) (by omega)

/-- **`RawVec<F192>::grow_one`** (`primitives`) from the runtime's contracts. -/
theorem f192GrowOne_of_contracts
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Field.Gf264x3F192GrowOne3.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow2.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 96 ≤ S) :
    GrowOneSpecFor GrowOneCopies.f192GrowOneSym 24 8 rt S := by
  obtain ⟨-, -, -, -, -, -, hmal, -, hre, -⟩ := hc
  exact FinishGrowPrim.growOne_spec hp hpf hmal hre hS

/-- **`RawVec<(usize, &[usize])>::grow_one`** (`keccak_gkr`) from the runtime's contracts. -/
theorem kgGrowOne_of_contracts (hp : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecGrowOne5.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow4.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 96 ≤ S) :
    GrowOneSpecFor GrowOneKg.growOneSym 24 8 rt S := by
  obtain ⟨-, -, -, -, -, -, hmal, -, hre, -⟩ := hc
  exact GrowOneKg.grow_one_kg_spec hp hpf hmal hre hS

end

#guard_axioms rustAlloc_of_contracts
#guard_axioms reserveCore_of_contracts
#guard_axioms reserveIsa_of_contracts
#guard_axioms reserveFs_of_contracts
#guard_axioms reserveKg_of_contracts
#guard_axioms reservePcs_of_contracts
#guard_axioms eventGrowOne_of_contracts
#guard_axioms fixupGrowOne_of_contracts
#guard_axioms drowVecGrowOne_of_contracts
#guard_axioms drowGrowOne_of_contracts
#guard_axioms krowGrowOne_of_contracts
#guard_axioms srowGrowOne_of_contracts
#guard_axioms cellGrowOne_of_contracts
#guard_axioms lanesGrowOne_of_contracts
#guard_axioms f192VecGrowOne_of_contracts
#guard_axioms f192GrowOne_of_contracts
#guard_axioms kgGrowOne_of_contracts

end ProverAsm.Runtime.X64.OfContracts
