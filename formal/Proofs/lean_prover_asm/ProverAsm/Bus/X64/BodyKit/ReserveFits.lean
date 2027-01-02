module

public import ProverAsm.Bus.X64.BodyKit.RawVec
public import ProverX64V3Clmul.Runtime.ReserveAlloc
import ProverAsm.Heavy

/-!
# `do_reserve_and_handle` for a list whose new layout is valid

`reserve_core_fits`: the contract `ReserveFits` of `lean_vm_core`'s copy, from the allocator's contracts. No capacity overflows, so its only stop is a failed allocation.
-/

namespace ProverAsm.Bus.X64.BodyKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.X64.Reserve ProverAsm.Runtime.X64.FinishGrow
open ProverAsm.Statement.RawVec ProverX64V3Clmul.Runtime

public section

/-- **`lean_vm_core`'s copy**, from `malloc` and `realloc`: `finish_grow` takes 80 bytes of stack and it takes 48 more. -/
theorem reserve_core_fits [Host] {k kf : Nat} (hp : NativeRustcX64.Placed ReserveCore.code k) (hpf : NativeRustcX64.Placed FinishGrowCore.code kf)
    {rt : Runtime} {S Sr size : Nat} (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) (hsize : 0 < size) : ReserveFits coreReserveSym size 8 rt S := fun σ h m ⟨hm, hc, hl⟩ ↦ by
  have h0 := Nat.le_mul_of_pos_left (max (2 * ((reg m .rsi).toNat + (reg m .rdx).toNat)) 8) hsize
  exact (reserve_alloc_relabel id (by rwa [map_relabel_id]) (fgSpecQ_of_fgSpec (fg_spec hpf hmal hre (S := Sr + 80) (Nat.le_refl _)) (Nat.dvd_refl 8)) rfl (by omega) hsize (by decide) σ h m
    hm (by omega) (by
      have h1 : newCap (reg m .rsi).toNat (reg m .rdx).toNat h.cap.toNat size ≤ max (2 * ((reg m .rsi).toNat + (reg m .rdx).toNat)) 8 := by
        unfold newCap
        split <;> omega
      have h2 := Nat.mul_le_mul_left size h1
      omega)).mono fun _ h ↦ h.imp_right fun h ↦ .of_raw h.1 h.2.1 h.2.2

#guard_axioms reserve_core_fits

end

end ProverAsm.Bus.X64.BodyKit
