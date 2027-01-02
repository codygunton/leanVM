module

public import ProverAsm.Runtime.X64.Reserve
public import ProverX64V3Clmul.Runtime.AllocAbort
import ProverAsm.Heavy

/-!
# `do_reserve_and_handle` below its capacity (x86-64)

`ReserveAlloc`: `ReserveSpecFor` for a list whose length and growth are at most `2 ^ 59` elements in all, and longer than its capacity then: no capacity overflows, so
its only stop is a failed allocation (`AllocAbort`). `reserve_core_alloc`: it, from the allocator's contracts.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.X64.Reserve ProverAsm.Runtime.X64.FinishGrow
open ProverAsm.Statement.RawVec

@[expose] public section

/-- **`do_reserve_and_handle`**, for elements of `size` bytes aligned to `align`, called when the list has no room for what comes (`cap ≤ len + additional`), at most
`2 ^ 59` elements: it returns, or the process ends at a failed allocation. -/
def ReserveAlloc [Host] (sym : Label) (size align : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h, SpecOrAbort (Kraken.label! sym)
    (fun m ↦ ReservePreFor size align true rt S σ h m ∧ h.cap.toNat ≤ (reg m .rsi).toNat + (reg m .rdx).toNat ∧
      (reg m .rsi).toNat + (reg m .rdx).toNat < 2 ^ 59) (ReservePostFor size align rt S σ h)

end

public section

/-- **`lean_vm_core`'s copy**, for elements of at most 4 bytes, from `malloc` and `realloc`: `finish_grow` takes 80 bytes of stack and `do_reserve_and_handle` 48 more. -/
theorem reserve_core_alloc [Host] {k kf : Nat} (hp : NativeRustcX64.Placed ReserveCore.code k) (hpf : NativeRustcX64.Placed FinishGrowCore.code kf)
    {rt : Runtime} {S Sr size align : Nat} (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) (hsize : 0 < size) (h4 : size ≤ 4)
    (hdvd : align ∣ 8) (h0 : 0 < align) : ReserveAlloc coreReserveSym size align rt S := fun σ h m ⟨hm, hc, hl⟩ ↦
  (reserve_alloc_relabel id (by rwa [map_relabel_id]) (fgSpecQ_of_fgSpec (fg_spec hpf hmal hre (S := Sr + 80) (Nat.le_refl _)) hdvd) rfl (by omega) hsize h0 σ h m
    hm (by omega) (by
      have h1 : newCap (reg m .rsi).toNat (reg m .rdx).toNat h.cap.toNat size ≤ 2 ^ 60 := by
        unfold newCap
        split <;> omega
      have h2 := Nat.mul_le_mul h4 h1
      have h3 := Nat.le_of_dvd (by decide) hdvd
      omega)).mono fun _ h ↦ h.imp_right fun h ↦ .of_raw h.1 h.2.1 h.2.2

end

#guard_axioms reserve_core_alloc

end ProverX64V3Clmul.Runtime
