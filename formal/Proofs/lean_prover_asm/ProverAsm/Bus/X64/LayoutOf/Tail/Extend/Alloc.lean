module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Extend.Run
import ProverAsm.Heavy

/-!
# `do_reserve_and_handle` with the bound of the new capacity

`resCapTo_alloc`: `ResCapTo AllocStop`, from the placed code and the allocator's contracts. As `resTo_alloc`, by
`reserve_cap_relabel`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Extend

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.Reserve (reserve_cap_relabel)

public section

/-- **Its only stop is a failed allocation.** -/
theorem resCapTo_alloc [Host] {k kf : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.ReserveCore.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) {rt : Runtime} {S Sr n : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) (hn : 0 < n) :
    ResCapTo AllocStop rt S n :=
  fun σ h m ⟨h1, h2, h3⟩ ↦ (reserve_cap_relabel id (by rwa [map_relabel_id])
    (ProverAsm.Runtime.X64.FinishGrow.fgSpecQ_of_fgSpec (ProverAsm.Runtime.X64.FinishGrow.fg_spec hpf hmal hre
      (S := Sr + 80) (Nat.le_refl _)) (Nat.dvd_refl 8)) rfl (by omega) hn (by decide) σ h m h1 h2 h3).mono
    fun _ hs ↦ hs.imp_right fun ⟨h4, h5, hr⟩ ↦ ⟨.inr ⟨h4, h5⟩, hr⟩

end

#guard_axioms resCapTo_alloc

end ProverAsm.Bus.X64.LayoutOf.Tail.Extend
