module

public import ProverAsm.Runtime.X64.Reserve
public import ProverX64V3Clmul.Shim.Spec
import ProverAsm.Heavy

/-!
# `isa`'s `do_reserve_and_handle` stops only on an allocation failure

`KReserveSpec`: `ReserveSpecFor` for `Vec<K>` (8 bytes aligned to 8), the run stopping only at an allocation failure's
entry. `kReserve_spec` proves it: every stop is at `raw_vec::handle_error` (`Reserve.reserve_he_relabel`), one of
`allocFailureEntries`. It does not say which of `handle_error`'s arms the call takes.
-/

namespace ProverAsm.Layout.X64.GPowInit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.RawVec
open ProverAsm.Runtime.X64 ProverAsm.Runtime.X64.Reserve
open ProverX64V3Clmul.Shim (SpecOrAlloc)

public section

/-- **`isa`'s `do_reserve_and_handle` for `Vec<K>`**, stopping only on an allocation failure. -/
@[expose] def KReserveSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h, SpecOrAlloc (Kraken.label! isaReserveSym) (ReservePreFor 8 8 true rt S σ h) (ReservePostFor 8 8 rt S σ h)

/-- **It meets this contract**, from its code, `finish_grow`'s and the allocator's contracts. -/
theorem kReserve_spec [Host] {k kf : Nat} (hp : Placed ProverX64V3Clmul.Runtime.ReserveIsa.code k)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowIsa.code kf) {rt : Runtime} {S Sr : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) : KReserveSpec rt S := by
  obtain ⟨hc, hr, hf, hh⟩ := Reserve.isa_copy
  have hfg := FinishGrow.fg_spec_isa hpf (size := 8) hmal hre (S := Sr + 80) (Nat.le_refl _)
  rw [hc] at hp
  rw [← hf] at hfg
  intro σ h m hpre
  rw [← hr]
  exact (reserve_he_relabel _ hp (FinishGrow.fgSpecQ_of_fgSpec hfg (Nat.dvd_refl 8)) hh
    (by omega) (by decide) (by decide) σ h m hpre).mono fun _ hs => hs.imp_right fun hx =>
      ⟨handleErrorSym, by simp [allocFailureEntries, handleErrorSym], hx.1⟩

end

#guard_axioms kReserve_spec

end ProverAsm.Layout.X64.GPowInit
