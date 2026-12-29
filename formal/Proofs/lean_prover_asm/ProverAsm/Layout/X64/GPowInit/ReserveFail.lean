module

public import ProverAsm.Runtime.X64.FailStop
public import ProverAsm.Runtime.X64.ReserveIsa

/-!
# The growth of `TABLES`' powers stops only at a failed allocation

`spec_from_iter` grows its `Vec<K>` through `isa`'s `do_reserve_and_handle`. That function stops at `raw_vec::handle_error`, with RDI `0` after a capacity overflow and with
RDI not `0` after a failed allocation. `TABLES` has `2 ^ 16` powers in each of its two `Vec`s, and one growth asks for at most two more, so no size overflows
(`kReserve_fail`, from `Reserve.reserve_alloc_relabel`).
-/

namespace ProverAsm.Layout.X64.GPowInit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.RawVec
open ProverAsm.Runtime.X64 ProverAsm.Runtime.X64.ReserveIsa

/-- **`isa`'s `do_reserve_and_handle` on a `Vec<K>` of at most `2 ^ 16` words, for at most two more**: it stops only at a failed allocation, RDI not `0`. -/
@[expose] public def KReserveSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h, SpecOrFail (Kraken.label! isaReserveSym)
    (fun m ↦ ReservePreFor 8 8 true rt S σ h m ∧ h.cap.toNat ≤ 2 ^ 16 ∧ (reg m .rdx).toNat ≤ 2) (ReservePostFor 8 8 rt S σ h)

public section

/-- **It meets this contract**, from its code, `finish_grow`'s and the allocator's contracts. -/
theorem kReserve_fail [Host] {k kf : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.ReserveIsa.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowIsa.code kf) {rt : Runtime} {S Sr : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) : KReserveSpec rt S := by
  obtain ⟨hc, hr, hf, hh⟩ := reserve_copy
  have hfg : FinishGrow.FgSpec isaFgSym rt (Sr + 80) 8 := by
    rw [← fg_copy.2]
    exact FinishGrow.fg_spec_relabel _ (fg_copy.1 ▸ hpf) hmal hre (Nat.le_refl _)
  rw [hc] at hp
  rw [← hf] at hfg
  intro σ h m ⟨hpre, hcap, hadd⟩
  have hlen : (reg m .rsi).toNat ≤ h.cap.toNat := hpre.2.2.2.1
  rw [← hr]
  refine (Reserve.reserve_alloc_relabel _ hp (FinishGrow.fgSpecQ_of_fgSpec hfg (Nat.dvd_refl 8)) hh (by omega) (by decide) (by decide)
    σ h m hpre (by omega) ?_).mono fun _ hs ↦ hs
  unfold Reserve.newCap
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ 8 = 1))]
  omega

end

#guard_axioms kReserve_fail

end ProverAsm.Layout.X64.GPowInit
