module

public import ProverX64V3Clmul.Execute.LibSpecs
public import ProverX64V3Clmul.Hints.Grow
public import ProverX64V3Clmul.Ntt.Transpose.Contract
public meta import ProverX64V3Clmul.Ntt.Transpose.Contract
public meta import ProverAsm.Runtime.X64.GrowOneCopies
public import ProverX64V3Clmul.Runtime.StopIn
import ProverX64V3Clmul.Runtime.StopAbort
public import ProverAsm.Runtime.X64.Reserve
public meta import ProverAsm.Runtime.X64.Reserve
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveCore
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveCore
public import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal2
public meta import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal2
import ProverAsm.Heavy

/-!
# `pcs`'s `do_reserve_and_handle`, for elements aligned to 8 bytes at most

`pcs`'s copy is `lean_vm_core`'s code with its labels renamed (`reserve_copy`), and it calls `pcs`'s own
`finish_grow`, which has other code than `lean_vm_core`'s (`GrowProof.fg_run`). `reserve_pcs_few`: below `2 ^ 52`
elements it returns with the list grown, or the process ends at a failed allocation.
-/

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Runtime.X64.FinishGrow (FgSpec fgSym fgSpecQ_of_fgSpec)
open ProverAsm.Statement.RawVec (coreReserveSym)
open ProverAsm.Runtime.X64.Reserve (handleErrorSym newCap reserve_alloc_relabel)
open ProverX64V3Clmul.Execute (LibSpecs)
open ProverX64V3Clmul.Ntt.Transpose (pcsReserveSym)
open ProverX64V3Clmul.Runtime (AllocAbort ReserveStopFor)

public section

/-- **`pcs`'s `do_reserve_and_handle` is `lean_vm_core`'s**, its labels renamed: its symbol, its `finish_grow`'s, and
the same `handle_error`. -/
theorem reserve_copy :
    ProverX64V3Clmul.Std.AllocGlobal2.code =
        ProverX64V3Clmul.Runtime.ReserveCore.code.map
          (relabel (relabelOf ProverX64V3Clmul.Runtime.ReserveCore.code ProverX64V3Clmul.Std.AllocGlobal2.code)) ∧
      relabelOf ProverX64V3Clmul.Runtime.ReserveCore.code ProverX64V3Clmul.Std.AllocGlobal2.code coreReserveSym =
        pcsReserveSym ∧
      relabelOf ProverX64V3Clmul.Runtime.ReserveCore.code ProverX64V3Clmul.Std.AllocGlobal2.code fgSym =
        GrowOneCopies.pcsFgSym ∧
      relabelOf ProverX64V3Clmul.Runtime.ReserveCore.code ProverX64V3Clmul.Std.AllocGlobal2.code handleErrorSym =
        handleErrorSym := by
  heavy_decide

variable [Host] {rt : Runtime} {S0 S k kf size align : Nat}

/-- **`pcs`'s `finish_grow`**, from the C library's contracts. -/
theorem finish_grow_pcs (hf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hL : LibSpecs rt S0) : FgSpec GrowOneCopies.pcsFgSym rt (S0 + 80) size := fun σ m hm ↦
  GrowProof.fg_run (C := seqCfg (rt.withBudget S0)) (.seq hL.seqOk) hf (Nat.le_refl S0) (Nat.le_refl _) σ m
    ⟨hm.al, ⟨fun _ _ ↦ trivial, fun _ _ _ ↦ ⟨trivial, trivial⟩⟩⟩

/-- **`pcs`'s `do_reserve_and_handle`, in bounds**: 128 bytes of stack above the allocator's. -/
theorem reserve_pcs_few (hp : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code k)
    (hf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hL : LibSpecs rt S0)
    (hS : S0 + 128 ≤ S) (hsize : 0 < size) (hs : size ≤ 2 ^ 8) (hdvd : align ∣ 8) (h0 : 0 < align) :
    ReserveStopFor AllocAbort pcsReserveSym size align rt S := by
  obtain ⟨hc, hr, hfg, hh⟩ := reserve_copy
  intro σ h m hm hcap hl
  rw [← hr]
  exact (reserve_alloc_relabel _ (hc ▸ hp) (hfg ▸ fgSpecQ_of_fgSpec (finish_grow_pcs hf hL) hdvd) hh (by omega) hsize
    h0 σ h m hm (by omega) (by
      have h1 : newCap (reg m .rsi).toNat (reg m .rdx).toNat h.cap.toNat size ≤ 2 ^ 53 := by
        unfold newCap
        split <;> omega
      have h2 := Nat.mul_le_mul hs h1
      have h3 := Nat.le_of_dvd (by decide) hdvd
      omega)).mono fun _ h ↦ h.imp_right fun h ↦ .of_raw h.1 h.2.1 h.2.2

end

#guard_axioms reserve_pcs_few

end ProverX64V3Clmul.Hints
