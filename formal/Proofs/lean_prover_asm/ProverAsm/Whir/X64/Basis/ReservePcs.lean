module

public import ProverAsm.Runtime.X64.ReserveCap
public import ProverAsm.Runtime.X64.AllocStop
public import ProverX64V3Clmul.Hints.Grow
public import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal2
public meta import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal2
import ProverAsm.Heavy

/-!
# `pcs`'s `do_reserve_and_handle` and `finish_grow` for small alignments

`pcs`'s copy of `do_reserve_and_handle` is `lean_vm_core`'s code with its labels renamed (`pcs_copy`). Its `finish_grow`
has another code. For an alignment that divides 8 it calls `malloc` or `realloc` only: `fg_pcs` is its contract in the
program's own run, from `Hints.GrowProof.fg_run`.

`reserve_pcs`: the copy returns grown as `GrownCap`, or stops at a failed allocation (`AllocStop`). The runtime's
contracts enter as `(seqCfg rt).OkW` (`seq_ok`).
-/

namespace ProverAsm.Whir.X64.Basis

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64 ProverAsm.Runtime.X64.Reserve ProverAsm.Runtime.X64.GrowOneCopies
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

set_option Elab.async false

public section

/-- `RawVecInner::reserve::do_reserve_and_handle::<Global>`, `pcs`'s. -/
@[expose] def pcsReserveSym : Label :=
  "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handle\
NtNtBa_5alloc6GlobalECs1Q7I9Pn6ABD_14pcs_x86v3clmul"

/-- **`pcs`'s `do_reserve_and_handle` is `lean_vm_core`'s**, its labels renamed. -/
theorem pcs_copy :
    ProverX64V3Clmul.Std.AllocGlobal2.code =
        ProverX64V3Clmul.Runtime.ReserveCore.code.map
          (relabel (relabelOf ProverX64V3Clmul.Runtime.ReserveCore.code ProverX64V3Clmul.Std.AllocGlobal2.code)) ∧
      relabelOf ProverX64V3Clmul.Runtime.ReserveCore.code ProverX64V3Clmul.Std.AllocGlobal2.code coreReserveSym =
        pcsReserveSym ∧
      relabelOf ProverX64V3Clmul.Runtime.ReserveCore.code ProverX64V3Clmul.Std.AllocGlobal2.code FinishGrow.fgSym =
        pcsFgSym ∧
      relabelOf ProverX64V3Clmul.Runtime.ReserveCore.code ProverX64V3Clmul.Std.AllocGlobal2.code handleErrorSym =
        handleErrorSym := by
  heavy_decide

variable [Host] {rt : Runtime} {k kf : Nat} {S Sr size : Nat}

/-- **`pcs`'s `finish_grow`** for an alignment of at most 8, in the program's own run. -/
theorem fg_pcs (hC : (seqCfg rt).OkW) (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hSb : rt.budget ≤ Sr) (hS : Sr + 80 ≤ S) : FinishGrow.FgSpec pcsFgSym rt S size := fun σ m hpre ↦
  ProverX64V3Clmul.Hints.GrowProof.fg_run hC hpf hSb hS σ m
    ⟨hpre.al, fun _ _ ↦ trivial, fun _ _ _ ↦ ⟨trivial, trivial⟩⟩

/-- **`pcs`'s `do_reserve_and_handle`**, for elements of `size` bytes aligned to a divisor of 8, with 128 bytes of
stack more than the allocator's: it returns grown, or stops at a failed allocation. -/
theorem reserve_pcs (hC : (seqCfg rt).OkW) (hp : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hSb : rt.budget ≤ Sr)
    (hS : Sr + 128 ≤ S) (hsize : 0 < size) {align : Nat} (hdvd : align ∣ 8) (h0 : 0 < align) (σ : RtState) (h : VecHdr)
    (m : MachineData) (hpre : ReservePreFor size align true rt S σ h m)
    (hB1 : (reg m .rsi).toNat + (reg m .rdx).toNat < 2 ^ 64)
    (hB2 : size * newCap (reg m .rsi).toNat (reg m .rdx).toNat h.cap.toNat size + align ≤ 2 ^ 63) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      GrownCap size align rt S σ h m st.data) ∨ AllocStop st) ⟨m, Kraken.label! pcsReserveSym⟩ := by
  obtain ⟨hc, hr, hf, hh⟩ := pcs_copy
  have hfg : FinishGrow.FgSpec pcsFgSym rt (Sr + 80) size := fg_pcs hC hpf hSb (Nat.le_refl _)
  rw [← hr]
  exact (reserve_cap_relabel _ (hc ▸ hp) (FinishGrow.fgSpecQ_of_fgSpec (hf ▸ hfg) hdvd) hh (by omega) hsize h0 σ h m hpre
    hB1 hB2).mono fun _ hs ↦ hs.imp_right .inr

end

#guard_axioms reserve_pcs

end ProverAsm.Whir.X64.Basis
