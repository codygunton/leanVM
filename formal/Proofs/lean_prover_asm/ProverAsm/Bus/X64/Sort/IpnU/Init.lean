module

public import ProverAsm.Bus.X64.Sort.IpnU.Facts

/-!
# `ipnsort<usize>`: the reverse's first block

`rv_init`: from a strictly descending run over the whole slice, the ghosts `σ2` gives.
-/

namespace ProverAsm.Bus.X64.Sort.IpnU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Std.UsizeLt

set_option Elab.async false

@[expose] public section


section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}

/-- **The reverse's first block's facts**, from a strictly descending run over the whole slice: the ghosts `σ2`
gives. -/
theorem rv_init (hpre : Pre elem rt S σ xs m0) {E : Env} (e5 : E.vars 5 = reg m0 .rdi)
    (e4 : E.vars 4 = BitVec.ofNat 64 xs.length) {d : MachineData} (hdf : d.df = false) (hinv : rt.Inv σ d.dmem)
    (hdesc : Desc elem xs xs.length) (hv : ElemsAt UsizeAt 8 d.dmem (reg m0 .rdi) xs) :
    PRv rt σ xs m0 (gOf σ2 E) d := by
  obtain ⟨hnw, h60, hn⟩ := slice_ends hpre
  have hend := ev_endS (E := E) e5 e4
  have hhalf : halfS.eval E = BitVec.ofNat 64 (xs.length / 2) := by
    show (Sym.bin .shr .W64 (.var 4) (.lit 1)).eval E = _
    rw [ev_shr _ _ rfl, ev_var, e4]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (show xs.length < 2 ^ 64 by omega)]
    omega
  refine ⟨hdf, hinv, hdesc, 0, by omega, by rw [Nat.mul_zero, revK_zero]; exact hv,
    by rw [Nat.mul_zero]; rfl, ?_, hhalf, ?_, ?_, ?_, ?_,
    ?_⟩
  · show (Sym.bin .add .W64 (.lit 18446744073709551584) endS).eval E = _
    rw [ev_add, ev_lit, hend]
    bv_ring
  · show (Sym.bin .and .W64 (.lit 576460752303423480) halfS).eval E = _
    rw [ev_and, ev_lit, hhalf]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.and_comm,
      Nat.mod_eq_of_lt (show xs.length / 2 < 2 ^ 64 by omega),
      show 576460752303423480 % 2 ^ 64 = 2 ^ 59 - 8 by decide, and_mask _ _ (by omega) (by decide)]
    omega
  · show (Sym.un .neg .W64 (.bin .and .W64 halfS (.lit 18446744073709551608))).eval E = _
    rw [ev_neg, ev_and, ev_lit, hhalf]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show xs.length / 2 < 2 ^ 64 by omega),
      show 18446744073709551608 % 2 ^ 64 = 2 ^ 64 - 8 by decide, and_mask _ _ (by omega) (by decide)]
    omega
  · show (Sym.bin .add .W64 (.var 5) (.lit 32)).eval E = _
    rw [ev_add, ev_var, ev_lit, e5]
  · show E.vars 5 = _
    rw [e5]; exact (BitVec.add_zero _).symm
  · show (Sym.bin .add .W64 (.lit 18446744073709551552) endS).eval E = _
    rw [ev_add, ev_lit, hend]
    bv_ring

end

end

end ProverAsm.Bus.X64.Sort.IpnU
