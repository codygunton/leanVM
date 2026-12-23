module

public import ProverAsm.Bus.X64.Sort.IpnP.Walks
public import ProverAsm.Bus.X64.Sort.IpnKey.Scan
public import ProverAsm.Heavy

/-!
# `ipnsort<(usize, Placement)>`'s reverse

The reverse's offsets as the code computes them (`ev_endS`, `ev_lastS`) and its walks (`revCode`, `KeyRev`'s).
-/

namespace ProverAsm.Bus.X64.Sort.IpnP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure0

set_option Elab.async false

@[expose] public section

/-- An element: `(usize, (variables, index))`. -/
abbrev T := Nat × Nat × Nat

section
variable [Kraken.Labels] {E : Env}

/-- The reverse's end offset. -/
theorem ev_endS {n : Nat} (h4 : E.vars 4 = BitVec.ofNat 64 n) (hn : 24 * n < 2 ^ 64) :
    endS.eval E = BitVec.ofNat 64 (24 * (n / 2)) := by
  show BinOp.apply .add .W64 (BinOp.apply .and .W64 (BinOp.apply .mul .W64 (E.vars 4) (BitVec.ofNat 64 4))
    (BitVec.ofNat 64 18446744073709551608)) (BinOp.apply .mul .W64 (BinOp.apply .and .W64
      (BinOp.apply .mul .W64 (E.vars 4) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 18446744073709551608))
      (BitVec.ofNat 64 2)) = _
  simp only [BinOp.apply, low_W64, ext_W64, h4]
  apply BitVec.eq_of_toNat_eq
  have h4n : (BitVec.ofNat 64 n * BitVec.ofNat 64 4).toNat = 4 * n := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hand : (BitVec.ofNat 64 n * BitVec.ofNat 64 4 &&& BitVec.ofNat 64 18446744073709551608).toNat = 8 * (n / 2) := by
    rw [BitVec.toNat_and, h4n, BitVec.toNat_ofNat, show 18446744073709551608 % 2 ^ 64 = 2 ^ 64 - 2 ^ 3 by decide,
      KeyRev.and_neg_pow _ 3 (by decide) (by omega)]
    omega
  rw [BitVec.toNat_add, BitVec.toNat_mul, hand, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Width.bits]
  omega

/-- The last element's offset. -/
theorem ev_lastS {n : Nat} (h4 : E.vars 4 = BitVec.ofNat 64 n) (hn : 24 * n < 2 ^ 64) (h1 : 1 ≤ n) :
    lastS.eval E = BitVec.ofNat 64 (24 * (n - 1)) := by
  show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.vars 4)
    (BinOp.apply .mul .W64 (E.vars 4) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 18446744073709551592) = _
  simp only [BinOp.apply, low_W64, ext_W64, h4]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

end

/-- **The reverse's code**, its walks checked by the kernel. -/
def revCode : KeyRev.RevCode key scanCode where
  h8 := by decide
  rvI := 43
  rvR := [(.rax, .var 23), (.rdx, .var 24), (.rcx, .var 25)]
  endS := endS
  lastS := lastS
  ev_endS _ _ h4 hn := ev_endS h4 hn
  ev_lastS _ _ h4 hn h1 := ev_lastS h4 hn h1
  wFin := ⟨_, _, wFin, okFinRet, wwFin0, okFinRv, wwFin1⟩
  wRv := ⟨_, _, wRv, okRvRv, wwRv0, swapW0, okRvRet, wwRv1, swapW1⟩

end

end ProverAsm.Bus.X64.Sort.IpnP
