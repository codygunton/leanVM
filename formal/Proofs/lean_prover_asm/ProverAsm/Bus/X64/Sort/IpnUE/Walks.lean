module

public import ProverAsm.Bus.X64.Sort.KeyRev
public import ProverAsm.Contract.Sort.Pcs
public import Bridge.ProverX64V3Clmul.Code.Whir.TransposeForwardNttSparseExtClosure0Closure0
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.KeyRev
public meta import Bridge.ProverX64V3Clmul.Code.Whir.TransposeForwardNttSparseExtClosure0Closure0

/-!
# `ipnsort<(usize, F192)>`'s walks

`transpose_forward_ntt_sparse_ext`'s `nonzeros.sort_unstable_by_key(|&(p, _)| p)`, as the ingested code
`ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure0.code`: 32-byte elements, the key the word at `0`
(`key`, its scan's compare `elem`). The scan's cuts are `IpnKey`'s (`scanCode`), at directives 9, 20 and 33; the
reverse's `KeyRev`'s (`rv`, at 43): the offsets in RCX and RSI, the end in RAX, one 32-byte `vmovups` each way.
-/

namespace ProverAsm.Bus.X64.Sort.IpnUE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure0

set_option Elab.async false

@[expose] public section

/-- The elements: `(usize, F192)`, by the `usize`. -/
def key : KeyElem (Nat × LeanVM.Parameters.E) 32 0 where
  dflt := (0, 0)
  At := UsizeEAt
  key x := x.1
  moves := usizeEAt_moves
  keyAt _ a _ h := by rw [show off a 0 = a from BitVec.add_zero a]; exact h.1
  mapped := usizeEAt_mapped
  hko := by decide

/-- The scan's compare, by the `usize`. -/
def elem : ScanElem (Nat × LeanVM.Parameters.E) 32 := key.scan

/-- The reverse's swap: the offsets in RCX and RSI, the end in RAX. -/
abbrev rv : Cut2 := KeyRev.rvCut 32 43 [(.rax, .var 23), (.rcx, .var 24), (.rsi, .var 25)]

/-- The cuts' directives. -/
def cuts : List Nat := [1, 9, 20, 33, 43]

sym_walk wEntry := run code jumpTargets cuts (entry keyShape).i (entry keyShape).S

sym_walk wC0 := run code jumpTargets cuts (c0 keyShape 32).i (c0 keyShape 32).S

sym_walk wDn := run code jumpTargets cuts (dn keyShape).i (dn keyShape).S

sym_walk wUp := run code jumpTargets cuts (up keyShape).i (up keyShape).S

sym_walk wFin := run code jumpTargets cuts (fin keyShape).i (fin keyShape).S

sym_walk wRv := run code jumpTargets cuts rv.i rv.S

/-! ## The reverse's offsets -/

/-- The reverse's end offset `32 (n / 2)`, as the code computes it: `n << 4` with its low five bits cleared. -/
def endS : Sym := .bin .and .W64 (.bin .shl .W64 (.var 4) (.lit 4)) (.lit 18446744073709551584)

/-- The last element's offset `32 (n - 1)`, as the code computes it. -/
def lastS : Sym := .bin .add .W64 (.lit 18446744073709551584) (.bin .shl .W64 (.var 4) (.lit 5))

/-! ## The edges' checks, by the kernel on the walks' states -/

theorem okFinRet : exitOk elem.H.F (fin elem.H).toCut wFin.S0 (.var 16) [] = true := by decide +kernel
theorem okFinRv : edgeOk2 (KeyRev.σ2 endS lastS) (fin elem.H) rv 1 wFin.S1 [] = true := by decide +kernel
theorem okRvRv : edgeOk2 (KeyRev.σ3 32) rv rv 1 wRv.S0 (KeyRev.swapLim 32) = true := by decide +kernel
theorem okRvRet : exitOk 0 rv.toCut wRv.S1 (.var 16) (KeyRev.swapLim 32) = true := by decide +kernel
theorem wwFin0 : writesWithin wFin.S0 [] = true := by decide +kernel
theorem wwFin1 : writesWithin wFin.S1 [] = true := by decide +kernel
theorem wwRv0 : writesWithin wRv.S0 (KeyRev.swapLim 32) = true := by decide +kernel
theorem wwRv1 : writesWithin wRv.S1 (KeyRev.swapLim 32) = true := by decide +kernel
theorem swapW0 : KeyRev.swapOk 32 wRv.S0 = true := by decide +kernel
theorem swapW1 : KeyRev.swapOk 32 wRv.S1 = true := by decide +kernel

/-- **The scan's code**, its walks checked by the kernel. -/
def scanCode : ScanCode elem where
  code := code
  jt := jumpTargets
  cuts := cuts
  ql := quicksortUsizeELabel
  wE := ⟨_, wEntry, by decide +kernel, by decide +kernel⟩
  wC0 := ⟨_, wC0, by decide +kernel, by decide +kernel, by decide +kernel⟩
  wScan
    | true => ⟨_, _, _, wDn, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel⟩
    | false => ⟨_, _, _, wUp, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel⟩

end

end ProverAsm.Bus.X64.Sort.IpnUE
