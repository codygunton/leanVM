module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Stage
public import ProverX64V3Clmul.Field.Inv.Asm
public import ProverX64V3Clmul.Pool.GPowers.Seed
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Stage
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): `g^o2` by squaring

`F64::pow(g, o2)` inlined (4733–4782), square-and-multiply on the exponent, low bit first: RAX the
exponent (RDX its high word, `0`), RCX the result from `1`, RSI the base from `g = 2`.

- `pPow0` (4733): `o2 = 0` (EBX), RCX `1`, on to the product (4782); else the loop's start (4766).
- `pMul` (4766, `sMul`): the exponent's low bit set, RCX times RSI (`Field.Inv.mulT`, the lookup
  `.LCPI484_1` and the reduction constant `27` at `128(%rsp)`).
- `pSqr` (4742): RSI squared (`Field.Inv.sqT`), the exponent halved; `0`, the product (4782).

`pow_loop`: from 4766 the loop ends at 4782 with RCX `powAcc r b e` (`Pool.GPowers.powAcc`), so
from 4733 RCX is `g^o2` (`pow_entry`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Field.Inv (sqT mulT spillLo spillHi eval_sqT eval_mulT sqP_eq)
open ProverX64V3Clmul.Pool.GPowers (powAcc powAcc_zero powAcc_pos shrd_zero bit0_apply half_apply)
open LeanVM.Semantics (DerefMode)

@[expose] public section

/-- At the product's multiplication (4766): region `5` the lookup `.LCPI484_1` (16-aligned); the
reduction constant's words at `128(%rsp)`. -/
def sMul : SState :=
  handlerS [16] [5] [] (spillWords 5 ++ c27Words) [] [(lcpiLabel, 5)] [alignFact 5 16]

/-- The registers the loop keeps. -/
def powKept : List Reg64 := [.rbx, .rbp, .r10, .r12, .r13, .r14, .r15]

end

set_option Elab.async false

sym_walk pPow0 := run code jt [4766, 4782] 4733 sNone
sym_walk pMul := run code jt [4742] 4766 sMul
sym_walk pSqr := run code jt [4766, 4782] 4742 sNone

/-- **The loop's walks**: no store, RSP `R`, `powKept` kept; `pPow0`: RCX `1`, and on to the loop
RAX `o2`, RDX `0`, RSI `2`; `pMul`: RCX unchanged or `mulT`; `pSqr`: RSI `sqT`, RAX and RDX the
exponent halved. -/
public theorem pow_leaves :
    (pPow0.S0.mem = [] ∧ pPow0.S0.reg .rsp = some (.ptr 0 8) ∧ pPow0.S0.reg .rcx = some (.lit 1) ∧
      ∀ r ∈ powKept, pPow0.S0.reg r = some (.reg r)) ∧
    (pPow0.S1.mem = [] ∧ pPow0.S1.reg .rsp = some (.ptr 0 8) ∧ pPow0.S1.reg .rcx = some (.lit 1) ∧
      pPow0.S1.reg .rax = some (.un .trunc .W32 (.reg .rbx)) ∧ pPow0.S1.reg .rdx = some (.lit 0) ∧
      pPow0.S1.reg .rsi = some (.lit 2) ∧ ∀ r ∈ powKept, pPow0.S1.reg r = some (.reg r)) ∧
    (pMul.S0.mem = [] ∧ pMul.S0.reg .rsp = some (.ptr 0 8) ∧
      ∀ r ∈ [Reg64.rax, .rcx, .rdx, .rsi] ++ powKept, pMul.S0.reg r = some (.reg r)) ∧
    (pMul.S1.mem = [] ∧ pMul.S1.reg .rsp = some (.ptr 0 8) ∧
      pMul.S1.reg .rcx = some (mulT (.reg .rcx) (.reg .rsi)) ∧
      ∀ r ∈ [Reg64.rax, .rdx, .rsi] ++ powKept, pMul.S1.reg r = some (.reg r)) ∧
    (pSqr.S0.mem = [] ∧ pSqr.S0.reg .rsp = some (.ptr 0 8) ∧
      pSqr.S0.reg .rsi = some (sqT (.reg .rsi)) ∧
      pSqr.S0.reg .rax = some (.tern .shrd .W64 (.reg .rax) (.reg .rdx) (.lit 1)) ∧
      pSqr.S0.reg .rdx = some (.bin .shr .W64 (.reg .rdx) (.lit 1)) ∧
      ∀ r ∈ [Reg64.rcx] ++ powKept, pSqr.S0.reg r = some (.reg r)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The loop's conditions: `o2`'s zero test, the low bit, the halved exponent's zero test. -/
public theorem pow_conds :
    run code jt [4766, 4782] 4733 sNone = some
      [⟨[(.cmp .eq .W32 (.bin .and .W32 (.reg .rbx) (.reg .rbx)) (.lit 0), true)], pPow0.S0, .at 4782⟩,
       ⟨[(.cmp .eq .W32 (.bin .and .W32 (.reg .rbx) (.reg .rbx)) (.lit 0), false)], pPow0.S1, .at 4766⟩] ∧
    run code jt [4742] 4766 sMul = some
      [⟨[(.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0), true)], pMul.S0, .at 4742⟩,
       ⟨[(.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0), false)], pMul.S1, .at 4742⟩] ∧
    run code jt [4766, 4782] 4742 sNone = some
      [⟨[(.cmp .eq .W64 (.bin .or .W64 (.tern .shrd .W64 (.reg .rax) (.reg .rdx) (.lit 1))
          (.bin .shr .W64 (.reg .rdx) (.lit 1))) (.lit 0), true)], pSqr.S0, .at 4782⟩,
       ⟨[(.cmp .eq .W64 (.bin .or .W64 (.tern .shrd .W64 (.reg .rax) (.reg .rdx) (.lit 1))
          (.bin .shr .W64 (.reg .rdx) (.lit 1))) (.lit 0), false)], pSqr.S0, .at 4766⟩] :=
  ⟨pPow0, pMul, pSqr⟩

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
