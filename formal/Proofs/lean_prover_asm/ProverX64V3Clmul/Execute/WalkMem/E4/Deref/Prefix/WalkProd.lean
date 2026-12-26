module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.WalkLog
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.PowLoop
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.WalkLog
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.PowLoop
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the product's logarithm, the walks

From the product (4782), RBP `p`, RCX `g^o2`, R10 `o3`:

- `pProd` (4782, `sMul`): `p · g^o2` (`Field.Inv.mulT`) in RSI, RBX `o3`, the product's home slot
  past its bounds check (8340), at its tag byte (4809).
- `pTag2` (4809) and `pSlot2` (4818): the index's probe; a miss on to `GPow::log_miss` (4829), the
  product found to the `a3` check (4837) with its exponent in R14 below `MAX_CELLS`, else to
  `WildPointer` (7833).
- `pMiss2` (4829): `GPow::log_miss(&mut g, p · g^o2, MAX_CELLS)`; `pMissRet2` (4834): `None` to
  `WildPointer`, else the `a3` check, R14 the logarithm.
- `pA3` (4837): `a3 = fp + o3` below `MAX_CELLS` to the dispatch (4854), R10 `a3`; else
  `OutOfMemory` (4842, `Prefix.WalkLog`).
- `pWild2` (7833): `ExecError::new` for `WildPointer`; back (7845, `pWild2Ret`) the error exit.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (execErrorNewLabel)
open ProverX64V3Clmul.Hints (gpowLogMissLabel)
open ProverX64V3Clmul.Field.Inv (mulT)

@[expose] public section

/-- The product `p · g^o2`, RBP `p`, RCX `g^o2`. -/
def prodS : Sym := mulT (.reg .rbp) (.reg .rcx)

/-- The exponent below `MAX_CELLS`, as the product's probe tests it (`cmp $1, %eax`). -/
def small2C : SBool := .cmp .eq .W32 smallX (.lit 1)

/-- `GPow::log_miss`'s `None` (EAX not `1`). -/
def none2C : SBool := (SBool.cmp .eq .W32 (.reg .rax) (.lit 1)).not

end

set_option Elab.async false

sym_walk pProd := run code jt [4809, 8340] 4782 sMul
sym_walk pTag2 := run code jt [4818, 4829, 8291] 4809 (sTag .rdi .r12)
sym_walk pSlot2 := run code jt [4818, 4829, 4837, 7833] 4818 (sSlot .rcx .r12)
sym_walk pMiss2 := run code jt [] 4829 sNone
sym_walk pMissRet2 := run code jt [4837, 7833] 4834 sNone
sym_walk pA3 := run code jt [4842, 4854] 4837 sNone
sym_walk pWild2 := run code jt [] 7833 sNone
sym_walk pWild2Ret := run code jt [7658] 7845 sNone

/-- **The product** (4782): the bounds panic, or the tag byte (4809) with RAX the mask, RCX the slot
count, RDX the tag bit's shift, RDI the tags, R12 the product's home slot, RSI the product, RBX
`o3` (R10). -/
public theorem prod_leaves :
    run code jt [4809, 8340] 4782 sMul = some
      [⟨[(boundC prodS, true)], pProd.S0, .at 8340⟩,
       ⟨[(boundC prodS, false)], pProd.S1, .at 4809⟩] ∧
    Quiet pProd.S1 [.rbp, .r13, .r15] ∧ pProd.S1.reg .rsi = some prodS ∧
    pProd.S1.reg .rbx = some (.reg .r10) ∧ pProd.S1.reg .rax = some Modes.maskS ∧
    pProd.S1.reg .rcx = some (.load 2 88 8) ∧ pProd.S1.reg .rdx = some (shR prodS) ∧
    pProd.S1.reg .rdi = some (.load 2 104 8) ∧ pProd.S1.reg .r12 = some (homeR prodS) := by
  refine ⟨pProd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The product's tag byte** (4809): the bit clear to the miss (4829), no slots the panic, else
the loop (4818) with RCX the slots. -/
public theorem tag2_leaves :
    run code jt [4818, 4829, 8291] 4809 (sTag .rdi .r12) = some
      [⟨[(clearC .rdx, true)], pTag2.S0, .at 4829⟩,
       ⟨[(zeroC, true), (clearC .rdx, false)], pTag2.S1, .at 8291⟩,
       ⟨[(zeroC, false), (clearC .rdx, false)], pTag2.S2, .at 4818⟩] ∧
    Quiet pTag2.S0 [.rsi, .rbx, .rbp, .r13, .r15] ∧
    Quiet pTag2.S2 [.rax, .r12, .rsi, .rbx, .rbp, .r13, .r15] ∧
    pTag2.S2.reg .rcx = some (.load 2 80 8) := by
  refine ⟨pTag2, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The product's probe loop** (4818): an empty slot to the miss (4829); the product found, its
exponent in R14, to the `a3` check (4837) below `MAX_CELLS`, else to `WildPointer` (7833); else the
next slot. -/
public theorem slot2_leaves :
    run code jt [4818, 4829, 4837, 7833] 4818 (sSlot .rcx .r12) = some
      [⟨[(emptyC, true)], pSlot2.S0, .at 4829⟩,
       ⟨[(small2C, true), (keyC (.reg .rsi), true), (emptyC, false)], pSlot2.S1, .at 4837⟩,
       ⟨[(small2C, false), (keyC (.reg .rsi), true), (emptyC, false)], pSlot2.S1, .at 7833⟩,
       ⟨[(keyC (.reg .rsi), false), (emptyC, false)], pSlot2.S2, .at 4818⟩] ∧
    Quiet pSlot2.S0 [.rsi, .rbx, .rbp, .r13, .r15] ∧
    (Quiet pSlot2.S1 [.rsi, .rbx, .rbp, .r13, .r15] ∧ pSlot2.S1.reg .r14 = some (.load 5 8 4) ∧
      ∀ p ∈ ([] : List (Reg64 × Nat)), pSlot2.S1.reg p.1 = some (.load 0 (p.2 + 8) 8)) ∧
    Quiet pSlot2.S2 [.rax, .rcx, .rsi, .rbx, .rbp, .r13, .r15] ∧ pSlot2.S2.reg .r12 = some nextS := by
  refine ⟨pSlot2, ?_, ⟨?_, ?_, by simp⟩, ?_, ?_⟩ <;> decide +kernel

/-- **`GPow::log_miss`'s call for the product** (4829): the return address at `R - 8`; RDI the
`Mem`'s `48`, RSI kept (the product), RDX `MAX_CELLS`. Back (4834): `None` to `WildPointer`
(7833), else the `a3` check (4837), R14 the logarithm. -/
public theorem miss2_leaves :
    writesWithin pMiss2.S0 [(0, 0, 8)] = true ∧ pMiss2.S0.reg .rsp = some (.ptr 0 0) ∧
    pMiss2.S0.reg .rdi = some (.ptr 2 48) ∧ pMiss2.S0.reg .rdx = some (.lit 268435456) ∧
    (∀ r ∈ [Reg64.rsi, .rbx, .rbp, .r13, .r15], pMiss2.S0.reg r = some (.reg r)) ∧
    run code jt [] 4829 sNone = some [⟨[], pMiss2.S0, .call gpowLogMissLabel 4834⟩] ∧
    run code jt [4837, 7833] 4834 sNone = some
      [⟨[(none2C, true)], pMissRet2.S0, .at 7833⟩, ⟨[(none2C, false)], pMissRet2.S0, .at 4837⟩] ∧
    Quiet pMissRet2.S0 [.rbx, .rbp, .r13, .r15] ∧
    pMissRet2.S0.reg .r14 = some (.un .trunc .W32 (.reg .rdx)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, pMiss2, pMissRet2, ?_, ?_⟩ <;> decide +kernel

/-- **The `a3` check** (4837), RBX `o3`: below `MAX_CELLS` to the dispatch (4854), R10 `a3`; else
`OutOfMemory` (4842). -/
public theorem a3_leaves :
    run code jt [4842, 4854] 4837 sNone = some
      [⟨[(a3C .rbx, true)], pA3.S0, .at 4854⟩, ⟨[(a3C .rbx, false)], pA3.S0, .at 4842⟩] ∧
    Quiet pA3.S0 [.rbx, .rbp, .r13, .r14, .r15] ∧ pA3.S0.reg .r10 = some (a3S .rbx) := by
  refine ⟨pA3, ?_, ?_⟩ <;> decide +kernel

/-- **`WildPointer` for the product** (7833): `ExecError::new`'s call; back (7845), the error
exit. -/
public theorem wild2_leaves :
    run code jt [] 7833 sNone = some [⟨[], pWild2.S0, .call execErrorNewLabel 7845⟩] ∧
    ErrCallLeaf pWild2.S0 40 1 wildLim ∧
    ((run code jt [7658] 7845 (errRetS false)).getD []).all errRetLeaf = true := by
  refine ⟨pWild2, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  rotate_right
  · rw [show errRetS false = sNone from rfl, pWild2Ret]; decide +kernel
  all_goals decide +kernel

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
