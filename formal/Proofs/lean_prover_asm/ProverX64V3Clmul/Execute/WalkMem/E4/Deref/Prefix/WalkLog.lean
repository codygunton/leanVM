module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Err
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.PowSyms
public import ProverX64V3Clmul.Execute.WalkMem.Callees
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Err
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the pointer's logarithm, the walks

From the pointer (3451), `p`'s lanes in RBP, `96(%rsp)` and R15:

- `pPtr` (3451): `p`'s upper limbs nonzero, `ExecError::new` for `WildPointer` (tag `1`, back at
  7347, `pWildRet`); else the home slot of `p` in the g-power index (`homeR`), past its bounds
  check (8279), at its tag byte (3470).
- `pTag` (3470) and `pSlot` (3479): the index's probe; a miss on to `GPow::log_miss` (3634), `p`
  found to the `a2` check (3643) with its exponent below `MAX_CELLS`, else to the product (4733).
- `pMiss` (3634): `GPow::log_miss(&mut g, p, MAX_CELLS)`; `pMissRet` (3640): `None` to the product,
  else the `a2` check.
- `pA2` (3643): `a2 = b + o2` past `MAX_CELLS` to the product (4733); else `a3 = fp + o3`: past
  `MAX_CELLS`, `ExecError::new` for `OutOfMemory` (4842, `pOomA3`, back at 4850, `pOomA3Ret`);
  else the mode's dispatch (4854).

The leaves' terms (`clearC`, `keyC`, `homeR`, …) are shared with the product's walks
(`Prefix.WalkProd`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (execErrorNewLabel)
open ProverX64V3Clmul.Hints (gpowLogMissLabel)

@[expose] public section

/-! ## The leaves' terms -/

/-- `Index::home`'s mix of `x`: bits `32` on of its product by `0x9E3779B97F4A7C15`. -/
def mixR (x : Sym) : Sym :=
  .bin .shr .W64 (.bin .mul .W64 x (.lit 11400714819323198485)) (.lit 32)

/-- The home slot of `x` in the `Mem`'s index: the mix masked by `n - 1` in 32 bits. -/
def homeR (x : Sym) : Sym := .bin .and .W32 (.un .trunc .W32 Modes.maskS) (mixR x)

/-- The tag bit's shift: the mix past the slot count's bits. -/
def shR (x : Sym) : Sym := .bin .shr .W64 (mixR x) (.un .ctz .W64 (.load 2 88 8))

/-- `p`'s upper limbs (R15, `96(%rsp)`) not both zero. -/
def wildC : SBool := (SBool.cmp .eq .W64 (.bin .or .W64 (.reg .r15) (.load 0 104 8)) (.lit 0)).not

/-- The home slot of `x` past the tags' length (`112`): the bounds check's panic. -/
def boundC (x : Sym) : SBool := (SBool.cmp .ult .W64 (homeR x) (.load 2 112 8)).not

/-- The tag bit clear: bit `r & 7` of the tag byte (region `5`), `r` the tag bit's shift. -/
def clearC (r : Reg64) : SBool :=
  (SBool.cmp .bit .W32 (.un (.zext .W8) .W32 (.load 5 0 1)) (.bin .and .W32 (.reg r) (.lit 7))).not

/-- No slots (RCX the slot count). -/
def zeroC : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx)) (.lit 0)

/-- The slot (region `5`) empty: its key zero. -/
def emptyC : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 5 0 8) (.load 5 0 8)) (.lit 0)

/-- The slot's key is `y`. -/
def keyC (y : Sym) : SBool := .cmp .eq .W64 (.load 5 0 8) y

/-- The slot's exponent below `MAX_CELLS`, as `setb` leaves it in AL. -/
def smallX : Sym :=
  .bin .merge .W8 (.lit 0)
    (.ite (.cmp .ult .W32 (.load 5 8 4) (.lit 268435456)) (.lit 1) (.lit 0))

/-- The exponent below `MAX_CELLS`, as the pointer's probe tests it (`test $1, %al`). -/
def small1C : SBool := (SBool.cmp .eq .W8 (.bin .and .W8 smallX (.lit 1)) (.lit 0)).not

/-- `GPow::log_miss`'s `None` (AL's bit `0` clear). -/
def noneC : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0)

/-- `a2 = b + o2`, the logarithm in EDX, `o2` in EBX. -/
def a2S : Sym := .bin .add .W64 (.un .trunc .W32 (.reg .rdx)) (.un .trunc .W32 (.reg .rbx))

/-- `a2` past `MAX_CELLS - 1`. -/
def bigC : SBool :=
  (SBool.cmp .ult .W64 a2S (.lit 268435455)).not.and (SBool.cmp .eq .W64 a2S (.lit 268435455)).not

/-- `a3 = fp + o3`, `fp` at `48(%rsp)`, `o3` in register `r`. -/
def a3S (r : Reg64) : Sym := .bin .add .W64 (.load 0 56 8) (.reg r)

/-- `a3` below `MAX_CELLS`. -/
def a3C (r : Reg64) : SBool := SBool.cmp .ult .W64 (a3S r) (.lit 268435456)

/-- The probe's next slot: `(i + 1) & (n - 1)`, R12 `i`, RAX `n - 1`. -/
def nextS : Sym := .bin .and .W64 (.bin .add .W64 (.reg .r12) (.lit 1)) (.reg .rax)

/-- **A quiet leaf**: no store, RSP `R`, the registers `ks` kept. -/
def Quiet (S : SState) (ks : List Reg64) : Prop :=
  S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ ks, S.reg r = some (.reg r)

instance (S : SState) (ks : List Reg64) : Decidable (Quiet S ks) := by
  unfold Quiet; infer_instance

/-- `WildPointer`'s spills: the tag at `464(%rsp)`, `p`'s limbs at `472(%rsp)`. -/
def wildLim : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 472, 476), (0, 480, 504)]

/-- `OutOfMemory`'s spill: the tag at `464(%rsp)`. -/
def oomLim : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 472, 476)]

end

set_option Elab.async false

/-! ## The walks -/

sym_walk pPtr := run code jt [3470, 8279] 3451 sNone
sym_walk pWildRet := run code jt [7658] 7347 s7347
sym_walk pTag := run code jt [3479, 3634, 8291] 3470 (sTag .rsi .r12)
sym_walk pSlot := run code jt [3479, 3634, 3643, 4733] 3479 (sSlot .rcx .r12)
sym_walk pMiss := run code jt [] 3634 sNone
sym_walk pMissRet := run code jt [3643, 4733] 3640 sNone
sym_walk pA2 := run code jt [4733, 4842, 4854] 3643 sNone
sym_walk pOomA3 := run code jt [] 4842 sNone
sym_walk pOomA3Ret := run code jt [7658, 4854] 4850 sNone

/-! ## Their leaves -/

/-- **The pointer** (3451): `WildPointer`'s call (`wildC`), the bounds panic, or the tag byte
(3470) with RAX the mask, RCX the slot count, RDX the tag bit's shift, RSI the tags, R12 `p`'s
home slot. -/
public theorem ptr_leaves :
    run code jt [3470, 8279] 3451 sNone = some
      [⟨[(wildC, true)], pPtr.S0, .call execErrorNewLabel 7347⟩,
       ⟨[(boundC (.reg .rbp), true), (wildC, false)], pPtr.S1, .at 8279⟩,
       ⟨[(boundC (.reg .rbp), false), (wildC, false)], pPtr.S2, .at 3470⟩] ∧
    ErrCallLeaf pPtr.S0 40 1 wildLim ∧
    Quiet pPtr.S2 [.rbx, .rbp, .r13, .r15] ∧ pPtr.S2.reg .rax = some Modes.maskS ∧
    pPtr.S2.reg .rcx = some (.load 2 88 8) ∧ pPtr.S2.reg .rdx = some (shR (.reg .rbp)) ∧
    pPtr.S2.reg .rsi = some (.load 2 104 8) ∧ pPtr.S2.reg .r12 = some (homeR (.reg .rbp)) := by
  refine ⟨pPtr, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The return from `ExecError::new` for `WildPointer` (7347): its leaves `errRetLeaf`s. -/
public theorem wildRet_leaves :
    ((run code jt [7658] 7347 (errRetS true)).getD []).all errRetLeaf = true := by
  rw [show errRetS true = s7347 from rfl, pWildRet]; decide +kernel

/-- **The tag byte** (3470): the bit clear to the miss (3634), no slots the panic, else the loop
(3479) with RCX the slots. -/
public theorem tag_leaves :
    run code jt [3479, 3634, 8291] 3470 (sTag .rsi .r12) = some
      [⟨[(clearC .rdx, true)], pTag.S0, .at 3634⟩,
       ⟨[(zeroC, true), (clearC .rdx, false)], pTag.S1, .at 8291⟩,
       ⟨[(zeroC, false), (clearC .rdx, false)], pTag.S2, .at 3479⟩] ∧
    Quiet pTag.S0 [.rbx, .rbp, .r13, .r15] ∧
    Quiet pTag.S2 [.rax, .r12, .rbx, .rbp, .r13, .r15] ∧ pTag.S2.reg .rcx = some (.load 2 80 8) := by
  refine ⟨pTag, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The probe loop** (3479): an empty slot to the miss (3634); `p` found, its exponent in RDX and
`o3` in R10, to the `a2` check (3643) below `MAX_CELLS`, else to the product (4733) (one state);
else the next slot. -/
public theorem slot_leaves :
    run code jt [3479, 3634, 3643, 4733] 3479 (sSlot .rcx .r12) = some
      [⟨[(emptyC, true)], pSlot.S0, .at 3634⟩,
       ⟨[(small1C, true), (keyC (.reg .rbp), true), (emptyC, false)], pSlot.S1, .at 3643⟩,
       ⟨[(small1C, false), (keyC (.reg .rbp), true), (emptyC, false)], pSlot.S1, .at 4733⟩,
       ⟨[(keyC (.reg .rbp), false), (emptyC, false)], pSlot.S2, .at 3479⟩] ∧
    Quiet pSlot.S0 [.rbx, .rbp, .r13, .r15] ∧
    (Quiet pSlot.S1 [.rbx, .rbp, .r13, .r15] ∧ pSlot.S1.reg .rdx = some (.load 5 8 4) ∧
      ∀ p ∈ [(Reg64.r10, 112)], pSlot.S1.reg p.1 = some (.load 0 (p.2 + 8) 8)) ∧
    Quiet pSlot.S2 [.rax, .rcx, .rbx, .rbp, .r13, .r15] ∧ pSlot.S2.reg .r12 = some nextS := by
  refine ⟨pSlot, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> decide +kernel

/-- **`GPow::log_miss`'s call** (3634): the return address at `R - 8`; RDI the `Mem`'s `48`, RSI
RBP, RDX `MAX_CELLS`; RBX, RBP, R13, R15 kept. Back (3640): `None` to the product (4733), else
the `a2` check (3643); R10 `o3`, the rest kept. -/
public theorem miss_leaves :
    writesWithin pMiss.S0 [(0, 0, 8)] = true ∧ pMiss.S0.reg .rsp = some (.ptr 0 0) ∧
    pMiss.S0.reg .rdi = some (.ptr 2 48) ∧ pMiss.S0.reg .rsi = some (.reg .rbp) ∧
    pMiss.S0.reg .rdx = some (.lit 268435456) ∧
    (∀ r ∈ [Reg64.rbx, .rbp, .r13, .r15], pMiss.S0.reg r = some (.reg r)) ∧
    run code jt [] 3634 sNone = some [⟨[], pMiss.S0, .call gpowLogMissLabel 3640⟩] ∧
    run code jt [3643, 4733] 3640 sNone = some
      [⟨[(noneC, true)], pMissRet.S0, .at 4733⟩, ⟨[(noneC, false)], pMissRet.S0, .at 3643⟩] ∧
    Quiet pMissRet.S0 [.rax, .rdx, .rbx, .rbp, .r13, .r15] ∧
    pMissRet.S0.reg .r10 = some (.load 0 120 8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, pMiss, pMissRet, ?_, ?_⟩ <;> decide +kernel

/-- **The `a2` check** (3643): `a2` past `MAX_CELLS` to the product (4733), R10 kept; else `a3`
past it to `OutOfMemory` (4842), else the dispatch (4854); R14 `a2`, R10 `a3`. -/
public theorem a2_leaves :
    run code jt [4733, 4842, 4854] 3643 sNone = some
      [⟨[(bigC, true)], pA2.S0, .at 4733⟩,
       ⟨[((a3C .r10).not, true), (bigC, false)], pA2.S1, .at 4842⟩,
       ⟨[((a3C .r10).not, false), (bigC, false)], pA2.S1, .at 4854⟩] ∧
    Quiet pA2.S0 [.r10, .rbx, .rbp, .r13, .r15] ∧
    Quiet pA2.S1 [.rbx, .rbp, .r13, .r15] ∧ pA2.S1.reg .r14 = some a2S ∧
    pA2.S1.reg .r10 = some (a3S .r10) := by
  refine ⟨pA2, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **`OutOfMemory` for `a3`** (4842): `ExecError::new`'s call; back (4850), the error exit or the
niche. -/
public theorem oom_leaves :
    run code jt [] 4842 sNone = some [⟨[], pOomA3.S0, .call execErrorNewLabel 4850⟩] ∧
    ErrCallLeaf pOomA3.S0 72 6 oomLim ∧
    ((run code jt [7658, 4854] 4850 (errRetS false)).getD []).all errRetLeaf = true := by
  refine ⟨pOomA3, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  rotate_right
  · rw [show errRetS false = sNone from rfl, pOomA3Ret]; decide +kernel
  all_goals decide +kernel

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
