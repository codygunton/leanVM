module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.WalkProd
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.IdxLook
public import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.Kit
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.Walks
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.Walks
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.WalkProd
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.GetWord
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `AllocDyn` hint (x86-64): the walks

`RHint::AllocDyn { ptr, size }` (`execute.rs:1094`): `sz = in_k(m.get(at(fp, size)?))?`,
`n = g_log_below(sz, MAX_CELLS)` or `NotAGPower`, then the allocation of `n` cells (`.LBB484_405`,
2450). From the dispatch (`.LBB484_79`, 517), R15 `ptr`, R13 `size`; the cell is computed in 64
bits (`movq`), so `Mem::get` is `E2.get_wordK`'s `wide` case. The three faults write
`ExecError::new`'s result to slots `464`, `144` and `752`, the fault at slot `1024`, and leave by
`.LBB484_1065` (7307), which copies slot `752` to the result (`BitsBase.fault_exitG`).

| walk | from | what |
|---|---|---|
| `dE` | 517 | the cell `fp + size`: past `MAX_CELLS` to 1213, else `Mem::get` (522) |
| `dO`, `dOr` | 1213, 1221 | `ExecError::new` (`OutOfMemory`) into slot `464`, then the error exit; the `Ok` niche to 2450 |
| `dG0`, `dGH`, `dGM` | 522, 524, 2409 | `Mem::get` (`wide`), to the `cmove`'s cut 2415 |
| `dW` | 2415 | `in_k`: not in `K` to 2421; else the key (RBX), its home slot's bounds panic (8279), its tag byte (2842) |
| `dN`, `dNr` | 2421, 2434 | `NotInK`: `ExecError::new` into slot `144`, then the error exit |
| `dT`, `dL` | 2842, 2850 | the index's probe: a miss (2870); the key found, its exponent to R13, below `MAX_CELLS` to 2450, else 2880 |
| `dM`, `dR` | 2870, 2876 | `GPow::log_miss(g, sz, MAX_CELLS)`: `Some` to 2450 (R13 the value), else 2880 |
| `dX`, `dXr` | 2880, 2892 | `NotAGPower`: `ExecError::new` into slot `752`, then the error exit |
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.AllocDyn

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (execErrorNewLabel)
open ProverX64V3Clmul.Hints (gpowLogMissLabel)
open ProverX64V3Clmul.Execute.WalkMem.E2 (cellR13S cellR13C CallWalk)
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (sNone)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase (exitLeafOk)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (sTag sSlot boundC clearC zeroC emptyC keyC nextS
  small2C homeR shR Quiet QuietAs)

@[expose] public section

/-- At 2415, past `Mem::get`'s `cmove`: region `5` the word's 24 bytes (RAX), read-only. -/
def sWordD : SState := handlerS [24] [5] [(.rax, .ptr 5 0), (.rbp, .ptr 2 0)] []

/-- `in_k`'s test: the word's high lanes both `0`. -/
def inKC : SBool := .cmp .eq .W64 (.bin .or .W64 (.load 5 16 8) (.load 5 8 8)) (.lit 0)

/-- `GPow::log_miss`'s `Some` (EAX `1`). -/
def someC : SBool := .cmp .eq .W32 (.reg .rax) (.lit 1)

/-- The registers the probe keeps: the key, the `Mem`, the hint, `ptr`. -/
def ks : List Reg64 := [.rbx, .rbp, .r14, .r15]

/-- The faults' frame scratch past `ExecError::new`: slot `752`'s 104 bytes (`.LBB484_404`). -/
def scr : List (Nat × Nat × Nat) := [(0, 760, 864)]

end

set_option Elab.async false

sym_walk dE := run code jt [1213, 522] 517 hintS
sym_walk dO := run code jt [] 1213 sNone
sym_walk dOr := run code jt [7658, 2450] 1221 sNone
sym_walk dG0 := run code jt [524, 2409] 522 hintS
sym_walk dGH := run code jt [2415] 524 sHitW
sym_walk dGM := run code jt [2415] 2409 hintS
sym_walk dW := run code jt [2842, 2421, 8279] 2415 sWordD
sym_walk dN := run code jt [] 2421 sNone
sym_walk dNr := run code jt [7658, 2450] 2434 sNone
sym_walk dT := run code jt [2850, 2870, 8291] 2842 (sTag .rsi .r12 [(.rbp, .ptr 2 0)])
sym_walk dL := run code jt [2850, 2870, 2450, 2880] 2850 (sSlot .rcx .r12)
sym_walk dM := run code jt [] 2870 sNone
sym_walk dR := run code jt [2450, 2880] 2876 sNone
sym_walk dX := run code jt [] 2880 sNone
sym_walk dXr := run code jt [7658, 2450] 2892 sNone

public section

/-- **The cell** (517): past `MAX_CELLS` to 1213, else 522; nothing written, RAX the cell, RBX,
RBP, R14, RSP and R15 kept. -/
theorem e_leaves :
    run code jt [1213, 522] 517 hintS = some
      [⟨[(cellR13C.not, true)], dE.S0, .at 1213⟩, ⟨[(cellR13C.not, false)], dE.S0, .at 522⟩] ∧
    dE.S0.mem = [] ∧ dE.S0.reg .rax = some cellR13S ∧ dE.S0.reg .rbx = some (.reg .rbx) ∧
    dE.S0.reg .rbp = some (.ptr 2 0) ∧ dE.S0.reg .r14 = some (.ptr 5 0) ∧
    dE.S0.reg .rsp = some (.ptr 0 8) ∧ dE.S0.reg .r15 = some (.reg .r15) := by
  refine ⟨dE, ?_⟩; decide +kernel

/-- **`OutOfMemory`'s call** (1213): into slot `464`, the program from slot `72`, tag `6`. -/
theorem o_leaf : run code jt [] 1213 sNone = some [⟨[], dO.S0, .call execErrorNewLabel 1221⟩] ∧
    FaultCallD dO.S0 464 1024 72 6 [(0, 0, 8), (0, 1032, 1036)] := by
  refine ⟨dO, ?_⟩; unfold FaultCallD; decide +kernel

/-- **`OutOfMemory`'s return** (1221): slot `464` through slot `752` to the result (7658), or the
`Ok` niche (2450). -/
theorem or_leaves : ∃ lv, run code jt [7658, 2450] 1221 sNone = some lv ∧
    lv.all (exitLeafOk 464 scr) = true :=
  ⟨_, dOr, by decide +kernel⟩

/-- **`Mem::get`'s walks** (`E2.get_wordK`, `wide`), to the `cmove`'s cut at 2415, R15 kept. -/
theorem get_walks : GetWalks 522 524 2409 2415 (wide := true) (kr := [.r15]) :=
  ⟨⟨_, dG0, by decide +kernel⟩, ⟨_, _, _, _, _, dGH, by decide +kernel⟩,
    ⟨_, dGM, by decide +kernel⟩⟩

/-- **`in_k` and the key's home slot** (2415): not in `K` to 2421; the bounds panic (8279); else the
tag byte (2842) with RAX the mask, RCX the slot count, RDX the tag bit's shift, RSI the tags, R12 the
home slot, RBX the key (the word's lane `0`); nothing written. -/
theorem w_leaves :
    run code jt [2842, 2421, 8279] 2415 sWordD = some
      [⟨[(boundC (.load 5 0 8), true), (inKC, true)], dW.S0, .at 8279⟩,
       ⟨[(boundC (.load 5 0 8), false), (inKC, true)], dW.S1, .at 2842⟩,
       ⟨[(inKC, false)], dW.S2, .at 2421⟩] ∧
    dW.S2.mem = [] ∧ dW.S2.reg .rsp = some (.ptr 0 8) ∧
    Quiet dW.S1 [.r14, .r15] ∧ dW.S1.reg .rbp = some (.ptr 2 0) ∧
    dW.S1.reg .rbx = some (.load 5 0 8) ∧
    dW.S1.reg .rax = some E4.Deref.Modes.maskS ∧ dW.S1.reg .rcx = some (.load 2 88 8) ∧
    dW.S1.reg .rdx = some (shR (.load 5 0 8)) ∧ dW.S1.reg .rsi = some (.load 2 104 8) ∧
    dW.S1.reg .r12 = some (homeR (.load 5 0 8)) := by
  refine ⟨dW, ?_⟩; decide +kernel

/-- **`NotInK`'s call** (2421): into slot `144`, the program from slot `40`, tag `2`. -/
theorem n_leaf : run code jt [] 2421 sNone = some [⟨[], dN.S0, .call execErrorNewLabel 2434⟩] ∧
    FaultCallD dN.S0 144 1024 40 2 [(0, 0, 8), (0, 1032, 1080)] := by
  refine ⟨dN, ?_⟩; unfold FaultCallD; decide +kernel

/-- **`NotInK`'s return** (2434): slot `144` through slot `752` to the result, or the `Ok`
niche. -/
theorem nr_leaves : ∃ lv, run code jt [7658, 2450] 2434 sNone = some lv ∧
    lv.all (exitLeafOk 144 scr) = true :=
  ⟨_, dNr, by decide +kernel⟩

/-- **The key's tag byte** (2842): the bit clear to the miss (2870), no slots the panic, else the
loop (2850) with RCX the slots. -/
theorem t_leaves :
    run code jt [2850, 2870, 8291] 2842 (sTag .rsi .r12 [(.rbp, .ptr 2 0)]) = some
      [⟨[(clearC .rdx, true)], dT.S0, .at 2870⟩,
       ⟨[(zeroC, true), (clearC .rdx, false)], dT.S1, .at 8291⟩,
       ⟨[(zeroC, false), (clearC .rdx, false)], dT.S2, .at 2850⟩] ∧
    QuietAs dT.S0 [(.rbp, .ptr 2 0)] ks ∧ QuietAs dT.S2 [(.rbp, .ptr 2 0)] (.rax :: .r12 :: ks) ∧
    dT.S2.reg .rcx = some (.load 2 80 8) := by
  refine ⟨dT, ?_⟩; unfold ks; decide +kernel

/-- **The probe loop** (2850): an empty slot to the miss (2870); the key found, its exponent in
R13, below `MAX_CELLS` (2450) or not (2880); else the next slot. -/
theorem l_leaves :
    run code jt [2850, 2870, 2450, 2880] 2850 (sSlot .rcx .r12) = some
      [⟨[(emptyC, true)], dL.S0, .at 2870⟩,
       ⟨[(small2C, true), (keyC (.reg .rbx), true), (emptyC, false)], dL.S1, .at 2450⟩,
       ⟨[(small2C, false), (keyC (.reg .rbx), true), (emptyC, false)], dL.S1, .at 2880⟩,
       ⟨[(keyC (.reg .rbx), false), (emptyC, false)], dL.S2, .at 2850⟩] ∧
    Quiet dL.S0 ks ∧ (Quiet dL.S1 ks ∧ dL.S1.reg .r13 = some (.load 5 8 4)) ∧
    Quiet dL.S2 (.rax :: .rcx :: ks) ∧ dL.S2.reg .r12 = some nextS := by
  refine ⟨dL, ?_⟩; unfold ks; decide +kernel

/-- **`GPow::log_miss`'s call** (2870): RDI `704(%rsp)`, RSI the key, RDX `MAX_CELLS`. -/
theorem m_walk : CallWalk 2870 gpowLogMissLabel 2876 [.rbx, .r14, .r15] dM.S0 ∧
    dM.S0.reg .rdi = some (.ptr 2 48) ∧ dM.S0.reg .rsi = some (.reg .rbx) ∧
    dM.S0.reg .rdx = some (.lit 268435456) := by
  refine ⟨⟨dM, ?_⟩, ?_⟩ <;> decide +kernel

/-- **`GPow::log_miss`'s return** (2876): `Some` to 2450 with R13 the value, else 2880; RBP the
`Mem` (`8(%rsp)`); nothing written. -/
theorem r_leaves :
    run code jt [2450, 2880] 2876 sNone = some
      [⟨[(someC, true)], dR.S0, .at 2450⟩, ⟨[(someC, false)], dR.S0, .at 2880⟩] ∧
    Quiet dR.S0 [.rbx, .r14, .r15] ∧ dR.S0.reg .rbp = some (.ptr 2 0) ∧
    dR.S0.reg .r13 = some (.un .trunc .W32 (.reg .rdx)) := by
  refine ⟨dR, ?_⟩; decide +kernel

/-- **`NotAGPower`'s call** (2880): into slot `752`, the program from slot `40`, tag `3`. -/
theorem x_leaf : run code jt [] 2880 sNone = some [⟨[], dX.S0, .call execErrorNewLabel 2892⟩] ∧
    FaultCallD dX.S0 752 1024 40 3 [(0, 0, 8), (0, 1032, 1064)] := by
  refine ⟨dX, ?_⟩; unfold FaultCallD; decide +kernel

/-- **`NotAGPower`'s return** (2892): slot `752` to the result, or the `Ok` niche. -/
theorem xr_leaves : ∃ lv, run code jt [7658, 2450] 2892 sNone = some lv ∧
    lv.all (exitLeafOk 752 scr) = true :=
  ⟨_, dXr, by decide +kernel⟩

end

end ProverX64V3Clmul.Execute.WalkMem.E2.AllocDyn
