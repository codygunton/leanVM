module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.WalkProd
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.IdxLook
public import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.Kit
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.Walks
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.Walks
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.WalkProd
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `AllocArm` hint (x86-64): the walks

`RHint::AllocArm { ptr, sel, sizes }` (`execute.rs:1100`): `x = in_k(m.get(at(fp, sel)?))?`,
`k = g_log_below(x, MAX_CELLS)` or `NotAGPower`, `n = sizes[k]` or `NotAGPower`, then the
allocation of `n` cells (`.LBB484_405`, 2450). From the dispatch (`.LBB484_93`, 597), R15 `ptr`,
R13 `sel`:

| walk | from | what |
|---|---|---|
| `aE` | 597 | the cell `fp + sel`: below `MAX_CELLS` to `Mem::get` (614), else 602 |
| `aO`, `aOr` | 602, 609 | `ExecError::new` (`OutOfMemory`), then the error exit; the `Ok` niche to 614 |
| `aG0`, `aGH`, `aGM` | 614, 618, 1502 | `Mem::get` (`E2.get_word`), to the `cmove`'s cut 1508 |
| `aW` | 1508 | `in_k`: not in `K` to 7167; else the key (RBX), its home slot's bounds panic (8279), its tag byte (1528) |
| `aN`, `aNr` | 7167, 7181 | `NotInK`: `ExecError::new`, then the error exit |
| `aT`, `aL` | 1528, 1536 | the index's probe: a miss (1547); the key found, its exponent (EDX) below `MAX_CELLS` to 1556, else 7240 |
| `aM`, `aR` | 1547, 1553 | `GPow::log_miss(g, x, MAX_CELLS)`: `None` to 7240; else 1556, EDX the value |
| `aS` | 1556 | `k` (EDX) against the sizes' length (`32(%r14)`): past it, 7285; else 1560 |
| `aZ` | 1560 | the size `sizes[k]` (`24(%r14)`'s array) to R13, the allocation (2450) |
| `aX`, `aXr` | 7240, 7252 | `NotAGPower` (no logarithm): `ExecError::new`, then the error exit |
| `aY`, `aYr` | 7285, 7297 | `NotAGPower` (`k` past the sizes): `ExecError::new`, then the error exit |
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.AllocArm

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (execErrorNewLabel)
open ProverX64V3Clmul.Hints (gpowLogMissLabel)
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (sNone)
open ProverX64V3Clmul.Execute.WalkMem.E2 (cellR13S cellR13C CallWalk)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (sHint)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp (sAlign notKC FaultCall FaultRet)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (sTag sSlot boundC clearC zeroC emptyC keyC nextS
  small2C none2C homeR shR Quiet QuietAs)

@[expose] public section

/-- At 1508, past `Mem::get`'s `cmove`: region `5` the word's 24 bytes (RAX), read-only. -/
def sWordA : SState := handlerS [24] [5] [(.rax, .ptr 5 0), (.rbp, .ptr 2 0)] []

/-- The size's address: the sizes' pointer (the hint's `24`) plus `4` times RAX. -/
def szA : Sym := .bin .add .W64 (.load 5 24 8) (.bin .mul .W64 (.reg .rax) (.lit 4))

/-- At 1560: region `5` the hint (R14), `6` the size `sizes[k]`'s 4 bytes, both read-only. -/
def sSz : SState := handlerS [40, 4] [5, 6] [(.r14, .ptr 5 0)] [] [(szA, 6, 0)]

/-- `k` (EDX's low half). -/
def kS : Sym := .un .trunc .W32 (.reg .rdx)

/-- `jbe`: the sizes' length (the hint's `32`) at most `k`. -/
def lenC : SBool := .or (.cmp .ult .W64 (.load 5 32 8) kS) (.cmp .eq .W64 (.load 5 32 8) kS)

/-- The registers the probe keeps: the key, the `Mem`, the hint, `ptr`. -/
def ks : List Reg64 := [.rbx, .rbp, .r14, .r15]

end

set_option Elab.async false

sym_walk aE := run code jt [602, 614] 597 hintS
sym_walk aO := run code jt [] 602 sNone
sym_walk aOr := run code jt [7658, 614] 609 sNone
sym_walk aG0 := run code jt [618, 1502] 614 hintS
sym_walk aGH := run code jt [1508] 618 sHit
sym_walk aGM := run code jt [1508] 1502 hintS
sym_walk aW := run code jt [1528, 7167, 8279] 1508 sWordA
sym_walk aN := run code jt [] 7167 sNone
sym_walk aNr := run code jt [7658] 7181 sAlign
sym_walk aT := run code jt [1536, 1547, 8291] 1528 (sTag .rsi .r12 [(.rbp, .ptr 2 0)])
sym_walk aL := run code jt [1536, 1547, 1556, 7240] 1536 (sSlot .rcx .r12)
sym_walk aM := run code jt [] 1547 sNone
sym_walk aR := run code jt [1556, 7240] 1553 sNone
sym_walk aS := run code jt [1560, 7285] 1556 sHint
sym_walk aZ := run code jt [2450] 1560 sSz
sym_walk aX := run code jt [] 7240 sNone
sym_walk aXr := run code jt [7658] 7252 sNone
sym_walk aY := run code jt [] 7285 sNone
sym_walk aYr := run code jt [7658] 7297 sNone

public section

/-- **The cell** (597): below `MAX_CELLS` to 614, else 602; nothing written, RAX the cell, RBX,
RBP, R14, RSP and R15 kept. -/
theorem e_leaves :
    run code jt [602, 614] 597 hintS = some
      [⟨[(cellR13C, true)], aE.S0, .at 614⟩, ⟨[(cellR13C, false)], aE.S0, .at 602⟩] ∧
    aE.S0.mem = [] ∧ aE.S0.reg .rax = some cellR13S ∧ aE.S0.reg .rbx = some (.reg .rbx) ∧
    aE.S0.reg .rbp = some (.ptr 2 0) ∧ aE.S0.reg .r14 = some (.ptr 5 0) ∧
    aE.S0.reg .rsp = some (.ptr 0 8) ∧ aE.S0.reg .r15 = some (.reg .r15) := by
  refine ⟨aE, ?_⟩; decide +kernel

/-- **`OutOfMemory`'s call** (602): `ExecError::new` into slot `144`, the fault (tag `6`) at slot
`464`, the program from slot `72`. -/
theorem o_leaf : aO.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 472, 4, .lit 6⟩] ∧
    aO.S0.reg .rdi = some (.ptr 0 152) ∧ aO.S0.reg .rcx = some (.ptr 0 472) ∧
    aO.S0.reg .rsi = some (.load 0 80 8) ∧ aO.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin aO.S0 [(0, 0, 8), (0, 472, 476)] = true ∧
    frameFree true [] [(0, 0, 8), (0, 472, 476)] = true ∧
    dxOk aO.S0 = true := by decide +kernel

/-- **`OutOfMemory`'s return** (609): the error exit, or the `Ok` niche to 614. -/
theorem or_eq : run code jt [7658, 614] 609 (handlerS [] [] [] []) = some
    [⟨[(nicheC, true)], aOr.S0, .at 7658⟩, ⟨[(nicheC, false)], aOr.S1, .at 614⟩] := aOr

/-- `aOr`'s error leaf: the result's 104 bytes copied from slot `144`. -/
theorem or_leaf : copiesAt aOr.S0.mem 1 0 104 152 = true ∧
    writesWithin aOr.S0 [(1, 0, 104)] = true ∧ aOr.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- **`Mem::get`'s walks** (`E2.get_wordK`), to the `cmove`'s cut at 1508, R15 kept. -/
theorem get_walks : GetWalks 614 618 1502 1508 (kr := [.r15]) :=
  ⟨⟨_, aG0, by decide +kernel⟩, ⟨_, _, _, _, _, aGH, by decide +kernel⟩,
    ⟨_, aGM, by decide +kernel⟩⟩

/-- **`in_k` and the key's home slot** (1508): not in `K` to 7167; the bounds panic (8279); else the
tag byte (1528) with RAX the mask, RCX the slot count, RDX the tag bit's shift, RSI the tags, R12 the
home slot, RBX the key (the word's lane `0`); nothing written. -/
theorem w_leaves :
    run code jt [1528, 7167, 8279] 1508 sWordA = some
      [⟨[(notKC, true)], aW.S0, .at 7167⟩,
       ⟨[(boundC (.load 5 0 8), true), (notKC, false)], aW.S1, .at 8279⟩,
       ⟨[(boundC (.load 5 0 8), false), (notKC, false)], aW.S2, .at 1528⟩] ∧
    aW.S0.mem = [] ∧ aW.S0.reg .rsp = some (.ptr 0 8) ∧
    Quiet aW.S2 [.r14, .r15] ∧ aW.S2.reg .rbp = some (.ptr 2 0) ∧
    aW.S2.reg .rbx = some (.load 5 0 8) ∧
    aW.S2.reg .rax = some E4.Deref.Modes.maskS ∧ aW.S2.reg .rcx = some (.load 2 88 8) ∧
    aW.S2.reg .rdx = some (shR (.load 5 0 8)) ∧ aW.S2.reg .rsi = some (.load 2 104 8) ∧
    aW.S2.reg .r12 = some (homeR (.load 5 0 8)) := by
  refine ⟨aW, ?_⟩; decide +kernel

/-- **`NotInK`'s call** (7167): tag `2`. -/
theorem n_leaf : FaultCall aN.S0 (.lit 2) := by unfold FaultCall; decide +kernel

/-- **`NotInK`'s return** (`.LBB484_1092`, from 7181). -/
theorem nr_leaf : FaultRet aNr.S0 [] := by unfold FaultRet; decide +kernel

/-- **The key's tag byte** (1528): the bit clear to the miss (1547), no slots the panic, else the
loop (1536) with RCX the slots. -/
theorem t_leaves :
    run code jt [1536, 1547, 8291] 1528 (sTag .rsi .r12 [(.rbp, .ptr 2 0)]) = some
      [⟨[(clearC .rdx, true)], aT.S0, .at 1547⟩,
       ⟨[(zeroC, true), (clearC .rdx, false)], aT.S1, .at 8291⟩,
       ⟨[(zeroC, false), (clearC .rdx, false)], aT.S2, .at 1536⟩] ∧
    QuietAs aT.S0 [(.rbp, .ptr 2 0)] ks ∧ QuietAs aT.S2 [(.rbp, .ptr 2 0)] (.rax :: .r12 :: ks) ∧
    aT.S2.reg .rcx = some (.load 2 80 8) := by
  refine ⟨aT, ?_⟩; unfold ks; decide +kernel

/-- **The probe loop** (1536): an empty slot to the miss (1547); the key found, its exponent in
EDX, below `MAX_CELLS` (1556) or not (7240); else the next slot. -/
theorem l_leaves :
    run code jt [1536, 1547, 1556, 7240] 1536 (sSlot .rcx .r12) = some
      [⟨[(emptyC, true)], aL.S0, .at 1547⟩,
       ⟨[(small2C, true), (keyC (.reg .rbx), true), (emptyC, false)], aL.S1, .at 1556⟩,
       ⟨[(small2C, false), (keyC (.reg .rbx), true), (emptyC, false)], aL.S1, .at 7240⟩,
       ⟨[(keyC (.reg .rbx), false), (emptyC, false)], aL.S2, .at 1536⟩] ∧
    Quiet aL.S0 ks ∧ (Quiet aL.S1 ks ∧ aL.S1.reg .rdx = some (.load 5 8 4)) ∧
    Quiet aL.S2 (.rax :: .rcx :: ks) ∧ aL.S2.reg .r12 = some nextS := by
  refine ⟨aL, ?_⟩; unfold ks; decide +kernel

/-- **`GPow::log_miss`'s call** (1547): RDI `704(%rsp)` (the `Mem`'s `48`), RSI the key, RDX `MAX_CELLS`. -/
theorem m_walk : CallWalk 1547 gpowLogMissLabel 1553 [.rbx, .r14, .r15] aM.S0 ∧
    aM.S0.reg .rdi = some (.ptr 2 48) ∧ aM.S0.reg .rsi = some (.reg .rbx) ∧
    aM.S0.reg .rdx = some (.lit 268435456) := by
  refine ⟨⟨aM, ?_⟩, ?_⟩ <;> decide +kernel

/-- **`GPow::log_miss`'s return** (1553): `None` to 7240, else 1556; RBP the `Mem` (`8(%rsp)`). -/
theorem r_leaves :
    run code jt [1556, 7240] 1553 sNone = some
      [⟨[(none2C, true)], aR.S0, .at 7240⟩, ⟨[(none2C, false)], aR.S0, .at 1556⟩] ∧
    Quiet aR.S0 [.rbx, .rdx, .r14, .r15] ∧ aR.S0.reg .rbp = some (.ptr 2 0) := by
  refine ⟨aR, ?_⟩; decide +kernel

/-- **`k` against the sizes' length** (1556): at most `k` to 7285, else 1560 with RAX `k`;
nothing written. -/
theorem s_leaves :
    run code jt [1560, 7285] 1556 sHint = some
      [⟨[(lenC, true)], aS.S0, .at 7285⟩, ⟨[(lenC, false)], aS.S0, .at 1560⟩] ∧
    Quiet aS.S0 [.rbx, .rbp, .r15] ∧ aS.S0.reg .rax = some kS ∧
    aS.S0.reg .r14 = some (.ptr 5 0) := by
  refine ⟨aS, ?_⟩; decide +kernel

/-- **The size** (1560): `sizes[k]` to R13, then the allocation (2450); nothing written. -/
theorem z_leaves :
    run code jt [2450] 1560 sSz = some [⟨[], aZ.S0, .at 2450⟩] ∧
    Quiet aZ.S0 [.rbp, .r15] ∧ aZ.S0.reg .r13 = some (.load 6 0 4) := by
  refine ⟨aZ, ?_⟩; decide +kernel

/-- **`NotAGPower`'s call** (7240, no logarithm): tag `3`. -/
theorem x_leaf : FaultCall aX.S0 (.lit 3) := by unfold FaultCall; decide +kernel

/-- **`NotAGPower`'s return** (`.LBB484_1028`, from 7252). -/
theorem xr_leaf : FaultRet aXr.S0 [] := by unfold FaultRet; decide +kernel

/-- **`NotAGPower`'s call** (7285, `k` past the sizes): tag `3`. -/
theorem y_leaf : FaultCall aY.S0 (.lit 3) := by unfold FaultCall; decide +kernel

/-- **`NotAGPower`'s return** (from 7297). -/
theorem yr_leaf : FaultRet aYr.S0 [] := by unfold FaultRet; decide +kernel

end

end ProverX64V3Clmul.Execute.WalkMem.E2.AllocArm
