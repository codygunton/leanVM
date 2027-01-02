module

public import ProverX64V3Clmul.Execute.WalkMem.E2.GetWord
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.BackQuotWalks
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.BackQuotWalks
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.States
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.GetWord
public meta import ProverX64V3Clmul.Execute.WalkMem.HintEntry
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Inverse` handler (x86-64): the walks

`RHint::Inverse { value, dst }` (`execute.rs:1241`), from `.LBB484_36` (`312`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E1.Inverse

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2 (putS0 lookSG sHit)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (sNone)
open ProverX64V3Clmul.Execute.WalkMem.E3.Xor (lkWords alignSlots vLanes symSubst)
open ProverX64V3Clmul.Field.Powers (tableLanes)

@[expose] public section

/-- Past `Mem::get`'s `cmove` (`1306`): region `5` the word's 24 bytes, `6` the hint (also at
`96(%rsp)`), read-only; RAX the word, RBP the `Mem`. -/
def sWordI : SState :=
  handlerS [24, 40] [5, 6] [(.rax, .ptr 5 0), (.rbp, .ptr 2 0)] [⟨0, 104, 8, .ptr 6 0⟩]

/-- At `1325`, the word's lanes in R15, RBX, R14: region `5` the lookup `.LCPI484_0`
(16-aligned, read-only); the slots `96`, `112` 16-aligned. -/
def sInvA : SState :=
  handlerS [16] [5] [] (lkWords 5) [] [(lcpi0Label, 5)] (alignFact 5 16 :: alignSlots [96, 112])

/-- At `1383`, the norm: `m`'s lanes `0`, `1` in XMM7, `k`'s lane `0` in XMM0, the lookup in
XMM6; the slots `96`, `112` 16-aligned. -/
def sInvB : SState :=
  { handlerS [] [] [] [] [] [] (alignSlots [96, 112]) with
    vregs := [(.mm0, [.vreg .mm0 0]), (.mm7, vLanes .mm7), (.mm6, tableLanes)] }

/-- At `1412`, back from `F64::inv`: region `5` the lookup (16-aligned, read-only); the slots
`112`, `1024` 16-aligned. -/
def sInvC : SState :=
  handlerS [16] [5] [] (lkWords 5) [] [(lcpi0Label, 5)] (alignFact 5 16 :: alignSlots [112, 1024])

/-- At the zero's put (`2307`): the slot `1024` 16-aligned. -/
def sZero : SState := handlerS [] [] [] [] [] [] (alignSlots [1024])

end

set_option Elab.async false

sym_walk wEnt := run code jt [317, 329] 312 hintS
sym_walk wErr := run code jt [] 317 sNone
sym_walk wErrRet := run code jt [7658, 328] 324 sNone
sym_walk w329 := run code jt [333, 1300] 329 hintS
sym_walk w333 := run code jt [1306] 333 sHit
sym_walk w1300 := run code jt [1306] 1300 hintS
sym_walk w1306 := run code jt [1314, 1325] 1306 sWordI
sym_walk wErr2 := run code jt [] 1314 sNone
sym_walk wErr2Ret := run code jt [7658, 1325] 1321 sNone
sym_walk_shared wA := run code jt [2307, 1383] 1325 sInvA
sym_walk_shared wB := run code jt [] 1383 sInvB
sym_walk_shared wC := run code jt [2318, 3123] 1412 sInvC
sym_walk wZ := run code jt [2318, 3123] 2307 sZero
-- The inlined put (`putI`).
sym_walk pG := run code jt [] 3123 putS0
sym_walk pGR := run code jt [2318] 3128 putS0
sym_walk pL := run code jt [2347, 3055] 2318 (lookSG [] (.reg .rbx) [1032])
sym_walk pC := run code jt [] 3055 putS0
sym_walk pCR := run code jt [2347, 7935] 3062 putS0
sym_walk pSt := run code jt [7991] 7935 putS0
sym_walk pE := run code jt [7658] 7991 putS0
sym_walk pA := run code jt [242] 2347 putS0
sym_walk pSR := run code jt [7991, 242] 2356 putS0

@[expose] public section

/-! ## The terms -/

namespace BI

/-- `k`'s lanes at `1325`: R15, RBX, R14. -/
def σk : Nat → Sym
  | 13 => .reg .r15
  | 23 => .reg .rbx
  | 14 => .reg .r14
  | i => .var i

/-- **`m`'s lanes** at `1325`: `φ(k) · φ²(k)` (`E3.Xor.BQ.mT`'s products, `k` in R15, RBX, R14). -/
def mT (j : Fin 3) : Sym := symSubst σk (symSubst E3.Xor.BQ.σm (E3.Xor.BQ.red j))

/-- `k`'s and `m`'s lanes at `1383`: XMM0's lane `0`, RBX, R14; XMM7's lanes, RSI. -/
def σkm : Nat → Sym
  | 13 => .vreg .mm0 0
  | 23 => .reg .rbx
  | 14 => .reg .r14
  | 44 => .vreg .mm7 0
  | 45 => .vreg .mm7 1
  | 46 => .reg .rsi
  | i => .var i

/-- **`F64::inv`'s argument** at `1383`: the norm's `c0`. -/
def rdiT : Sym := symSubst σkm (symSubst E3.Xor.BQ.σn E3.Xor.BQ.nRed)

/-- `m` at `1412`: `112(%rsp)`, `120(%rsp)`, `96(%rsp)`; the inverse in RAX. -/
def σi : Nat → Sym
  | 44 => .load 0 120 8
  | 45 => .load 0 128 8
  | 46 => .load 0 104 8
  | 47 => .reg .rax
  | i => .var i

/-- **`k⁻¹`'s lanes** at `1412`: `t = m · n⁻¹`. -/
def tT (j : Fin 3) : Sym := symSubst σi (symSubst E3.Xor.BQ.σt (E3.Xor.BQ.red j))

/-- `k`'s word zero: its lanes `or`ed. -/
def zeroC : SBool :=
  .cmp .eq .W64 (.bin .or .W64 (.bin .or .W64 (.reg .rbx) (.reg .r15)) (.reg .r14)) (.lit 0)

end BI

/-- `dst = fp + dst` (`48(%rsp)` plus the hint's `8`, the hint in region `6`). -/
def dS : Sym := .bin .add .W64 (.load 0 56 8) (.load 6 8 4)

/-- `dst` below `MAX_CELLS`. -/
def dC : SBool := .cmp .ult .W64 dS (.lit 268435456)

/-- `used ≤ dst` (EBX `dst`'s `u32`, from R13): `jbe`. -/
def growZ : SBool :=
  .or (.cmp .ult .W64 (.load 2 736 8) (.un .trunc .W32 (.reg .r13)))
    (.cmp .eq .W64 (.load 2 736 8) (.un .trunc .W32 (.reg .r13)))

/-- `dst < used`: `ja`. -/
def lookC : SBool :=
  .and (SBool.cmp .ult .W64 (.load 2 736 8) (.un .trunc .W32 (.reg .r13))).not
    (SBool.cmp .eq .W64 (.load 2 736 8) (.un .trunc .W32 (.reg .r13))).not

/-- The registers the inverse keeps to the put. -/
def keepI : List Reg64 := [.rbx, .r12, .r13, .r14, .rbp]

/-- **The value's cell at the entry** (`E2.cell_entry`). -/
theorem wEnt_cell : E2.CellWalk 312 329 317 := ⟨_, wEnt, by decide +kernel⟩

/-- **`Mem::get`'s walks** (`E2.get_word`), to the `cmove`'s cut at `1306`. -/
theorem get_walks : E2.GetWalks 329 333 1300 1306 :=
  ⟨⟨_, w329, by decide +kernel⟩, ⟨_, _, _, _, w333, by decide +kernel⟩,
    ⟨_, w1300, by decide +kernel⟩⟩

/-- **`wErr`'s leaf**: `ExecError::new` with `OutOfMemory`, the program from slot `72`. -/
theorem err_leaf : wErr.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 472, 4, .lit 6⟩] ∧
    wErr.S0.reg .rdi = some (.ptr 0 152) ∧ wErr.S0.reg .rcx = some (.ptr 0 472) ∧
    wErr.S0.reg .rsi = some (.load 0 80 8) ∧ wErr.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wErr.S0 [(0, 0, 8), (0, 472, 476)] = true ∧
    frameFree true [] [(0, 0, 8), (0, 472, 476)] = true ∧
    dxOk wErr.S0 = true := by heavy_decide

/-- **`wErrRet`'s error leaf** (7658). -/
theorem errRet_leaf : copiesAt wErrRet.S0.mem 1 0 104 152 = true ∧
    writesWithin wErrRet.S0 [(1, 0, 104)] = true ∧ wErrRet.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- **`w1306`'s leaf** (`1325` if `dC`, else `1314`): nothing written; the word's lanes in R15,
RBX, R14; R13 `dst`; RBP the `Mem`. -/
theorem w1306_leaf : w1306.S0.mem = [] ∧ w1306.S0.reg .rsp = some (.ptr 0 8) ∧
    w1306.S0.reg .r15 = some (.load 5 0 8) ∧ w1306.S0.reg .rbx = some (.load 5 8 8) ∧
    w1306.S0.reg .r14 = some (.load 5 16 8) ∧ w1306.S0.reg .r13 = some dS ∧
    w1306.S0.reg .rbp = some (.ptr 2 0) := by
  decide +kernel

/-- **`wErr2`'s leaf**: `ExecError::new` with `OutOfMemory`. -/
theorem err2_leaf : wErr2.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 472, 4, .lit 6⟩] ∧
    wErr2.S0.reg .rdi = some (.ptr 0 152) ∧ wErr2.S0.reg .rcx = some (.ptr 0 472) ∧
    wErr2.S0.reg .rsi = some (.load 0 80 8) ∧ wErr2.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wErr2.S0 [(0, 0, 8), (0, 472, 476)] = true ∧
    frameFree true [] [(0, 0, 8), (0, 472, 476)] = true ∧
    dxOk wErr2.S0 = true := by heavy_decide

/-- **`wErr2Ret`'s error leaf** (7658). -/
theorem err2Ret_leaf : copiesAt wErr2Ret.S0.mem 1 0 104 152 = true ∧
    writesWithin wErr2Ret.S0 [(1, 0, 104)] = true ∧ wErr2Ret.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- **`wA`'s leaves**: the word zero (`2307`), nothing written, `keepI` and R15 kept; else
(`1383`) nothing written, `m`'s lanes `0`, `1` in XMM7, its lane `2` in RSI, `k`'s lane `0` in
XMM0, the lookup in XMM6, `keepI` kept. -/
theorem wA_leaf : wA.S0.mem = [] ∧ wA.S0.reg .rsp = some (.ptr 0 8) ∧
    E2.keepsRegs (.r15 :: keepI) wA.S0 = true ∧
    wA.S1.mem = [] ∧ wA.S1.reg .rsp = some (.ptr 0 8) ∧ wA.S1.reg .rsi = some (BI.mT 2) ∧
    wA.S1.vreg .mm7 = some [BI.mT 0, BI.mT 1] ∧ wA.S1.vreg .mm0 = some [.reg .r15] ∧
    wA.S1.vreg .mm6 = some tableLanes ∧ E2.keepsRegs keepI wA.S1 = true := by
  decide +kernel

/-- `wB`'s writes: the return address, `m` at `96(%rsp)` and `112(%rsp)`. -/
def limB : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 104, 136)]

/-- **`wB`'s leaf**, the call of `F64::inv`: RDI the norm's `c0`; `m`'s lane `2` at `96(%rsp)`,
its lanes `0`, `1` at `112(%rsp)`; `keepI` kept. -/
theorem wB_leaf : writesWithin wB.S0 limB = true ∧ frameFree true [] limB = true ∧
    wB.S0.reg .rsp = some (.ptr 0 0) ∧ wB.S0.reg .rdi = some BI.rdiT ∧
    (∀ i < 8, findWrite 0 (104 + i) wB.S0.mem = some (.reg .rsi, i)) ∧
    (∀ i < 8, findWrite 0 (120 + i) wB.S0.mem = some (.vreg .mm7 0, i)) ∧
    (∀ i < 8, findWrite 0 (128 + i) wB.S0.mem = some (.vreg .mm7 1, i)) ∧
    E2.keepsRegs keepI wB.S0 = true := by
  decide +kernel

/-- `wC`'s and `wZ`'s writes: the word at `1024(%rsp)`. -/
def limC : List (Nat × Nat × Nat) := [(0, 1032, 1056)]

/-- **`wC`'s leaf** (`2318` if `lookC`, else `3123`): `k⁻¹` at `1024(%rsp)` and in RBP, R14,
R15; EBX `dst`; R13 kept. -/
theorem wC_leaf : writesWithin wC.S0 limC = true ∧ frameFree true [5] limC = true ∧
    wC.S0.reg .rsp = some (.ptr 0 8) ∧
    (∀ i < 8, findWrite 0 (1032 + i) wC.S0.mem = some (BI.tT 0, i)) ∧
    (∀ i < 8, findWrite 0 (1040 + i) wC.S0.mem = some (BI.tT 1, i)) ∧
    (∀ i < 8, findWrite 0 (1048 + i) wC.S0.mem = some (BI.tT 2, i)) ∧
    wC.S0.reg .rbp = some (BI.tT 0) ∧ wC.S0.reg .r14 = some (BI.tT 1) ∧
    wC.S0.reg .r15 = some (BI.tT 2) ∧ wC.S0.reg .rbx = some (.un .trunc .W32 (.reg .r13)) ∧
    wC.S0.reg .r13 = some (.reg .r13) := by
  decide +kernel

/-- **`wZ`'s leaf** (`3123` if `growZ`, else `2318`): zero at `1024(%rsp)` and in RBP, R14, R15;
EBX `dst`; R13 kept. -/
theorem wZ_leaf : writesWithin wZ.S0 limC = true ∧ frameFree true [] limC = true ∧
    wZ.S0.reg .rsp = some (.ptr 0 8) ∧
    (∀ i < 8, findWrite 0 (1032 + i) wZ.S0.mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 0 (1040 + i) wZ.S0.mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 0 (1048 + i) wZ.S0.mem = some (.lit 0, i)) ∧
    wZ.S0.reg .rbp = some (.lit 0) ∧ wZ.S0.reg .r14 = some (.lit 0) ∧
    wZ.S0.reg .r15 = some (.lit 0) ∧ wZ.S0.reg .rbx = some (.un .trunc .W32 (.reg .r13)) ∧
    wZ.S0.reg .r13 = some (.reg .r13) := by
  decide +kernel

/-- **The inlined put's code** in `Inverse`: grow `3123` (`.LBB484_525`)/`3128`, lookup `2318`
(`.LBB484_381`, the `Mem` loaded into RDX and not kept, the calls load it into RSI; the word's
slot `1024` 16-aligned), the store's cut
`2347` (`.LBB484_387`, AL the `linked` flag), conflict `.LBB484_515` (`3055`, back at `3062`, its
`Ok` `2347`), the error's staging `.LBB484_1157` (`7935`) and exit (`7991`), spread's return
`2356`; both continuations the hint loop (`242`); the word at `1024(%rsp)` and in RBP, R14, R15;
the cell in RBX and R13. -/
def putI : E2.PutCode where
  iG := 3123
  jP := 8090
  jG := 3128
  iL := 2318
  iA := 2347
  iC := 3055
  jC := 3062
  iCok := 2347
  iSt := 7935
  iE := 7991
  jS := 2356
  iN := 242
  iN2 := 242
  q := 1024
  r := .reg .rbx
  mr := .rsi
  rr := .reg .r13
  lk := .rax
  ra := .rcx
  rb := .rax
  e0 := .reg .rbp
  e8 := .reg .r14
  e16 := .reg .r15
  rs := [.rbx, .r13, .r14, .r15, .rbp]
  rl := []
  rm := []
  mrPre := false
  al := [1032]
  mrKept := false

/-- **The put's walks meet `put_cell`'s checks.** -/
theorem putI_walks : E2.PutWalks putI true where
  wf := by decide +kernel
  grow := ⟨_, pG, by decide +kernel⟩
  growRet := ⟨_, pGR, by decide +kernel⟩
  look := ⟨_, pL, by decide +kernel⟩
  conf := ⟨_, pC, by decide +kernel⟩
  confRet := ⟨_, pCR, by decide +kernel⟩
  stage := ⟨_, pSt, by decide +kernel⟩
  exit := ⟨_, pE, by decide +kernel⟩
  after := ⟨_, pA, by decide +kernel⟩
  spreadRet := ⟨_, pSR, by decide +kernel⟩

end

end ProverX64V3Clmul.Execute.WalkMem.E1.Inverse
