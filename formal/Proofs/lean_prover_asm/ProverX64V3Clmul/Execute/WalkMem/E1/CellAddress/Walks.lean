module

public import ProverX64V3Clmul.Execute.WalkMem.E1.CellAddress.States
public import ProverX64V3Clmul.Execute.WalkMem.E1.Note
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E1.CellAddress.States
public meta import ProverX64V3Clmul.Execute.WalkMem.E1.Note
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutCell
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates

/-!
# `walk::<Mem>`'s `CellAddress` handler (x86-64): the walks (`CellAddress.States`)

Each walk's leaves are checked here (`decide +kernel` in the walk's own module).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E1.CellAddress

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2 (PutCode PutWalks putS0 lookSG)

set_option Elab.async false

-- The entry to the check's outcomes: the error (`784`), `GPow::extend`'s block (`3107`), the
-- product (`804`).
sym_walk wEnt := run code jt [784, 3107, 804] 779 hintS

-- The cell's error: the call of `ExecError::new`.
sym_walk wErr := run code jt [] 784 sNone

-- After `ExecError::new`: the error copied to the result, at the error exit.
sym_walk wErrRet := run code jt [7658, 795] 791 sNone

-- The call of `GPow::extend`.
sym_walk wExt := run code jt [] 3107 sNone

-- After `GPow::extend`: the bounds check, to the product.
sym_walk wExtRet := run code jt [804] 3112 sNone

-- The product, `ptr`'s check, `g^cell` staged: the put's lookup (`845`) or `Mem::grow`'s block
-- (`3117`); `ptr` past `MAX_CELLS` (`815`).
sym_walk wProd := run code jt [845, 3117, 815] 804 sProd

-- `ptr`'s error: the call of `ExecError::new`.
sym_walk wErr2 := run code jt [] 815 sNone

-- After `ExecError::new`: the error copied to the result, at the error exit.
sym_walk wErr2Ret := run code jt [7658, 826] 822 sNone

-- The inlined put (`putC`).
sym_walk pG := run code jt [] 3117 putS0
sym_walk pGR := run code jt [845] 3122 putS0
sym_walk pL := run code jt [239, 866] 845 (lookSG [] (.reg .rbx) [])
sym_walk pC := run code jt [] 866 putS0
sym_walk pCR := run code jt [883, 7935] 872 putS0
sym_walk pSt := run code jt [7991] 7935 putS0
sym_walk pE := run code jt [7658] 7991 putS0
sym_walk pA := run code jt [242] 239 putS0
sym_walk pSR := run code jt [7991, 242] 892 putS0

public section

/-! ## The leaves -/

/-- `cell = fp + cell` (`48(%rsp)` plus the hint's `8`). -/
@[expose] def kS : Sym := .bin .add .W64 (.load 0 56 8) (.load 5 8 4)

/-- `cell` below `MAX_CELLS`. -/
@[expose] def kC : SBool := .cmp .ult .W64 kS (.lit 268435456)

/-- `cell`'s stride not covered: `cell >> 6` (32 bits) at or past the strides' count. -/
@[expose] def strideC : SBool :=
  .not (.cmp .ult .W64 (.bin .shr .W32 kS (.lit 6)) (.load 2 64 8))

/-- `ptr = fp + ptr` (`48(%rsp)` plus the hint's `4`, region `7` at the product). -/
@[expose] def pS : Sym := .bin .add .W64 (.load 0 56 8) (.load 7 4 4)

/-- `ptr` below `MAX_CELLS`. -/
@[expose] def ptrC : SBool := .cmp .ult .W64 pS (.lit 268435456)

/-- The put's grow test: `used ≤ ptr` (EBX `ptr`'s `u32`). -/
@[expose] def growC : SBool :=
  .or (.cmp .ult .W64 (.load 2 736 8) (.un .trunc .W32 pS))
    (.cmp .eq .W64 (.load 2 736 8) (.un .trunc .W32 pS))

/-- **`wEnt`'s leaves**: `cell` not covered (`S0`, 3107; also `804`, covered); the panic (`S1`);
`cell` past `MAX_CELLS` (`S2`, 784). Nothing written; EBX `cell`, R12 `cell >> 6`, RBP the `Mem`,
R14 the hint. -/
theorem ent_leaf :
    E2.quietLeaf [] wEnt.S0 = true ∧ wEnt.S0.reg .rbx = some (.un .trunc .W32 kS) ∧
    wEnt.S0.reg .r12 = some (.bin .shr .W32 kS (.lit 6)) ∧ wEnt.S0.reg .rbp = some (.ptr 2 0) ∧
    wEnt.S0.reg .r14 = some (.ptr 5 0) ∧ E2.quietLeaf [] wEnt.S2 = true := by
  decide +kernel

/-- **`wErr`'s leaf**: `ExecError::new` with `OutOfMemory`, the program from slot `72`. -/
theorem err_leaf : wErr.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 472, 4, .lit 6⟩] ∧
    wErr.S0.reg .rdi = some (.ptr 0 152) ∧ wErr.S0.reg .rcx = some (.ptr 0 472) ∧
    wErr.S0.reg .rsi = some (.load 0 80 8) ∧ wErr.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wErr.S0 [(0, 0, 8), (0, 472, 476)] = true ∧
    frameFree true [] [(0, 0, 8), (0, 472, 476)] = true ∧
    dxOk wErr.S0 = true := by decide +kernel

/-- **`wErrRet`'s error leaf** (7658): the result's 104 bytes copied from slot `144`. -/
theorem errRet_leaf : copiesAt wErrRet.S0.mem 1 0 104 152 = true ∧
    writesWithin wErrRet.S0 [(1, 0, 104)] = true ∧ wErrRet.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- **`GPow::extend`'s call** (`3107`): RDI `ma + 48`, RSI EBX's `cell`; R12, RBX, R14 kept. -/
theorem ext_leaf :
    E2.CallWalk 3107 ProverX64V3Clmul.Hints.gpowExtendLabel 3112 [.r12, .rbx, .r14] wExt.S0 ∧
    wExt.S0.reg .rdi = some (.ptr 2 48) ∧ wExt.S0.reg .rsi = some (.reg .rbx) :=
  ⟨⟨wExt, by decide +kernel⟩, by decide +kernel⟩

/-- **`wExtRet`'s leaf** (804): nothing written; R12, RBX, R14 kept, RBP the `Mem`. -/
theorem extRet_leaf : E2.quietLeaf [.r12, .rbx, .r14] wExtRet.S0 = true ∧
    wExtRet.S0.reg .rbp = some (.ptr 2 0) := by
  decide +kernel

/-- The product's writes: `g^cell` and two zeros at `1024(%rsp)`. -/
@[expose] def prodLim : List (Nat × Nat × Nat) := [(0, 1032, 1056)]

/-- `ptr`'s error's writes: the product's operands spilled at `96(%rsp)` and `112(%rsp)`. -/
@[expose] def spillLim : List (Nat × Nat × Nat) := [(0, 104, 136)]

/-- **The product's leaves** (`S0`: `3117` if `growC`, else `845`): `g^cell` at slot `1024`, `0`
at `1032` and `1040`, EBX `ptr`'s `u32`, R14 `g^cell`. (`S1`, `815`, `ptr` past `MAX_CELLS`): the
spills only. -/
theorem prod_leaf :
    writesWithin wProd.S0 prodLim = true ∧ frameFree true (E1.powRo 1) prodLim = true ∧
    (∀ i < 8, findWrite 0 (1032 + i) wProd.S0.mem = some (E4.Deref.Modes.powS kLo, i)) ∧
    (∀ i < 8, findWrite 0 (1040 + i) wProd.S0.mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 0 (1048 + i) wProd.S0.mem = some (.lit 0, i)) ∧
    wProd.S0.reg .rsp = some (.ptr 0 8) ∧ wProd.S0.reg .rbx = some (.un .trunc .W32 pS) ∧
    wProd.S0.reg .r14 = some (E4.Deref.Modes.powS kLo) ∧
    writesWithin wProd.S1 spillLim = true ∧ frameFree true (E1.powRo 1) spillLim = true ∧
    wProd.S1.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- **`wErr2`'s leaf**: `ExecError::new` with `OutOfMemory`, the program from slot `72`. -/
theorem err2_leaf : wErr2.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 472, 4, .lit 6⟩] ∧
    wErr2.S0.reg .rdi = some (.ptr 0 152) ∧ wErr2.S0.reg .rcx = some (.ptr 0 472) ∧
    wErr2.S0.reg .rsi = some (.load 0 80 8) ∧ wErr2.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wErr2.S0 [(0, 0, 8), (0, 472, 476)] = true ∧
    frameFree true [] [(0, 0, 8), (0, 472, 476)] = true ∧
    dxOk wErr2.S0 = true := by decide +kernel

/-- **`wErr2Ret`'s error leaf** (7658): the result's 104 bytes copied from slot `144`. -/
theorem err2Ret_leaf : copiesAt wErr2Ret.S0.mem 1 0 104 152 = true ∧
    writesWithin wErr2Ret.S0 [(1, 0, 104)] = true ∧ wErr2Ret.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel


/-- **The inlined put's code** in `CellAddress`: grow `3117` (`.LBB484_524`)/`3122`, lookup `845`
(`.LBB484_139`, the `Mem` loaded into RSI), the store's cut `239` (AL the `linked` flag),
conflict `.LBB484_512` (`866`, back at `872`, its `Ok` `883`), the error's staging
`.LBB484_1157` (`7935`) and exit (`7991`), spread's return `892`; both continuations the hint
loop (`242`); the word at `1024(%rsp)`, `g^cell` (R14) and two zeros; the cell in RBX. -/
@[expose] def putC : PutCode where
  iG := 3117
  jP := 8090
  jG := 3122
  iL := 845
  iA := 239
  iC := 866
  jC := 872
  iCok := 883
  iSt := 7935
  iE := 7991
  jS := 892
  iN := 242
  iN2 := 242
  q := 1024
  r := .reg .rbx
  mr := .rsi
  rr := .reg .rbx
  lk := .rax
  ra := .rcx
  rb := .rax
  e0 := .reg .r14
  e8 := .lit 0
  e16 := .lit 0
  rs := [.rbx, .r14]
  rl := []
  rm := []
  mrPre := false

/-- **The put's walks meet `put_cell`'s checks.** -/
theorem putC_walks : PutWalks putC true where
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

end ProverX64V3Clmul.Execute.WalkMem.E1.CellAddress
