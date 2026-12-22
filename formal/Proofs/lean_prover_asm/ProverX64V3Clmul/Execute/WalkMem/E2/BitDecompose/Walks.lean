module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.States
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Execute.WalkMem.ErrCopy
public import ProverX64V3Clmul.Execute.WalkMem.Leaf
public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates

/-!
# `walk::<Mem>`'s `BitDecompose` handler (x86-64): the walks (`BitDecompose.States`)
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (usedC nullC)

set_option Elab.async false

sym_walk wEnt := run code jt [491, 503] 484 sEnt
sym_walk wErr := run code jt [] 491 sNone
sym_walk wErrRet := run code jt [7658, 503] 498 sNone
sym_walk w503 := run code jt [507, 1720] 503 sEnt
sym_walk w507 := run code jt [1734, 2100, 7096] 507 s507
sym_walk w1720 := run code jt [1734, 2100, 7096] 1720 s1720
sym_walk w1734 := run code jt [2100, 7096] 1734 sEnt
sym_walk wHeap := run code jt [2100, 7096, 7551] 1743 sHint
sym_walk w2100 := run code jt [2109, 242] 2100 sNone
sym_walk w2109 := run code jt [2130, 2185] 2109 s2109
sym_walk w2161 := run code jt [2109, 242] 2161 sNone
-- The inlined put (`putBD`).
sym_walk pG := run code jt [] 2185 putS0
sym_walk pGR := run code jt [2130] 2190 putS0
sym_walk pL := run code jt [2158, 2166] 2130 (lookS .r13 .r15)
sym_walk pC := run code jt [] 2166 putS0
sym_walk pCR := run code jt [2158, 7935] 2173 putS0
sym_walk pSt := run code jt [7991] 7935 putS0
sym_walk pE := run code jt [7658] 7991 putS0
sym_walk pA := run code jt [2161] 2158 putS0
sym_walk pSR := run code jt [7991, 2161] 2198 putS0

public section

/-- **`wEnt`'s cells' leaf** (503 and 491): nothing written; RAX the cell `fp + value`, RBX, RBP,
R14 and RSP kept. -/
theorem ent_leaf : wEnt.S1.mem = [] ∧
    wEnt.S1.reg .rax = some (.bin .add .W64 (.load 0 56 8) (.load 5 4 4)) ∧
    wEnt.S1.reg .rbx = some (.reg .rbx) ∧ wEnt.S1.reg .rbp = some (.ptr 2 0) ∧
    wEnt.S1.reg .r14 = some (.ptr 5 0) ∧ wEnt.S1.reg .rsp = some (.ptr 0 8) := by decide +kernel

/-- **`wErr`'s leaf**: the call of `ExecError::new` into slot `144` (region `0`'s `152`) with the
fault at slot `464` (its tag `6`), the program from slot `72`; the return address pushed. -/
theorem err_leaf : wErr.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 472, 4, .lit 6⟩] ∧
    wErr.S0.reg .rdi = some (.ptr 0 152) ∧ wErr.S0.reg .rcx = some (.ptr 0 472) ∧
    wErr.S0.reg .rsi = some (.load 0 80 8) ∧ wErr.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wErr.S0 [(0, 0, 8), (0, 472, 476)] = true ∧
    frameFree true [] [(0, 0, 8), (0, 472, 476)] = true := by decide +kernel

/-- **`wErrRet`'s error leaf** (7658): the result's 104 bytes copied from slot `144`; RSP back. -/
theorem errRet_leaf : copiesAt wErrRet.S0.mem 1 0 104 152 = true ∧
    writesWithin wErrRet.S0 [(1, 0, 104)] = true ∧ wErrRet.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- **`w503`'s leaves** (507 and 1720): nothing written; EAX the cell, truncated; RBP, R14, RSP
kept. -/
theorem w503_leaf : w503.S0.mem = [] ∧ w503.S0.reg .rax = some (.un .trunc .W32 (.reg .rax)) ∧
    w503.S0.reg .rbp = some (.ptr 2 0) ∧ w503.S0.reg .r14 = some (.ptr 5 0) ∧
    w503.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

/-- The word's lanes the walks from 507 store, the `cmove` between the cell (region `6`) and
`Cell::UNWRITTEN` (region `8`). -/
@[expose] def lane507 (o : Nat) : Sym := .ite nullC (.load 8 o 8) (.load 6 o 8)

/-- **A leaf past `Mem::get`**: the word's lanes `l0`, `l1`, `l2` stored to slots `112`, `120`,
`96` (region `0`'s `120`, `128`, `104`) and nothing else, RBX `nbits` (the hint's `8` in region
`h`), RSP kept. -/
@[expose] def GetLeaf (S : SState) (ro : List Nat) (h : Nat) (l0 l1 l2 : Sym) : Prop :=
  writesWithin S [(0, 104, 112), (0, 120, 136)] = true ∧
    frameFree true ro [(0, 104, 112), (0, 120, 136)] = true ∧
    (∀ i < 8, findWrite 0 (120 + i) S.mem = some (l0, i)) ∧
    (∀ i < 8, findWrite 0 (128 + i) S.mem = some (l1, i)) ∧
    (∀ i < 8, findWrite 0 (104 + i) S.mem = some (l2, i)) ∧
    S.reg .rbx = some (.load h 8 4) ∧ S.reg .rsp = some (.ptr 0 8)

/-- **`w507`'s run leaves** (2100 and 7096): RDX `fp + off`. -/
theorem w507_leaf1 : GetLeaf w507.S1 [5, 6, 7, 8] 7 (lane507 0) (lane507 8) (lane507 16) ∧
    w507.S1.reg .rdx = some (.bin .add .W64 (.load 0 56 8) (.load 7 16 4)) := by
  unfold GetLeaf; decide +kernel

/-- **`w507`'s heap leaf** (1734): RDX `ptr`, RBP the `Mem`, R14 the hint. -/
theorem w507_leaf2 : GetLeaf w507.S2 [5, 6, 7, 8] 7 (lane507 0) (lane507 8) (lane507 16) ∧
    w507.S2.reg .rdx = some (.load 7 16 4) ∧ w507.S2.reg .rbp = some (.ptr 2 0) ∧
    w507.S2.reg .r14 = some (.ptr 7 0) := by
  unfold GetLeaf; decide +kernel

/-- **`w1720`'s run leaves** (2100 and 7096), `Cell::UNWRITTEN`'s lanes (region `6`). -/
theorem w1720_leaf0 :
    GetLeaf w1720.S0 [5, 6] 5 (.load 6 0 8) (.load 6 8 8) (.load 6 16 8) ∧
    w1720.S0.reg .rdx = some (.bin .add .W64 (.load 0 56 8) (.load 5 16 4)) := by
  unfold GetLeaf; decide +kernel

/-- **`w1720`'s heap leaf** (1734). -/
theorem w1720_leaf1 :
    GetLeaf w1720.S1 [5, 6] 5 (.load 6 0 8) (.load 6 8 8) (.load 6 16 8) ∧
    w1720.S1.reg .rdx = some (.load 5 16 4) ∧ w1720.S1.reg .rbp = some (.ptr 2 0) ∧
    w1720.S1.reg .r14 = some (.ptr 5 0) := by
  unfold GetLeaf; decide +kernel

/-! ## The heap run -/

/-- **`w1734`'s leaves**: past `MAX_CELLS` (7096), nothing written; `heap_base::<Mem>`'s call
(back at 1743): the return address the only write, RDI slot `144`, RSI the `Mem`, RDX
`fp + ptr`. -/
theorem w1734_leaf : w1734.S0.mem = [] ∧ w1734.S0.reg .rsp = some (.ptr 0 8) ∧
    writesWithin w1734.S1 [(0, 0, 8)] = true ∧ frameFree true [5] [(0, 0, 8)] = true ∧
    w1734.S1.reg .rsp = some (.ptr 0 0) ∧ w1734.S1.reg .rdi = some (.ptr 0 152) ∧
    w1734.S1.reg .rsi = some (.ptr 2 0) ∧
    w1734.S1.reg .rdx = some (.bin .add .W64 (.load 0 56 8) (.reg .rdx)) ∧
    w1734.S1.reg .rbx = some (.reg .rbx) ∧ w1734.S1.reg .r14 = some (.ptr 5 0) := by
  decide +kernel

/-- **`wHeap`'s leaves**, nothing written: `heap_base`'s error (7551, EAX its tag); past
`MAX_CELLS` (7096); the run's start (2100), RBX `nbits`, RDX `heap_base`'s cell (slot `148`). -/
theorem wHeap_leaf : wHeap.S0.mem = [] ∧ wHeap.S0.reg .rsp = some (.ptr 0 8) ∧
    wHeap.S0.reg .rax = some (.load 0 152 4) ∧
    wHeap.S1.mem = [] ∧ wHeap.S1.reg .rsp = some (.ptr 0 8) ∧
    wHeap.S2.mem = [] ∧ wHeap.S2.reg .rsp = some (.ptr 0 8) ∧
    wHeap.S2.reg .rbx = some (.load 5 8 4) ∧ wHeap.S2.reg .rdx = some (.load 0 156 4) := by
  decide +kernel

/-! ## The loop's walks -/

/-- `w2100`'s writes: `bb` (EDX) to slot `1408`, and at 2109 `nbits` (EBX) to slot `720`. -/
@[expose] def w2100Lim : List (Nat × Nat × Nat) := [(0, 1416, 1424), (0, 728, 736)]

/-- **`w2100`'s leaves**: at 242 (`nbits = 0`), slot `1408` `bb`; at 2109, slot `720` `nbits`
too, RBP `0`; RSP kept, RBX and RDX kept. -/
theorem w2100_leaf :
    (∀ S ∈ [w2100.S0, w2100.S1], writesWithin S w2100Lim = true ∧
      (∀ i < 8, findWrite 0 (1416 + i) S.mem = some (.un .trunc .W32 (.reg .rdx), i)) ∧
      S.reg .rsp = some (.ptr 0 8) ∧ S.reg .rbx = some (.reg .rbx)) ∧
    frameFree true [] w2100Lim = true ∧
    (∀ i < 8, findWrite 0 (728 + i) w2100.S1.mem = some (.un .trunc .W32 (.reg .rbx), i)) ∧
    w2100.S1.reg .rbp = some (.lit 0) := by
  decide +kernel

/-- The lane of bit `j` (RBP): slot `112`'s, `120`'s or `96`'s word (region `0`'s `120`, `128`,
`104`), by `j >> 6`. -/
@[expose] def laneSel : Sym :=
  .ite (.cmp .eq .W64 laneS (.lit 0)) (.load 0 120 8)
    (.ite (.cmp .eq .W64 laneS (.lit 1)) (.load 0 128 8) (.load 0 104 8))

/-- Bit `j` of the word (`shrx`, then `and $1`). -/
@[expose] def bitS : Sym := .bin .and .W32 (.bin .shr .W64 laneSel (.reg .rbp)) (.lit 1)

/-- The cell `bb + j`. -/
@[expose] def cellS : Sym := .bin .add .W64 (.load 0 1416 8) (.reg .rbp)

/-- `used ≤ bb + j` (the cell truncated to `u32`). -/
@[expose] def growC : SBool :=
  .or (.cmp .ult .W64 (.load 2 736 8) (.un .trunc .W32 cellS))
    (.cmp .eq .W64 (.load 2 736 8) (.un .trunc .W32 cellS))

/-- `w2109`'s writes: the word's copy at slot `144` (its `24` bytes), the put's word at `1024`. -/
@[expose] def w2109Lim : List (Nat × Nat × Nat) := [(0, 152, 176), (0, 1032, 1056)]

/-- **`w2109`'s leaves**: the bound's panic (`j = 192`); else at 2130 (`bb + j` below `used`) or at
2185 (at or past it), the bit at slot `1024` and in R14, `0` at `1032` and `1040`, RBX the cell,
R15 its `u32`, R13 the `Mem`; RBP and RSP kept. -/
theorem w2109_leaf :
    writesWithin w2109.S1 w2109Lim = true ∧ frameFree true [] w2109Lim = true ∧
    (∀ i < 8, findWrite 0 (1032 + i) w2109.S1.mem = some (bitS, i)) ∧
    (∀ i < 8, findWrite 0 (1040 + i) w2109.S1.mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 0 (1048 + i) w2109.S1.mem = some (.lit 0, i)) ∧
    w2109.S1.reg .rsp = some (.ptr 0 8) ∧ w2109.S1.reg .rbp = some (.reg .rbp) ∧
    w2109.S1.reg .rbx = some cellS ∧ w2109.S1.reg .r15 = some (.un .trunc .W32 cellS) ∧
    w2109.S1.reg .r13 = some (.ptr 2 0) ∧ w2109.S1.reg .r14 = some bitS := by
  decide +kernel

/-- **`w2161`'s leaves**: `j + 1` in RBP, nothing written; at 2109 if it is not `nbits` (slot
`720`), else at 242. -/
theorem w2161_leaf :
    w2161.S0.mem = [] ∧ w2161.S0.reg .rsp = some (.ptr 0 8) ∧
    w2161.S0.reg .rbp = some (.bin .add .W64 (.reg .rbp) (.lit 1)) := by
  decide +kernel

/-- **The inlined put's code** in the loop (`PutStates`' table): grow `2185`/`2190`, lookup `2130`,
the store's cut `.LBB484_355` (`2158`, AL the `linked` flag), conflict `.LBB484_357` (`2166`, back
at `2173`), the error's staging `.LBB484_1157` (`7935`) and exit `.LBB484_1163` (`7991`), spread's
return `2198`, the continuation `.LBB484_356` (`2161`); the word at `1024(%rsp)`, the bit (R14)
and two zeros. -/
@[expose] def putBD : PutCode where
  iG := 2185
  jG := 2190
  iL := 2130
  iA := 2158
  iC := 2166
  jC := 2173
  iCok := 2158
  iSt := 7935
  iE := 7991
  jS := 2198
  iN := 2161
  iN2 := 2161
  q := 1024
  r := .r15
  mr := .r13
  rr := .rbx
  lk := .rax
  ra := .rcx
  rb := .rax
  e0 := .reg .r14
  e8 := .lit 0
  e16 := .lit 0
  rs := [.rbx, .rbp, .r14, .r15]
  rl := [.r13]
  rm := []

/-! The put's walks meet `put_cell`'s checks. -/

theorem putBD_wf : putBD.wf = true := by decide +kernel
theorem putBD_G : growOk putBD true pG.S0 = true := by decide +kernel
theorem putBD_GR : quietLeaf (putBD.rs ++ putBD.rl) pGR.S0 = true := by decide +kernel
theorem putBD_C : errCallOk putBD true pC.S0 = true := by decide +kernel

theorem putBD_L {lv : List Leaf}
    (h : run ExecuteMem.code jt [putBD.iA, putBD.iC] putBD.iL (lookS putBD.mr putBD.r) = some lv) :
    lv.all (lookLeafOk putBD) = true := by
  rw [show putBD.iA = 2158 from rfl, show putBD.iC = 2166 from rfl, show putBD.iL = 2130 from rfl,
    show putBD.mr = .r13 from rfl, show putBD.r = .r15 from rfl, pL] at h
  cases h; decide +kernel

theorem putBD_CR {lv : List Leaf}
    (h : run ExecuteMem.code jt [putBD.iCok, putBD.iSt] putBD.jC putS0 = some lv) :
    lv.all (confRetOk putBD true) = true := by
  rw [show putBD.iCok = 2158 from rfl, show putBD.iSt = 7935 from rfl,
    show putBD.jC = 2173 from rfl, pCR] at h
  cases h; decide +kernel

theorem putBD_St : copiesAt pSt.S0.mem 0 760 95 472 = true ∧
    writesWithin pSt.S0 [(0, 760, 855)] = true ∧ frameFree true [] [(0, 760, 855)] = true ∧
    pSt.S0.reg putBD.ra = some (.reg putBD.ra) ∧ pSt.S0.reg putBD.rb = some (.reg putBD.rb) ∧
    pSt.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem putBD_E : (∀ i < 8, findWrite 1 (0 + i) pE.S0.mem = some (.reg putBD.ra, i)) ∧
    findWrite 1 8 pE.S0.mem = some (.un .trunc .W8 (.reg putBD.rb), 0) ∧
    copiesAt pE.S0.mem 1 9 95 760 = true ∧ writesWithin pE.S0 [(1, 0, 104)] = true ∧
    pE.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem putBD_A {lv : List Leaf}
    (h : run ExecuteMem.code jt [putBD.iN] putBD.iA putS0 = some lv) :
    lv.all (afterLeafOk putBD true) = true := by
  rw [show putBD.iN = 2161 from rfl, show putBD.iA = 2158 from rfl, pA] at h
  cases h; decide +kernel

theorem putBD_SR {lv : List Leaf}
    (h : run ExecuteMem.code jt [putBD.iE, putBD.iN2] putBD.jS putS0 = some lv) :
    lv.all (spreadRetOk putBD true) = true := by
  rw [show putBD.iE = 7991 from rfl, show putBD.iN2 = 2161 from rfl,
    show putBD.jS = 2198 from rfl, pSR] at h
  cases h; decide +kernel

end

end ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose
