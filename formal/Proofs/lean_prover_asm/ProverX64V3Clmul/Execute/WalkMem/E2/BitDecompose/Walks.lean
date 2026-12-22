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
sym_walk w2109 := run code jt [2130] 2109 s2109
sym_walk wGrow := run code jt [2130] 2190 sNone
sym_walk w2130 := run code jt [2109, 242] 2130 s2130
sym_walk wConf := run code jt [7658, 2158] 2173 sNone
sym_walk wSpread := run code jt [7658, 2109, 242] 2198 sNone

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
theorem errRet_leaf : copiesFrom wErrRet.S0.mem 1 104 152 = true ∧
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

end

end ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose
