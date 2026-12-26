module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.States
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.WalkMem.HintEntry
public meta import ProverX64V3Clmul.Execute.WalkMem.HintEntry
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Execute.WalkMem.ErrCopy
public import ProverX64V3Clmul.Execute.WalkMem.Leaf
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E2.GetWord
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.GetWord
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase.Walks

/-!
# `walk::<Mem>`'s `BitDecomposeExp` handler (x86-64): the walks (`BitDecomposeExp.States`)
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (sEnt sNone sHint)

set_option Elab.async false

sym_walk wEnt := run code jt [1060, 1072] 1055 hintS
sym_walk wErr := run code jt [] 1060 sNone
sym_walk wErrRet := run code jt [7658, 1072] 1067 sNone
sym_walk w1072 := run code jt [1076, 1639] 1072 hintS
sym_walk w1076 := run code jt [1645] 1076 sHit
sym_walk w1639 := run code jt [1645] 1639 hintS
sym_walk w1645 := run code jt [7138] 1645 sWord
sym_walk w7138 := run code jt [] 7138 sNone
sym_walk w7151 := run code jt [7658] 7151 sAlign
sym_walk w1656 := run code jt [7217, 1666, 2211, 7103] 1656 sHint
sym_walk w7217 := run code jt [] 7217 sNone
sym_walk w7227 := run code jt [7658] 7227 sNone
sym_walk w7103 := run code jt [] 7103 sNone
sym_walk w7628 := run code jt [7658] 7628 sNone

public section

/-- **The entry's walk** checks the value's cell (`E2.cell_entry`). -/
theorem wEnt_cell : CellWalk 1055 1072 1060 := ⟨_, wEnt, by decide +kernel⟩

/-- **`Mem::get`'s walks** (`E2.get_word`), to the `cmove`'s cut at 1645. -/
theorem get_walks : GetWalks 1072 1076 1639 1645 :=
  ⟨⟨_, w1072, by decide +kernel⟩, ⟨_, _, _, _, _, w1076, by decide +kernel⟩,
    ⟨_, w1639, by decide +kernel⟩⟩

/-- **`wErr`'s leaf**: `ExecError::new` into slot `144` with the fault `OutOfMemory` (tag `6`) at
slot `464`, the program from slot `72`. -/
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

/-- A fault's call of `ExecError::new` (`BitsBase.fault_exit_at`'s `h1`): into slot `144`, the
fault at slot `464` of tag `tv`, the program from slot `40`, the writes in the return address and the fault (`BitsBase.oomLim`). -/
@[expose] def FaultCall (S : SState) (tv : Sym) : Prop :=
  S.reg .rdi = some (.ptr 0 152) ∧ S.reg .rcx = some (.ptr 0 472) ∧
    S.reg .rsi = some (.load 0 48 8) ∧ S.reg .rsp = some (.ptr 0 0) ∧
    writesWithin S [(0, 0, 8), (0, 472, 544)] = true ∧ frameFree true [] [(0, 0, 8), (0, 472, 544)] = true ∧
    (List.range 4).all (fun t ↦ findWrite 0 (472 + t) S.mem == some (tv, t)) = true ∧ dxOk S = true

/-- A fault's return to the error exit (`BitsBase.fault_exit_at`'s `h3`): slot `144` copied to
the result, frame scratch `lim` written besides. -/
@[expose] def FaultRet (S : SState) (lim : List (Nat × Nat × Nat)) : Prop :=
  copiesAt S.mem 1 0 104 152 = true ∧ writesWithin S ((1, 0, 104) :: lim) = true ∧
    frameFree true [] lim = true ∧ S.reg .rsp = some (.ptr 0 8)

/-- **`NotInK`'s call** (7138): tag `2`. -/
theorem notInK_leaf : FaultCall w7138.S0 (.lit 2) := by unfold FaultCall; decide +kernel

/-- **`NotInK`'s return** (`.LBB484_1092`, from 7151). -/
theorem notInKRet_leaf : FaultRet w7151.S0 [] := by unfold FaultRet; decide +kernel

/-- **`NotAGPower`'s call** (7217): tag `3`. -/
theorem notPow_leaf : FaultCall w7217.S0 (.lit 3) := by unfold FaultCall; decide +kernel

/-- **`NotAGPower`'s return** (`.LBB484_1098`, from 7227): the error staged at `464(%rsp)` too. -/
theorem notPowRet_leaf : FaultRet w7227.S0 [(0, 472, 552)] := by unfold FaultRet; decide +kernel

/-- **The run's `OutOfMemory`** (7103, `.LBB484_1096`): tag `6`. -/
theorem oom_leaf : FaultCall w7103.S0 (.lit 6) := by unfold FaultCall; decide +kernel

/-- **The run's `OutOfMemory`'s return** (`.LBB484_1028`, from 7628). -/
theorem oomRet_leaf : FaultRet w7628.S0 [] := by unfold FaultRet; decide +kernel

/-- `Mem::get`'s word's high lanes are not both `0`: `in_k`'s `NotInK` (region `5` the word). -/
@[expose] def notKC : SBool := (SBool.cmp .eq .W64 (.bin .or .W64 (.load 5 16 8) (.load 5 8 8)) (.lit 0)).not

/-- **`w1645`'s leaves** (its type: `notKC`): `NotInK` (7138), nothing written; else `bounded_dlog(752(%rsp), c0,
nbits)` (RDI slot `752`, RSI the word's lane `0`, EDX the hint's `nbits`), the return address the
only write, R14 the hint. -/
theorem w1645_leaf :
    w1645.S0.mem = [] ∧ w1645.S0.reg .rsp = some (.ptr 0 8) ∧
    w1645.S1.reg .rdi = some (.ptr 0 760) ∧ w1645.S1.reg .rsi = some (.load 5 0 8) ∧
    w1645.S1.reg .rdx = some (.load 6 8 4) ∧ w1645.S1.reg .rsp = some (.ptr 0 0) ∧
    w1645.S1.reg .r14 = some (.ptr 6 0) ∧
    writesWithin w1645.S1 [(0, 0, 8)] = true ∧ frameFree true [5, 6] [(0, 0, 8)] = true := by
  decide +kernel

/-- `bounded_dlog`'s result is `None`: the tag's low bit (slot `752`) clear. -/
@[expose] def noneC : SBool := .cmp .eq .W8 (.bin .and .W8 (.load 0 760 1) (.lit 1)) (.lit 0)

/-- The frame run's end `fp + off + nbits` (the hint in region `5`). -/
@[expose] def runEndS : Sym := .bin .add .W64 (.bin .add .W64 (.load 0 56 8) (.load 5 16 4)) (.load 5 8 4)

/-- **A leaf past `bounded_dlog`'s `Some`**: `n`'s low word (slot `768`) to slot `112`, its high
word (slot `776`) to slot `96`, nothing else written; RBX `nbits`, RSP kept. -/
@[expose] def NLeaf (S : SState) : Prop :=
  writesWithin S [(0, 104, 112), (0, 120, 128)] = true ∧
    frameFree true [5] [(0, 104, 112), (0, 120, 128)] = true ∧
    (∀ i < 8, findWrite 0 (120 + i) S.mem = some (.load 0 776 8, i)) ∧
    (∀ i < 8, findWrite 0 (104 + i) S.mem = some (.load 0 784 8, i)) ∧
    S.reg .rbx = some (.load 5 8 4) ∧ S.reg .rsp = some (.ptr 0 8)

/-- **`w1656`'s leaves**: `None`, `NotAGPower` (7217); else `bits_base`: a frame run past
`MAX_CELLS` (7103) or within (2211, RDX its start), or a heap run (1666, RDX `ptr`). -/
theorem w1656_leaf :
    w1656.S0.mem = [] ∧ w1656.S0.reg .rsp = some (.ptr 0 8) ∧
    NLeaf w1656.S1 ∧ w1656.S1.reg .rdx = some (.bin .add .W64 (.load 0 56 8) (.load 5 16 4)) ∧
    NLeaf w1656.S2 ∧ w1656.S2.reg .rdx = some (.load 5 16 4) ∧
    w1656.S2.reg .r14 = some (.ptr 5 0) := by
  unfold NLeaf; decide +kernel

end

end ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp
