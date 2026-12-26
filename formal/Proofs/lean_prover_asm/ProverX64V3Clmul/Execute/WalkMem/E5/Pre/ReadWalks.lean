module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.States
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates
public import ProverX64V3Clmul.Execute.WalkMem.ReadStep
public import ProverX64V3Clmul.Execute.WalkMem.ReadEnsure
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase.ExitAt
public meta import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates
public meta import ProverX64V3Clmul.Execute.WalkMem.ReadPush
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the reads' walks

Read `j` (`3736`, R15 `4 j`, R14 `272 - 16 j`, R13 the `Mem`) of the cell at `2336 + 4 j`
(`execute.rs:1391`, `Machine::read` inlined):

- the ensure (`sReadAt j`, `ensChk`), `Mem::grow`'s call (`rG`, from `sGrow`) and return (`rGr`);
- the store (`rS`, from `sStore`, `On.read_stepG`'s `readLeafG`): `counts` raised by a branch
  (`gtC`, `tmK`); the word's low lanes spilled to `112(%rsp)`, RDI the top lane (spilled to
  `128(%rsp)` before the push, which reloads it); `grow_one` (`rO`) and the push (`rP`);
- after the read (`sAfterAt j`, `afterChk`, `3779`): the top lane nonzero, `KeccakInput`
  (`7030`, `rKe`; `ExecError::new` with the fault `9` at `752(%rsp)` into `464(%rsp)`, `rKer` to the
  error exit); else the low lanes to `144(%rsp) + 16 j`, the count to `2208(%rsp) + 4 j`, on to the
  next read (`3736`) or after the last to `keccak_input` (`4151`).

`reads_chk` checks the ensure's and the after-walk's leaves of all 17 reads in one
`decide +kernel` (rule 14); `ens_walk`, `after_walk` take one out.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Pre

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

@[expose] public section

/-- The store (`3740`): R13 the `Mem`, the cell in RBX; region `5` the page's entry, `6` the cell;
the word's spill (`112(%rsp)`) 16-aligned. -/
def sStore : SState := E2.lookSG [(.r13, .ptr 2 0)] (.reg .rbx) [120]

/-- After read `j` (`3779`), R15 `4 j`, R14 `272 - 16 j`, R13 the `Mem`. -/
def sAfterAt (j : Nat) : SState :=
  handlerS [] [] [(.r15, .lit (4 * j)), (.r14, .lit (272 - 16 * j)), (.r13, .ptr 2 0)] [] [] []
    [alignFactAt 0 120 16]

/-- `Mem::grow`'s call (`3789`): R13 the `Mem`. -/
def sGrow : SState := handlerS [] [] [(.r13, .ptr 2 0)] []

/-- The cell's page past the table (`8083`). -/
def readPage : SBool :=
  .not (.cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.reg .rbx)) (.lit 16)) (.load 2 16 8))

/-- `counts` below the cell's count one more (`ja .LBB484_628`). -/
def gtC : SBool :=
  .and (.not (.cmp .ult .W32 E3.Set.cntS (.load 2 760 4)))
    (.not (.cmp .eq .W32 E3.Set.cntS (.load 2 760 4)))

/-- `counts`' new value at a store leaf: the count one more where `gtC`, else `counts`. -/
def tmK (lf : Leaf) : Sym := if (gtC, true) ∈ lf.conds then E3.Set.cntS else .load 2 760 4

/-- The registers the read keeps across `grow_one` and the push: the cell, its count before, the
loop's counters. -/
def readKeep : List Reg64 := [.rbx, .r12, .r14, .r15]

/-- The store's frame writes: the word's spills (`112(%rsp)` to `136(%rsp)`). -/
def readLim : List (Nat × Nat × Nat) := [(0, 120, 144)]

/-- **A store leaf's values**: RBX, R14, R15 kept, R12 the cell's count, RDI its top lane, the low lanes at
region `0`'s `120` and `128`. -/
def storeFacts (S : SState) : Bool :=
  decide (S.reg .rbx = some (.reg .rbx)) && decide (S.reg .r14 = some (.reg .r14)) &&
    decide (S.reg .r15 = some (.reg .r15)) && decide (S.reg .r12 = some (.load 6 24 4)) &&
    decide (S.reg .rdi = some (.load 6 16 8)) &&
    (List.range 8).all (fun i ↦ decide (findWrite 0 (120 + i) S.mem = some (.load 6 0 8, i))) &&
    (List.range 8).all (fun i ↦ decide (findWrite 0 (128 + i) S.mem = some (.load 6 8 8, i)))

/-- Read `j`'s cell, as the ensure loads it. -/
def cellS (j : Nat) : Sym := .load 0 (2344 + 4 * j) 4

/-- **The ensure's leaf**: nothing written, RSP `R`, RBX the cell, R13 to R15 as at the entry. -/
def ensLeaf (j : Nat) (S : SState) : Bool :=
  decide (S.mem = []) && decide (S.reg .rsp = some (.ptr 0 8)) &&
    decide (S.reg .rbx = some (cellS j)) && decide (S.reg .r13 = some (.ptr 2 0)) &&
    decide (S.reg .r14 = some (.lit (272 - 16 * j))) && decide (S.reg .r15 = some (.lit (4 * j)))

/-- **Read `j`'s ensure walk's leaves**: `used ≤ a` to `Mem::grow` (3789), else the store (3740). -/
def ensChk (j : Nat) : Option (List Leaf) → Bool
  | some [l0, l1] =>
    decide (l0.conds = [(usedLeS (cellS j), true)]) && decide (l0.stop = .at 3789) &&
      decide (l1.conds = [(usedLeS (cellS j), false)]) && decide (l1.stop = .at 3740) &&
      decide (l1.S = l0.S) && ensLeaf j l0.S
  | _ => false

/-- The top lane nonzero (`testq %rdi, %rdi; jne`). -/
def topC : SBool := .not (.cmp .eq .W64 (.bin .and .W64 (.reg .rdi) (.reg .rdi)) (.lit 0))

/-- Where read `j`'s after-walk goes on: the next read's, or after the last `keccak_input`. -/
def readNext (j : Nat) : Nat := if j = 16 then 4151 else 3736

/-- **The after-walk's leaf on**: the low lanes (from `112(%rsp)`) to `144(%rsp) + 16 j`, the count
(R12) to `2208(%rsp) + 4 j`; RSP `R`, R13 the `Mem`, R14 and R15 the next read's. -/
def afterLeaf (j : Nat) (S : SState) : Bool :=
  writesWithin S [(0, 152 + 16 * j, 168 + 16 * j), (0, 2216 + 4 * j, 2220 + 4 * j)] &&
    frameFree false [] [(0, 152 + 16 * j, 168 + 16 * j), (0, 2216 + 4 * j, 2220 + 4 * j)] &&
    (List.range 8).all (fun i ↦
      decide (findWrite 0 (152 + 16 * j + i) S.mem = some (.load 0 120 8, i))) &&
    (List.range 8).all (fun i ↦
      decide (findWrite 0 (160 + 16 * j + i) S.mem = some (.load 0 128 8, i))) &&
    (List.range 4).all (fun i ↦
      decide (findWrite 0 (2216 + 4 * j + i) S.mem = some (.un .trunc .W32 (.reg .r12), i))) &&
    decide (S.reg .rsp = some (.ptr 0 8)) && decide (S.reg .r13 = some (.ptr 2 0)) &&
    decide (S.reg .r14 = some (.lit (256 - 16 * j))) && decide (S.reg .r15 = some (.lit (4 * j + 4)))

/-- **The after-walk's leaf to `KeccakInput`**: nothing written, RSP `R`. -/
def topErrLeaf (S : SState) : Bool := writesWithin S [] && decide (S.reg .rsp = some (.ptr 0 8))

/-- **Read `j`'s after-walk's leaves**: the top lane nonzero (7030), else on. -/
def afterChk (j : Nat) : Option (List Leaf) → Bool
  | some [l0, l1] =>
    decide (l0.conds = [(topC, true)]) && decide (l0.stop = .at 7030) && topErrLeaf l0.S &&
      decide (l1.conds = [(topC, false)]) && decide (l1.stop = .at (readNext j)) && afterLeaf j l1.S
  | _ => false

end

set_option Elab.async false

sym_walk rG := run code jt [] 3789 sGrow
sym_walk rGr := run code jt [3740] 3794 sNone
sym_walk rS := run code jt [3779, 3773, 3770, 8083] 3740 sStore
sym_walk rO := run code jt [] 3770 sNone
sym_walk rP := run code jt [3779] 3773 (pushSG .rbp [.r13])
sym_walk rKe := run code jt [] 7030 sNone
sym_walk rKer := run code jt [7658] 7039 sNone

/-- **The 17 reads' ensure and after walks** pass `ensChk` and `afterChk`. -/
public theorem reads_chk : (List.range 17).all (fun j ↦
    ensChk j (run code jt [3740, 3789] 3736 (sReadAt j)) &&
      afterChk j (run code jt [3736, 4151, 7030] 3779 (sAfterAt j))) = true := by
  decide +kernel

/-- **Read `j`'s ensure walk** (`j < 17`). -/
public theorem ens_walk {j : Nat} (hj : j < 17) : ∃ Sl,
    run code jt [3740, 3789] 3736 (sReadAt j) =
      some [⟨[(usedLeS (cellS j), true)], Sl, .at 3789⟩, ⟨[(usedLeS (cellS j), false)], Sl, .at 3740⟩] ∧
      ensLeaf j Sl = true := by
  have h := List.all_eq_true.mp reads_chk j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true] at h
  have h1 := h.1
  revert h1
  generalize run code jt [3740, 3789] 3736 (sReadAt j) = r
  intro h1
  match r, h1 with
  | some [⟨cs0, S0, st0⟩, ⟨cs1, S1, st1⟩], h1 =>
    simp only [ensChk, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, h0⟩ := h1
    exact ⟨_, rfl, h0⟩

/-- **Read `j`'s after-walk** (`j < 17`). -/
public theorem after_walk {j : Nat} (hj : j < 17) : ∃ S0 S1,
    run code jt [3736, 4151, 7030] 3779 (sAfterAt j) =
      some [⟨[(topC, true)], S0, .at 7030⟩, ⟨[(topC, false)], S1, .at (readNext j)⟩] ∧
      topErrLeaf S0 = true ∧ afterLeaf j S1 = true := by
  have h := List.all_eq_true.mp reads_chk j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true] at h
  have h2 := h.2
  revert h2
  generalize run code jt [3736, 4151, 7030] 3779 (sAfterAt j) = r
  intro h2
  match r, h2 with
  | some [⟨cs0, S0, st0⟩, ⟨cs1, S1, st1⟩], h2 =>
    simp only [afterChk, Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, h0⟩, rfl⟩, rfl⟩, h1⟩ := h2
    exact ⟨S0, S1, rfl, h0, h1⟩

/-- **`Mem::grow`'s call** (`rG`, R13 the `Mem`) **and return** (`rGr`), as `On.ensure_stepG` takes
them: RBX the cell, R13 to R15 kept. -/
public theorem grow_leaves :
    (writesWithin rG.S0 [(0, 0, 8)] = true ∧ frameFree false [] [(0, 0, 8)] = true ∧
      rG.S0.reg .rsp = some (.ptr 0 0) ∧ rG.S0.reg .rdi = some (.ptr 2 0) ∧
      rG.S0.reg .rsi = some (.reg .rbx) ∧ rG.S0.reg .r13 = some (.ptr 2 0) ∧
      ∀ x ∈ [Reg64.rbx, .r14, .r15], rG.S0.reg x = some (.reg x)) ∧
    (rGr.S0.mem = [] ∧ rGr.S0.reg .rsp = some (.ptr 0 8) ∧
      ∀ x ∈ [Reg64.rbx, .r13, .r14, .r15], rGr.S0.reg x = some (.reg x)) := by
  decide +kernel

/-- **The read's store, `grow_one` and push**, as `On.read_stepG` takes them, and the store leaves'
values (`storeFacts`). -/
public theorem store_ok :
    (∃ lv, run code jt [3779, 3773, 3770, 8083] 3740 sStore = some lv ∧
      lv.all (readLeafG 3779 3773 3770 readPage .rbp [.r13] [.r13] [(.rdi, 128)] readLim
        E3.Set.cntS tmK) = true ∧
      ∀ lf ∈ lv, lf.stop ≠ .at 8083 → storeFacts lf.S = true ∧
        ((gtC, true) ∈ lf.conds ∨ (gtC, false) ∈ lf.conds)) ∧
    growLeafB .rbp (readKeep ++ [.r13]) rO.S0 = true ∧
    pushLeafG .rbp readKeep [.r13] [(.rdi, 128)] (.un .trunc .W32 (.reg .rbx)) rP.S0 = true := by
  exact ⟨⟨_, rS, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- `KeccakInput`'s call has the pc in EDX. -/
public theorem rKe_dx : dxOk rKe.S0 = true := by decide +kernel

/-- **`KeccakInput`'s call** (`rKe`, as `fault_exitG` takes it): `ExecError::new` into
`464(%rsp)`, the fault's tag `9` at `752(%rsp)`; **and the return** (`rKer`) to the error exit. -/
public theorem keccakInput_leaves :
    (rKe.S0.reg .rdi = some (.ptr 0 ((464 + 8 : Nat) : Int)) ∧
      rKe.S0.reg .rcx = some (.ptr 0 ((752 + 8 : Nat) : Int)) ∧
      rKe.S0.reg .rsi = some (.load 0 48 8) ∧ rKe.S0.reg .rsp = some (.ptr 0 0) ∧
      writesWithin rKe.S0 [(0, 0, 8), (0, 760, 768)] = true ∧
      frameFree true [] [(0, 0, 8), (0, 760, 768)] = true ∧
      (List.range 4).all (fun t ↦ findWrite 0 (752 + 8 + t) rKe.S0.mem == some (.lit 9, t)) = true) ∧
    ∃ lv, run code jt [7658] 7039 (handlerS [] [] [] [] [] [] []) = some lv ∧
      lv.all (exitLeafOk 464 []) = true :=
  ⟨by decide +kernel, _, rKer, by decide +kernel⟩

end ProverX64V3Clmul.Execute.WalkMem.E5.Pre
