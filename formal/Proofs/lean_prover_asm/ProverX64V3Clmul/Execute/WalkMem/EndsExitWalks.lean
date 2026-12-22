module

public import ProverX64V3Clmul.Execute.WalkMem.EndsDrop
public import ProverX64V3Clmul.Execute.WalkMem.ErrCopy
public import ProverX64V3Clmul.Execute.WalkMem.EndsGlue
public meta import ProverX64V3Clmul.Execute.WalkMem.ErrCopy
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.Bridge
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s write-back: its walks (x86-64)

- `wExStop` (`.LBB484_1073`, 7390): the stop's exit; BL `1`, EDX the stop's pc (slot `1356`), EAX
  `fp` (slot `92`), R14 the `Run`, then the halt's write-back at 7396.
- `wEx1` (`.LBB484_1075`, 7396): the pc, `fp`, `next_free` and the step count into the `Run`; the
  taken streams, bytecode counts and profile back into it (the placeholders own no block, so no
  `free`); the `RowSet` copied from the loop's (`R + 1488`) to `R + 144`; then
  `drop_glue::<RowSet>` on the `Run`'s placeholder (`ra + 48`), returning to 7454.
- `wEx2` (7454): the `RowSet` copied from `R + 144` into the `Run`, `Ok(b)` into the result, the
  frame popped, `ret`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- The `Run`'s placeholder words the write-back tests: the streams' and the counts' capacities
`0`, the profile `None`. -/
def exitW : List Write := [⟨3, 0, 8, .lit 0⟩, ⟨3, 24, 8, .lit 0⟩, ⟨3, 240, 8, .lit (2 ^ 64 - 1)⟩]

/-- The state at 7396: R14 the `Run`. -/
def ex1S : SState := handlerS [] [] [(.r14, .ptr 3 0)] exitW

/-- The state at 7454, past the drop: the fixed regions, R14 the `Run`'s `RowSet`, the result's
address at slot `24`. -/
def ex2S : SState :=
  { initRo [] fixedSizes [(.rsp, .ptr 0 8), (.r14, .ptr 3 48)] with known := [⟨0, 32, 8, .ptr 1 0⟩] }

/-- The drop's label. -/
abbrev dropLabel : Label := ProverX64V3Clmul.Execute.TraceRowSetRowSet.entryLabel

/-- **A walk wrote the words `ws`** (region, offset, bytes, value). -/
def writesWords (mem : List Write) (ws : List (Nat × Nat × Nat × Sym)) : Bool :=
  ws.all fun q ↦ (List.range q.2.2.1).all fun i ↦ findWrite q.1 (q.2.1 + i) mem == some (q.2.2.2, i)

/-- **A walk copied `n` bytes** of region `0` from `o` to region `r` from `d`. -/
def copiesAt (mem : List Write) (r d n o : Nat) : Bool :=
  (List.range n).all fun i ↦ copyByteOk (findWrite r (d + i) mem) o i

/-- The `Run`'s words the write-back writes before the drop. -/
def ex1Words : List (Nat × Nat × Nat × Sym) :=
  [(3, 0, 8, .load 0 1448 8), (3, 8, 8, .load 0 1280 8), (3, 16, 8, .load 0 720 8),
    (3, 24, 8, .load 0 1440 8), (3, 32, 8, .load 0 1384 8), (3, 40, 8, .load 0 1464 8),
    (3, 240, 8, .lit (2 ^ 64 - 1)), (3, 264, 8, .reg .rcx), (3, 280, 4, .load 0 964 4),
    (3, 276, 4, .un .trunc .W32 (.reg .rax)), (3, 272, 4, .un .trunc .W32 (.reg .rdx))]

/-- The result's words. -/
def ex2Words : List (Nat × Nat × Nat × Sym) :=
  [(1, 0, 8, .lit (2 ^ 64 - 1)), (1, 8, 1, .un .trunc .W8 (.reg .rbx))]

end

set_option Elab.async false

sym_walk wExStop := run ExecuteMem.code jt [7396] 7390 (handlerS [] [] [] [])
sym_walk wEx1 := run ExecuteMem.code jt [] 7396 ex1S
sym_walk wEx2 := run ExecuteMem.code jt [] 7454 ex2S

public section

theorem exStop_leaves : run ExecuteMem.code jt [7396] 7390 (handlerS [] [] [] []) =
    some [⟨[], wExStop.S0, .at 7396⟩] := by
  rw [wExStop]

/-- The stop's exit: nothing written; BL `1`, EDX the stop's pc, EAX `fp`, R14 the `Run`, RCX
kept. -/
theorem exStop_S0 : wExStop.S0.mem = [] ∧ wExStop.S0.reg .rsp = some (.ptr 0 8) ∧
    wExStop.S0.reg .rbx = some (.bin .merge .W8 (.reg .rbx) (.lit 1)) ∧
    wExStop.S0.reg .rdx = some (.load 0 1364 4) ∧ wExStop.S0.reg .rax = some (.load 0 100 4) ∧
    wExStop.S0.reg .r14 = some (.ptr 3 0) ∧ wExStop.S0.reg .rcx = some (.reg .rcx) := by
  heavy_decide

theorem ex1_leaves : run ExecuteMem.code jt [] 7396 ex1S =
    some [⟨[], wEx1.S0, .call dropLabel 7454⟩] := by
  rw [wEx1]

/-- **The write-back before the drop**: the return address pushed, the `RowSet` copied to
`R + 144`, the `Run`'s words; RDI and R14 the `Run`'s placeholder `RowSet`, RBX kept. -/
theorem ex1_S0 : writesWithin wEx1.S0 [(0, 0, 8), (0, 152, 344), (3, 0, 48), (3, 240, 288)] = true ∧
    findWrite 0 0 wEx1.S0.mem = some (.retAddr, 0) ∧
    (∀ w ∈ wEx1.S0.mem, w.r = 0 → w.off < 8 → w = ⟨0, 0, 8, .retAddr⟩) ∧
    copiesAt wEx1.S0.mem 0 152 192 1496 = true ∧ writesWords wEx1.S0.mem ex1Words = true ∧
    wEx1.S0.reg .rdi = some (.ptr 3 48) ∧ wEx1.S0.reg .r14 = some (.ptr 3 48) ∧
    wEx1.S0.reg .rbx = some (.reg .rbx) ∧ wEx1.S0.reg .rsp = some (.ptr 0 0) := by
  heavy_decide

theorem ex2_leaves : run ExecuteMem.code jt [] 7454 ex2S =
    some [⟨[], wEx2.S0, .ret (.load 0 2688 8)⟩] := by
  rw [wEx2]

/-- **The write-back after the drop**: the `RowSet` copied into the `Run`, `Ok(b)` into the result;
the saved registers popped, RSP past the return address. -/
theorem ex2_S0 : writesWithin wEx2.S0 [(1, 0, 9), (3, 48, 240)] = true ∧
    copiesAt wEx2.S0.mem 3 48 192 152 = true ∧ writesWords wEx2.S0.mem ex2Words = true ∧
    wEx2.S0.reg .rbx = some (.load 0 2640 8) ∧ wEx2.S0.reg .r12 = some (.load 0 2648 8) ∧
    wEx2.S0.reg .r13 = some (.load 0 2656 8) ∧ wEx2.S0.reg .r14 = some (.load 0 2664 8) ∧
    wEx2.S0.reg .r15 = some (.load 0 2672 8) ∧ wEx2.S0.reg .rbp = some (.load 0 2680 8) ∧
    wEx2.S0.reg .rsp = some (.ptr 0 2696) := by
  heavy_decide

end

end ProverX64V3Clmul.Execute.WalkMem
