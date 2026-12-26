module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Cuts

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64), `reads`: the cuts

`read(c)` then `in_k` three times, each a call of `{closure#17}(out, self, what, cell)` (RDI the
result at `2456`, `2528`, `2600(%rsp)`; RSI the segment; RDX:ECX the operand's name; R8D the cell),
its result's tag tested against the `Ok` niche `-1`; then the word to `24`, `160`, `32(%rsp)` and
the count to `64`, `112`, `144(%rsp)`. A fault goes to `ExecError::new(192(%rsp), program, pc,
&result)` and on to the error exit `.LBB520_1600` (10053). Directives of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`:

| cut | directive | what |
|---|---|---|
| `E` | 4830 (`.LBB520_866`) | the entry: RBX `ac`, R12 `ad`, R14 `af` |
| `R1`, `R2`, `R3` | 4838, 4850, 4862 | after each call: its result's tag |
| `X` | 4868 | the row's entry: `c`, `d`, `f` in the frame |
| `F 9952`, `F 9959`, `F 10047` | `_1588`, `_1589`, `_1599` | a read's fault |

The cuts are `RowKit.Cuts`' (`mkCut`): the frame, the segment, `malloc`'s GOT slot, the base
words; and the program (`88(%rsp)`, ghost 31) for `ExecError::new`. Ghosts 40, 41, 42 the cells
`ac`, `ad`, `af`; 43, 44, 45 the words `c`, `d`, `f` once stored, 46, 47, 48 their counts.

A fault's path is `ErrCall`'s, from `ErrCall.entry 0 i ret` (the cells' frame alone, no fault stored):
`ExecError::new` returns to 9958, 9965 (then `jmp .LBB520_1600`) or straight to the error exit
`.LBB520_1600` (10053).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.RowKit (mkCut)

@[expose] public section

/-- Where the piece writes beside `RowKit.kitDirty`: `c` (`24`), `f` (`32`), the counts (`64`,
`112`, `144`), `d` (`160`), the three results (`2456` to `2672`). -/
def D : List (Nat × Nat × Nat) :=
  [(0, 32, 48), (0, 72, 76), (0, 120, 124), (0, 152, 156), (0, 168, 176), (0, 2464, 2680)]

/-- The program, `88(%rsp)` (ghost 31). -/
def progW : Write := ⟨0, 96, 8, .var 31⟩

/-- `c` at `24(%rsp)`, `d` at `160(%rsp)`. -/
def cW : Write := ⟨0, 32, 8, .var 43⟩
def dW : Write := ⟨0, 168, 8, .var 44⟩

/-- `f` at `32(%rsp)`. -/
def fW : Write := ⟨0, 40, 8, .var 45⟩

/-- The reads' counts at `64(%rsp)`, `112(%rsp)`, `144(%rsp)` (ghosts 46, 47, 48). -/
def k0W : Write := ⟨0, 72, 4, .var 46⟩
def k1W : Write := ⟨0, 120, 4, .var 47⟩
def k2W : Write := ⟨0, 152, 4, .var 48⟩

/-- A cut of the piece. -/
abbrev cut (i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write) (ret : Nat := 0) : Cut2 :=
  mkCut D i [] regs (progW :: ws) (ret := ret)

/-- `.LBB520_866`, the entry; the first call returns to `4838`. -/
def E : Cut2 := cut 4830 [(.rbx, .var 40), (.r12, .var 41), (.r14, .var 42)] [] 4838

/-- After the first call; the second returns to `4850`. -/
def R1 : Cut2 := cut 4838 [(.r12, .var 41), (.r14, .var 42)] [] 4850

/-- After the second call, `c` stored; the third returns to `4862`. -/
def R2 : Cut2 := cut 4850 [(.r14, .var 42)] [cW, k0W] 4862

/-- After the third call, `c` and `d` stored. -/
def R3 : Cut2 := cut 4862 [] [cW, dW, k0W, k1W]

/-- The row's entry: `c`, `d`, `f` stored. -/
def X : Cut2 := cut 4868 [] [cW, dW, fW, k0W, k1W, k2W]

/-- A read's fault, the jump's target. -/
def F (i : Nat) : Cut2 := cut i [] []

/-- The directives the jumps of the piece's paths go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(4839, 9952), (4851, 9959), (4863, 10047), (9958, 10053), (9965, 10053)]

end

end ProverX64V3Clmul.Execute.SegWalk.Jump.Reads
