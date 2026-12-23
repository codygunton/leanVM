module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Out.Walks
public meta import ProverX64V3Clmul.Execute.WalkMem.E5.Out.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the row's walks

The `Krow` push, from the write's end (`6557`, `.LBB484_961`) to the back edge (`5720`):

| directive | what |
|---|---|
| `6557` (`.LBB484_961`) | `wStage`: the row's first 152 bytes staged at `464(%rsp)` from `2176(%rsp)` (the placed fills, then the counts from `2208(%rsp)`); the row count's low 14 bits zero: a new chunk (`6575`); else the chunks' pointer to R14 and their count to RBX (`6596`) |
| `6606` (`.LBB484_969`) | `wRow`: the row at the last chunk's pointer plus `176` times its length R15: the staged 152 bytes at `0`, the fill (`2072(%rsp)`) at `152`, the pc, `fp` and the bytecode count at `160`, `164`, `168`; the chunk's length and the row count one more; on to `5720` |

`krow_layout` composes the two: the row's byte `o < 152` is `2176(%rsp) + o` at `6557`, so the
placed fills (`2176(%rsp)`, `z_leaf`) are at `0` and the counts (`2208(%rsp)`, the written cells'
from `2276(%rsp)`, `cntLim`) at `32` (`rowFields`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Row

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2 (isStop)
open ProverX64V3Clmul.Execute.WalkMem.E5.Pre (sNone)

@[expose] public section

/-- The word `v` (8 bytes) at region `r`'s `o`. -/
def wordAtR (S : SState) (r o : Nat) (v : Sym) : Bool :=
  (List.range 8).all fun t ↦ findWrite r (o + t) S.mem == some (v, t)

/-- The end of the chunks' headers (`leaq (%r14,%r12,8)`): R14 the chunks' pointer, R12 `3 n`. -/
def endS : Sym := mkAdd64 (mkAdd64 (.reg .r14) (mkBin .mul .W64 (.reg .r12) (.lit 8))) (.lit 0)

/-- The row (`(%rax,%rcx)`): the last chunk's pointer plus `176` times its length R15. -/
def rowS : Sym :=
  mkAdd64 (.load 5 8 8) (mkBin .mul .W64 (mkBin .mul .W64 (.reg .r15) (.lit 176)) (.lit 1))

/-- At the row (`6606`): RBX the last chunk's header, region `5` (`endS` `24` past it); region `6`
the row. -/
def s6606 : SState := handlerS [24, 176] [] [(.rbx, .ptr 5 0)] [] [(endS, 5, 24), (rowS, 6, 0)]

/-- **The staging's leaves**: a new chunk (`6575`) or the last chunk (`6596`), each with the row's
first 152 bytes staged at `464(%rsp)` from `2176(%rsp)`. -/
def stagedOk (lf : Leaf) : Bool :=
  (isStop lf (.at 6575) || isStop lf (.at 6596)) &&
    (List.range 19).all fun k ↦ wordAtR lf.S 0 (472 + 8 * k) (.load 0 (2184 + 8 * k) 8)

/-- **The row's stores**: the staged bytes from `464(%rsp)` at `0`, the fill from `2072(%rsp)` at
`152`. -/
def rowOk (S : SState) : Bool :=
  (List.range 19).all (fun k ↦ wordAtR S 6 (8 * k) (.load 0 (472 + 8 * k) 8)) &&
    wordAtR S 6 152 (.load 0 2080 8)

end

set_option Elab.async false

sym_walk wStage := run code jt [6575, 6596] 6557 sNone
sym_walk wRow := run code jt [5720] 6606 s6606

/-- **The staging's walk meets `stagedOk`.** -/
public theorem stage_ok : ∃ lv, run code jt [6575, 6596] 6557 sNone = some lv ∧
    lv.all stagedOk = true :=
  ⟨_, wStage, by decide +kernel⟩

/-- **The row's walk**: one leaf, at the back edge, its stores `rowOk`. -/
public theorem row_ok : ∃ S, run code jt [5720] 6606 s6606 = some [⟨[], S, .at 5720⟩] ∧
    rowOk S = true :=
  ⟨_, wRow, by decide +kernel⟩

/-- **`Krow`'s layout, from the asm**: at `6557`, `2176(%rsp) + o` for `o < 152` is staged at
`464(%rsp) + o`, which the row's stores put at the row's `o`; the placed fills (`2176(%rsp)`) at
`0..32`, the counts (`2208(%rsp)`) at `32..152`, the fill at `152`. -/
public theorem krow_layout :
    (∃ lv, run code jt [6575, 6596] 6557 sNone = some lv ∧ ∀ lf ∈ lv, ∀ k < 19,
      wordAtR lf.S 0 (472 + 8 * k) (.load 0 (2184 + 8 * k) 8) = true) ∧
    (∃ S, run code jt [5720] 6606 s6606 = some [⟨[], S, .at 5720⟩] ∧
      (∀ k < 19, wordAtR S 6 (8 * k) (.load 0 (472 + 8 * k) 8) = true) ∧
      wordAtR S 6 152 (.load 0 2080 8) = true) := by
  obtain ⟨lv, h, hok⟩ := stage_ok
  obtain ⟨S, hS, hrow⟩ := row_ok
  refine ⟨⟨lv, h, fun lf hlf k hk ↦ ?_⟩, ⟨S, hS, fun k hk ↦ ?_, ?_⟩⟩
  · have := List.all_eq_true.1 hok lf hlf
    simp only [stagedOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at this
    exact this.2 k hk
  · simp only [rowOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hrow
    exact hrow.1 k hk
  · simp only [rowOk, Bool.and_eq_true] at hrow
    exact hrow.2

end ProverX64V3Clmul.Execute.WalkMem.E5.Row
