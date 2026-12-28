module

public import ProverAsm.Model.Trace.Counts
public import ProverX64V3Clmul.Execute.SegWalk.Op
public import ProverX64V3Clmul.Execute.SegWalk.RunIn
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Model
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64): its contract

`Op::Xor { a, b, c }` and `Op::Mul { a, b, c }` share one handler, `.LBB520_809` (directive
4510), which keeps the op's tag (DIL: `0` for `XOR`, `1` for `MUL`) at `112(%rsp)` and tests it
where the two differ (`MUL`'s back-solve, the sum or the product, the row's table). The op at
`c.q` (`ArithAt`): `a` the `u32` at `4` (R8), `b` and `c` the low and high `u32`s of the word at
`8` (R13, and `48(%rsp)`). Against the model's `runArithS isXor r a b c` on `c.s` (`arith_step`):

- the model's step `.ok (r', s')`: at the back edge (directive 9534) with `OpNext` to `s'`, the pc
  `r'.pc` in EBP and `r'.fp` at `124(%rsp)`;
- the model's fault `f`: at the error exit of its cause (`errExits`), with the `ExecError` at
  `192(%rsp)` and `f`'s tag (`OpErrOut`): `fp + a`, `fp + b`, `fp + c` past `MAX_CELLS` (the
  `OutOfMemory` of `ExecError::new` at 4522, 4540, 4559, the exits 9660, 9927, 9884), `MUL`'s
  back-solve through zero (`ExecError::new` at 10504, the exit 9807);
- or a stop entry, in a callee, a bounds check (`.LBB520_898`) or an allocation failure.

The code splits into pieces at the inlined parts of `arithRun` (`Arith/Model.lean`), each a
contract at its own entry cut (`pieceAt`); they compose by `Eventually.bind` along the model:

| piece | directives | model |
|---|---|---|
| `cells` | 4510 (`_809`) to 4567 (`_821`) | `cell_at` ×3, each with `ExecError::new` (4522, 4540, 4559) |
| `back` | 4567 (`_821`) to 8895 (`_1451`) | `MUL`'s back-solve: `written` ×3, `get` ×2 (`over`, `grow_one<(u8, u32)>`), `F64::inv` (8727), `put` (`spread` 9570, back at `_1450`); `XOR` jumps to 8895 |
| `reads` | 8895 (`_1451`) to 9167 (`_1489`) | `read a`, `read b` (`over`, `grow_one<(u8, u32)>`) |
| `put` | 9167 (`_1489`) to 9257 (`_1506`) | `put_counted(c, ·)` (`over`, `spread` 9552, `grow_one<(u8, u32)>`) |
| `row` | 9257 (`_1506`) to the back edge 9534 | `row(0 or 1)`: the pending counts into the fixups (`grow_one<Fixup>`), the `Xrow` pushed (a new chunk by `malloc`, 9432 and 9484) |

Every array index the code checks goes to `.LBB520_898` (a bounds panic, a stop entry).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open LeanVM.Semantics
open ProverAsm.Model.Execute (runArithS Run)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- The op's tag byte: `XOR` `0`, `MUL` `1`. -/
def tagOf (isXor : Bool) : Nat := if isXor then 0 else 1

/-- **The op at `c.q` is `Xor`/`Mul { a, b, c }`**: the tag at `0`, `a` the `u32` at `4`, `b` and
`c'` the low and high `u32`s of the word at `8`. -/
def ArithAt (c : OpCtx) (isXor : Bool) (a b c' : Nat) : Prop :=
  opWord c 0 1 = tagOf isXor ∧ opWord c 4 4 = a ∧ opWord c 8 4 = b ∧ opWord c 12 4 = c'

/-- What the handler writes in its frame (the stores of directives 4510 to 10662 to `N(%rsp)`):
its scratch words, the tag at `112`, the error at `192` (the back-solve's and the reads'
scratch first), the scratch at `472`, the fault's tag at `528`, tables `0` and `1`'s headers and
counts, `spread`'s word at `2048`. -/
def fw (c : OpCtx) : BitVec 64 → Prop :=
  frameW c [(24, 24), (48, 8), (64, 16), (96, 8), (112, 1), (144, 32), (192, errBytes), (472, 8),
    (528, 4), (rowsOff 0, 64), (2048, 32)]

/-- The error exits, after `ExecError::new`: `fp + a`, `fp + b`, `fp + c` past `MAX_CELLS`
(`.LBB520_1555`, `_1587`, `_1583`), the back-solve through zero (`_1575`). -/
def errExits : List Nat := [9660, 9927, 9884, 9807]

/-- The pieces' entries (`cells`, `back`, `reads`, `put`, `row`) and the back edge. -/
def pieceAt : List Nat := [4510, 4567, 8895, 9167, 9257, 9534]

/-- **`Xor`/`Mul`'s contract**, its code placed at `k`: from the entry (directive 4510), the
model's step at the back edge (its row's fields the pc, `fp`, the three cells' counts and the
bytecode count before the step), its fault at an error exit, or a stop entry. -/
def Spec [Host] (ρ : RunCfg) (k : Nat) (c : OpCtx) (isXor : Bool) (r : Run) (a b c' : Nat) : Prop :=
  Eventually ρ.tr
    (fun st ↦
      (st.pc = Host.addrOf (k + 9534) ∧ ∃ r' s',
        runArithS (M := SegMem GPow) isXor r a b c' c.s = .ok (r', s') ∧
        OpNext c (fw c) s' r'.pc r'.fp (if isXor then 0 else 1)
          (drowFields c.pc c.fp (ProverAsm.Model.Trace.readCountsN [c.fp + a, c.fp + b, c.fp + c']
            (ProverAsm.Model.Segments.segCnt c.s)) c.cnt) st.data) ∨
      (∃ e ∈ errExits, st.pc = Host.addrOf (k + e) ∧ ∃ f,
        runArithS (M := SegMem GPow) isXor r a b c' c.s = .error f ∧
        OpErrOut c (fw c) (faultTag f) e st.data) ∨ ρ.Stp st)
    ⟨c.m0, Host.addrOf (k + 4510)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Arith
