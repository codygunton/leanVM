module

public import ProverAsm.Model.Execute.EmitM
public import ProverAsm.Model.Trace.Counts
public import ProverAsm.Model.Segments.SegEmits
public import ProverX64V3Clmul.Execute.SegWalk.Op
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Model
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Runtime.Ghost.Cfg

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64): its contract, split at the machine's calls

`Op::Deref { o1, o2, o3, mode }` at `c.q` (`DerefAt`: the mode byte at `1`, `o1` the `u32` at
`4`, `o2` and `o3` the two `u32`s of the word at `8`), from the handler's entry `.LBB520_829`
(directive 4602) under `OpPre`. The handler is 1530 directives; it splits into pieces at the
inlined calls of the model's step (the parts of `Deref/Model.lean`), each a contract at its own
entry cut:

| piece | directives | model |
|---|---|---|
| `read` | 4602 (`_829`) to `_982` (5456) | `cellAt fp o1`, `SegMem.read a1` (`over`, `grow_one<(u8, u32)>`), `asBase` |
| `a2` | 5456 (`_982`) to `_1050` (6485) | `a2Of`: two `g_log_below` (the shared index, the cache, `GPow::find`, the cache's `insert`) |
| `a3` | 6485 (`_1050`) to `_1053` (6503) | `cellAt fp o3` |
| `write` | 6503 (`_1053`) to `_1395` (8317) | `writeOf mode`: `deref_cell` (`over` ×2, `link`, `put`'s `spread`), or `g_note` and `put` |
| `bumps` | 8317 (`_1395`) to the back edge 9534 | `bumpsRow`: `bump` ×2 (`over`), `row(3)` (`grow_one<Fixup>`, `Drow`, `malloc`) |

This module states the whole handler's contract (`Spec`) and the pieces' entries (`pieceAt`),
the cuts at which the pieces' contracts are to be stated; they compose by `Eventually.bind` along
the model's parts.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (runOpS Plan Run maxCells asBase cellAt)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- `DerefMode`'s byte. -/
def modeByte : DerefMode → Nat
  | .cell => 0
  | .pc => 1
  | .fp => 2

/-- **The op at `c.q` is `Deref { o1, o2, o3, mode }`**: the mode byte at `1`, `o1` the `u32` at
`4`, `o2` and `o3` the low and high `u32`s of the word at `8`. -/
def DerefAt (c : OpCtx) (o1 o2 o3 : Nat) (mode : DerefMode) : Prop :=
  opWord c 1 1 = modeByte mode ∧ opWord c 4 4 = o1 ∧ opWord c 8 4 = o2 ∧ opWord c 12 4 = o3

/-- What the handler writes in its frame: its scratch words, the error at `192` (the pending
counts' drain first), the fault at `528`, table `3`'s header and count. -/
def fw (c : OpCtx) : BitVec 64 → Prop :=
  frameW c [(24, 16), (48, 8), (64, 8), (96, 8), (112, 8), (144, 1), (160, 8), (192, errBytes),
    (528, 32), (rowsOff 3, 32)]

/-- The error exits, after `ExecError::new`: `a1`'s and `a3`'s `OutOfMemory`, the
`WildPointer`s. -/
def errExits : List Nat := [9660, 9884, 9580, 10190]

/-- The pieces' entries (`read`, `a2`, `a3`, `write`, `bumps`) and the back edge. -/
def pieceAt : List Nat := [4602, 5456, 6485, 6503, 8317, 9534]

/-- **Where the handler ends** under the run `E`: the model's step at the back edge, its row's fields the pc, `fp`, the counts of the three cells its emit names and the bytecode
count, all before the step; its fault at an error exit; or a stop of the run. -/
abbrev Done [Host] (E : RunCfg) (k : Nat) (c : OpCtx) (plan : Plan) (ks : Array KeccakState) (r : Run)
    (o1 o2 o3 : Nat) (mode : DerefMode) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 9534) ∧ ∃ r' s' a2,
    runOpS (M := SegMem GPow) plan ks r (.deref o1 o2 o3 mode) c.s = .ok ((r', ks), s') ∧
    OpNext c (fw c) s' r'.pc r'.fp 3
      (drowFields c.pc c.fp (ProverAsm.Model.Trace.readCountsN [c.fp + o1, a2, c.fp + o3]
        (ProverAsm.Model.Segments.segCnt c.s)) c.cnt) st.data ∧
    ∀ prog e, ProverAsm.Model.Execute.runOpE (M := SegMem GPow) plan prog ks r
      (.deref o1 o2 o3 mode) c.s = .ok (((r', ks), e), s') →
      e.cells = [c.fp + o1, a2, c.fp + o3]) ∨
  (∃ e ∈ errExits, st.pc = Host.addrOf (k + e) ∧ ∃ f,
    runOpS (M := SegMem GPow) plan ks r (.deref o1 o2 o3 mode) c.s = .error f ∧
    OpErrOut c (fw c) (faultTag f) e st.data) ∨ E.Stp st

/-- **`Deref`'s contract** under the run `E`, its code placed at `k`: from the entry (directive 4602) to an end of the handler (`Done`). -/
def Spec [Host] (E : RunCfg) (k : Nat) (c : OpCtx) (plan : Plan) (ks : Array KeccakState) (r : Run)
    (o1 o2 o3 : Nat) (mode : DerefMode) : Prop :=
  Eventually E.tr (Done E k c plan ks r o1 o2 o3 mode) ⟨c.m0, Host.addrOf (k + 4602)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Deref
