module

public import ProverAsm.Model.Trace.Counts
public import ProverAsm.Model.Segments.SegEmits
public import ProverX64V3Clmul.Execute.SegWalk.Op
public import ProverX64V3Clmul.Execute.SegWalk.RunIn
public import ProverAsm.Model.Execute.Machine
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64): its contract

`Op::Jump { oc, od, of }` at `c.q` (`JumpAt`: `oc` the `u32` at `4`, `od` and `of` the two
`u32`s at `8`), from the handler's entry `.LBB520_855` (directive 4782) under `OpPre`, against
the model's `runOpS plan ks r (.jump oc od of)` on `c.s` (`r` the run at the op: its `fp` and pc
`c`'s):

- the model's step `.ok ((r', ks), s')`: at the back edge (directive 9534) with `OpNext` to `s'`,
  the pc `r'.pc` in EBP and `r'.fp` at `124(%rsp)`;
- the model's fault `f`: at one of the error exits (`errExits`) with the `ExecError` at
  `192(%rsp)` and `f`'s tag (`OpErrOut`);
- or a stop entry, in a callee or an allocation failure.

The code, in the model's order (directive ranges in `HANDLERS.md`):

1. the three cells `fp + oc`, `fp + od`, `fp + of`, each past `MAX_CELLS` an `OutOfMemory`
   (`ExecError::new`, the exits `9593`, `9660`, `10464`);
2. `{closure#17}` ×3 (`ReadKSpec`: `read`, then `inK`), a fault the exit `10053`;
3. `Machine::row(4)` inlined: the pending counts drained into the fixups (`grow_one<Fixup>`), the
   row pushed to table `4` (`Drow`, a new chunk by `malloc`);
4. `c ≠ 0`: `g_log_below(d, prog.len())` and `g_log_below(f, MAX_CELLS)` inlined (the shared
   index's probe, the cache's probe, else `GPow::find` and the cache's `insert`), a miss
   (`_1601`, 10066; `_1132`, 10111) `NotAGPower` through `ExecError::new` to the exit
   `.LBB520_1586` (9580).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open LeanVM.Semantics
open ProverAsm.Model.Execute (runOpS Plan Run)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The op at `c.q` is `Jump { oc, od, of }`**: `oc` the `u32` at `4`, `od` and `of` the low and
high `u32`s of the word at `8`. -/
def JumpAt (c : OpCtx) (oc od of : Nat) : Prop :=
  opWord c 4 4 = oc ∧ opWord c 8 4 = od ∧ opWord c 12 4 = of

/-- What the handler writes in its frame: its scratch words, the error at `192` (the pending
counts' drain first), the fault at `528`, table `4`'s header and count, the three reads' results
at `2456`, `2528`, `2600`. -/
def fw (c : OpCtx) : BitVec 64 → Prop :=
  frameW c [(24, 8), (32, 8), (48, 8), (64, 8), (96, 8), (112, 8), (124, 4), (144, 4), (160, 8),
    (192, errBytes), (528, 32), (rowsOff 4, 32), (2456, 3 * faultBytes)]

/-- The error exits, after `ExecError::new`: the three cells' `OutOfMemory`, a read's fault,
`NotAGPower`. -/
def errExits : List Nat := [9593, 9660, 10464, 10053, 9580]

/-- **The handler's exits**, its code placed at `k`, under the run `E`: the model's step at the back edge, its row's fields the pc, `fp`, the three cells' counts and the
bytecode count before the step; its fault at an error exit, or a stop entry. -/
def Done [Host] (E : RunCfg) (k : Nat) (c : OpCtx) (plan : Plan) (ks : Array KeccakState) (r : Run)
    (oc od of : Nat) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 9534) ∧ ∃ r' s',
    runOpS (M := SegMem GPow) plan ks r (.jump oc od of) c.s = .ok ((r', ks), s') ∧
    OpNext c (fw c) s' r'.pc r'.fp 4
      (drowFields c.pc c.fp (ProverAsm.Model.Trace.readCountsN
        [c.fp + oc, c.fp + od, c.fp + of] (ProverAsm.Model.Segments.segCnt c.s)) c.cnt)
      st.data) ∨
  (∃ e ∈ errExits, st.pc = Host.addrOf (k + e) ∧ ∃ f,
    runOpS (M := SegMem GPow) plan ks r (.jump oc od of) c.s = .error f ∧
    OpErrOut c (fw c) (faultTag f) e st.data) ∨ E.Stp st

/-- **`Jump`'s contract**: from the entry (directive 4782) to one of its exits (`Done`). -/
def Spec [Host] (E : RunCfg) (k : Nat) (c : OpCtx) (plan : Plan) (ks : Array KeccakState) (r : Run)
    (oc od of : Nat) : Prop :=
  Eventually E.tr (Done E k c plan ks r oc od of) ⟨c.m0, Host.addrOf (k + 4782)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Jump
