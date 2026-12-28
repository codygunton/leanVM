module

public import ProverX64V3Clmul.Execute.SegWalk.RunIn
public import ProverX64V3Clmul.Execute.SegWalk.GLog.Model

/-!
# `walk::<Segment>`'s inlined `g_log_below` (x86-64): a copy's contract

rustc inlines `Machine::g_log_below` for `Segment` (`segments.rs:725`, `SegMem.gLogBelow`) seven
times. Each copy runs, from its entry, on the loop's frame (RSP `R`, the segment at `0(%rsp)`, the
cache's map at `496(%rsp)`):

1. the shared index's probe (`GPow`'s `Index` at `184(seg)`: the tag of the key's home slot, then
   the slots from it, `walk::<Mem>`'s `idx_probe`), a hit the slot's exponent;
2. if the cache has items (`216(seg)`), hashbrown's probe of the cache (control bytes at `192(seg)`,
   mask at `200(seg)`; SSE `vpcmpeqb`/`vpmovmskb` groups), a hit the bucket's exponent;
3. else `GPow::find(gpow, x, bound)` (`FindE`): `None` the miss; `Some e` the cache's
   `insert(map, x, e)` (`CacheInsertE`);
4. the logarithm `e` below the bound to the join, else the miss.

A copy (`Copy`) is where it starts, where it reads the key, where it leaves the logarithm, the
callee-saved registers it keeps, and its join and miss. `Spec` is its contract at a handler's
context `z` (`HCtx`; an opcode handler's piece gives one at a cut, `RowKit.RC.Seg.hf`): from the
entry `z.m0`, the model's `z.s.gLogBelow x b` (`Post`)

- `(some e, s')`: at the join, `e` at the copy's `dst`, the machine `s'` (`GLogEnd`);
- `none`: at the miss, the machine after `gLogBelow`;
- or a stop entry, in `GPow::find` or the insert.

`GLogEnd`: RSP `R`, the direction flag clear, the copy's registers kept, the frame's bytes kept
but the calls' return slot and the result's slot, and the machine stepped to `s'` (`SegStep`)
writing only the callees' stack and the result's slot.

The copies (directives of `ProverX64V3Clmul.Execute.SegmentsSegment.code`, the bound `MAX_CELLS`
but `jumpD`'s, the program's length in R13, which it loads):

| copy | handler | entry | key | logarithm | join | miss |
|---|---|---|---|---|---|---|
| `allocArm` | `AllocArm` | 2282 | RBX | EBP | 2388 (`_414`) | 9681 (`_1561`) |
| `allocFrames` | `AllocFrames` | 2433 | R12 | EBP | 2539 (`_441`) | 9694 (`_1563`) |
| `allocDyn` | `AllocDyn` | 3305 (`_606`) | RBX | R12D | 4242 (`_579`) | 4225 (`_792`) |
| `jumpD` | `Jump`, `d` | 5155 | `160(%rsp)` | EBP | 6860 | 10066 (`_1601`) |
| `derefA` | `Deref`, `a2`'s first | 5456 (`_982`) | RBX | R12D | 6305 (`_1024`) | 6312 (`_1025`) |
| `derefB` | `Deref`, `a2`'s second | 6372 | R12 | `32(%rsp)` | 6485 (`_1050`) | 9913 (`_1585`) |
| `jumpF` | `Jump`, `f` | 6860 | `32(%rsp)` | `124(%rsp)` | 9534 (`_1545`) | 10111 (`_1132`) |

Each probe's index panics (a home slot past the tags, no slots) go to `_1692` (10625) and `_1697`
(10649), which a sound table never reaches.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open LeanVM.Parameters (K)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem)

@[expose] public section

/-- **Where a copy reads its key or leaves the logarithm**: a register, or the `n` bytes at
`o(%rsp)` (RSP the loop's `R`). -/
inductive Loc where
  | inReg (r : Reg64)
  | inFrame (o n : Nat)
  deriving DecidableEq

/-- **The key `x` at `l`**: the register's word, or the frame's 8 bytes at `o`. -/
def Loc.Key (z : HCtx) (l : Loc) (m : MachineData) (x : K) : Prop :=
  match l with
  | .inReg r => reg m r = x.lane.toBitVec
  | .inFrame o _ => WordAt m.dmem (z.R + BitVec.ofNat 64 o) 8 x.lane.toNat

/-- **The logarithm `e` at `l`**: the register zero-extended from its `u32`, or the frame's `u32`
at `o`. -/
def Loc.Res (z : HCtx) (l : Loc) (m : MachineData) (e : Nat) : Prop :=
  match l with
  | .inReg r => reg m r = BitVec.ofNat 64 e
  | .inFrame o _ => WordAt m.dmem (z.R + BitVec.ofNat 64 o) 4 e

/-- **The frame bytes the result's store writes**: none for a register, the slot's `n` bytes. -/
def Loc.Bytes (z : HCtx) (l : Loc) (p : BitVec 64) : Prop :=
  match l with
  | .inReg _ => False
  | .inFrame o n => InRange (z.R + BitVec.ofNat 64 o) n p

/-- **A copy of `g_log_below`**: its entry, the key's place, the logarithm's, the callee-saved
registers it keeps, its join (the logarithm below the bound) and its miss (none, or not below). -/
structure Copy where
  entry : Nat
  key : Loc
  dst : Loc
  kept : List Reg64
  join : Nat
  miss : Nat

/-- **After a copy, the machine `s'`**: RSP `R`, the direction flag clear, the copy's registers
kept, the frame's bytes but the calls' return slot (`R - 8`) and the result's as at the entry; the
machine stepped to `s'`, writing the callees' stack and the result's slot. -/
structure GLogEnd [Kraken.Labels] (z : HCtx) (cp : Copy) (s' : SegMem GPow) (m : MachineData) :
    Prop where
  rsp : rspOf m = z.R
  df : m.df = false
  saved : ∀ r ∈ cp.kept, reg m r = reg z.m0 r
  keep : ∀ p, InRange (frameReg z.R).1 (frameReg z.R).2 p → ¬ InRange (z.R - 8#64) 8 p →
    ¬ cp.dst.Bytes z p → m.dmem.get? p = z.m0.dmem.get? p
  step : ∃ σ' h' tb', SegStep z.rt (z.S + 8) z.σ z.sa z.h z.s z.pg z.pgt z.ga z.n z.gh z.tb
    (fun p ↦ scratchRet z.m0 (z.S + 8) p ∨ cp.dst.Bytes z p) σ' h' s' tb' z.m0 m

/-- **Where a copy ends**: `g_log_below(x, b)`'s logarithm at the join, its miss at the miss, or a stop of the run
`E`. -/
def Post [Host] (E : RunCfg) (k : Nat) (cp : Copy) (z : HCtx) (x : K) (b : Nat) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + cp.join) ∧ ∃ e s', z.s.gLogBelow x b = (some e, s') ∧
    cp.dst.Res z st.data e ∧ GLogEnd z cp s' st.data) ∨
  (st.pc = Host.addrOf (k + cp.miss) ∧ (z.s.gLogBelow x b).1 = none ∧
    GLogEnd z cp (z.s.gLogBelow x b).2 st.data) ∨ E.Stp st

/-- **A copy's contract**, its code placed at `k`, under the run `E`, the key `x`, the bound `b`: from the entry at
`z.m0`, `g_log_below(x, b)`'s logarithm at the join, its miss at the miss, or a stop entry. -/
def Spec [Host] (E : RunCfg) (k : Nat) (cp : Copy) (z : HCtx) (x : K) (b : Nat) : Prop :=
  Eventually E.tr (Post E k cp z x b) ⟨z.m0, Host.addrOf (k + cp.entry)⟩

/-! ## The copies -/

/-- `AllocArm`'s. -/
def allocArm : Copy :=
  { entry := 2282, key := .inReg .rbx, dst := .inReg .rbp, kept := [.rbx, .r12, .r13, .r14, .r15],
    join := 2388, miss := 9681 }

/-- `AllocFrames`'. -/
def allocFrames : Copy :=
  { entry := 2433, key := .inReg .r12, dst := .inReg .rbp, kept := [.rbx, .r12, .r13, .r14, .r15],
    join := 2539, miss := 9694 }

/-- `AllocDyn`'s. -/
def allocDyn : Copy :=
  { entry := 3305, key := .inReg .rbx, dst := .inReg .r12, kept := [.rbx, .rbp, .r13, .r14, .r15],
    join := 4242, miss := 4225 }

/-- `Jump`'s first, `d`'s logarithm below the program's length (R13, which it loads). -/
def jumpD : Copy :=
  { entry := 5155, key := .inFrame 160 8, dst := .inReg .rbp, kept := [.rbx, .r12, .r14, .r15],
    join := 6860, miss := 10066 }

/-- `Deref`'s `a2`, the first. -/
def derefA : Copy :=
  { entry := 5456, key := .inReg .rbx, dst := .inReg .r12, kept := [.rbx, .rbp, .r13, .r14, .r15],
    join := 6305, miss := 6312 }

/-- `Deref`'s `a2`, the second. -/
def derefB : Copy :=
  { entry := 6372, key := .inReg .r12, dst := .inFrame 32 8, kept := [.rbx, .rbp, .r12, .r13, .r14, .r15],
    join := 6485, miss := 9913 }

/-- `Jump`'s second, `f`'s logarithm. -/
def jumpF : Copy :=
  { entry := 6860, key := .inFrame 32 8, dst := .inFrame 124 4,
    kept := [.rbx, .rbp, .r12, .r13, .r14, .r15], join := 9534, miss := 10111 }

end

end ProverX64V3Clmul.Execute.SegWalk.GLog
