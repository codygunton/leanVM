module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.Alloc.Contract
public import ProverX64V3Clmul.Execute.SegWalk.AllocKit.Outcome
public import ProverX64V3Clmul.Execute.WalkMem.Fields

/-!
# `walk::<Segment>`'s `AllocFrames`, `AllocDyn` and `AllocArm` hints (x86-64): their contracts

Each handler reads its hint, the cell `fp + a` (`OutOfMemory` past `MAX_CELLS`), its word by an
inlined `Segment::observe` (`GetKit`), `in_k` (`NotInK`), the logarithm by an inlined
`g_log_below` (`GLog`'s copies `allocFrames`, `allocDyn`, `allocArm`; `NotAGPower`), the size,
then the allocation path at 4242 (`Alloc.PathSpec`). `Spec ρ k entry exits c out` is the shared
shape, the outcome `out` the model's (`AllocKit.Outcome`: `framesE`, `dynE`, `armE`; `frames_step`,
`dyn_step`, `arm_step` say each is `runHintS`'s):

- at the next hint (250): `out = .ok (nf', s')`, `HandlerNext` to `s'`, `next_free` `nf'` at
  `524(%rsp)` (`Alloc.NextFreeAt`);
- at an error exit `e` of `exits`: `out = .error f`, the machine `s'` reached, its rows the
  entry's, `ErrOut` with the error as the exit leaves it (`ErrRes c e tag`);
- or a stop entry.

The exits (directives of `ProverX64V3Clmul.Execute.SegmentsSegment.code`), the path's `9593`
(`.LBB520_1550`) and `9580` (`.LBB520_1586`) for each:

| handler | entry | its own exits |
|---|---|---|
| `AllocFrames` | 760 (`_125`) | 9660 (`_1555`), 10190 (`_1611`), 9807 (`_1575`), 9580 |
| `AllocDyn` | 557 (`_87`) | 9896 (`_794`: the error at `848(%rsp)`) |
| `AllocArm` | 384 (`_52`) | 9660, 10190, 9580, 9874 (in `_1581`, after `ExecError::new`) |

`ErrRes`: at 9593 the error's first 12 bytes also in RAX and EBX, at 9660 in RAX and R12D
(`CellAddress.ErrIn`), at 9896 the error at `848(%rsp)` with its first 12 bytes in RAX and R12D;
else the error at `192(%rsp)` (`ErrStored`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.AllocKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open LeanVM.Parameters (K)
open ProverAsm.Model.Execute (Fault)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- What the three handlers write in their frame: the allocation path's (`Alloc.fw`) and
`AllocDyn`'s errors at `528` and `848` (104 bytes each). -/
def fw (c : HCtx) (p : BitVec 64) : Prop :=
  Alloc.fw c p ∨ InRange (c.R + 528#64) 104 p ∨ InRange (c.R + 848#64) 104 p

/-- The registers the handlers keep: R15. -/
def kept : List Reg64 := [.r15]

/-- **The error as exit `e` leaves it**, its fault's tag `tag`: at `9593` and `9660` stored at
`192(%rsp)`, its first 8 bytes in RAX, the next 4 in EBX or R12D; at `9896` at `848(%rsp)`, the
first 12 bytes in RAX and R12D; else stored at `192(%rsp)`. -/
def ErrRes (c : HCtx) (e tag : Nat) (eb : List Region) (m : MachineData) : Prop :=
  match e with
  | 9593 => CellAddress.ErrIn c .rax .rbx tag eb m
  | 9660 => CellAddress.ErrIn c .rax .r12 tag eb m
  | 9896 => (ErrAt m.dmem (c.R + BitVec.ofNat 64 848) eb ∧
      WordAt m.dmem (c.R + BitVec.ofNat 64 (848 + 24)) 4 tag) ∧
      WordAt m.dmem (c.R + 848#64) 8 (reg m .rax).toNat ∧
      WordAt m.dmem (c.R + 856#64) 4 ((reg m .r12).setWidth 32).toNat
  | _ => ErrStored c tag eb m

/-- **Where a handler ends**, its code placed at `k`, its outcome `out`: the next hint with the
outcome's `next_free` and machine, an error exit of `exits` with the outcome's fault, or a stop
entry. -/
def SpecQ [Host] (ρ : RunCfg) (k : Nat) (exits : List Nat) (c : HCtx) (out : Except Fault (Nat × SegMem GPow))
    (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 250) ∧ ∃ nf' s', out = .ok (nf', s') ∧
    HandlerNext c (fw c) kept s' st.data ∧ Alloc.NextFreeAt c nf' st.data) ∨
  (∃ e ∈ exits, st.pc = Host.addrOf (k + e) ∧ ∃ (f : Fault) (tag : Nat) (s' : SegMem GPow),
    out = .error f ∧ s'.seg.rows = c.s.seg.rows ∧
    ErrOut c (fw c) kept s' (ErrRes c e tag) st.data) ∨
  ρ.Stp st

/-- **A handler's contract**, its code placed at `k`, from `entry`, its outcome `out`: it ends as
`SpecQ` says. -/
def Spec [Host] (ρ : RunCfg) (k entry : Nat) (exits : List Nat) (c : HCtx)
    (out : Except Fault (Nat × SegMem GPow)) : Prop :=
  Eventually ρ.tr (SpecQ ρ k exits c out) ⟨c.m0, Host.addrOf (k + entry)⟩

/-! ## The hints' fields -/

/-- **`AllocDyn { ptr, size }` at `q`**: `ptr`'s `u32` at `4`, `size`'s at `8`. -/
def DynAt (d : DataMem) (q : BitVec 64) (ptr size : Nat) : Prop :=
  WordAt d (q + 4#64) 4 ptr ∧ WordAt d (q + 8#64) 4 size

/-- **`n` bytes at `a` a handler only reads**, as the hint's (`HintOk`): data memory that does not
wrap, not the runtime's, apart from the frame, the segment, its pages and blocks, `TABLE`, its
blocks and the stack. -/
structure ReadOk [Kraken.Labels] (c : HCtx) (a : BitVec 64) (n : Nat) : Prop where
  mapped : Mapped c.m0.dmem a n
  noWrap : NoWrap a n
  notOwned : NotOwned c.σ [(a, n)]
  frame : Apart a n (frameReg c.R).1 (frameReg c.R).2
  seg : ∀ r ∈ (c.sa, segBytes) :: pageRegs c.pg c.n ++ c.h.blocks, Apart a n r.1 r.2
  table : OffTable c.tb [(a, n)]
  stack : Apart a n (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 16)

/-- **`AllocArm { ptr, sel, sizes }` at the hint `c.q`** (`WalkMem.allocArmFields`: `ptr`, `sel`,
the sizes' slice), the sizes' bytes (`WalkMem.hintRefs`) only read when there are any (an empty
slice's pointer may dangle: the code bounds-checks and never reads it). -/
def ArmAt [Kraken.Labels] (c : HCtx) (ptr sel : Nat) (sizes : List Nat) : Prop :=
  WalkMem.allocArmFields c.m0.dmem c.q ptr sel sizes ∧
    ∀ p : BitVec 64, WordAt c.m0.dmem (c.q + 24#64) 8 p.toNat → 0 < sizes.length →
      ReadOk c p (4 * sizes.length)

/-- **`AllocFrames { ptr, size, end, start_inverse, tail }` at `q`**: the `u32`s `ptr`, `size`,
`end`, `tail` at `4`, `8`, `12`, `16`; `start_inverse`'s lane at `24`. -/
def FramesAt (d : DataMem) (q : BitVec 64) (ptr size stop : Nat) (si : K) (tail : Nat) : Prop :=
  WordAt d (q + 4#64) 4 ptr ∧ WordAt d (q + 8#64) 4 size ∧ WordAt d (q + 12#64) 4 stop ∧
    WordAt d (q + 16#64) 4 tail ∧ WordAt d (q + 24#64) 8 si.lane.toNat

/-! ## The three contracts -/

/-- The exits of `AllocDyn`: its own (9896), the path's. -/
def dynExits : List Nat := [9896, 9593, 9580]

/-- The exits of `AllocArm`. -/
def armExits : List Nat := [9660, 10190, 9580, 9874, 9593]

/-- The exits of `AllocFrames`. -/
def framesExits : List Nat := [9660, 10190, 9807, 9580, 9593]

/-- **`AllocDyn`'s contract** from `.LBB520_87` (557). -/
def DynSpec [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (ptr size nf : Nat) : Prop :=
  Spec ρ k 557 dynExits c (dynE c.s c.fp nf ptr size)

/-- **`AllocArm`'s contract** from `.LBB520_52` (384). -/
def ArmSpec [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (ptr sel nf : Nat) (sizes : List Nat) : Prop :=
  Spec ρ k 384 armExits c (armE c.s c.fp nf ptr sel sizes)

/-- **`AllocFrames`' contract** from `.LBB520_125` (760). -/
def FramesSpec [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (ptr size stop nf : Nat) (si : K) (tail : Nat) :
    Prop :=
  Spec ρ k 760 framesExits c (framesE c.s c.fp nf ptr size stop si tail)

/-- **What each handler's proof assumes at its entry**: `HandlerPre`, the program and the pc's
other copies (`HintLocals2`, which the error paths' `ExecError::new` reads), `next_free` at
`524(%rsp)`. -/
structure Pre [Kraken.Labels] (c : HCtx) (nf : Nat) : Prop extends HandlerPre c where
  locals2 : HintLocals2 c.m0.dmem c.R c.prog c.pc
  nfW : WordAt c.m0.dmem (c.R + 524#64) 4 nf

end

end ProverX64V3Clmul.Execute.SegWalk.AllocKit
