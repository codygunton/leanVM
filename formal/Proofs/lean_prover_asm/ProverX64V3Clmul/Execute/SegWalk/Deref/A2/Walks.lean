module

public import ProverX64V3Clmul.Execute.SegWalk.ErrCall.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.ErrCall.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Cells.Walks
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Cells.Walks
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Cuts
public import ProverX64V3Clmul.Execute.LoopEnv
public meta import ProverX64V3Clmul.Execute.LoopEnv
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `a2`: the walks

Between `GLog.derefA` and `GLog.derefB` (directives of `ProverX64V3Clmul.Execute.SegmentsSegment.code`):

- `wJoin` (6305, `.LBB520_1024`, `derefA`'s join): `a2 = e + o2` (R12D, R13D) stored at `32(%rsp)`;
  below `MAX_CELLS` to `a3`'s entry (6485), else the power (6312);
- `wPow0` (6312, `.LBB520_1025`, `derefA`'s miss): `o2 = 0` (R13D) to the product (6361) with RCX
  `1`, else the loop's head (6345) with RAX `o2`, RDX `0`, RCX `1`, RSI `g = 2`;
- `wMul` (6345, `.LBB520_1028`): the exponent's low bit set, RCX times RSI;
- `wSqr` (6321, `.LBB520_1027`): RSI squared, the exponent halved; `0` to the product (6361), else
  the head;
- `wProd` (6361, `.LBB520_1031`): R12 `p · g^o2` (RBX times RCX), on to `derefB`'s entry (6372).

Their state `aS`: region 0 the frame from `R - 8`, region 1 the lookup `.LCPI520_0` (read-only,
16-aligned); the reduction constant `27` at `96(%rsp)` (`Early.c27`).

The miss of `derefB` (9913, `.LBB520_1585`): `wE` to `ExecError::new`'s call with `WildPointer`'s
tag `1` at `528(%rsp)` (its payload at `536`, 24 bytes), `wEX` after it to the error exit (9580).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Cells (climErr resErr)
open ProverX64V3Clmul.Execute.SegWalk.ErrCall (afterErr exitErr limE)

@[expose] public section

/-- The walks' jumps (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(6311, 6485), (6314, 6359), (6319, 6345), (6344, 6361), (6347, 6321), (6358, 6321),
    (9926, 9580)]

/-- The words the walks read: the reduction constant (`96(%rsp)`, `104`), the lookup's two words. -/
def aWords : List Write :=
  [⟨0, 104, 8, .lit 27⟩, ⟨0, 112, 8, .lit 0⟩, ⟨1, 0, 8, .lit ProverX64V3Clmul.Field.Inv.spillLo⟩,
    ⟨1, 8, 8, .lit ProverX64V3Clmul.Field.Inv.spillHi⟩]

/-- **The walks' state**: the frame (region 0, 2808 bytes from `R - 8`), the lookup (region 1,
read-only, at `.LCPI520_0`, 16-aligned), RSP `R`, the registers their atoms. -/
def aS : SState :=
  LoopEnv.state [2808] [] [16] [1] [] aWords [] [(FrameAddress.spillLabel, 1)] [alignFact 1 16]

end

set_option Elab.async false

sym_walk wJoin := run code jt [6485, 6312] 6305 aS
sym_walk wPow0 := run code jt [6345, 6361] 6312 aS
sym_walk wMul := run code jt [6321] 6345 aS
sym_walk wSqr := run code jt [6345, 6361] 6321 aS
sym_walk wProd := run code jt [6372] 6361 aS
sym_walk wE := run code jt [] 9913 (ErrCall.entry 32 9913 9926).S
sym_walk wEX := run code jt [9580] 9926 (afterErr 32 9926).S

@[expose] public section

/-- `e + o2` as the code forms it: R12D plus R13D, 64-bit. -/
def sumS : Sym := .bin .add .W64 (.un .trunc .W32 (.reg .r12)) (.un .trunc .W32 (.reg .r13))

/-- The registers the power's walks keep. -/
def powKept : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- The registers `derefB`'s entry keeps from the product. -/
def prodKept : List Reg64 := [.rbx, .rbp, .r13, .r14, .r15]

end

public section

/-- **`wJoin`'s leaf**: RSP `R`, the callee-saved registers kept, the one store: `e + o2` at
`32(%rsp)` (region 0's `40`). -/
theorem join_leaf : wJoin.S0.reg .rsp = some (.ptr 0 8) ∧
    (∀ r ∈ powKept, wJoin.S0.reg r = some (.reg r)) ∧
    writesWithin wJoin.S0 [(0, 40, 48)] = true ∧
    ∀ i < 8, findWrite 0 (40 + i) wJoin.S0.mem = some (sumS, i) := by
  decide +kernel

/-- **The power's walks**: no store, RSP `R`, `powKept` kept; `wPow0`: RCX `1`, and on to the loop
RAX `o2`, RDX `0`, RSI `2`; `wMul`: RCX unchanged or `mulT`; `wSqr`: RSI `sqT`, RAX and RDX the
exponent halved; `wProd`: R12 `mulT` of RBX and RCX. -/
theorem pow_leaves :
    (wPow0.S0.mem = [] ∧ wPow0.S0.reg .rsp = some (.ptr 0 8) ∧ wPow0.S0.reg .rcx = some (.lit 1) ∧
      ∀ r ∈ powKept, wPow0.S0.reg r = some (.reg r)) ∧
    (wPow0.S1.mem = [] ∧ wPow0.S1.reg .rsp = some (.ptr 0 8) ∧ wPow0.S1.reg .rcx = some (.lit 1) ∧
      wPow0.S1.reg .rax = some (.un .trunc .W32 (.reg .r13)) ∧ wPow0.S1.reg .rdx = some (.lit 0) ∧
      wPow0.S1.reg .rsi = some (.lit 2) ∧ ∀ r ∈ powKept, wPow0.S1.reg r = some (.reg r)) ∧
    (wMul.S0.mem = [] ∧ wMul.S0.reg .rsp = some (.ptr 0 8) ∧
      ∀ r ∈ [Reg64.rax, .rcx, .rdx, .rsi] ++ powKept, wMul.S0.reg r = some (.reg r)) ∧
    (wMul.S1.mem = [] ∧ wMul.S1.reg .rsp = some (.ptr 0 8) ∧
      wMul.S1.reg .rcx = some (ProverX64V3Clmul.Field.Inv.mulT (.reg .rcx) (.reg .rsi)) ∧
      ∀ r ∈ [Reg64.rax, .rdx, .rsi] ++ powKept, wMul.S1.reg r = some (.reg r)) ∧
    (wSqr.S0.mem = [] ∧ wSqr.S0.reg .rsp = some (.ptr 0 8) ∧
      wSqr.S0.reg .rsi = some (ProverX64V3Clmul.Field.Inv.sqT (.reg .rsi)) ∧
      wSqr.S0.reg .rax = some (.tern .shrd .W64 (.reg .rax) (.reg .rdx) (.lit 1)) ∧
      wSqr.S0.reg .rdx = some (.bin .shr .W64 (.reg .rdx) (.lit 1)) ∧
      ∀ r ∈ [Reg64.rcx] ++ powKept, wSqr.S0.reg r = some (.reg r)) ∧
    (wProd.S0.mem = [] ∧ wProd.S0.reg .rsp = some (.ptr 0 8) ∧
      wProd.S0.reg .r12 = some (ProverX64V3Clmul.Field.Inv.mulT (.reg .rbx) (.reg .rcx)) ∧
      ∀ r ∈ prodKept, wProd.S0.reg r = some (.reg r)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **`derefB`'s miss to `ExecError::new`**: the edge's check, the error at `192(%rsp)`, the fault
at `528(%rsp)` (the fault's `fb = 32` bytes: the tag and `p`'s three coordinates). -/
theorem ok_E :
    callOk2 [] [] resErr (ErrCall.entry 32 9913 9926) (afterErr 32 9926) 1 wE.S0 (limE 32) climErr []
      = true ∧
    writesWithin wE.S0 (limE 32) = true ∧
    ((ErrCall.entry 32 9913 9926).dirty ++ (limE 32) ++ climErr).all
      (covered [] (exOf [] resErr) (ErrCall.entry 32 9913 9926) (afterErr 32 9926)) = true ∧
    wE.S0.reg .rsp = some (.ptr 0 0) ∧ wE.S0.reg .rdi = some (.ptr 0 200) ∧
    wE.S0.reg .rcx = some (.ptr 0 (528 + 8)) ∧ wE.S0.reg .rsi = some (.var 31) := by
  decide +kernel

/-- `WildPointer`'s tag `1`, stored at `528(%rsp)`. -/
theorem ok_E_tag : ∀ i < 4, findWrite 0 (536 + i) wE.S0.mem = some (.lit 1, i) := by
  decide +kernel

/-- **After `ExecError::new`, to the error exit.** -/
theorem ok_EX : edgeOk2 [] (afterErr 32 9926) (exitErr 32 9580) 1 wEX.S0 [] = true ∧
    (afterErr 32 9926).dirty.all (covered [] [] (afterErr 32 9926) (exitErr 32 9580)) = true ∧
    wEX.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.A2
