module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.States
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Err
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates
public import ProverX64V3Clmul.Execute.WalkMem.ReadPush
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.WalkMem.ReadCell
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.WalkRead
public meta import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.States
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Err
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates
public meta import ProverX64V3Clmul.Execute.WalkMem.ReadPush
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Execute.WalkMem.ReadCell
public meta import ProverX64V3Clmul.Execute.WalkMem.ReadStep
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Jump` handler (x86-64): the reads' walks

The three reads `read(fp + oc)`, `read(fp + od)`, `read(fp + of)` (`execute.rs:1365`), each
`Machine::read` inlined: the cell past `used` grows the `Mem` (`Mem::grow`, `.LBB484_988`, `_989`,
`_992`); the page's entry and the cell (`E4.Deref.sCell`, R15 the cell): the page past the table
panics (8083), else the count, state and `counts` stored; a cell not written pushed on the unwritten
reads (`RawVec<u32>::grow_one` first on a full `Vec`); then the word in `K` (its upper limbs zero),
else `ExecError::new` with `NotInK` (`.LBB484_1071`, `_1072`, `_1082`).

| read | entry | grow | store | `grow_one` | push (length) | `K` test | error |
|---|---|---|---|---|---|---|---|
| `c` (R14) | 3806 | 6740 → 6745 | 3811 | 3841 | 3844 (R13) | 3850 → 3854 | 7359 |
| `d` (EBX) | 3854 | 6746 → 6751 | 3857 | 3888 | 3891 (R14) | 3897 → 3901 | 7375 |
| `f` (`112(%rsp)`) | 3901 | 6764 → 6769 | 3905 | 3935 | 3938 (R14) | 3945 | 7470 |

The `K` test of `f` (3945) goes on to the row count's chunk test (`wT`, 3949): a full last chunk
(4002) or not (4023).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Jump

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (sCell)

set_option Elab.async false

/-! ## The read of `c` -/

sym_walk wU1 := run code jt [3811, 6740] 3806 E2.putS0
sym_walk wG1 := run code jt [] 6740 E2.putS0
sym_walk wJ1 := run code jt [3811] 6745 E2.putS0
sym_walk wR1 := run code jt [3841, 3844, 3850, 8083] 3811 (sCell .r15)
sym_walk wO1 := run code jt [] 3841 (handlerS [] [] [] [])
sym_walk wP1 := run code jt [3850] 3844 (pushS .r13)
sym_walk wK1 := run code jt [7359, 3854] 3850 sMa

/-! ## The read of `d` -/

sym_walk wU2 := run code jt [3857, 6746] 3854 sMa
sym_walk wG2 := run code jt [] 6746 E2.putS0
sym_walk wJ2 := run code jt [3857] 6751 E2.putS0
sym_walk wR2 := run code jt [3888, 3891, 3897, 8083] 3857 (sCell .r15)
sym_walk wO2 := run code jt [] 3888 (handlerS [] [] [] [])
sym_walk wP2 := run code jt [3897] 3891 (pushS .r14)
sym_walk wK2 := run code jt [7375, 3901] 3897 sNone

/-! ## The read of `f` -/

sym_walk wU3 := run code jt [3905, 6764] 3901 sNone
sym_walk wG3 := run code jt [] 6764 E2.putS0
sym_walk wJ3 := run code jt [3905] 6769 E2.putS0
sym_walk wR3 := run code jt [3935, 3938, 3945, 8083] 3905 (sCell .r15)
sym_walk wO3 := run code jt [] 3935 (handlerS [] [] [] [])
sym_walk wP3 := run code jt [3945] 3938 (pushS .r14)
sym_walk wK3 := run code jt [7470, 3949] 3945 sNone

/-! ## `NotInK`: `ExecError::new`, then the error exit -/

sym_walk wE1 := run code jt [] 7359 sNone
sym_walk wE2 := run code jt [] 7375 sNone
sym_walk wE3 := run code jt [] 7470 sNone
sym_walk wE1r := run code jt [7658] 7374 (E4.Deref.errRetS true)
sym_walk wE2r := run code jt [7658] 7389 (E4.Deref.errRetS true)
sym_walk wE3r := run code jt [7658] 7485 (E4.Deref.errRetS true)

/-! ## The row count's chunk test -/

sym_walk wT := run code jt [4002, 4023] 3949 sNone

/-! ## The leaves -/

open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (pageLt)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (cntS maxS errRetS errRetLeaf ErrCallLeaf)

/-- The cells as the ensures compare them: `ac` (R14's `u32`), `ad` (RBX's), `af` (`112(%rsp)`'s). -/
@[expose] public def aC : Sym := .un .trunc .W32 (.reg .r14)
@[expose] public def aD : Sym := .un .trunc .W32 (.reg .rbx)
@[expose] public def aF : Sym := .load 0 120 4

/-- `af` as the push stores it. -/
@[expose] public def taF : Sym := .un .trunc .W32 (.load 0 120 8)

/-- The registers the ensures keep: `c`'s R14 (`ac`) and RBX (`ad`); `d`'s RBX; `f`'s RBP (`d`'s
word's low lane). -/
@[expose] public def rsC : List Reg64 := [.rbx, .r14]
@[expose] public def rsD : List Reg64 := [.rbx]
@[expose] public def rsF : List Reg64 := [.rbp]

/-- The registers the stores' leaves keep through `grow_one` and the push. -/
@[expose] public def keepC : List Reg64 := [.rbx, .r12, .r14, .r15]
@[expose] public def keepD : List Reg64 := [.rbx, .rbp, .r12, .r15]

/-- The stores' frame spills: `c`'s count (`48(%rsp)`) and low lane (`96(%rsp)`), `d`'s count
(`448(%rsp)`), `f`'s low lane (`128(%rsp)`). -/
@[expose] public def limC : List (Nat × Nat × Nat) := [(0, 56, 64), (0, 104, 112)]
@[expose] public def limD : List (Nat × Nat × Nat) := [(0, 456, 464)]
@[expose] public def limF : List (Nat × Nat × Nat) := [(0, 136, 144)]

/-- **`c`'s store leaves**: R12, R15 the word's upper lanes, RBX and R14 kept; the count and the
low lane spilled. -/
@[expose] public def storeC (S : SState) : Bool :=
  leafRegs [(.r12, .load 6 16 8), (.r15, .load 6 8 8), (.rbx, .reg .rbx), (.r14, .reg .r14)] S &&
    leafSpills [(56, .load 6 24 4), (104, .load 6 0 8)] S

/-- **`d`'s store leaves**: RBP the low lane, R12, R15 the upper lanes, RBX kept; the count
spilled. -/
@[expose] public def storeD (S : SState) : Bool :=
  leafRegs [(.rbp, .load 6 0 8), (.r12, .load 6 16 8), (.r15, .load 6 8 8), (.rbx, .reg .rbx)] S &&
    leafSpills [(456, .load 6 24 4)] S

/-- **`f`'s store leaves**: RBX, R15 the upper lanes, R12 the count, RBP kept; the low lane
spilled. -/
@[expose] public def storeF (S : SState) : Bool :=
  leafRegs [(.rbx, .load 6 8 8), (.r15, .load 6 16 8), (.r12, .load 6 24 4), (.rbp, .reg .rbp)] S &&
    leafSpills [(136, .load 6 0 8)] S

public theorem ensC : ensureLeafB .r15 aC rsC wU1.S0 wG1.S0 wJ1.S0 = true := by heavy_decide
public theorem ensD : ensureLeafB .r15 aD rsD wU2.S0 wG2.S0 wJ2.S0 = true := by heavy_decide
public theorem ensF : ensureLeafB .r15 aF rsF wU3.S0 wG3.S0 wJ3.S0 = true := by heavy_decide

public theorem rdC : ∀ lv, run code jt [3841, 3844, 3850, 8083] 3811 (sCell .r15) = some lv →
    lv.all (readLeafB 3850 3844 3841 (.not (pageLt .r15)) .r13 [.rdi] limC cntS maxS) = true ∧
      ∀ lf ∈ lv, lf.stop ≠ .at 8083 → storeC lf.S = true := by
  intro lv h
  obtain rfl := Option.some.inj (wR1.symm.trans h)
  decide +kernel

public theorem rdD : ∀ lv, run code jt [3888, 3891, 3897, 8083] 3857 (sCell .r15) = some lv →
    lv.all (readLeafB 3897 3891 3888 (.not (pageLt .r15)) .r14 [] limD cntS maxS) = true ∧
      ∀ lf ∈ lv, lf.stop ≠ .at 8083 → storeD lf.S = true := by
  intro lv h
  obtain rfl := Option.some.inj (wR2.symm.trans h)
  decide +kernel

public theorem rdF : ∀ lv, run code jt [3935, 3938, 3945, 8083] 3905 (sCell .r15) = some lv →
    lv.all (readLeafB 3945 3938 3935 (.not (pageLt .r15)) .r14 [] limF Set.cntS Set.maxS) = true ∧
      ∀ lf ∈ lv, lf.stop ≠ .at 8083 → storeF lf.S = true := by
  intro lv h
  obtain rfl := Option.some.inj (wR3.symm.trans h)
  decide +kernel

public theorem pushC : growLeafB .r13 keepC wO1.S0 = true ∧ pushLeafB .r13 keepC [.rdi] aC wP1.S0 = true := by
  heavy_decide
public theorem pushD : growLeafB .r14 keepD wO2.S0 = true ∧ pushLeafB .r14 keepD [] aD wP2.S0 = true := by
  heavy_decide
public theorem pushF : growLeafB .r14 keepD wO3.S0 = true ∧ pushLeafB .r14 keepD [] taF wP3.S0 = true := by
  heavy_decide

/-- **The `K` tests' leaves**: nothing written, RSP `R`; `c`'s RBX kept and RDI the `Mem`; `d`'s
RBP kept; `f`'s RBP and R12 kept. -/
public theorem kLeaves : (wK1.S0.mem = [] ∧ leafRegs [(.rsp, .ptr 0 8), (.rbx, .reg .rbx), (.rdi, .ptr 2 0)] wK1.S0 = true) ∧
    (wK2.S0.mem = [] ∧ leafRegs [(.rsp, .ptr 0 8), (.rbp, .reg .rbp)] wK2.S0 = true) ∧
    (wK3.S0.mem = [] ∧ leafRegs [(.rsp, .ptr 0 8), (.rbp, .reg .rbp), (.r12, .reg .r12)] wK3.S0 = true) := by
  heavy_decide

/-- **The chunk test's leaves**: nothing written, RSP `R`, RBP and R12 kept; at 4023 RBX the
chunks' count (`1632(%rsp)`), R14 their pointer (`1624(%rsp)`). -/
public theorem tLeaves : (wT.S0.mem = [] ∧ leafRegs [(.rsp, .ptr 0 8), (.rbp, .reg .rbp), (.r12, .reg .r12)] wT.S0 = true) ∧
    (wT.S1.mem = [] ∧ leafRegs [(.rsp, .ptr 0 8), (.rbp, .reg .rbp), (.r12, .reg .r12),
      (.rbx, .load 0 1640 8), (.r14, .load 0 1632 8)] wT.S1 = true) := by
  heavy_decide

/-- The `NotInK` errors' frame writes: the return address and the fault (`464(%rsp)`). -/
@[expose] public def limE : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 472, 520)]

/-- **`ExecError::new`'s calls for `NotInK`** (tag `2`, the program from `40(%rsp)`). -/
public theorem errCalls : ∀ S ∈ [wE1.S0, wE2.S0, wE3.S0], ErrCallLeaf S 40 2 limE := by
  have h : ∀ S ∈ [wE1.S0, wE2.S0, wE3.S0], S.reg .rsp = some (.ptr 0 0) ∧
      S.reg .rdi = some (.ptr 0 152) ∧ S.reg .rcx = some (.ptr 0 472) ∧
      S.reg .rsi = some (.load 0 (40 + 8) 8) ∧ writesWithin S limE = true ∧
      frameFree false [] limE = true ∧ (∀ i < 4, findWrite 0 (472 + i) S.mem = some (.lit 2, i)) ∧
      dxOk S = true := by
    decide +kernel
  intro S hS
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h S hS
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

public theorem errRet1 : ((run code jt [7658] 7374 (errRetS true)).getD []).all errRetLeaf = true := by
  rw [wE1r]; decide +kernel
public theorem errRet2 : ((run code jt [7658] 7389 (errRetS true)).getD []).all errRetLeaf = true := by
  rw [wE2r]; decide +kernel
public theorem errRet3 : ((run code jt [7658] 7485 (errRetS true)).getD []).all errRetLeaf = true := by
  rw [wE3r]; decide +kernel

end ProverX64V3Clmul.Execute.WalkMem.E3.Jump
