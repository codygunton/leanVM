module

public import ProverAsm.Prove.Exec.G6.Base
public meta import ProverAsm.Prove.Exec.G6.Base
public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `cpu::prove_execution`, piece G6a: the table inputs' drop and the sample before `r_pi`

From `table_sumcheck::prove`'s return (directive 5290, assembly line 105660) to `.LBB325_870` (5436, line
105806): the table inputs' twelve buffers and their block (`free` through RBX, the GOT slot's word), the block at
`120(%rsp)` (through RCX), the two `Vec<Vec<_>>` that `table_sumcheck` handed back at `1848(%rsp)` and
`1872(%rsp)` (their elements' buffers in a loop each, then their own), and the transcript's pending sample: taken
from the `ProverState` at `960(%rsp)` when its first word is `1`, else `FiatShamirState::duplex(928, 960)`.

| directive | callee | back at |
| --- | --- | --- |
| 5294 … 5349 | `free`, the table inputs' buffers (capacity not `0`) | the next `cmpq` |
| 5352 | `free` (RBX), the table inputs' block | 5353 |
| 5375 | `free` (RCX), the block at `120(%rsp)` | 5376 |
| 5395 | `free`, an element's buffer of the `Vec` at `1848` | 5396 |
| 5401 | `free`, that `Vec`'s buffer | 5402 |
| 5415 | `free`, an element's buffer of the `Vec` at `1872` | 5416 |
| 5421 | `free`, that `Vec`'s buffer | 5422 |
| 5435 | `FiatShamirState::duplex(928(%rsp), 960(%rsp))` | 5436 |

Regions past the base (`G6.mk`, `15` of them): `15` the table claims (ghost `41`), `16` the table inputs (ghost `22`, the `520` bytes the drops read, born) up to
5345; in the loops `16` the element (`24` bytes, its `Vec`'s header: ghost `31` at `1848`'s, `32` at `1872`'s).
Ghosts: `26` to `30` the words at `1848`, `1856`, `1864`, `1880`, `1888` (R13, R14, RBP, RBX, R12 after 5353;
RBP and R12 count down in the loops).
-/

namespace ProverAsm.Prove.Exec.G6.Drops

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

@[expose] public section

/-- The jumps G6a's walks take (`jumpTable code` restricted to directives `5290` to `5436`). -/
def jt : List (Nat × Nat) :=
  [(5292, 5295), (5297, 5300), (5302, 5305), (5307, 5310), (5312, 5315), (5317, 5320), (5322, 5325),
    (5327, 5330), (5332, 5335), (5337, 5340), (5342, 5345), (5347, 5350), (5384, 5397), (5386, 5391),
    (5390, 5397), (5393, 5387), (5396, 5387), (5399, 5402), (5404, 5417), (5406, 5411), (5410, 5417),
    (5413, 5407), (5416, 5407), (5419, 5422), (5426, 5432), (5431, 5436)]

/-- The table claims' buffer (ghost `41`, the six `48`-byte claims), born, and its address: at `1720(%rsp)` (the
`Vec` `table_sumcheck` returned at `1712`) up to 5353, then at `824(%rsp)`, where 5372 moves it. -/
def tcR : List (Nat × Nat) := [(41, 288)]

def tcW0 : List Write := [⟨0, 1728, 8, .ptr 15 0⟩]

def tcW : List Write := [⟨0, 832, 8, .ptr 15 0⟩]

/-- The table claims and the table inputs' block (ghost `22`, `520` bytes), born. -/
def tiR : List (Nat × Nat) := tcR ++ [(22, 520)]

/-- **`table_sumcheck::prove`'s return** (5290): R14 the table inputs. -/
def c5290 : Cut2 := mk 5290 [(.r14, .ptr 16 0)] tiR tcW0 (born := [15, 16]) (ret := 5295)

/-- **A drop of the table inputs' buffers** (5295 to 5345, the joins after each `free`): R14 the table inputs,
RBX `free`'s address. -/
def cT (i : Nat) : Cut2 :=
  mk i [(.r14, .ptr 16 0), (.rbx, .label "free")] tiR tcW0 (born := [15, 16]) (ret := i + 5)

/-- **The table inputs' block's `free`** (5350): R14 its address (ghost `22`, no region: `free` takes it back). -/
def c5350 : Cut2 := mk 5350 [(.r14, .var 22), (.rbx, .label "free")] tcR tcW0 (born := [15]) (ret := 5353)

/-- **After it** (5353): the `Vec`s at `1848` and `1872` next; `free` (RCX) returns to 5376. -/
def c5353 : Cut2 := mk 5353 [(.rbx, .label "free")] tcR tcW0 (born := [15]) (ret := 5376)

/-- The words at `1848`, `1856`, `1864`, `1880`, `1888`. -/
def vecR : List (Reg64 × Sym) :=
  [(.r13, .var 26), (.r14, .var 27), (.rbp, .var 28), (.rbx, .var 29), (.r12, .var 30)]

/-- **After the block at `120`'s `free`** (5376). -/
def c5376 : Cut2 := mk 5376 vecR tcR tcW (born := [15])

/-- **The first loop's head** (`.LBB325_856`, 5391) and its `free`'s return (5396): R15 at word `1` of the
element (region `5`, ghost `31`), RBP the elements left. -/
def cL1 (i : Nat) : Cut2 := mk i ((.r15, .ptr 16 8) :: vecR) (tcR ++ [(31, 24)]) tcW (born := [15]) (ret := 5396)

/-- **`.LBB325_858`** (5397): the first `Vec`'s buffer next. -/
def c5397 : Cut2 :=
  mk 5397 [(.r13, .var 26), (.r14, .var 27), (.rbx, .var 29), (.r12, .var 30)] tcR tcW (born := [15]) (ret := 5402)

/-- **`.LBB325_860`** (5402). -/
def c5402 : Cut2 := mk 5402 [(.rbx, .var 29), (.r12, .var 30)] tcR tcW (born := [15])

/-- **The second loop's head** (`.LBB325_863`, 5411) and its `free`'s return (5416): R14 at word `1` of the
element (ghost `32`), R12 the elements left. -/
def cL2 (i : Nat) : Cut2 :=
  mk i [(.r14, .ptr 16 8), (.rbx, .var 29), (.r12, .var 30)] (tcR ++ [(32, 24)]) tcW (born := [15]) (ret := 5416)

/-- **`.LBB325_865`** (5417): the second `Vec`'s buffer next. -/
def c5417 : Cut2 := mk 5417 [(.rbx, .var 29)] tcR tcW (born := [15]) (ret := 5422)

/-- **`.LBB325_867`** (5422): the pending sample; `duplex` returns to 5436. -/
def c5422 : Cut2 := mk 5422 [] tcR tcW (born := [15]) (ret := 5436)

/-- **`.LBB325_870`** (5436): G6a's exit. -/
def c5436 : Cut2 := mk 5436 [] tcR tcW (born := [15]) (ret := 5443)

/-- The cuts of G6a's walks. -/
def cuts : List Nat :=
  [5290, 5295, 5300, 5305, 5310, 5315, 5320, 5325, 5330, 5335, 5340, 5345, 5350, 5353, 5376, 5391, 5396, 5397,
    5402, 5411, 5416, 5417, 5422, 5436]

/-! ## The walks -/

sym_walk w5290 := run code jt cuts c5290.i c5290.S
sym_walk w5295 := run code jt cuts (cT 5295).i (cT 5295).S
sym_walk w5300 := run code jt cuts (cT 5300).i (cT 5300).S
sym_walk w5305 := run code jt cuts (cT 5305).i (cT 5305).S
sym_walk w5310 := run code jt cuts (cT 5310).i (cT 5310).S
sym_walk w5315 := run code jt cuts (cT 5315).i (cT 5315).S
sym_walk w5320 := run code jt cuts (cT 5320).i (cT 5320).S
sym_walk w5325 := run code jt cuts (cT 5325).i (cT 5325).S
sym_walk w5330 := run code jt cuts (cT 5330).i (cT 5330).S
sym_walk w5335 := run code jt cuts (cT 5335).i (cT 5335).S
sym_walk w5340 := run code jt cuts (cT 5340).i (cT 5340).S
sym_walk w5345 := run code jt cuts (cT 5345).i (cT 5345).S
sym_walk w5350 := run code jt cuts c5350.i c5350.S
sym_walk w5353 := run code jt cuts c5353.i c5353.S
sym_walk w5376 := run code jt cuts c5376.i c5376.S
sym_walk w5391 := run code jt cuts (cL1 5391).i (cL1 5391).S
sym_walk w5396 := run code jt cuts (cL1 5396).i (cL1 5396).S
sym_walk w5397 := run code jt cuts c5397.i c5397.S
sym_walk w5402 := run code jt cuts c5402.i c5402.S
sym_walk w5411 := run code jt cuts (cL2 5411).i (cL2 5411).S
sym_walk w5416 := run code jt cuts (cL2 5416).i (cL2 5416).S
sym_walk w5417 := run code jt cuts c5417.i c5417.S
sym_walk w5422 := run code jt cuts c5422.i c5422.S

/-! ## The edge checks

In the walks' own module (the kernel does not unfold another module's walk states). `free` writes none of the
regions; `duplex` writes its output (`928..952`) and the `ProverState` (`960..1248`). -/

/-- `duplex`'s writes in the frame. -/
def duplexW : List (Nat × Nat × Nat) := [(0, 936, 960), (0, 968, 1256)]

theorem w5290_ok : edgeOk2 [] c5290 (cT 5295) 17 w5290.S0 dBase = true ∧
    callOk2 [] [] [] c5290 (cT 5295) 17 w5290.S1 dBase [] [] = true := by
  decide +kernel

theorem w5295_ok : edgeOk2 [] (cT 5295) (cT 5300) 17 w5295.S0 dBase = true ∧
    callOk2 [] [] [] (cT 5295) (cT 5300) 17 w5295.S1 dBase [] [] = true := by
  decide +kernel

theorem w5300_ok : edgeOk2 [] (cT 5300) (cT 5305) 17 w5300.S0 dBase = true ∧
    callOk2 [] [] [] (cT 5300) (cT 5305) 17 w5300.S1 dBase [] [] = true := by
  decide +kernel

theorem w5305_ok : edgeOk2 [] (cT 5305) (cT 5310) 17 w5305.S0 dBase = true ∧
    callOk2 [] [] [] (cT 5305) (cT 5310) 17 w5305.S1 dBase [] [] = true := by
  decide +kernel

theorem w5310_ok : edgeOk2 [] (cT 5310) (cT 5315) 17 w5310.S0 dBase = true ∧
    callOk2 [] [] [] (cT 5310) (cT 5315) 17 w5310.S1 dBase [] [] = true := by
  decide +kernel

theorem w5315_ok : edgeOk2 [] (cT 5315) (cT 5320) 17 w5315.S0 dBase = true ∧
    callOk2 [] [] [] (cT 5315) (cT 5320) 17 w5315.S1 dBase [] [] = true := by
  decide +kernel

theorem w5320_ok : edgeOk2 [] (cT 5320) (cT 5325) 17 w5320.S0 dBase = true ∧
    callOk2 [] [] [] (cT 5320) (cT 5325) 17 w5320.S1 dBase [] [] = true := by
  decide +kernel

theorem w5325_ok : edgeOk2 [] (cT 5325) (cT 5330) 17 w5325.S0 dBase = true ∧
    callOk2 [] [] [] (cT 5325) (cT 5330) 17 w5325.S1 dBase [] [] = true := by
  decide +kernel

theorem w5330_ok : edgeOk2 [] (cT 5330) (cT 5335) 17 w5330.S0 dBase = true ∧
    callOk2 [] [] [] (cT 5330) (cT 5335) 17 w5330.S1 dBase [] [] = true := by
  decide +kernel

theorem w5335_ok : edgeOk2 [] (cT 5335) (cT 5340) 17 w5335.S0 dBase = true ∧
    callOk2 [] [] [] (cT 5335) (cT 5340) 17 w5335.S1 dBase [] [] = true := by
  decide +kernel

theorem w5340_ok : edgeOk2 [] (cT 5340) (cT 5345) 17 w5340.S0 dBase = true ∧
    callOk2 [] [] [] (cT 5340) (cT 5345) 17 w5340.S1 dBase [] [] = true := by
  decide +kernel

/-- **The last buffer, to the block's `free`**: the block's address, ghost `22`, out of its region. -/
theorem w5345_ok : edgeOk2 [(22, .ptr 16 0)] (cT 5345) c5350 16 w5345.S0 dBase = true ∧
    callOk2 [(22, .ptr 16 0)] [] [] (cT 5345) c5350 16 w5345.S1 dBase [] [] = true := by
  decide +kernel

/-- `free` on the table inputs' block. -/
theorem w5350_rdi : w5350.S0.reg .rdi = some (.var 22) := by
  decide +kernel

theorem w5350_ok : callOk2 [] [] [] c5350 c5353 16 w5350.S0 dBase [] [] = true := by
  decide +kernel

/-- The words the `Vec`s at `1848` and `1872` hold, R13 to R12 after the call. -/
def vecIn : List (Nat × Sym) :=
  [(26, .load 0 1856 8), (27, .load 0 1864 8), (28, .load 0 1872 8), (29, .load 0 1888 8), (30, .load 0 1896 8)]

/-- `free` (RCX) on the block at `120(%rsp)`. -/
theorem w5353_rdi : w5353.S0.reg .rdi = some (.load 0 128 8) := by
  decide +kernel

theorem w5353_ok : callOk2 vecIn [] [] c5353 c5376 16 w5353.S0 dBase [] [] = true := by
  decide +kernel

/-- **No element: to `.LBB325_858`**; **the first loop's entry**, the element at the buffer. -/
theorem w5376_ok : edgeOk2 [] c5376 c5397 16 w5376.S0 dBase = true ∧
    edgeOk2 [(31, subBase (regOf w5376.S1 .r15) 8)] c5376 (cL1 5391) 16 w5376.S1 dBase = true := by
  decide +kernel

/-- The next element: `24` bytes on (R15 the leaf's, `8` into it), one fewer left. -/
def nextL1 (S : SState) : List (Nat × Sym) :=
  [(31, subBase (regOf S .r15) 8), (28, .bin .sub .W64 (.var 28) (.lit 1))]

theorem w5391_ok : edgeOk2 [] (cL1 5391) c5397 16 w5391.S0 dBase = true ∧
    edgeOk2 (nextL1 w5391.S0) (cL1 5391) (cL1 5391) 16 w5391.S0 dBase = true ∧
    callOk2 [] [] [] (cL1 5391) (cL1 5396) 17 w5391.S1 dBase [] [] = true := by
  decide +kernel

theorem w5396_ok : edgeOk2 [] (cL1 5396) c5397 16 w5396.S0 dBase = true ∧
    edgeOk2 (nextL1 w5396.S0) (cL1 5396) (cL1 5391) 16 w5396.S0 dBase = true := by
  decide +kernel

theorem w5397_ok : edgeOk2 [] c5397 c5402 16 w5397.S0 dBase = true ∧
    callOk2 [] [] [] c5397 c5402 16 w5397.S1 dBase [] [] = true := by
  decide +kernel

theorem w5402_ok : edgeOk2 [] c5402 c5417 16 w5402.S0 dBase = true ∧
    edgeOk2 [(32, subBase (regOf w5402.S1 .r14) 8)] c5402 (cL2 5411) 16 w5402.S1 dBase = true := by
  decide +kernel

def nextL2 (S : SState) : List (Nat × Sym) :=
  [(32, subBase (regOf S .r14) 8), (30, .bin .sub .W64 (.var 30) (.lit 1))]

theorem w5411_ok : edgeOk2 [] (cL2 5411) c5417 16 w5411.S0 dBase = true ∧
    edgeOk2 (nextL2 w5411.S0) (cL2 5411) (cL2 5411) 16 w5411.S0 dBase = true ∧
    callOk2 [] [] [] (cL2 5411) (cL2 5416) 17 w5411.S1 dBase [] [] = true := by
  decide +kernel

theorem w5416_ok : edgeOk2 [] (cL2 5416) c5417 16 w5416.S0 dBase = true ∧
    edgeOk2 (nextL2 w5416.S0) (cL2 5416) (cL2 5411) 16 w5416.S0 dBase = true := by
  decide +kernel

theorem w5417_ok : edgeOk2 [] c5417 c5422 16 w5417.S0 dBase = true ∧
    callOk2 [] [] [] c5417 c5422 16 w5417.S1 dBase [] [] = true := by
  decide +kernel

/-- **The sample waiting: to `.LBB325_870`**; **else `duplex`**. -/
theorem w5422_ok : edgeOk2 [] c5422 c5436 16 w5422.S1 dBase = true ∧
    callOk2 [] [] [] c5422 c5436 16 w5422.S0 dBase duplexW [] = true := by
  decide +kernel


end

end ProverAsm.Prove.Exec.G6.Drops
