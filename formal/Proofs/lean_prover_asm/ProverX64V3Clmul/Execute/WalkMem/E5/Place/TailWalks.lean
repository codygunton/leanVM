module

public import ProverX64V3Clmul.Execute.WalkMem.AlignLit
public import ProverX64V3Clmul.Execute.WalkMem.E5.Place.PutWalks
public import ProverX64V3Clmul.Execute.WalkMem.E5.Place.CellWalks
public import ProverX64V3Clmul.Execute.WalkMem.E5.Out.LoopWalks
public meta import ProverX64V3Clmul.Execute.WalkMem.E5.Place.PutWalks
public meta import ProverX64V3Clmul.Execute.WalkMem.E5.Place.CellWalks
public meta import ProverX64V3Clmul.Execute.WalkMem.E5.Out.LoopWalks

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the placed write past its cells, the walks

Past the cells (`collectOk`'s `malloc(16 j)`, `j` the placed cells, `2` or `3`), the walks depend
on `j` and on the loops' index `i`: each takes them as literals (`R13`, `RCX`, `R12`), so the
loops' tests fold, and `walkOk` checks every pair at once.

| directive | what |
|---|---|
| `6106` | `malOk j`: `malloc(16 j)`'s null result, `handle_error` (a stop); else the block at `448(%rsp)`, `j` at `424(%rsp)`, the capacity `4` at `744(%rsp)`; RCX `0`, R8 the placed byte; on to `6362` |
| `6362` | `priorAOk j i`: cell `i` from the cells' block (region `5`) to EDX; below `used`: `6366`, else `6379` |
| `6366` | `priorLOk j i`: the cell's page past the table, a panic (dead); its 16 bytes (region `6`) copied to the prior words' block (region `7`) at `16 i`; then `6362` or `6391` (EDX `j`) |
| `6379` | `priorZOk j i`: `Cell::UNWRITTEN`'s 16 bytes (region `6`) to the block (region `5`) at `16 i` |
| `6391` | `pvCallOk`: `place_value(464(%rsp), 448(%rsp), RDX, 752(%rsp), R8)`, back at `6396` |
| `6396` | `pvRetOk j`: `place_value`'s result's header to `968(%rsp)` and `720(%rsp)`, its fills to `2176(%rsp)`, the cells' block (RBP) to `48(%rsp)`; R13 `4 j`, RCX `16` times the length, R12 `0`, RBX the result's block; on to `6411` |
| `6411` | `headPOk j i`: word `i` of `place_value`'s block (region `6`) to `128`, `96` and `1968(%rsp)`, cell `i` (region `5`) to EDX; `Mem::grow` (`6510`) or the lookup (`6426`): `putP` |
| `6461`, `6530` | `bumpPOk up j i`: after the put, `Mem::grow` (dead), the page's panic (dead), else the bump, the old count at `2276(%rsp) + 4 i`; on to `6411` or `6538` |
| `6538`, `6544`, `6551` | `free` of `place_value`'s block, of the prior words', of the cells' (`freeOk`) |
| `8219`, `8224`, `8230`, `8236` | the same after a failed put, then the error exit `7658` |
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Place

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2 (hasC isStop stopLeaf pageLtC)
open ProverX64V3Clmul.Execute.WalkMem.E5.Out (walkOk wordW)
open ProverX64V3Clmul.Execute.WalkMem.E5.Row (wordAtR)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (bumpLim)

@[expose] public section

/-! ## The checks' pieces -/

/-- The leaf took the condition `c` with the value `b`, in either polarity. -/
def condIs (lf : Leaf) (c : SBool) (b : Bool) : Bool :=
  hasC lf.conds (c, b) || hasC lf.conds (c.not, !b)

/-- `used ≤ t`. -/
def usedS (t : Sym) : SBool :=
  .or (.cmp .ult .W64 (.load 2 736 8) t) (.cmp .eq .W64 (.load 2 736 8) t)

/-- `t < used` (`cmpq t, 736(mem); ja`): neither below nor equal. -/
def aboveS (t : Sym) : SBool :=
  .and (SBool.cmp .ult .W64 (.load 2 736 8) t).not (SBool.cmp .eq .W64 (.load 2 736 8) t).not

/-- The leaf took `used ≤ t` to be `b`: tested by `jbe` (`usedS`), or with `up` by `ja`
(`aboveS`). -/
def usedIs (up : Bool) (lf : Leaf) (t : Sym) (b : Bool) : Bool :=
  if up then condIs lf (aboveS t) (!b) else condIs lf (usedS t) b

/-- Cell `i` of the cells' block (region `r`). -/
def cellLd (r i : Nat) : Sym := .load r (4 * i) 4

/-- The cell's address in its page (`cellA 5 .rdx`) is null. -/
def nullD : SBool := .cmp .eq .W64 (.bin .and .W64 (E2.cellA 5 .rdx) (E2.cellA 5 .rdx)) (.lit 0)

/-- The 16 bytes at region `d`'s `o` are region `r`'s first 16 (two words). -/
def copy16 (S : SState) (d o r : Nat) : Bool :=
  wordAtR S d o (.load r 0 8) && wordAtR S d (o + 8) (.load r 8 8)

/-- The `panic_bounds_check` entry. -/
def panicBounds : Label := "_RNvNtCskADBYZwJmSU_4core9panicking18panic_bounds_check"

/-- The `handle_error` entry. -/
def handleError : Label := "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error"

/-! ## `malloc(16 j)`'s return (6106) -/

/-- At `6106`: R13 `j`, R12 the cells' capacity `4`, RBX the `Mem`. -/
def sMal (j : Nat) : SState :=
  handlerS [] [] [(.r13, .lit j), (.r12, .lit 4), (.rbx, .ptr 2 0)] []

/-- **`6106`'s leaves**: null, `handle_error` with an alignment (a stop); else at `6362` the block (RAX) at
`448(%rsp)`, `j` at `424(%rsp)`, `4` at `744(%rsp)`; RCX `0`, R8 the placed byte, RBX, R13, RBP
kept. -/
def malOk (j : Nat) (lf : Leaf) : Bool :=
  (isStop lf (.call handleError 8404) && alignLit lf.S && condIs lf E4.Deref.Tail.nullC true) ||
  (isStop lf (.at 6362) && condIs lf E4.Deref.Tail.nullC false &&
    writesWithin lf.S [(0, 432, 440), (0, 456, 464), (0, 752, 760)] &&
    wordW lf.S 432 (.lit j) && wordW lf.S 456 (.reg .rax) && wordW lf.S 752 (.lit 4) &&
    lf.S.reg .rsp == some (.ptr 0 8) && lf.S.reg .rax == some (.reg .rax) &&
    lf.S.reg .rcx == some (.lit 0) && lf.S.reg .r8 == some (.load 0 1304 8) &&
    lf.S.reg .rbx == some (.ptr 2 0) && lf.S.reg .r13 == some (.lit j) &&
    lf.S.reg .rbp == some (.reg .rbp))

/-! ## The prior words (6362) -/

/-- At `6362`, cell `i` of `j` next: region `5` the cells' block, RBP its pointer, RCX `i`,
RBX the `Mem`, R13 `j`. -/
def sPA (j i : Nat) : SState :=
  handlerS [16] [5] [(.rcx, .lit i), (.rbp, .ptr 5 0), (.rbx, .ptr 2 0), (.r13, .lit j)] []

/-- **`6362`'s leaves**: cell `i` (region `5`'s `4 i`) in EDX; `used ≤` it, `6379`, else `6366`;
nothing written, the rest kept. -/
def priorAOk (j i : Nat) (lf : Leaf) : Bool :=
  ((isStop lf (.at 6379) && condIs lf (usedS (cellLd 5 i)) true) ||
    (isStop lf (.at 6366) && condIs lf (usedS (cellLd 5 i)) false)) &&
  lf.S.mem == [] && lf.S.reg .rsp == some (.ptr 0 8) && lf.S.reg .rdx == some (cellLd 5 i) &&
  lf.S.reg .rcx == some (.lit i) && lf.S.reg .rbx == some (.ptr 2 0) &&
  lf.S.reg .r13 == some (.lit j) && lf.S.reg .rbp == some (.ptr 5 0) &&
  lf.S.reg .rax == some (.reg .rax) && lf.S.reg .r8 == some (.reg .r8)

/-- The prior loop's continuations: cell `i + 1` next (`6362`), or `place_value` (`6391`, EDX
`j`); RCX `i + 1`, RAX `16` on, R8 and RBP kept, RBX the `Mem`. -/
def priorNext (j i : Nat) (r : Nat) (lf : Leaf) : Bool :=
  (if i + 1 < j then isStop lf (.at 6362) else isStop lf (.at 6391) && lf.S.reg .rdx == some (.lit j)) &&
  lf.S.reg .rsp == some (.ptr 0 8) && lf.S.reg .rcx == some (.lit (i + 1)) &&
  lf.S.reg .rax == some (.ptr r ((16 * i + 16 : Nat) : Int)) && lf.S.reg .r13 == some (.lit j) &&
  lf.S.reg .r8 == some (.reg .r8) && lf.S.reg .rbp == some (.reg .rbp) &&
  lf.S.reg .rbx == some (.ptr 2 0)

/-- At `6366`, cell `i` of `j` below `used`, in EDX: regions `5` and `6` the page's entry and the
cell (`ptAS`, `cellAS`), `7` the prior words' block (RAX at `16 i`), `8` `Cell::UNWRITTEN`. -/
def sPL (j i : Nat) : SState :=
  handlerS [8, 32, 16 * j, 24] [5, 6, 8]
    [(.rcx, .lit i), (.rax, .ptr 7 ((16 * i : Nat) : Int)), (.rbx, .ptr 2 0), (.r13, .lit j)] []
    [(E2.ptAS (.reg .rdx), 5, 0), (E2.cellAS 5 (.reg .rdx), 6, 0)] [(zeroWordLabel, 8)]

/-- **`6366`'s leaves**: the page past the table, the panic (`8362`, dead); the cell's address null
(dead, on to `6362` or `6391`); else its 16 bytes to region `7`'s `16 i`, then on. -/
def priorLOk (j i : Nat) (lf : Leaf) : Bool :=
  (stopLeaf 8362 lf && condIs lf (pageLtC (.reg .rdx)) false) ||
  (condIs lf nullD true && (isStop lf (.at 6362) || isStop lf (.at 6391))) ||
  (condIs lf nullD false && writesWithin lf.S [(7, 16 * i, 16 * i + 16)] &&
    copy16 lf.S 7 (16 * i) 6 && priorNext j i 7 lf)

/-- At `6379`, cell `i` of `j` at or past `used`: region `5` the prior words' block (RAX at
`16 i`), `6` `Cell::UNWRITTEN`. -/
def sPZ (j i : Nat) : SState :=
  handlerS [16 * j, 24] [6]
    [(.rcx, .lit i), (.rax, .ptr 5 ((16 * i : Nat) : Int)), (.rbx, .ptr 2 0), (.r13, .lit j)] []
    [] [(zeroWordLabel, 6)]

/-- **`6379`'s leaves**: `Cell::UNWRITTEN`'s 16 bytes to region `5`'s `16 i`, then on. -/
def priorZOk (j i : Nat) (lf : Leaf) : Bool :=
  writesWithin lf.S [(5, 16 * i, 16 * i + 16)] && copy16 lf.S 5 (16 * i) 6 && priorNext j i 5 lf

/-! ## `place_value` (6391, 6396) -/

/-- **`place_value`'s call** (`6391`): RDI `464(%rsp)`, RSI the prior words (`448(%rsp)`), RCX the
lanes (`752(%rsp)`), RDX, R8, R13 and RBP kept. -/
def pvCallOk (lf : Leaf) : Bool :=
  isStop lf (.call SegWalk.placeValueLabel 6396) && writesWithin lf.S [(0, 0, 8)] &&
    lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi == some (.ptr 0 472) &&
    lf.S.reg .rsi == some (.load 0 456 8) && lf.S.reg .rcx == some (.ptr 0 760) &&
    lf.S.reg .rdx == some (.reg .rdx) && lf.S.reg .r8 == some (.reg .r8) &&
    lf.S.reg .r13 == some (.reg .r13) && lf.S.reg .rbp == some (.reg .rbp)

/-- At `place_value`'s return (`6396`): R13 `j`. -/
def sPV (j : Nat) : SState := handlerS [] [] [(.r13, .lit j)] []

/-- **`6396`'s leaf**: the result's capacity and pointer to `968(%rsp)` and `720(%rsp)`, its fills
(`488(%rsp)`, 32 bytes) to `2176(%rsp)`, RBP to `48(%rsp)`; R13 `4 j`, RCX the length times `16`,
R12 `0`, RBX the pointer; at `6411`. -/
def pvRetOk (j : Nat) (lf : Leaf) : Bool :=
  isStop lf (.at 6411) &&
    writesWithin lf.S [(0, 56, 64), (0, 728, 736), (0, 976, 984), (0, 2184, 2216)] &&
    wordW lf.S 976 (.load 0 472 8) && wordW lf.S 728 (.load 0 480 8) &&
    E4.Deref.Modes.copiesAt' lf.S.mem 0 2184 32 496 && wordW lf.S 56 (.reg .rbp) &&
    lf.S.reg .rsp == some (.ptr 0 8) && lf.S.reg .r13 == some (.lit (4 * j)) &&
    lf.S.reg .rcx == some (.bin .shl .W64 (.load 0 488 8) (.lit 4)) &&
    lf.S.reg .r12 == some (.lit 0) && lf.S.reg .rbx == some (.load 0 480 8) &&
    lf.S.reg .rbp == some (.reg .rbp)

/-! ## The put loop (6411, 6461, 6530) -/

/-- At the put loop's head (`6411`), cell `i` of `j` next: region `5` the cells' block (RBP),
`6` `place_value`'s words (`16 j` bytes, RBX at `16 i`); R12 `4 i`, R13 `4 j`, RCX `16 (j - i)`. -/
def sHead (j i : Nat) : SState :=
  handlerS [16, 16 * j] [5, 6]
    [(.rbp, .ptr 5 0), (.rbx, .ptr 6 ((16 * i : Nat) : Int)), (.r12, .lit (4 * i)),
      (.r13, .lit (4 * j)), (.rcx, .lit (16 * (j - i)))] []

/-- **The head's leaves**: `used ≤` the cell, `Mem::grow` (`6510`), else the lookup (`6426`); the
remaining length at `112(%rsp)`, word `i`'s lanes at `128(%rsp)`, `96(%rsp)` and
`1968(%rsp)` (with `0`), the cell in EDX, RBP the `Mem`. -/
def headPOk (j i : Nat) (lf : Leaf) : Bool :=
  ((isStop lf (.at 6510) && condIs lf (usedS (cellLd 5 i)) true) ||
    (isStop lf (.at 6426) && condIs lf (usedS (cellLd 5 i)) false)) &&
  writesWithin lf.S [(0, 104, 112), (0, 120, 128), (0, 136, 144), (0, 1976, 2000)] &&
  wordW lf.S 120 (.lit (16 * (j - i))) && wordW lf.S 136 (.load 6 (16 * i) 8) &&
  wordW lf.S 104 (.load 6 (16 * i + 8) 8) && wordW lf.S 1976 (.load 6 (16 * i) 8) &&
  wordW lf.S 1984 (.load 6 (16 * i + 8) 8) && wordW lf.S 1992 (.lit 0) &&
  lf.S.reg .rsp == some (.ptr 0 8) && lf.S.reg .rdx == some (cellLd 5 i) &&
  lf.S.reg .rbp == some (.ptr 2 0) && lf.S.reg .r12 == some (.lit (4 * i)) &&
  lf.S.reg .r13 == some (.lit (4 * j)) && lf.S.reg .rbx == some (.ptr 6 ((16 * i : Nat) : Int))

/-- At the bump (`6461`, `6530`), cell `i` of `j`: RBP the `Mem`, the cell in EDX, its page in R15
and its index in R14 (`putP.rk`), regions `5`, `6` the page's entry and the cell; R12 `4 i`, R13
`4 j`, the remaining length `16 (j - i)` at `112(%rsp)`. -/
def sBump (j i : Nat) : SState :=
  handlerS [8, 32] [5]
    [(.r15, .bin .shr .W32 (.un .trunc .W32 (.reg .rdx)) (.lit 16)),
      (.r14, .un (.zext .W16) .W32 (.reg .rdx)), (.rbp, .ptr 2 0), (.r12, .lit (4 * i)),
      (.r13, .lit (4 * j))]
    [⟨0, 120, 8, .lit (16 * (j - i))⟩]
    [(E2.ptAS (.reg .rdx), 5, 0), (E2.cellAS 5 (.reg .rdx), 6, 0)]

/-- The bump's frame write: the old count at `2276(%rsp) + 4 i`. -/
def cntP (i : Nat) : List (Nat × Nat × Nat) := [(0, 2284 + 4 * i, 2288 + 4 * i)]

/-- **The bump's leaves** (`up`: from `6530`, whose test is `ja`): `used ≤` the cell, `Mem::grow`
at `6532` (dead); the page past the table, the panic (`8326`, dead); else the bump (the cell's
count and the `Mem`'s largest, the old count at `2276 + 4 i`), R12 `4 (i + 1)`, RBX `16` on, RCX
`16 (j - i - 1)`, RBP the cells' block (`48(%rsp)`), at the head (`6411`) or past the last cell
(`6538`). -/
def bumpPOk (up : Bool) (j i : Nat) (lf : Leaf) : Bool :=
  (usedIs up lf (.reg .rdx) true && isStop lf (.at 6532)) ||
  (stopLeaf 8326 lf && condIs lf (pageLtC (.reg .rdx)) false) ||
  ((if i + 1 < j then isStop lf (.at 6411) else isStop lf (.at 6538)) &&
    usedIs up lf (.reg .rdx) false && writesWithin lf.S (bumpLim ++ cntP i) &&
    ((List.range 4).all fun t ↦ findWrite 6 (24 + t) lf.S.mem == some (E3.Set.cntS, t)) &&
    ((List.range 4).all fun t ↦ findWrite 2 (760 + t) lf.S.mem == some (E3.Set.maxS, t)) &&
    ((List.range 4).all fun t ↦ findWrite 0 (2284 + 4 * i + t) lf.S.mem == some (.load 6 24 4, t)) &&
    lf.S.reg .rsp == some (.ptr 0 8) && lf.S.reg .r12 == some (.lit (4 * (i + 1))) &&
    lf.S.reg .r13 == some (.lit (4 * j)) && lf.S.reg .rcx == some (.lit (16 * (j - i - 1))) &&
    lf.S.reg .rbx == some (.bin .add .W64 (.lit 16) (.reg .rbx)) &&
    lf.S.reg .rbp == some (.load 0 56 8))

/-! ## The frees (6538, 8219) -/

/-- At the frees: region `5` `free`'s GOT slot; `j` at `424(%rsp)`, `4` at `744(%rsp)`; RBX `4`
where `rbx`. -/
def sFree (j : Nat) (rbx : Bool) : SState :=
  handlerS [8] [5] (if rbx then [(.rbx, .lit 4)] else [])
    [⟨5, 0, 8, .label "free"⟩, ⟨0, 432, 8, .lit j⟩, ⟨0, 752, 8, .lit 4⟩] [] [(gotLabel "free", 5)]

/-- `place_value`'s capacity (`968(%rsp)`) is `0`. -/
def capZ : SBool := .cmp .eq .W64 (.load 0 976 8) (.lit 0)

/-- **A free's call**: `free(rdi)` back at `i`, the return address the only write. -/
def freeCall (i : Nat) (rdi : Sym) (lf : Leaf) : Bool :=
  isStop lf (.call "free" i) && writesWithin lf.S [(0, 0, 8)] &&
    lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi == some rdi

/-- **The first free's leaves** (`6538` or `8219`): `place_value`'s block (`720(%rsp)`), back at
`i`, RBP kept; its capacity `0`: on at `i`. -/
def free1Ok (i : Nat) (lf : Leaf) : Bool :=
  (condIs lf capZ false && freeCall i (.load 0 728 8) lf && lf.S.reg .rbp == some (.reg .rbp)) ||
    (condIs lf capZ true && isStop lf (.at i))

end

set_option Elab.async false

/-- The walk from `6106`, `j` cells. -/
public theorem mal_ok : ∀ j < 4, 2 ≤ j → walkOk [6362] 6106 (sMal j) (malOk j) = true := by
  decide +kernel

/-- The walks from `6362`. -/
public theorem priorA_ok : ∀ j < 4, 2 ≤ j → ∀ i < j, walkOk [6366, 6379] 6362 (sPA j i)
    (priorAOk j i) = true := by
  decide +kernel

/-- The walks from `6366`. -/
public theorem priorL_ok : ∀ j < 4, 2 ≤ j → ∀ i < j, walkOk [6362, 6391] 6366 (sPL j i)
    (priorLOk j i) = true := by
  decide +kernel

/-- The walks from `6379`. -/
public theorem priorZ_ok : ∀ j < 4, 2 ≤ j → ∀ i < j, walkOk [6362, 6391] 6379 (sPZ j i)
    (priorZOk j i) = true := by
  decide +kernel

sym_walk wPvC := run code jt [6395] 6391 E5.Pre.sNone

/-- **`place_value`'s call, cut at the call** (6395): nothing written, RSI the prior words' block. -/
public theorem pv_cut : ∃ S, run code jt [6395] 6391 E5.Pre.sNone = some [⟨[], S, .at 6395⟩] ∧ S.mem = [] ∧ S.reg .rsi = some (.load 0 456 8) ∧
    walkOk [6396] 6395 S pvCallOk = true :=
  ⟨_, wPvC, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `place_value`'s return. -/
public theorem pvRet_ok : ∀ j < 4, 2 ≤ j → walkOk [6411] 6396 (sPV j) (pvRetOk j) = true := by
  decide +kernel

/-- The put loop's heads. -/
public theorem headP_ok : ∀ j < 4, 2 ≤ j → ∀ i < j, walkOk [6426, 6510] 6411 (sHead j i)
    (headPOk j i) = true := by
  decide +kernel

/-- The bumps from `putP`'s first continuation. -/
public theorem bumpN_ok : ∀ j < 4, 2 ≤ j → ∀ i < j, walkOk [6411, 6538, 6532] 6461 (sBump j i)
    (bumpPOk false j i) = true := by
  decide +kernel

/-- The bumps from `putP`'s second continuation. -/
public theorem bumpN2_ok : ∀ j < 4, 2 ≤ j → ∀ i < j, walkOk [6411, 6538, 6532] 6530 (sBump j i)
    (bumpPOk true j i) = true := by
  decide +kernel

/-- The frees after the loop. -/
public theorem freeA_ok : ∀ j < 4, 2 ≤ j →
    walkOk [6544] 6538 (sFree j false) (free1Ok 6544) = true ∧
    walkOk [6551] 6544 (sFree j false) (fun lf ↦ freeCall 6551 (.load 0 456 8) lf &&
      lf.S.reg .rbx == some (.lit 4) && lf.S.reg .rbp == some (.reg .rbp)) = true ∧
    walkOk [6557] 6551 (sFree j true) (freeCall 6557 (.reg .rbp)) = true := by
  decide +kernel

/-- The frees after a failed put, then the error exit. -/
public theorem freeE_ok : ∀ j < 4, 2 ≤ j →
    walkOk [8224] 8219 (sFree j false) (free1Ok 8224) = true ∧
    walkOk [8230] 8224 (sFree j false) (freeCall 8230 (.load 0 456 8)) = true ∧
    walkOk [8236] 8230 (sFree j false) (freeCall 8236 (.load 0 56 8)) = true ∧
    walkOk [7658] 8236 E5.Pre.sNone (fun lf ↦ isStop lf (.at 7658) && lf.S.mem == [] &&
      lf.S.reg .rsp == some (.ptr 0 8)) = true := by
  decide +kernel

end ProverX64V3Clmul.Execute.WalkMem.E5.Place
