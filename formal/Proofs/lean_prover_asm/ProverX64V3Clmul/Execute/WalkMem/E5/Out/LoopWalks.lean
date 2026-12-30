module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Out.PutWalks
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Walks
public meta import ProverX64V3Clmul.Execute.WalkMem.E5.Out.PutWalks
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Walks

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the unplaced write's walks

From the base in range (5750, RCX the base):

| directive | what |
|---|---|
| `5750` (`.LBB484_860`) | `wSt`: the base to `1484(%rsp)`; a placed write (`1348`'s bit `0`): `5755`; else the output's thirteen cells' limbs (`cellsOfState`, the layout `outOdd`, the flags' bit `8`) from the lanes at `752(%rsp)` to `480(%rsp) + 16 i`, the count `n` (`two ? 2 : 13`) to `112(%rsp)`, the base to `128(%rsp)`; RBP `0`, R13 `488(%rsp)`; on to `5940` |
| `5940` (`.LBB484_879`) | the head, cell `j` (RBP; R13 `488 + 16 j`): `base + j` past `MAX_CELLS`: `5950`; else its limbs to R14, RBX and `1320(%rsp)`, R15 the cell, R12 the `Mem`; `Mem::grow` (`6050`) or the lookup (`5970`): `putK` (`E5/Out/PutWalks.lean`) |
| `5950` (`.LBB484_882`) | `ExecError::new(1024(%rsp), program, pc, &OutOfMemory)` (`wO`), back at `5958`; its error to the exit (`wOR`) |
| `6004` (`.LBB484_892`) | the bump (`Machine::bump`, the old count to `2276(%rsp) + 4 j`), RBP `j + 1`, R13 `16` more; below `n`: `5940`, else `6073` |
| `6073` (`.LBB484_901`) | `wZ`: no placed fills (`2176(%rsp)` zero), on to the row (`6557`) |

The head's and the bump's walks depend on `j` (RBP and R13 are its): `headOk` and `bumpOk` check the
thirteen of each at once (`walkOk`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Out

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2 (hasC isStop stopLeaf pageLtC)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (bumpLim usedLe)
open LeanVM.Semantics (cellLanes)

@[expose] public section

/-! ## The checks -/

/-- A walk from `i` with the cuts `cuts`, every leaf passing `ok`. -/
def walkOk (cuts : List Nat) (i : Nat) (S : SState) (ok : Leaf → Bool) : Bool :=
  match run code jt cuts i S with
  | some lv => lv.all ok
  | none => false

theorem walkOk_spec {cuts : List Nat} {i : Nat} {S : SState} {ok : Leaf → Bool}
    (h : walkOk cuts i S ok = true) : ∃ lv, run code jt cuts i S = some lv ∧ lv.all ok = true := by
  unfold walkOk at h
  split at h
  · exact ⟨_, by assumption, h⟩
  · cases h

/-- The leaf's state writes the word `v` (8 bytes) at region `0`'s `o`. -/
def wordW (S : SState) (o : Nat) (v : Sym) : Bool :=
  (List.range 8).all fun t ↦ findWrite 0 (o + t) S.mem == some (v, t)

/-- The flags' `outOdd` test (`testl $256, 1416(%rsp)`): bit `8` clear. -/
def oddC : SBool := .cmp .eq .W32 (.bin .and .W32 (.load 0 1424 4) (.lit 256)) (.lit 0)

/-- The placed write's test (`testb $1, 1348(%rsp)`): bit `0` clear. -/
def placedC : SBool := .cmp .eq .W8 (.bin .and .W8 (.load 0 1356 1) (.lit 1)) (.lit 0)

/-- The count of cells (`two ? 2 : 13`, `1344`'s bit `0`). -/
def nS : Sym :=
  .ite (SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 1352 1) (.lit 1)) (.lit 0)).not (.lit 2) (.lit 13)

/-- Limb `h` of cell `i` in the layout `odd`, as the walk copies it: lane `l` from `752(%rsp) + 8 l`,
or zero. -/
def limbS (odd : Bool) (i h : Nat) : Sym :=
  match (if h = 0 then (cellLanes odd i).1 else (cellLanes odd i).2) with
  | some l => .load 0 (760 + 8 * l) 8
  | none => .lit 0

/-- The thirteen cells' limbs copied, cell `i`'s at `480 + 16 i` and `488 + 16 i`. -/
def cellsOk (odd : Bool) (S : SState) : Bool :=
  (List.range 13).all fun i ↦ wordW S (488 + 16 * i) (limbS odd i 0) && wordW S (496 + 16 * i) (limbS odd i 1)

/-- `wSt`'s frame writes. -/
def limSt : List (Nat × Nat × Nat) :=
  [(0, 56, 64), (0, 104, 112), (0, 120, 128), (0, 136, 144), (0, 456, 464), (0, 480, 712),
    (0, 1492, 1496)]

/-- **`wSt`'s leaves**: the placed write (`5755`, the base at `1484` only); or the head (`5940`) with
the cells' limbs in the layout the conditions give (two of the four pairs contradict). -/
def stLeafOk (lf : Leaf) : Bool :=
  (isStop lf (.at 5755) && hasC lf.conds (placedC, false) &&
    writesWithin lf.S [(0, 1492, 1496)] && lf.S.reg .rsp == some (.ptr 0 8)) ||
  (isStop lf (.at 5940) && hasC lf.conds (placedC, true) &&
    writesWithin lf.S limSt && slotFree [] limSt && lf.S.reg .rsp == some (.ptr 0 8) &&
    lf.S.reg .rbp == some (.lit 0) && lf.S.reg .r13 == some (.ptr 0 496) &&
    lf.S.reg .rcx == some (.un .trunc .W32 (.reg .rcx)) &&
    wordW lf.S 136 (.un .trunc .W32 (.reg .rcx)) && wordW lf.S 120 nS &&
    ((hasC lf.conds (oddC, true) && hasC lf.conds (oddC.not, true)) ||
      (hasC lf.conds (oddC, false) && hasC lf.conds (oddC.not, false)) ||
      (hasC lf.conds (oddC, true) && hasC lf.conds (oddC.not, false) && cellsOk false lf.S) ||
      (hasC lf.conds (oddC, false) && hasC lf.conds (oddC.not, true) && cellsOk true lf.S)))

/-- At the head, cell `j`: RBP `j`, R13 `488(%rsp) + 16 j`. -/
def headS (j : Nat) : SState :=
  handlerS [] [] [(.rbp, .lit j), (.r13, .ptr 0 ((496 + 16 * j : Nat) : Int))] []

/-- The cell `base + j` (`leaq (%rcx, %rbp)`). -/
def cellS (j : Nat) : Sym := if j = 0 then .reg .rcx else .bin .add .W64 (.reg .rcx) (.lit j)

/-- The cell past `MAX_CELLS`. -/
def oomC (j : Nat) : SBool := (SBool.cmp .ult .W64 (cellS j) (.lit 268435456)).not

/-- The cell in 32 bits (`addl %ebp, %ecx`). -/
def r15S (j : Nat) : Sym := .bin .add .W32 (.lit j) (.reg .rcx)

/-- `used ≤` the cell. -/
def usedC (j : Nat) : SBool :=
  .or (.cmp .ult .W64 (.load 2 736 8) (r15S j)) (.cmp .eq .W64 (.load 2 736 8) (r15S j))

/-- **The head's leaves**: past `MAX_CELLS` (`5950`, nothing written); else at `Mem::grow`
(`6050`) or the lookup (`5970`), cell `j`'s limbs at `1320(%rsp)` and in R14, RBX, the cell in R15,
the `Mem` in R12. -/
def headLeafOk (j : Nat) (lf : Leaf) : Bool :=
  (isStop lf (.at 5950) && hasC lf.conds (oomC j, true) && lf.S.mem == [] &&
    lf.S.reg .rsp == some (.ptr 0 8)) ||
  ((isStop lf (.at 6050) && hasC lf.conds (usedC j, true) ||
      isStop lf (.at 5970) && hasC lf.conds (usedC j, false)) &&
    hasC lf.conds (oomC j, false) && writesWithin lf.S [(0, 1328, 1352)] &&
    wordW lf.S 1328 (.load 0 (488 + 16 * j) 8) && wordW lf.S 1336 (.load 0 (496 + 16 * j) 8) &&
    wordW lf.S 1344 (.lit 0) && lf.S.reg .rsp == some (.ptr 0 8) &&
    lf.S.reg .r15 == some (r15S j) && lf.S.reg .r14 == some (.load 0 (488 + 16 * j) 8) &&
    lf.S.reg .rbx == some (.load 0 (496 + 16 * j) 8) && lf.S.reg .r12 == some (.ptr 2 0) &&
    lf.S.reg .r13 == some (.ptr 0 ((496 + 16 * j : Nat) : Int)) && lf.S.reg .rbp == some (.lit j))

/-- At the bump (`6004`), cell `j`: RBX its page and R14 its index (the lookup's), RBP `j`, R13
`488(%rsp) + 16 j`; region `5` its page's entry, `6` the cell. -/
def bumpS (j : Nat) : SState :=
  handlerS [8, 32] [5] [(.rbx, .bin .shr .W32 (.un .trunc .W32 (.reg .r15)) (.lit 16)),
    (.r14, .un (.zext .W16) .W32 (.reg .r15)), (.rbp, .lit j),
    (.r13, .ptr 0 ((496 + 16 * j : Nat) : Int))] []
    [(E2.ptAS (.reg .r15), 5, 0), (E2.cellAS 5 (.reg .r15), 6, 0)]

/-- Cell `j + 1` is not the last (`cmpq %rbp, 112(%rsp)`). -/
def moreC (j : Nat) : SBool := (SBool.cmp .eq .W64 (.load 0 120 8) (.lit (j + 1))).not

/-- The bump's frame write: the old count at `2276(%rsp) + 4 j`. -/
def cntLim (j : Nat) : List (Nat × Nat × Nat) := [(0, 2284 + 4 * j, 2288 + 4 * j)]

/-- **The bump's leaves**: `Mem::grow` (`6071`, `used ≤` the cell); the page's bounds panic, under the page past
the table (dead); or the bump (`BumpLeaf`'s words, the old count at `2276 + 4 j` besides), RBP `j + 1`, R13 `16` more, RCX the
base from `128(%rsp)`, R12 the `Mem`, at the head (`5940`) or past the last cell (`6073`). -/
def bumpLeafOk (j : Nat) (lf : Leaf) : Bool :=
  (isStop lf (.at 6071) && hasC lf.conds (usedLe .r15, true)) || (stopLeaf 8300 lf && (hasC lf.conds ((pageLtC (.reg .r15)).not, true) || hasC lf.conds (pageLtC (.reg .r15), false))) ||
  ((isStop lf (.at 5940) && hasC lf.conds (moreC j, true) ||
      isStop lf (.at 6073) && hasC lf.conds (moreC j, false)) &&
    hasC lf.conds (usedLe .r15, false) && writesWithin lf.S (bumpLim ++ cntLim j) &&
    ((List.range 4).all fun i ↦ findWrite 6 (24 + i) lf.S.mem == some (E3.Set.cntS, i)) &&
    ((List.range 4).all fun i ↦ findWrite 2 (760 + i) lf.S.mem == some (E3.Set.maxS, i)) &&
    ((List.range 4).all fun i ↦ findWrite 0 (2284 + 4 * j + i) lf.S.mem == some (.load 6 24 4, i)) &&
    lf.S.reg .rsp == some (.ptr 0 8) && lf.S.reg .rbp == some (.lit (j + 1)) &&
    lf.S.reg .r13 == some (.ptr 0 ((512 + 16 * j : Nat) : Int)) &&
    lf.S.reg .rcx == some (.load 0 136 8) && lf.S.reg .r12 == some (.ptr 2 0))

end

set_option Elab.async false

sym_walk wSt := run code jt [5755, 5940] 5750 E5.Pre.sNone
sym_walk wO := run code jt [] 5950 E5.Pre.sNone
sym_walk wOR := run code jt [5962, 7658] 5958 E5.Pre.sNone
sym_walk wZ := run code jt [6557] 6073 E5.Pre.sNone

/-- **`wSt`'s leaves meet `stLeafOk`.** -/
public theorem st_ok : ∃ lv, run code jt [5755, 5940] 5750 E5.Pre.sNone = some lv ∧
    lv.all stLeafOk = true :=
  ⟨_, wSt, by decide +kernel⟩

/-- **The thirteen heads' walks meet `headLeafOk`.** -/
public theorem head_ok : ∀ j < 13, walkOk [5950, 5970, 6050] 5940 (headS j) (headLeafOk j) = true := by
  decide +kernel

/-- **The thirteen bumps' walks meet `bumpLeafOk`.** -/
public theorem bump_ok : ∀ j < 13,
    walkOk [5940, 6073, 8300, 6071] 6004 (bumpS j) (bumpLeafOk j) = true := by
  decide +kernel

/-- `wO`, its call by name. -/
public theorem o_eq :
    run code jt [] 5950 E5.Pre.sNone = some [⟨[], wO.S0, .call SegWalk.execErrorNewLabel 5958⟩] := wO

/-- **The error's call** as `WalkMem.oom_exitAt` takes it: `ExecError::new` into `1024(%rsp)` with
the fault at `1680(%rsp)`; RSI the program (`72(%rsp)`). -/
public theorem o_leaf : (∀ t < 4, findWrite 0 (1680 + 8 + t) wO.S0.mem = some (.lit 6, t)) ∧
    wO.S0.reg .rdi = some (.ptr 0 ((1024 + 8 : Nat) : Int)) ∧
    wO.S0.reg .rcx = some (.ptr 0 ((1680 + 8 : Nat) : Int)) ∧
    wO.S0.reg .rsi = some (.load 0 80 8) ∧ wO.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wO.S0 [(0, 0, 8), (0, 1680 + 8, 1680 + 12)] = true ∧
    frameFree true [] [(0, 0, 8), (0, 1680 + 8, 1680 + 12)] = true := by
  decide +kernel

/-- The error's call has the pc in EDX. -/
public theorem o_dx : dxOk wO.S0 = true := by decide +kernel

/-- **The error's return** (`exitLeafOk`: the result's copy and the error exit, or on). -/
public theorem oR_ok : ∃ lv, run code jt [5962, 7658] 5958 (handlerS [] [] [] []) = some lv ∧
    lv.all (exitLeafOk 1024 []) = true :=
  ⟨_, wOR, by decide +kernel⟩

/-- **No placed fills** (`6073`): `2176(%rsp)`'s 32 bytes zero, nothing else written; on to the row. -/
public theorem z_leaf : wZ.S0.reg .rsp = some (.ptr 0 8) ∧
    writesWithin wZ.S0 [(0, 2184, 2216)] = true ∧ slotFree [] [(0, 2184, 2216)] = true ∧
    wordW wZ.S0 2184 (.lit 0) = true ∧ wordW wZ.S0 2192 (.lit 0) = true ∧
    wordW wZ.S0 2200 (.lit 0) = true ∧ wordW wZ.S0 2208 (.lit 0) = true ∧
    ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], wZ.S0.reg r = some (.reg r) := by
  decide +kernel

end ProverX64V3Clmul.Execute.WalkMem.E5.Out
