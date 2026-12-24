module

public import ProverAsm.Prove.Exec.G6.Base
public import ProverAsm.Prove.Exec.G6.Refute
public meta import ProverAsm.Prove.Exec.G6.Base
public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `cpu::prove_execution`, piece G6c: the tables' column claims

From `.LBB325_905` (directive 5841, assembly line 106217) to `.LBB325_921` (5976, line 106356): the claims' `Vec` at
`240(%rsp)` (moved from `320`) reserved for `204` more (`do_reserve_and_handle` at `.LBB325_1183`, 7440, back to
`.LBB325_906`, 5854), then for each of the six tables `k` (the `(data, vtable)` pairs at `480(%rsp)`, written at
5854): `Table::n_committed_columns` through slot `24` of its vtable (5889, back at 5890), and for each of its columns
`j` whose stacked index `colStarts[k] + j` is not in `116 .. 179` (Keccak's, `.LBB325_914`): a clone of table `k`'s
claim's point (`malloc`, `memcpy`, at 5943 and 5950), its `j`-th value, and the `ColumnClaim` pushed onto the
`Vec` (`.LBB325_912`; `grow_one` at 5974 when full).

The loop over the tables is unrolled: each cut of a table's walk is one per `k` (`kW k`: `104(%rsp)` is `16 k`,
`160(%rsp)` is `k`; `112(%rsp)` the column start), so that each walk reads its pair's words. The table claims' address
is at `80(%rsp)` (`w80`, region `15`, ghost `41`).

Regions past the base: `15` the table claims; at `.LBB325_919` (5964) `16` the `j`-th value of table `k`'s claims
(`24` bytes, ghost `67`, its address the alias `32(claims_k) + 24 j`), at `.LBB325_912` (5906) `16` the pushed slot
(`56` bytes, ghost `66`, the alias `248(%rsp) + 56 len`). Ghosts: `61` the column `j` (RBP), `62` `24 j` (R14), `63`
the table's committed columns (R12; R15 around the clone), `64` the claims' length (R13 at the push), `65`
`n_committed_columns`' result, `70` the clone's block, `71` the point's buffer, `72` its bytes.

The stop cuts: `panic_bounds_check` (7591: a table past the claims; 7457: a column past its claim's values),
`handle_error` after the clone's failed allocation (6005).
-/

namespace ProverAsm.Prove.Exec.G6.Columns

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

@[expose] public section

/-- The jumps G6c's walks take. -/
def jt : List (Nat × Nat) :=
  [(5853, 7440), (5876, 5884), (5883, 5976), (5892, 5877), (5895, 7591), (5904, 5927), (5926, 5877),
    (5931, 5922), (5935, 5958), (5945, 6005), (5956, 5964), (5957, 7457), (5963, 7457), (5972, 5906),
    (5975, 5906), (7446, 5854)]

def tcR : List (Nat × Nat) := [(41, 288)]

def tcW : List Write := [⟨0, 832, 8, .ptr 15 0⟩]

/-- The table claims' address at `80(%rsp)`. -/
def w80 : List Write := [⟨0, 88, 8, .ptr 15 0⟩]

/-- The six `(data, vtable)` pairs at `480(%rsp)`. -/
def pairsW : List Write :=
  [⟨0, 488, 8, .label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.255"⟩,
    ⟨0, 496, 8, .label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.256"⟩,
    ⟨0, 504, 8, .label ".Lanon.d74135bdccc798679365a46b1d65ca28.126"⟩,
    ⟨0, 512, 8, .label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.256"⟩,
    ⟨0, 520, 8, .lit 1⟩, ⟨0, 528, 8, .label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.258"⟩,
    ⟨0, 536, 8, .lit 1⟩, ⟨0, 544, 8, .label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.259"⟩,
    ⟨0, 552, 8, .lit 1⟩, ⟨0, 560, 8, .label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.260"⟩,
    ⟨0, 568, 8, .lit 1⟩, ⟨0, 576, 8, .label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.261"⟩]

/-- Table `k`'s loop words: `104(%rsp)` is `16 k`, `160(%rsp)` is `k`. -/
def kW (k : Nat) : List Write := [⟨0, 112, 8, .lit (16 * k)⟩, ⟨0, 168, 8, .lit k⟩]

/-- Table `k`'s first stacked column. -/
def cs (k : Nat) : Nat := colStarts.getD k 0

/-- Table `k`'s words in its columns' loop: `kW k`, `112(%rsp)` the column start. -/
def colW (k : Nat) : List Write := w80 ++ pairsW ++ kW k ++ [⟨0, 120, 8, .lit (cs k)⟩]

def c5841 : Cut2 := mk 5841 [] tcR tcW (born := [15])

def c7440 : Cut2 := mk 7440 [] tcR w80 (born := [15]) (ret := 7446)

def c7446 : Cut2 := mk 7446 [] tcR w80 (born := [15])

def c5854 : Cut2 := mk 5854 [] tcR w80 (born := [15]) (ret := 5890)

/-- **`n_committed_columns`' return** for table `k` (5890): RAX the count. -/
def c5890 (k : Nat) : Cut2 :=
  mk 5890 [(.rax, .var 65)] tcR (w80 ++ pairsW ++ kW k) (born := [15]) (ret := 5890)

/-- The column loop's registers: RBX the column start, RBP `j`, R12 the count, R14 `24 j`, R15 table `k`'s
claim. -/
def colR (k : Nat) : List (Reg64 × Sym) :=
  [(.rbx, .lit (cs k)), (.rbp, .var 61), (.r12, .var 63), (.r14, .var 62), (.r15, .ptr 15 (48 * k))]

/-- **The column loop's head** (`.LBB325_914`, 5927); `malloc` returns to 5944. -/
def c5927 (k : Nat) : Cut2 := mk 5927 (colR k) tcR (colW k) (born := [15]) (ret := 5944)

/-- **The clone's `malloc`'s return** (5944): R13 the point's buffer, R12 its bytes, R15 the count, RBX the claim. -/
def c5944 (k : Nat) : Cut2 :=
  mk 5944 [(.rax, .var 70), (.rbx, .ptr 15 (48 * k)), (.r15, .var 63), (.r13, .var 71), (.r12, .var 72),
    (.rbp, .var 61), (.r14, .var 62)] tcR (colW k) (born := [15]) (ret := 5951)

/-- **`memcpy`'s return** (5951). -/
def c5951 (k : Nat) : Cut2 :=
  mk 5951 [(.rbx, .ptr 15 (48 * k)), (.r15, .var 63), (.rbp, .var 61), (.r14, .var 62)] tcR (colW k) (born := [15])

/-- **The column's value** (`.LBB325_919`, 5964): region `16` the value, at `32(claim) + 24 j`; `grow_one`
returns to 5975. -/
def c5964 (k : Nat) : Cut2 :=
  mk 5964 (colR k) (tcR ++ [(67, 24)]) (colW k) (born := [15, 16]) (ret := 5975)
    (aliases := [(.bin .add .W64 (.load 15 (48 * k + 32) 8) (.var 62), 16, 0)])

/-- **`grow_one`'s return** (5975). -/
def c5975 (k : Nat) : Cut2 := mk 5975 ((.r13, .var 64) :: colR k) tcR (colW k) (born := [15])

/-- **The push** (`.LBB325_912`, 5906): region `16` the slot, at `248(%rsp) + 56 len`, R13 the length. -/
def c5906 (k : Nat) : Cut2 :=
  mk 5906 ((.r13, .var 64) :: colR k) (tcR ++ [(66, 56)]) (colW k) (born := [15, 16]) (ret := 5890)
    (aliases := [(.bin .add .W64 (.load 0 256 8) (.bin .mul .W64 (.var 64) (.lit 56)), 16, 0)])

/-- **`.LBB325_921`** (5976): G6c's exit. -/
def c5976 : Cut2 := mk 5976 []

def stops : List Nat := [7591, 7457, 6005]

def cuts : List Nat := [5854, 7440, 7446, 5890, 5927, 5944, 5951, 5964, 5975, 5906, 5976] ++ stops

/-! ## The walks -/

sym_walk w5841 := run code jt cuts c5841.i c5841.S
sym_walk w7440 := run code jt cuts c7440.i c7440.S
sym_walk w7446 := run code jt cuts c7446.i c7446.S
sym_walk w5854 := run code jt cuts c5854.i c5854.S
sym_walk w5890_0 := run code jt cuts (c5890 0).i (c5890 0).S
sym_walk w5890_1 := run code jt cuts (c5890 1).i (c5890 1).S
sym_walk w5890_2 := run code jt cuts (c5890 2).i (c5890 2).S
sym_walk w5890_3 := run code jt cuts (c5890 3).i (c5890 3).S
sym_walk w5890_4 := run code jt cuts (c5890 4).i (c5890 4).S
sym_walk w5890_5 := run code jt cuts (c5890 5).i (c5890 5).S
sym_walk w5927_0 := run code jt cuts (c5927 0).i (c5927 0).S
sym_walk w5927_1 := run code jt cuts (c5927 1).i (c5927 1).S
sym_walk w5927_2 := run code jt cuts (c5927 2).i (c5927 2).S
sym_walk w5927_3 := run code jt cuts (c5927 3).i (c5927 3).S
sym_walk w5927_4 := run code jt cuts (c5927 4).i (c5927 4).S
sym_walk w5927_5 := run code jt cuts (c5927 5).i (c5927 5).S
sym_walk w5944_0 := run code jt cuts (c5944 0).i (c5944 0).S
sym_walk w5944_1 := run code jt cuts (c5944 1).i (c5944 1).S
sym_walk w5944_2 := run code jt cuts (c5944 2).i (c5944 2).S
sym_walk w5944_3 := run code jt cuts (c5944 3).i (c5944 3).S
sym_walk w5944_4 := run code jt cuts (c5944 4).i (c5944 4).S
sym_walk w5944_5 := run code jt cuts (c5944 5).i (c5944 5).S
sym_walk w5951_0 := run code jt cuts (c5951 0).i (c5951 0).S
sym_walk w5951_1 := run code jt cuts (c5951 1).i (c5951 1).S
sym_walk w5951_2 := run code jt cuts (c5951 2).i (c5951 2).S
sym_walk w5951_3 := run code jt cuts (c5951 3).i (c5951 3).S
sym_walk w5951_4 := run code jt cuts (c5951 4).i (c5951 4).S
sym_walk w5951_5 := run code jt cuts (c5951 5).i (c5951 5).S
sym_walk w5964_0 := run code jt cuts (c5964 0).i (c5964 0).S
sym_walk w5964_1 := run code jt cuts (c5964 1).i (c5964 1).S
sym_walk w5964_2 := run code jt cuts (c5964 2).i (c5964 2).S
sym_walk w5964_3 := run code jt cuts (c5964 3).i (c5964 3).S
sym_walk w5964_4 := run code jt cuts (c5964 4).i (c5964 4).S
sym_walk w5964_5 := run code jt cuts (c5964 5).i (c5964 5).S
sym_walk w5975_0 := run code jt cuts (c5975 0).i (c5975 0).S
sym_walk w5975_1 := run code jt cuts (c5975 1).i (c5975 1).S
sym_walk w5975_2 := run code jt cuts (c5975 2).i (c5975 2).S
sym_walk w5975_3 := run code jt cuts (c5975 3).i (c5975 3).S
sym_walk w5975_4 := run code jt cuts (c5975 4).i (c5975 4).S
sym_walk w5975_5 := run code jt cuts (c5975 5).i (c5975 5).S
sym_walk w5906_0 := run code jt cuts (c5906 0).i (c5906 0).S
sym_walk w5906_1 := run code jt cuts (c5906 1).i (c5906 1).S
sym_walk w5906_2 := run code jt cuts (c5906 2).i (c5906 2).S
sym_walk w5906_3 := run code jt cuts (c5906 3).i (c5906 3).S
sym_walk w5906_4 := run code jt cuts (c5906 4).i (c5906 4).S
sym_walk w5906_5 := run code jt cuts (c5906 5).i (c5906 5).S

/-! ## The edge checks

`n_committed_columns` and `memcpy` (into the clone, no region), the allocators and `free` write none of the regions;
`do_reserve_and_handle` and `grow_one` the `Vec` at `240(%rsp)`. -/

def vec240 : List (Nat × Nat × Nat) := [(0, 248, 272)]

/-- The directive a call returns to. -/
def backOf : Stop → Option Nat
  | .call _ i => some i
  | .callAt _ i => some i
  | _ => none

/-- After table `k`'s columns: table `k + 1`'s `n_committed_columns`, or after the sixth the exit. -/
def nextTable (A : Cut2) (k : Nat) (lf : Leaf) : Bool :=
  match lf.stop, backOf lf.stop with
  | .at 5976, _ => k == 5 && edgeOk2 [] A c5976 15 lf.S A.dirty
  | _, some 5890 => k < 5 && callOk2 [] [(.rax, 65)] [] A (c5890 (k + 1)) 16 lf.S A.dirty [] []
  | _, _ => false

/-- The next column: `j + 1`, `24` bytes on. -/
def nextCol : List (Nat × Sym) :=
  [(61, .bin .add .W64 (.var 61) (.lit 1)), (62, .bin .add .W64 (.var 62) (.lit 24))]

theorem w5841_ok : (leavesOf w5841).all (fun lf => match lf.stop with
    | .at 7440 => edgeOk2 [] c5841 c7440 16 lf.S c5841.dirty
    | .at 5854 => edgeOk2 [] c5841 c5854 16 lf.S c5841.dirty
    | _ => false) = true := by
  decide +kernel

theorem w7440_ok : (leavesOf w7440).all (fun lf => match backOf lf.stop with
    | some 7446 => callOk2 [] [] [] c7440 c7446 16 lf.S c7440.dirty vec240 []
    | _ => false) = true := by
  decide +kernel

theorem w7446_ok : (leavesOf w7446).all (fun lf => match lf.stop with
    | .at 5854 => edgeOk2 [] c7446 c5854 16 lf.S c7446.dirty
    | _ => false) = true := by
  decide +kernel

theorem w5854_ok : (leavesOf w5854).all (fun lf => match backOf lf.stop with
    | some 5890 => callOk2 [] [(.rax, 65)] [] c5854 (c5890 0) 16 lf.S c5854.dirty [] []
    | _ => false) = true := by
  decide +kernel

/-- Table `k`'s count: none, the next table; else its columns' loop from `0`, or the bounds panic. -/
def from5890 (k : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf => match lf.stop with
    | .at 7591 => edgeOk2 [] (c5890 k) (stopCut 7591) 15 lf.S (c5890 k).dirty
    | .at 5927 => edgeOk2 [(61, .lit 0), (62, .lit 0), (63, .var 65)] (c5890 k) (c5927 k) 16 lf.S
        (c5890 k).dirty
    | _ => nextTable (c5890 k) k lf

theorem w5890_ok : from5890 0 (leavesOf w5890_0) = true ∧ from5890 1 (leavesOf w5890_1) = true ∧
    from5890 2 (leavesOf w5890_2) = true ∧ from5890 3 (leavesOf w5890_3) = true ∧
    from5890 4 (leavesOf w5890_4) = true ∧ from5890 5 (leavesOf w5890_5) = true := by
  decide +kernel

/-- A column: Keccak's skipped (the next column, or the next table), the clone's `malloc`, the claim's value with
an empty point, or the bounds panic. -/
def from5927 (k : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf => match lf.stop with
    | .at 5927 => edgeOk2 nextCol (c5927 k) (c5927 k) 16 lf.S (c5927 k).dirty
    | .at 7457 => edgeOk2 [] (c5927 k) (stopCut 7457) 15 lf.S (c5927 k).dirty
    | .at 5964 => edgeOk2 [] (c5927 k) (c5964 k) 16 lf.S (c5927 k).dirty
    | .call _ 5944 => callOk2 [(71, regOf lf.S .r13), (72, regOf lf.S .r12)] [(.rax, 70)] [] (c5927 k) (c5944 k) 16
        lf.S (c5927 k).dirty [] []
    | _ => nextTable (c5927 k) k lf

theorem w5927_ok : from5927 0 (leavesOf w5927_0) = true ∧ from5927 1 (leavesOf w5927_1) = true ∧
    from5927 2 (leavesOf w5927_2) = true ∧ from5927 3 (leavesOf w5927_3) = true ∧
    from5927 4 (leavesOf w5927_4) = true ∧ from5927 5 (leavesOf w5927_5) = true := by
  decide +kernel

def from5944 (k : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf => match lf.stop with
    | .at 6005 => edgeOk2 [] (c5944 k) (stopCut 6005) 15 lf.S (c5944 k).dirty
    | .call _ 5951 => callOk2 [] [] [] (c5944 k) (c5951 k) 16 lf.S (c5944 k).dirty [] []
    | _ => false

theorem w5944_ok : from5944 0 (leavesOf w5944_0) = true ∧ from5944 1 (leavesOf w5944_1) = true ∧
    from5944 2 (leavesOf w5944_2) = true ∧ from5944 3 (leavesOf w5944_3) = true ∧
    from5944 4 (leavesOf w5944_4) = true ∧ from5944 5 (leavesOf w5944_5) = true := by
  decide +kernel

def from5951 (k : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf => match lf.stop with
    | .at 7457 => edgeOk2 [] (c5951 k) (stopCut 7457) 15 lf.S (c5951 k).dirty
    | .at 5964 => edgeOk2 [] (c5951 k) (c5964 k) 16 lf.S (c5951 k).dirty
    | _ => false

theorem w5951_ok : from5951 0 (leavesOf w5951_0) = true ∧ from5951 1 (leavesOf w5951_1) = true ∧
    from5951 2 (leavesOf w5951_2) = true ∧ from5951 3 (leavesOf w5951_3) = true ∧
    from5951 4 (leavesOf w5951_4) = true ∧ from5951 5 (leavesOf w5951_5) = true := by
  decide +kernel

/-- The pushed slot's address, `248(%rsp) + 56 len`, `len` at `256(%rsp)` (`slotOf (.load 0 264 8)`) or R13. -/
def slotOf (len : Sym) : Sym := .bin .add .W64 (.load 0 256 8) (.bin .mul .W64 len (.lit 56))

def from5964 (k : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf => match lf.stop with
    | .at 5906 => edgeOk2 [(64, .load 0 264 8), (66, slotOf (.load 0 264 8))] (c5964 k) (c5906 k) 16 lf.S
        (c5964 k).dirty
    | .call _ 5975 => callOk2 [(64, .load 0 264 8)] [] [] (c5964 k) (c5975 k) 16 lf.S (c5964 k).dirty vec240 []
    | _ => false

theorem w5964_ok : from5964 0 (leavesOf w5964_0) = true ∧ from5964 1 (leavesOf w5964_1) = true ∧
    from5964 2 (leavesOf w5964_2) = true ∧ from5964 3 (leavesOf w5964_3) = true ∧
    from5964 4 (leavesOf w5964_4) = true ∧ from5964 5 (leavesOf w5964_5) = true := by
  decide +kernel

def from5975 (k : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf => match lf.stop with
    | .at 5906 => edgeOk2 [(66, slotOf (.var 64))] (c5975 k) (c5906 k) 16 lf.S (c5975 k).dirty
    | _ => false

theorem w5975_ok : from5975 0 (leavesOf w5975_0) = true ∧ from5975 1 (leavesOf w5975_1) = true ∧
    from5975 2 (leavesOf w5975_2) = true ∧ from5975 3 (leavesOf w5975_3) = true ∧
    from5975 4 (leavesOf w5975_4) = true ∧ from5975 5 (leavesOf w5975_5) = true := by
  decide +kernel

/-- After the push: the next column, or the next table. -/
def from5906 (k : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf => match lf.stop with
    | .at 5927 => edgeOk2 nextCol (c5906 k) (c5927 k) 16 lf.S (c5906 k).dirty
    | _ => nextTable (c5906 k) k lf

theorem w5906_ok : from5906 0 (leavesOf w5906_0) = true ∧ from5906 1 (leavesOf w5906_1) = true ∧
    from5906 2 (leavesOf w5906_2) = true ∧ from5906 3 (leavesOf w5906_3) = true ∧
    from5906 4 (leavesOf w5906_4) = true ∧ from5906 5 (leavesOf w5906_5) = true := by
  decide +kernel


/-! ## The internal panics refuted (decision 14 (c))

`panic_bounds_check` at 7591 needs table `k ≤ 5` past the claims' length (`120(%rsp)`, copied from `832`: six);
at 7457 needs the column `j` (ghost `61`) past table `k`'s claim's values (word `5` of its claim). -/

/-- At 5890: the table claims' length is at least `6`. -/
def f5890 : Facts := { iv := [(.load 0 128 8, 6, 6)] }

/-- In table `k`'s columns' loop: the column `j` is below its claim's values' length. -/
def fCol (k : Nat) : Facts := { lt := [(.var 61, .load 15 (48 * k + 40) 8)] }

theorem dead5890_0 : f5890.deadIn [7591] (leavesOf w5890_0) = true := by decide +kernel
theorem dead5890_1 : f5890.deadIn [7591] (leavesOf w5890_1) = true := by decide +kernel
theorem dead5890_2 : f5890.deadIn [7591] (leavesOf w5890_2) = true := by decide +kernel
theorem dead5890_3 : f5890.deadIn [7591] (leavesOf w5890_3) = true := by decide +kernel
theorem dead5890_4 : f5890.deadIn [7591] (leavesOf w5890_4) = true := by decide +kernel
theorem dead5890_5 : f5890.deadIn [7591] (leavesOf w5890_5) = true := by decide +kernel
theorem dead5927_0 : (fCol 0).deadIn [7457] (leavesOf w5927_0) = true := by decide +kernel
theorem dead5927_1 : (fCol 1).deadIn [7457] (leavesOf w5927_1) = true := by decide +kernel
theorem dead5927_2 : (fCol 2).deadIn [7457] (leavesOf w5927_2) = true := by decide +kernel
theorem dead5927_3 : (fCol 3).deadIn [7457] (leavesOf w5927_3) = true := by decide +kernel
theorem dead5927_4 : (fCol 4).deadIn [7457] (leavesOf w5927_4) = true := by decide +kernel
theorem dead5927_5 : (fCol 5).deadIn [7457] (leavesOf w5927_5) = true := by decide +kernel
theorem dead5951_0 : (fCol 0).deadIn [7457] (leavesOf w5951_0) = true := by decide +kernel
theorem dead5951_1 : (fCol 1).deadIn [7457] (leavesOf w5951_1) = true := by decide +kernel
theorem dead5951_2 : (fCol 2).deadIn [7457] (leavesOf w5951_2) = true := by decide +kernel
theorem dead5951_3 : (fCol 3).deadIn [7457] (leavesOf w5951_3) = true := by decide +kernel
theorem dead5951_4 : (fCol 4).deadIn [7457] (leavesOf w5951_4) = true := by decide +kernel
theorem dead5951_5 : (fCol 5).deadIn [7457] (leavesOf w5951_5) = true := by decide +kernel

end

end ProverAsm.Prove.Exec.G6.Columns
