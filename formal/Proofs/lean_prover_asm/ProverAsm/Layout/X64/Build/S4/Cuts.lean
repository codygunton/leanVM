module

public import ProverAsm.Layout.X64.Build.Back.Cuts

/-!
# The tables' fills (S4), 2009 to 2126 (x86-64): the cuts

S4 clears `IN_TASK`, frees the padding block's lanes (if any, to `cF1`, 2022) and the `Blocks`' buffer (if any, to
`cF2`, 2027), lays out the six tables'
`(data, vtable)` pairs at `960(%rsp)` and walks them (`.LBB325_334`, 2060): for table `k`, `n_committed_columns` (to `cN
k`, 2068), `padding` into
`320(%rsp)` (to `cPd k`, 2076), the `FillCtx` at `1344(%rsp)`, `fill` of the windows from `GLOBAL_COLUMN_BASES[k]` (to
`cFl k`, 2113), the check that it
filled every column, and `free` of the padding row (to `cRf k`, 2125). After the last table the code is at `c2126`.

The loop is unrolled: each cut of the loop is one of `k < 6` (RBX `GLOBAL_COLUMN_BASES[k]` or `96 - 16 k`, R14 `8 k`),
so that each call through a vtable
has a label. New ghosts: 221 the instructions' buffer, 222 the column count, 223 to 225 the padding row's `Vec`
(capacity, pointer, length), 226 `filled`.
-/

namespace ProverAsm.Layout.X64.Build.S4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Build.X64 (TableVtable tableVtables)
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.D2 ProverAsm.Layout.X64.Build.S3
    ProverAsm.Layout.X64.Build.Back

@[expose] public section

/-- `GLOBAL_COLUMN_BASES`: table `k`'s first window. -/
def columnBases : List Nat := [6, 21, 36, 44, 59, 73]

/-- The tables' data pointers: `Arith`'s `is_xor` bytes (`XOR`, `MUL`), the zero-sized ones (`1`). -/
def tableData : List Sym :=
  [.label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.255", .label ".Lanon.d74135bdccc798679365a46b1d65ca28.126", .lit 1,
      .lit 1, .lit 1, .lit 1]

/-- Table `k`'s vtable. -/
def vtOf (k : Nat) : Label := ((tableVtables[k]?).map (·.vtable)).getD ""

/-- Table `k`'s method `f`. -/
def methodOf (k : Nat) (f : TableVtable → Label) : Label := ((tableVtables[k]?).map f).getD ""

/-- The frame's words that S4 reads and `c2126` does not have: the windows' length, the instructions' length, the
states' length, the `Blocks`' capacity and buffer, `q_keccak`'s window's address. -/
def liveS : List Nat := [96, 120, 240, 920, 1264, 1688]

/-- The words of `c1856` at `liveS`. -/
def wS : List Write := c1856.words.filter fun w ↦ w.r == 0 && liveS.contains w.off

/-- A cut of S4. -/
def cutS (i : Nat) (regs : List (Reg64 × Sym)) (more : List Write := []) (ret : Nat := 0) : Cut2 :=
    cutK i regs 0 (wS ++ more) ret

/-- The program: its region. -/
def progS : Sym := .ptr 18 0

/-- **S4's start** (2009): `IN_TASK` set, `2192(%rsp)` `-1`; R13 the padding `Vec`'s pointer, R14 the program, R15 the
`Vec`'s capacity. -/
def c2009 : Cut2 :=
  cutK 2009 [(.r13, .var 211), (.r14, progS), (.r15, .var 206)] 1
    (wS ++ [⟨0, 2200, 8, .lit 18446744073709551615⟩]) 2022

/-- **After the padding block's `free`** (`.LBB325_330`, 2022). -/
def cF1 : Cut2 := cutS 2022 [(.r14, progS)] [] 2027

/-- **After the `Blocks`' `free`** (`.LBB325_332`, 2027). -/
def cF2 : Cut2 := cutS 2027 [(.r14, progS)]

/-- The tables' pairs at `960(%rsp)`, and `288(%rsp)` the instructions' buffer. -/
def wPairs : List Write :=
  ⟨0, 296, 8, .var 221⟩ :: (List.range 6).flatMap fun k ↦ [⟨0, 968 + 16 * k, 8, tableData.getD k (.lit 0)⟩,
      ⟨0, 976 + 16 * k, 8, .label (vtOf k)⟩]

/-- **The loop's head at table `k`** (`.LBB325_334`, 2060). -/
def cH (k : Nat) : Cut2 := cutS 2060 [(.rbx, .lit (96 - 16 * k)), (.r14, .lit (8 * k))] wPairs 2068

/-- `96(%rsp)`: what is left of the pairs' bytes at table `k`. -/
def wLeft (k : Nat) : Write := ⟨0, 104, 8, .lit (96 - 16 * k)⟩

/-- Table `k`'s registers across its calls: RBX its first window, R12 its data, R14 `8 k`, R15 its vtable. -/
def regsT (k : Nat) : List (Reg64 × Sym) :=
  [(.rbx, .lit (columnBases.getD k 0)), (.r12, tableData.getD k (.lit 0)), (.r14, .lit (8 * k)),
      (.r15, .label (vtOf k))]

/-- **After `n_committed_columns`** (2068): RAX the column count. -/
def cN (k : Nat) : Cut2 := cutS 2068 (regsT k ++ [(.rax, .var 222)]) (wPairs ++ [wLeft k]) 2076

/-- **After `padding`** (2076): RBP `gpow`'s buffer, R13 the table's log-height; `160(%rsp)` the column count,
`104(%rsp)` `gpow`'s length, the padding row's `Vec` at `320(%rsp)`. -/
def cPd (k : Nat) : Cut2 :=
  cutS 2076 (regsT k ++ [(.rbp, .var 22), (.r13, .var (44 + k))])
    (wPairs ++ [wLeft k, ⟨0, 168, 8, .var 222⟩, ⟨0, 112, 8, .var 26⟩, ⟨0, 328, 8, .var 223⟩, ⟨0, 336, 8, .var 224⟩,
    ⟨0, 344, 8, .var 225⟩]) 2113

/-- **After `fill`** (2113): R14 the column count; `120(%rsp)` `8 k`, the padding row's `Vec` in the `FillCtx`, `filled`
at `1440(%rsp)`. -/
def cFl (k : Nat) : Cut2 :=
  cutS 2113 [(.r14, .var 222)]
    (wPairs ++ [wLeft k, ⟨0, 128, 8, .lit (8 * k)⟩, ⟨0, 1352, 8, .var 223⟩, ⟨0, 1360, 8, .var 224⟩,
    ⟨0, 1448, 8, .var 226⟩]) 2125

/-- **After the padding row's `free`** (2125): RBX `96 - 16 k`, R12 the output words. -/
def cRf (k : Nat) : Cut2 := cutS 2125 [(.rbx, .lit (96 - 16 * k)), (.r12, .ptr rD 0)]
    (wPairs ++ [⟨0, 128, 8, .lit (8 * k)⟩])

/-- S4's cuts' directives. -/
def cutsS4 : List Nat := [2022, 2027, 2060, 2068, 2076, 2113, 2125, 2126] ++ stopSites

/-! ## The targets -/

/-- The frees' and the pairs' targets. -/
def tgtF : Nat → Option Tgt
  | 2022 => some { e := { B := cF1, call := some "free" } }
  | 2027 => some { e := { B := cF2, call := some "free" } }
  | 2060 => some { e := { B := cH 0 } }
  | _ => none

/-- What `padding` writes, as ghosts. -/
def resPd : List (Nat × Nat × Nat) := [(0, 328, 223), (0, 336, 224), (0, 344, 225)]

/-- Table `k`'s targets. -/
def tgtT (k : Nat) : Nat → Option Tgt
  | 2068 => some { e := { B := cN k, call := some (methodOf k (·.nCommitted)), res := [(.rax, 222)] } }
  | 2076 => some { e := { B := cPd k, call := some (methodOf k (·.padding)), resM := resPd, clim := [(0, 328, 352)] } }
  | 2113 => some { e := { B := cFl k, call := some (methodOf k (·.fill)), resM := [(0, 1448, 226)], clim :=
                     [(0, 1448, 1456)] } }
  | 2125 => some { e := { B := cRf k, call := some "free" } }
  | 2060 => if k < 5 then some { e := { B := cH (k + 1) } } else none
  | 2126 => if k = 5 then some { e := { B := c2126 } } else none
  | _ => none

/-- The `FillCtx` at `1344(%rsp)` at table `k`'s `fill` call: the padding row's `Vec` (ghosts 223 to 225), the trace
(the execution's `56`), the memory (the
execution), `gpow` (22, 26), the instructions (221, 21), the `KECCAK` input lanes (`q_keccak`'s window 204, `50 · steps`
words), the height `2 ^ taus[k]` (ghost `44 + k`), `filled` `0`. -/
def ctxWords (k : Nat) : List (Nat × Sym) :=
  [(1352, .var 223), (1360, .var 224), (1368, .var 225), (1376, .ptr 1 56), (1384, .ptr 1 0), (1392, .var 22),
      (1400, .var 26), (1408, .var 221),
    (1416, .var 21), (1424, .var 204), (1432, .bin .shl .W64 (.lit 50) (.var 93)),
    (1440, .bin .shl .W64 (.lit 1) (.var (44 + k))), (1448, .lit 0)]

/-- The 8-byte word at `o` of region `r` of a leaf is `v`: each of its bytes is `v`'s, from a write or the cut's known
words. -/
def wordIs8 (S : SState) (r o : Nat) (v : Sym) : Bool := (List.range 8).all fun u ↦
    findWrite r (o + u) (S.mem ++ S.known) == some (v, u)

/-- The padding block's `free` is skipped for a capacity of `0` or `-1` (none). -/
def padCond : SBool := .not (.cmp .ult .W64 (.bin .sub .W64 (.var 206) (.lit 1)) (.lit 18446744073709551614))

/-- The `Blocks`' buffer's `free` is skipped for a capacity of `0`. -/
def blocksCond : SBool := .cmp .eq .W64 (.var 27) (.lit 0)

/-! ## The checks of the leaves -/

/-- A leaf at a call: RSP the frame's base, RDI `v`. -/
def argOk (lf : Leaf) (v : Sym) : Bool := lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi == some v

/-- **A leaf of a walk of S4**: a panic whose conditions pass `rf`, or it writes the frame and `IN_TASK` only and passes
`ed` at an edge, `cl` at a call; it gives no ghost below `n`. -/
def chkG (n : Nat) (A : Cut2) (tgt : Nat → Option Tgt) (rf : List (SBool × Bool) → Bool)
    (ed cl : Nat → Leaf → Bool) (lf : Leaf) : Bool :=
  oldTo n A tgt lf && if isStop lf then rf lf.conds else writesWithin lf.S limF && match lf.stop with
    | .at i => ed i lf
    | .call _ i => cl i lf
    | _ => false

/-- What an edge up to the loop from the cut at `s` says. -/
def edF (s : Nat) : Nat → Leaf → Bool
  | 2022, _ => s == 2009
  | 2027, lf => s == 2022 && lf.conds.contains (blocksCond, true)
  | 2060, lf => s == 2027 && (σB { B := cH 0 } lf.S).lookup 221 == some (.load 18 8 8)
  | _, _ => false

/-- What a call up to the loop from the cut at `s` says. -/
def clF (s : Nat) : Nat → Leaf → Bool
  | 2022, lf => s == 2009 && argOk lf (.var 211) && lf.conds.contains (padCond, false)
  | 2027, lf => s == 2022 && argOk lf (.var 28) && lf.conds.contains (blocksCond, false)
  | _, _ => false

/-- `fill`'s leaf: its arguments, the `FillCtx`, `IN_TASK` clear. -/
def fillOk (k : Nat) (lf : Leaf) : Bool :=
  lf.S.reg .rsi == some (.ptr 0 1352) && lf.S.reg .rcx == some (.var 222) && lf.S.reg .rdx == some
      (.ptr rWin (16 * columnBases.getD k 0)) &&
    (ctxWords k).all (fun q ↦ wordIs8 lf.S 0 q.1 q.2) && findWrite 4 0 (lf.S.mem ++ lf.S.known) == some (.lit 0, 0)

/-- What a call of table `k` from the cut at `s` says. -/
def clT (k s : Nat) : Nat → Leaf → Bool
  | 2068, lf => s == 2060 && argOk lf (tableData.getD k (.lit 0))
  | 2076, lf => s == 2068 && argOk lf (.ptr 0 328)
  | 2113, lf => s == 2076 && argOk lf (tableData.getD k (.lit 0)) && fillOk k lf
  | 2125, lf => s == 2113 && argOk lf (.var 224)
  | _, _ => false

/-- An edge of table `k` is from after its `fill` or its row's `free`, to the next table's head or past the loop. -/
def edT (s : Nat) : Nat → Leaf → Bool
  | 2060, _ | 2126, _ => s == 2113 || s == 2125
  | _, _ => false

/-- The panics of table `k` that never happen, from the cut at `s`: its columns past the `210` windows (before its
`fill`), and `filled` not its column count (after it). -/
def rfT (k s : Nat) (cs : List (SBool × Bool)) : Bool :=
  let b : Sym := .lit (columnBases.getD k 0)
  let e : Sym := .bin .add .W64 b (.var 222)
  s == 2076 && (cs.contains (.cmp .addC .W64 b (.var 222), true) ||
      cs.contains (.and (.not (.cmp .ult .W64 e (.lit 210))) (.not (.cmp .eq .W64 e (.lit 210))), true)) ||
    s == 2113 && cs.contains (.not (.cmp .eq .W64 (.var 226) (.var 222)), true)

/-- The walk up to the loop from `A`. -/
def walkF (A : Cut2) : Prop := walkT A cutsS4 limF true tgtF (chkG 216 A tgtF (fun _ ↦ false) (edF A.i) (clF A.i)) A.i
    A.S = true

/-- Table `k`'s walk from `A`. -/
def walkS (k : Nat) (A : Cut2) : Prop := walkT A cutsS4 limF true (tgtT k) (chkG 227 A (tgtT k) (rfT k A.i) (edT A.i)
    (clT k A.i))
    A.i A.S = true

end

end ProverAsm.Layout.X64.Build.S4
