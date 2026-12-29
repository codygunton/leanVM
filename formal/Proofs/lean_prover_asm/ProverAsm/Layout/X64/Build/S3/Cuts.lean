module

public import ProverAsm.Layout.X64.Build.D2.Cuts

/-!
# The build's third segment (S3), 1552 to 1856: its cuts (x86-64)

S3 redirects the windows: the `KECCAK` words' to their buffers (columns 116 to 178), `q_keccak`'s (5) taken, its spare
slots to their columns (`col3 k`); then it takes the padding block's lanes (`block_lanes_into`), and ends at D3's
start.

- `c1552`: D2's end. `c1781 k`: the spare slots' loop at slot `k`, past the bound's check, so that the column is a
number. The walk of `c1552` ends at
  slot `0`, that of slot `k` at `k + 1`; from slot `49` on the column is past `N_COLUMNS` and the code stops.
- `c1790`: the loop's end. `c1829`: after `block_lanes_into`. `c1856`: D3's start.

New ghosts: 202 what is left of `q_keccak`'s window, 203 the next slot's address, 204 the window's; 206 to 208 the
padding `Vec`; 211 to 215 the numbers of the rows.
-/

namespace ProverAsm.Layout.X64.Build.S3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.D2

@[expose] public section

/-- The windows' region: `N_COLUMNS` slices of 16 bytes. -/
abbrev rWin : Nat := rD + 3

/-- The frame slots (region offsets) that S3 and what follows read. -/
def live3 : List Nat :=
  [80, 88, 96, 112, 120, 136, 144, 200, 232, 456, 464, 472, 904, 912, 920, 928, 1264, 1272, 1280, 1288, 1344, 1704,
      1824, 2152, 2160] ++
    (List.range 32).map fun i ↦ 480 + 8 * i

/-- D2's words that stay, `IN_TASK` clear. -/
def w3 : List Write := (c1552.words.filter fun w ↦ if w.r = 0 then live3.contains w.off else w.r != 4) ++
    [⟨4, 0, 1, .lit 0⟩]

/-- The words after the windows' copies: `232(%rsp)` the states' length `50 · steps`, `1680(%rsp)` `q_keccak`'s
window's
address. -/
def w3L : List Write := w3 ++ [⟨0, 240, 8, .bin .shl .W64 (.lit 50) (.var 93)⟩, ⟨0, 1688, 8, .var 204⟩]

/-- A cut of S3: `cutB`'s registers replaced. -/
def cut3 (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) : Cut2 :=
  { toT (cutB i rsWin [] words (ro := [rD + 2]) (al := alC) (ret := ret)) with regs := (.rsp, .ptr 0 8) :: regs }

/-- The column of spare slot `k`. -/
def col3 (k : Nat) : Nat := 73 + if k < 18 then k else 88 + k

/-- **The spare slots' loop at slot `k`** (1781). -/
def c1781 (k : Nat) : Cut2 :=
  cut3 1781 [(.rax, .var 202), (.rbx, .ptr rWin 0), (.rcx, .var 203), (.rsi, .bin .mul .W64 (.var 96) (.lit 8)),
      (.rdi, .lit (BitVec.ofNat 64 (col3 k)).toNat),
    (.r8, .lit (k + 88)), (.r11, .ptr 1 0), (.r12, .var 29), (.r13, .var 96), (.r14, .lit nCols)] w3L

/-- **The loop's end** (`.LBB325_291`, 1790). -/
def c1790 : Cut2 := cut3 1790 [(.r11, .ptr 1 0), (.r12, .var 29), (.r13, .var 96)] w3L (ret := 1829)

/-- The cuts' directives. -/
def cuts3 : List Nat := [1781, 1790, 1829, 1856] ++ stopSites

/-- What S3's walks write: the frame, `IN_TASK`, the windows. -/
def lim3 : List (Nat × Nat × Nat) := [(0, 0, 2896), (4, 0, 1), (rWin, 0, 16 * nCols)]

/-- The windows' walks' targets: slot `k` of the loop, its end. -/
def tgtW (k : Nat) : Nat → Option Tgt
  | 1781 => some { e := { B := c1781 k } }
  | 1790 => some { e := { B := c1790 } }
  | _ => none

/-! ## What a walk writes in the windows -/

/-- A word split in two halves and joined again, as the engine reads it back from a vector, is the word. -/
def join : Sym → Sym
  | .bin .or .W64 (.un .trunc .W32 x) (.bin .shl .W64 (.bin .shr .W64 y (.lit 32)) (.lit 32)) =>
    if x = y then x else .bin .or .W64 (.un .trunc .W32 x) (.bin .shl .W64 (.bin .shr .W64 y (.lit 32)) (.lit 32))
  | x => x

/-- The word at `o` of region `r` after a walk. -/
def wordS (S : SState) (r o : Nat) : Sym := join (loadSym S.mem r o 8)

/-- **The windows after a walk**: column `c`'s address and length are `f c`, or as they were. -/
def winsLeaf (S : SState) (f : Nat → Option (Sym × Sym)) : Bool :=
  (List.range nCols).all fun c ↦ match f c with
    | some (p, n) => wordS S rWin (16 * c) == p && wordS S rWin (16 * c + 8) == n
    | none => wordS S rWin (16 * c) == .load rWin (16 * c) 8 && wordS S rWin (16 * c + 8) == .load rWin (16 * c + 8) 8

/-- The words' windows' redirection, `q_keccak`'s taken. -/
def first3 (c : Nat) : Option (Sym × Sym) :=
  if c = 5 then some (.lit 8, .lit 0)
  else if 116 ≤ c ∧ c < 152 then some (.var (101 + (c - 116)), .var 96)
  else if 152 ≤ c ∧ c < 179 then some (.var (137 + (c - 152)), .var 96)
  else none

/-- Slot `k`'s window. -/
def slot3 (k c : Nat) : Option (Sym × Sym) := if c = col3 k then some (.var 203, .var 96) else none

/-- What is left of `q_keccak`'s window past the states, whole slots. -/
def rest0 : Sym :=
  .bin .and .W64 (.bin .sub .W64 (.load rWin 88 8) (.bin .shl .W64 (.lit 50) (.var 93))) (.un .neg .W64 (.var 96))

/-- `jbe` or `ja` after `cmp x, steps`: `steps ≤ x` is `b`. -/
def leCond (lf : Leaf) (x : Sym) (b : Bool) : Bool :=
  lf.conds.contains (.and (.not (.cmp .ult .W64 (.var 96) x)) (.not (.cmp .eq .W64 (.var 96) x)), !b) ||
    lf.conds.contains (.or (.cmp .ult .W64 (.var 96) x) (.cmp .eq .W64 (.var 96) x), b)

/-- `q_keccak`'s spare slots' start. -/
def next0 : Sym := .bin .add .W64 (.load rWin 80 8) (.bin .mul .W64 (.bin .shl .W64 (.lit 50) (.var 93)) (.lit 8))

/-- A leaf that stops. -/
def isStop (lf : Leaf) : Bool := match lf.stop with | .at i => stopSites.contains i | _ => false

/-- `q_keccak`'s window is shorter than the states. -/
def shortC : SBool := .cmp .ult .W64 (.load rWin 88 8) (.bin .shl .W64 (.lit 50) (.var 93))

/-- The ghost `j` at a leaf that goes to the loop at slot `k`. -/
def at1781 (k : Nat) (lf : Leaf) (j : Nat) (v : Sym) : Bool := (σB { B := c1781 k } lf.S).lookup j == some v

/-- A leaf of the walk from S3's start. -/
def chkA (lf : Leaf) : Bool :=
  oldTo 200 c1552 (tgtW 0) lf && (isStop lf && lf.conds.contains (shortC, true) ||
    winsLeaf lf.S first3 && lf.conds.contains (shortC, false) &&
      (lf.stop == .at 1781 && leCond lf rest0 true && at1781 0 lf 202 rest0 && at1781 0 lf 203 next0 && at1781 0 lf 204
          (.load rWin 80 8) ||
      lf.stop == .at 1790 && leCond lf rest0 false && (σB { B := c1790 } lf.S).lookup 204 == some (.load rWin 80 8)))

/-- What is left after a slot. -/
def rest1 : Sym := .bin .sub .W64 (.var 202) (.var 96)

/-- The next slot's address. -/
def next1 : Sym := .bin .add .W64 (.bin .mul .W64 (.var 96) (.lit 8)) (.var 203)

/-- A leaf of the walk from the loop at slot `k`: past the columns the code stops, with whole slots left. -/
def chkL (k : Nat) (lf : Leaf) : Bool :=
  oldTo 200 (c1781 k) (tgtW (k + 1)) lf && (isStop lf && leCond lf rest1 true && decide (14 ≤ k + 1) ||
      winsLeaf lf.S (slot3 k) &&
      (lf.stop == .at 1781 && decide (k + 1 < 49) && leCond lf rest1 true && at1781 (k + 1) lf 202 rest1 && at1781
          (k + 1) lf 203 next1 &&
          ((σB { B := c1781 (k + 1) } lf.S).lookup 204).isNone ||
      lf.stop == .at 1790 && leCond lf rest1 false && ((σB { B := c1790 } lf.S).lookup 204).isNone))

end

end ProverAsm.Layout.X64.Build.S3
