module

public import ProverAsm.Layout.X64.Build.S3.Cuts

/-!
# S3's end, 1790 to 1856 (x86-64): the cuts

The rows' numbers, and the padding block's lanes when a block of `512` steps is past the inputs (`block_lanes_into`,
`1828`).

Ghosts: 205 the execution's `KECCAK` rows; 206 to 208 the padding `Vec` (capacity, `-1` with none; pointer; length);
211
the pointer in R13; 212 the rounded rows, 213 its blocks, 214 its log, 215 `64` less it.
-/

namespace ProverAsm.Layout.X64.Build.S3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.D2

@[expose] public section

/-- `⌈rows / 512⌉`. -/
def nBlk : Sym := .bin .shr .W64 (.bin .add .W64 (.var 29) (.lit 511)) (.lit 9)

/-- `block_lanes_into`. -/
def blockLanes : String := "_RNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witness16block_lanes_into"

/-- `1704(%rsp)`: the execution's rows. -/
def w3B : List Write := w3L ++ [⟨0, 1712, 8, .var 205⟩]

/-- **After `block_lanes_into`** (1829): its `Vec` at `2192(%rsp)`. -/
def c1829 : Cut2 :=
  cut3 1829 [(.rbx, .var 213), (.rbp, .var 212), (.r12, .var 29), (.r13, .var 214), (.r14, .var 215), (.r15, nBlk)]
    (w3B ++ [⟨0, 2200, 8, .var 206⟩, ⟨0, 2208, 8, .var 207⟩, ⟨0, 2216, 8, .var 208⟩])

/-- **D3's start** (1856). -/
def c1856 : Cut2 :=
  cut3 1856 [(.rax, .ptr 0 312), (.rbx, .var 213), (.rbp, .var 212), (.r12, .var 29), (.r13, .var 211), (.r15, nBlk)]
    (w3B ++
      [⟨0, 168, 8, .var 206⟩, ⟨0, 304, 8, .var 214⟩, ⟨0, 312, 8, .lit 12⟩, ⟨0, 856, 8, .var 209⟩, ⟨0, 864, 8, .var 208⟩,
          ⟨0, 2144, 8, .var 214⟩])

/-- The result's words, as ghosts. -/
def resBL : List (Nat × Nat × Nat) := [(0, 2200, 206), (0, 2208, 207), (0, 2216, 208)]

def tgtE : Nat → Option Tgt
  | 1829 => some { e := { B := c1829, call := some blockLanes, resM := resBL, clim := [(0, 2200, 2224)] } }
  | 1856 => some { e := { B := c1856 } }
  | _ => none

/-! ## The rows' numbers -/

/-- `max rows 512 - 1`. -/
def mR : Sym := .bin .sub .W64 (.ite (.not (.cmp .ult .W64 (.var 29) (.lit 513))) (.var 29) (.lit 512)) (.lit 1)

/-- Its leading zeros. -/
def clzR : Sym := .un .clz .W64 mR

/-- The rounded rows' log. -/
def logR : Sym := .bin .sub .W64 (.lit 64) clzR

/-- The rounded rows. -/
def rowsR : Sym := .bin .shl .W64 (.lit 1) logR

/-- Their blocks. -/
def blkR : Sym := .bin .shr .W64 rowsR (.lit 9)

/-- The states' length is the rounded rows'. -/
def eqR : SBool := .not (.cmp .eq .W64 (.bin .shl .W64 (.lit 50) (.var 93)) (.bin .shl .W64 (.lit 50)
    (.un .neg .W64 clzR)))

/-- The `Blocks` have the execution's rows. -/
def eqE : SBool := .not (.cmp .eq .W64 (.var 29) (.load 1 240 8))

/-- A block past the inputs. -/
def pastR : SBool := .not (.cmp .ult .W64 nBlk blkR)

/-- `x` is above `y` (`ja`). -/
def gtC (x y : Sym) : SBool := .and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))

/-- `1 << (x - c)`, the count in the low byte of `x`: the `64` slots a row of `x = 6` and the rounded rows. -/
def slotsS (x c : Sym) : Sym := .bin .shl .W64 (.lit 1) (.bin .merge .W8 x (.bin .sub .W8 x c))

/-- The panics' conditions at the leaves from 1790: the `Blocks` are not the execution's rows, the states' length is
not
the rounded rows', or the rows or the states are past the slots. -/
def panicP (c : List (SBool × Bool)) : Bool :=
  c.contains (eqE, true) || c.contains (eqR, true) || c.contains (gtC (.var 29) rowsR, true) ||
    c.contains (gtC (.bin .shl .W64 (.lit 50) (.var 93)) (slotsS (.lit 6) clzR), true)

/-- The panics' conditions at the leaves from 1829. -/
def panicQ (c : List (SBool × Bool)) : Bool :=
  c.contains (gtC (.var 29) (.var 212), true) ||
    c.contains (gtC (.bin .shl .W64 (.lit 50) (.var 93)) (slotsS (.bin .merge .W8 (.var 208) (.lit 6)) (.var 215)),
        true)

/-- The numbers' ghosts of an edge from 1790. -/
def nums (σ : List (Nat × Sym)) : Bool :=
  (σ.lookup 204).isNone && σ.lookup 205 == some (.load 1 240 8) && σ.lookup 212 == some rowsR && σ.lookup 213 == some
      blkR && σ.lookup 214 == some logR

/-- A leaf of the walk from 1790. -/
def chkP (lf : Leaf) : Bool :=
  oldTo 200 c1790 tgtE lf && (isStop lf && panicP lf.conds || lf.conds.contains (eqR, false) && lf.conds.contains
      (eqE, false) &&
    (lf.stop == .call blockLanes 1829 && lf.conds.contains (pastR, false) && nums
    (σB { B := c1829, call := some blockLanes, resM := resBL } lf.S) &&
        (σB { B := c1829, call := some blockLanes, resM := resBL } lf.S).lookup 215 == some clzR &&
        lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi == some (.ptr 0 2200) && lf.S.reg .rsi == some (.lit 12) &&
            lf.S.reg .rdx == some (.ptr 0 1352) &&
        wordS lf.S 0 1352 == .lit 0 && writesWithin lf.S limF ||
      lf.stop == .at 1856 && lf.conds.contains (pastR, true) && nums (σB { B := c1856 } lf.S) &&
        (σB { B := c1856 } lf.S).lookup 206 == some (.lit 18446744073709551615) && writesWithin lf.S limF))

/-- The pointer that D3 reads: the padding's, or `0` with none. -/
def ptrP : Sym := .ite (.not (.cmp .eq .W64 (.var 206) (.lit 18446744073709551615))) (.var 207) (.lit 0)

/-- A leaf of the walk from 1829. -/
def chkQ (lf : Leaf) : Bool :=
  let σ := σB { B := c1856 } lf.S
  oldTo 209 c1829 tgtE lf && (isStop lf && panicQ lf.conds || lf.stop == .at 1856 && σ.lookup 209 == some ptrP &&
      (σ.lookup 212).isNone &&
      (σ.lookup 213).isNone &&
    (σ.lookup 214).isNone && writesWithin lf.S limF && σ.lookup 211 == some (.var 207))

end

end ProverAsm.Layout.X64.Build.S3
