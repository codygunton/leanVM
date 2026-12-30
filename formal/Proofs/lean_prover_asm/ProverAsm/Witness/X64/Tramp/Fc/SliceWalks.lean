module

public import ProverAsm.Witness.X64.Tramp.Fc.Interfaces
public import ProverAsm.Witness.X64.Transpose.Stage
public import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Witness.X64.Tramp.Fc.Interfaces
public meta import ProverAsm.Witness.X64.Transpose.Stage
public meta import Elf.X64.Sym.WalkCmd

/-!
# The walks of `from_committed`'s slice

`from_committed`'s slice (directives `150 → 653` of `fcCode`) gathers, for each lane and word, the
64 committed instances' lane (rows `200` bytes apart) into the frame's words from `864`, transposes
them by the swap loops for `j = 8, 4, 2, 1` and the `vpshufb` fix (`transpose64`), and scatters the
64 transposed words from `352` into the state. The walks:

- `swP` (`150 → 174`): the frame's bytes `[352, 864)` zeroed, RBX the state (frame word `40`), R10
  the start's RBX plus one, RAX the state plus `192`, RCX `0`, R11 the frame plus `1120`;
- `swL` (`174 → 181`), the lane loop's head: RCX incremented, RDX the inputs plus `8·RCX`, RSI RAX,
  R8 `0`;
- `swG` (`181 → 394`, in `SliceWalkG`), `sw8` to `sw1` (the swap loops' heads `394`, `405`, `435`,
  `466`, `495`, in `SliceWalk8` to `SliceWalk1`), `swF` (`495 → 635`, the fix, in `SliceWalkF`);
  each in a module of its own, to bound the memory of its kernel checks;
- `swS` (`635 → 181, 174, 653`): the 64 words from `352` stored `64` bytes apart from `RSI − 192`,
  then the word loop's and the lane loop's counters.

Each transpose stage's sources are closed forms checked by the kernel (`SrcIs`): `swapSrc` for the
swap loops, `fixSrc` for the fix, `gatherSrcF` for the gather; `chain_ok` checks that they compose
to the transpose.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Lanes ProverAsm.Witness.X64.Transpose
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0

@[expose] public section

/-- **The slice's transpose's setting.** -/
def fcT : Setting where
  code := fcCode
  frameSize := fcFrameBytes
  tables := fcTables

/-- The swap loops' frame pointers. -/
def swRegs : List (Reg64 × Sym) := [(.r15, .ptr 0 992), (.r12, .ptr 0 928), (.r13, .ptr 0 896)]

/-- The rows' size: 64 rows 200 bytes apart. -/
def sRowsSize : Nat := 12608

/-- The rows' region: after the frame and the five constants. -/
def sRowsRegion : Nat := 6

/-- The rows' address: RDX (ghost 18) plus `12800` times R8 (ghost 19). -/
def sRowsAddr : Sym := .bin .add .W64 (.var 18) (.bin .mul .W64 (.var 19) (.lit 12800))

/-- YMM4's lanes: the `j = 8` mask. -/
def sMask8 : List Sym := [.lit 71777214294589695, .lit 71777214294589695, .lit 71777214294589695,
  .lit 71777214294589695]

/-- The stages' frame pointers: the swap loops' and R11 at `1120`. -/
def stRegs : List (Reg64 × Sym) := swRegs ++ [(.r11, .ptr 0 1120)]

/-- The `j = 8` swap loop's start: R9 at frame offset `1120`, RDI `0`. -/
def j8Regs : List (Reg64 × Sym) := stRegs ++ [(.r9, .ptr 0 1120), (.rdi, .lit 0)]

/-- The `j = 8` swap loop's start: YMM4 the mask. -/
def j8Vregs : List (RegMm × List Sym) := [(.mm4, sMask8)]

/-- The gather's registers: the stages' frame pointers, RDX ghost 18 and R8 ghost 19. -/
def sgRegs : List (Reg64 × Sym) := stRegs ++ [(.rdx, .var 18), (.r8, .var 19)]

/-- The gather's template: the stages' frame and constants, and region 6 the 64 rows, read only, at
`RDX + 12800·R8`. -/
def sgS : SState := (fcT.tpl sgRegs [] [sRowsSize] [(sRowsAddr, sRowsRegion, 0)]).S

/-- The scatter's template: region 0 the frame, read only, region 1 the lane's words of the state
from `RSI − 192` (4040 bytes); RDI `0`. -/
def scT : Tpl where
  sizes := [fcFrameBytes, 4040]
  ro := [0]
  regs := [(.rsp, .ptr 0 0), (.rsi, .ptr 1 192), (.rdi, .lit 0)]

/-- The gather's source of bit `c` of frame word `z` from `864`: bit `c` of row `16 (z % 4) + z / 4`. -/
def gatherSrcF (z c : Nat) : Nat × Nat := (16 * (z % 4) + z / 4, c)

/-- A swap loop's source for the distance `dz` in words and `dc` in bits: bit `c` of word `z`
swapped with bit `c ^^^ dc` of word `z ^^^ dz` when their selecting bits differ. -/
def swapSrc (dz dc z c : Nat) : Nat × Nat :=
  if z / dz % 2 = c / dc % 2 then (z, c) else (z ^^^ dz, c ^^^ dc)

/-- The fix's source of bit `c` of frame word `z` from `352`: a word from `864` and a bit. -/
def fixSrc (z c : Nat) : Nat × Nat := (4 * (z % 16) + c / 16, 16 * (z / 16) + c % 16)

/-- **A word's sources are `g`**: bit `c` of the form `B` is bit `(g c).2` of the frame word
`(g c).1` from `lo` at the start. -/
def WordSrc (B : Bits) (lo : Nat) (g : Nat → Nat × Nat) : Bool :=
  (List.range 64).all fun c ↦
    B.at c == [(.load 0 (lo + 8 * (g c).1) 8, (g c).2)] && decide ((g c).1 < 64) &&
      decide ((g c).2 < 64)

/-- **A stage's sources are `f`** for the frame words `z ∈ zs` from `base`: bit `c` of word `z` in
the leaf `S` is bit `(f z c).2` of the frame word `(f z c).1` from `lo` at the start. Each word's
form is computed once; the kernel checks a stage in chunks of 8 words (`chunk8`), one theorem each,
to bound its memory. -/
def SrcIs (S : SState) (base lo : Nat) (f : Nat → Nat → Nat × Nat) (zs : List Nat) : Bool :=
  zs.all fun z ↦ WordSrc (bitsOf (loadSym S.mem 0 (base + 8 * z) 8)) lo (f z)

/-- The words `8 i` to `8 i + 7`. -/
def chunk8 (i : Nat) : List Nat := List.range' (8 * i) 8

/-- **A gathered word's sources**: bit `c` of the form `B` of the frame word `z` from `864` is bit
`c` of row `(gatherSrcF z c).1`. -/
def GWordSrc (B : Bits) (z : Nat) : Bool :=
  (List.range 64).all fun c ↦ B.at c == [(.load sRowsRegion (200 * (gatherSrcF z c).1) 8, c)]

/-- **The gather's sources**: `GWordSrc` for the frame words `z ∈ zs` from `864` in the leaf
`S`. -/
def GSrcIs (S : SState) (zs : List Nat) : Bool :=
  zs.all fun z ↦ GWordSrc (bitsOf (loadSym S.mem 0 (864 + 8 * z) 8)) z

/-- The composed sources of the fix and the swap loops: bit `c` of word `z` from `352` at the end
is bit `(chainF z c).2` of word `(chainF z c).1` from `864` at the gather's end. -/
def chainF (z c : Nat) : Nat × Nat :=
  let p := fixSrc z c
  let p := swapSrc 4 1 p.1 p.2
  let p := swapSrc 8 2 p.1 p.2
  let p := swapSrc 16 4 p.1 p.2
  swapSrc 32 8 p.1 p.2

/-- The composed sources are the transpose: bit `c` of word `z` is bit `z` of row `c`. -/
def ChainOk : Bool :=
  (List.range 64).all fun z ↦ (List.range 64).all fun c ↦
    decide ((chainF z c).1 < 64) && decide ((chainF z c).2 < 64) &&
      gatherSrcF (chainF z c).1 (chainF z c).2 == (c, z)

/-- The frame's bytes the gather and the fix write: from `96` to `160` and from `192`. -/
def sLim : List (Nat × Nat × Nat) := [(0, 96, 160), (0, 192, 1376)]

/-- The scatter's writes: the 64 words `64` bytes apart. -/
def sScatterLim : List (Nat × Nat × Nat) := (List.range 64).map fun z ↦ (1, 64 * z, 64 * z + 8)

/-- The scatter's stores: word `64 z` of the lane's bytes is the frame's word `352 + 8 z`. -/
def sScatterOk (S : SState) : Bool :=
  (List.range 64).all fun z ↦ loadSym S.mem 1 (64 * z) 8 == .load 0 (352 + 8 * z) 8

/-- The registers the scatter keeps. -/
def scKeep : List Reg64 := [.rbx, .rcx, .rdx, .rbp, .r8, .r10, .r11, .r12, .r13, .r15]

/-- The registers the stages keep. -/
def sKeep : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r10, .r14]

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk swP := run fcCode (jumpTable fcCode) [174] 150 (stageS fcT swRegs)

sym_walk swL := run fcCode (jumpTable fcCode) [181] 174 (stageS fcT stRegs)

sym_walk swS := run fcCode (jumpTable fcCode) [181, 174, 653] 635 scT.S

/-- Eight facts as one, for `i < 8`. -/
theorem chunks_of {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5)
    (h6 : P 6) (h7 : P 7) : ∀ i < 8, P i
  | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3 | 4, _ => h4 | 5, _ => h5 | 6, _ => h6
  | 7, _ => h7

/-- A word below `64` is in its chunk. -/
theorem mem_chunk8 {z : Nat} : z ∈ chunk8 (z / 8) := by
  simp only [chunk8, List.mem_range'_1]
  omega

/-! ## The walks' leaves, by the kernel -/

theorem chain_ok : ChainOk = true := by decide +kernel

theorem swP_regs : swP.S0.reg .rax = some (.bin .add .W64 (.load 0 40 8) (.lit 192)) ∧
    swP.S0.reg .rbx = some (.load 0 40 8) ∧ swP.S0.reg .rcx = some (.lit 0) ∧
    swP.S0.reg .r10 = some (.bin .add .W64 (.reg .rbx) (.lit 1)) ∧
    NextOk fcT swP.S0 stRegs [] 352 864 = true ∧ Keeps swP.S0 [.rbp] = true := by decide +kernel

theorem swL_regs : swL.S0.reg .rcx = some (.bin .add .W64 (.reg .rcx) (.lit 1)) ∧
    swL.S0.reg .rdx = some (.bin .add .W64 (.load 0 32 8) (.bin .mul .W64 (.reg .rcx) (.lit 8))) ∧
    swL.S0.reg .rsi = some (.reg .rax) ∧ swL.S0.reg .r8 = some (.lit 0) ∧
    NextOk fcT swL.S0 stRegs [] 0 0 = true ∧ Keeps swL.S0 [.rax, .rbx, .rbp, .r10] = true := by
  decide +kernel

theorem swS_regs (S : SState) (hS : S = swS.S0 ∨ S = swS.S1) :
    S.reg .rsi = some (.ptr 1 200) ∧ S.reg .rsp = some (.ptr 0 0) ∧ Keeps S scKeep = true ∧
    writesWithin S sScatterLim = true ∧ sScatterOk S = true := by
  rcases hS with rfl | rfl <;> decide +kernel

theorem swS_S0 : Keeps swS.S0 [.rax] = true := by decide +kernel

theorem swS_S1 : swS.S1.reg .rax = some (.bin .add .W64 (.lit 4096) (.reg .rax)) := by decide +kernel

end

end ProverAsm.Witness.X64.Tramp.Fc
