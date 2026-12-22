module

public import ProverAsm.Witness.X64.Tramp.Slice.Walks
public meta import ProverAsm.Witness.X64.Tramp.Slice.Walks

/-!
# The walks of the slice's loops

Besides the gather (`ProverAsm.Witness.X64.Tramp.Slice.GatherWalks`) and the transpose
(`ProverAsm.Witness.X64.Tramp.Slice.Walks`), `block`'s first loop in `run`'s trampoline runs:

- `wPre` (`98 → 119`): the rows' bytes zeroed, R14 the block's inputs (`+= [RSP + 104]`), RAX the
  state plus `192`, RCX `0`;
- `wLane` (`119 → 126`), the lane loop's head (`.LBB213_13`): RCX incremented, RDX the lane's first
  word plus `192`, RSI `0`, R8 the lane's first row, R9 `0`;
- `wWord` (`126 → 141`), the word loop's head (`.LBB213_14`): RDI the word's first row, R10 its
  lane, R11 `0`;
- `wScatter` (`484 → 126, 119, 507`): the 64 transposed words stored into the state, `8 w` from
  the lane's `64 z`-th word (region 1, `RDX − 192`), then the word loop's and the lane loop's
  counters, by R9 (ghost 50) and RCX (ghost 51).

The leaves' checks follow, here where the leaves are defined: the registers each keeps or sets
and its writes (`wPre_regs`, `wLane_regs`, `wWord_regs`, `wScatter_regs`, ...).
-/

namespace ProverAsm.Witness.X64.Tramp.Slice

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Witness.X64.Lanes (Tpl)

@[expose] public section

/-- The frame alone, from RSP, 32-aligned; YMM0's lanes the machine's (for `vpxor`). -/
def frameT : Tpl where
  sizes := [frameBytes]
  regs := [(.rsp, .ptr 0 0)]
  bounds := [alignFact 0 16, alignFact 0 32]
  vregs := [(.mm0, (List.range 8).map (.vreg .mm0 ·))]

/-- No region. -/
def noneT : Tpl where
  sizes := []

/-- The scatter's template: the frame, read only, and the lane's words of the state from
`RDX − 192` (4040 bytes); R9 and RCX the ghosts 50 and 51. -/
def scatterT : Tpl where
  sizes := [frameBytes, 4040]
  ro := [0]
  regs := [(.rsp, .ptr 0 0), (.rdx, .ptr 1 192), (.r9, .var 50), (.rcx, .var 51)]

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk wPre := run runT.code (jumpTable runT.code) [119] 98 frameT.S

sym_walk wLane := run runT.code (jumpTable runT.code) [126] 119 noneT.S

sym_walk wWord := run runT.code (jumpTable runT.code) [141] 126 noneT.S

sym_walk wScatter := run runT.code (jumpTable runT.code) [126, 119, 507] 484 scatterT.S

end

@[expose] public section

/-- The registers the lane loop's head keeps. -/
def laneKept : List Reg64 := [.rax, .rbx, .rbp, .rsp, .r13, .r14]

/-- The registers the word loop's head keeps. -/
def wordKept : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .rsp, .r8, .r9, .r13, .r14]

/-- The registers the prefix keeps. -/
def preKept : List Reg64 := [.rbx, .rbp, .r13]

/-- The registers the scatter keeps. -/
def scatterKept : List Reg64 := [.rbx, .rbp, .r13]

/-- The scatter's writes: the 64 words `64` bytes apart. -/
def scatterLim : List (Nat × Nat × Nat) := (List.range 64).map fun z ↦ (1, 64 * z, 64 * z + 8)

/-- The scatter's stores: word `64 z` of the lane's words is the frame's word `256 + 8 z`. -/
def ScatterOk (S : SState) : Bool :=
  (List.range 64).all fun z ↦ loadSym S.mem 1 (64 * z) 8 == .load 0 (256 + 8 * z) 8

/-- The 64 words of the state the scatter writes, from `a`. -/
def ScatterW (a p : BitVec 64) : Prop := ∃ z < 64, InRange (a + BitVec.ofNat 64 (64 * z)) 8 p

end

public theorem wLane_regs : wLane.S0.reg .rcx = some (.bin .add .W64 (.reg .rcx) (.lit 1)) ∧
    wLane.S0.reg .rdx = some (.reg .rax) ∧ wLane.S0.reg .rsi = some (.lit 0) ∧
    wLane.S0.reg .r8 = some (.reg .r14) ∧ wLane.S0.reg .r9 = some (.lit 0) ∧
    Transpose.Keeps wLane.S0 laneKept = true ∧ writesWithin wLane.S0 [] = true := by decide +kernel

public theorem wWord_regs : wWord.S0.reg .rdi = some (.reg .rsi) ∧ wWord.S0.reg .r10 = some (.reg .r8) ∧
    wWord.S0.reg .r11 = some (.lit 0) ∧ Transpose.Keeps wWord.S0 wordKept = true ∧
    writesWithin wWord.S0 [] = true := by decide +kernel

public theorem wPre_regs : wPre.S0.reg .rax = some (.bin .add .W64 (.reg .r13) (.lit 192)) ∧
    wPre.S0.reg .rcx = some (.lit 0) ∧ wPre.S0.reg .rsp = some (.ptr 0 0) ∧
    wPre.S0.reg .r14 = some (.bin .add .W64 (.load 0 104 8) (.reg .r14)) ∧
    Transpose.Keeps wPre.S0 preKept = true ∧ writesWithin wPre.S0 [(0, 256, 768)] = true := by decide +kernel

public theorem wScatter_regs (S : SState) (hS : S = wScatter.S0 ∨ S = wScatter.S1) :
    S.reg .rcx = some (.var 51) ∧ S.reg .r9 = some (.var 50) ∧ S.reg .rdx = some (.ptr 1 200) ∧
    S.reg .rsi = some (.bin .add .W64 (.lit 64) (.reg .rsi)) ∧ S.reg .rsp = some (.ptr 0 0) ∧
    S.reg .r8 = some (.bin .add .W64 (.lit 12800) (.reg .r8)) ∧ Transpose.Keeps S scatterKept = true ∧
    writesWithin S scatterLim = true ∧ ScatterOk S = true := by
  rcases hS with rfl | rfl <;> decide +kernel

public theorem wScatter_S0 : Transpose.Keeps wScatter.S0 [.rax, .r14] = true := by decide +kernel

public theorem wScatter_S1 : wScatter.S1.reg .rax = some (.bin .add .W64 (.lit 4096) (.reg .rax)) ∧
    wScatter.S1.reg .r14 = some (.bin .add .W64 (.lit 8) (.reg .r14)) := by decide +kernel

end ProverAsm.Witness.X64.Tramp.Slice
