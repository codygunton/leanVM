module

public import ProverAsm.Layout.X64.Build.Back.Facts
public import ProverAsm.Layout.X64.Build.Back.Cuts
public import ProverAsm.Layout.X64.Build.Disp.Open
public import ProverAsm.Layout.X64.Build.Cuts

/-!
# The bytecode counters (S5 and D5), 2382 to 2581 (x86-64): the cuts

`parallel::fill` of the window `4` with `gpow[bytecode_count[i]]`: a chunk of `w` slots a task, `w` from two `div`s;
one
thread or one task runs inline (2678 to 2760), more go to the pool (2468 to 2581).

Ghosts: 274 the window's address, 275 its length, 276 the chunk `w`, 277 the task count, 278 and 279 a `div`'s
quotient
and remainder, 280 the inline
task, 281 to 287 its registers (R11, R15, the chunk's address, its bytes, the slot, the slot's offset,
`bytecode_count`'s length), 288 to 290 the places of the slot's count, of its power and of the slot.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.Disp

@[expose] public section

/-- **After the memory's fill** (`.LBB325_391`, 2382): R13 `g_powers`' `Vec`, R15 the windows. -/
def c2382 : Cut2 := toT (cutK 2382 [(.r12, .ptr rD 0), (.r13, .ptr 0 1272), (.r15, .ptr (rD + 3) 0)] 0)

/-- The closure's environment, up to the chunk's word. -/
def wEnv5 : List Write := [⟨0, 304, 8, .ptr 0 1272⟩, ⟨0, 312, 8, .ptr 1 56⟩, ⟨0, 2184, 8, .ptr 0 304⟩]

/-- **The chunk is chosen** (2421): R15 `w`. -/
def c2421 : Cut2 := toT (cutK 2421 [(.r12, .ptr rD 0), (.rbx, .var 275), (.r14, .var 274), (.r15, .var 276)] 0 wEnv5)

/-- The job's objects in the frame: the closure's environment, the view, the two pairs, the job's data word. -/
def wJ5 : List Write :=
  wEnv5 ++ [⟨0, 2192, 8, .var 276⟩, ⟨0, 856, 8, .ptr 0 2184⟩, ⟨0, 864, 8, .ptr 0 2192⟩, ⟨0, 1712, 8, .ptr 0 856⟩,
      ⟨0, 1352, 8, .var 274⟩,
    ⟨0, 1360, 8, .var 276⟩, ⟨0, 1368, 8, .var 275⟩]

/-- The view's and the environment's pair, the job's data word. -/
def wP5 : List Write := wJ5 ++ [⟨0, 248, 8, .ptr 0 1712⟩, ⟨0, 256, 8, .ptr 0 1352⟩, ⟨0, 824, 8, .ptr 0 248⟩]

/-- `n + w - 1`, as RBP holds it. -/
def sumS : Sym := .bin .sub .W64 (.bin .add .W64 (.var 275) (.var 276)) (.lit 1)

/-- **The tasks are counted** (`.LBB325_399`, 2447): RBX their number. -/
def c2447 : Cut2 := toT (cutK 2447 [(.r12, .ptr rD 0), (.rbx, .var 277), (.rbp, sumS), (.r15, .var 276)] 0 wJ5)

/-- **The publication's start** (2468). -/
def c2468 : Cut2 := toT (cutK 2468 [(.r12, .ptr rD 0), (.rbx, .var 277)] 1 wP5)

/-- **The end of the dispatch or of the inline path** (`.LBB325_426`, 2581), with the job's words. -/
def c2581J : Cut2 := cutK 2581 [(.rbp, .var Reg64.r12.idx), (.r12, .ptr rD 0)] 1 (ret := 2586)

/-- The inline loop's registers. -/
def regs5 : List (Reg64 × Sym) :=
  [(.r12, .ptr rD 0), (.rbp, .var Reg64.r12.idx), (.r9, .ptr 0 248), (.r11, .var 281), (.r13, .var 280),
      (.r15, .var 282), (.rbx, .var 277)]

/-- **The inline loop's head** (`.LBB325_443`, 2693) at task `t`. -/
def c2693 : Cut2 := toT (cutK 2693 regs5 1 wP5)

/-- The slot loop's registers. -/
def regsS5 : List (Reg64 × Sym) :=
  [(.r9, .ptr 0 248), (.r11, .var 281), (.r13, .var 280), (.r15, .var 282), (.rbx, .var 277), (.r12, .var 283),
      (.r8, .var 284), (.rdi, .var 285),
    (.r14, .var 286), (.r10, .var 287), (.rdx, .ptr 1 56), (.rax, .ptr 0 1272)]

/-- The places of a slot's count, of its power, of the slot. -/
def al5 : List (Sym × Nat × Int) :=
  [(.bin .add .W64 (.load 1 256 8) (.bin .mul .W64 (.var 285) (.lit 4)), 24, 0),
    (.bin .add .W64 (.var 22) (.bin .mul .W64 (.load 24 0 4) (.lit 8)), 25, 0), (.bin .add .W64 (.var 283) (.var 286),
    26, 0)]

/-- **The slot loop's head** (`.LBB325_449`, 2745) at a slot: its count's cell, its power's word, the slot itself are
regions 24 to 26. -/
def c2745 : Cut2 :=
  let C := cutK 2745 regsS5 1 wP5
  toT { C with
    rs := C.rs ++ [(288, 4), (289, 8), (290, 8)], ro := C.ro ++ [24, 25]
    aliases := C.aliases ++ al5 }

/-- **After the slot's write** (2756). -/
def c2756 : Cut2 := toT (cutK 2756 regsS5 1 wP5)

/-- **Before the slot loop** (2743), its first slot not opened. -/
def c2743 : Cut2 := toT (cutK 2743 (regsS5.filter (·.1 != .r14)) 1 wP5)

/-- D5's cuts' directives. -/
def cuts5 : List Nat := [2421, 2447, 2468, 2581, 2693, 2743, 2745, 2756] ++ stopSites

/-- D5's writes: the frame, `IN_TASK`, the slot. -/
def lim5 : List (Nat × Nat × Nat) := limF ++ [(26, 0, 8)]

/-- The edge leaves ghost `j`. -/
def sameG (σ : List (Nat × Sym)) (j : Nat) : Bool := σ.lookup j == none || σ.lookup j == some (.var j)

/-- D5's targets. -/
def tgt5 : Nat → Option Tgt
  | 2421 => some { e := { B := c2421 } }
  | 2447 => some { e := { B := c2447 } }
  | 2468 => some { e := { B := c2468 } }
  | 2581 => some { e := { B := c2581J } }
  | 2693 => some { e := { B := c2693 } }
  | 2743 => some { e := { B := c2743 } }
  | 2745 => some { e := { B := c2745 }, na := al5 }
  | 2756 => some { e := { B := c2756 } }
  | _ => none

end

end ProverAsm.Layout.X64.Build.Back
