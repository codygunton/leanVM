module

public import ProverAsm.Bus.X64.Balance.Cuts
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Contract.Bus.BalanceEntry

/-!
# `leaf::prove_balance`: what its cuts share

Every cut of `prove_balance` is an `At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c P g st (rtRel σ0.own)`: the
outer memory `Out` is the runtime's at the entry, the stack below the frame and what code that dispatches may write
(`DispatchMem`, which `BalancePost` allows) but the start's regions (`startRegions`); the heap part `Hp` the runtime's
memory at the entry and what was not data memory then (the blocks the function allocates); the runtime may unmap what
it owned at the entry. Each cut's facts `P` are its own.

The frame's pieces that the cuts after the prologue share: the regions `rsF` (the frame with the stack arguments, the
result, the five GOT slots), their labels `labsF` and read-only ones `roF`; the words `baseW` (the GOT slots', the
stack arguments', the return address and the six pushes), `entryW` and `laysW`; the dirty ranges `dirtyF`.

Ghosts: below 18 the fixed ones; 18 to 22 the GOT slots' bases; 23 to 30 the stack arguments; from 31 each cut's
own.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64

@[expose] public section

/-- The regions at the start: the frame with the stack arguments, the result, the GOT slots. -/
def startRegions [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) :=
  (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) :: (reg m0 .rdi, 120) :: gotSyms.map fun l => (gotAddr l, 8)

/-- The function's outer memory: the runtime's at the entry, the stack below the frame, and, but the start's
regions, what code that dispatches may write (`DispatchMem`) and the transcript's memory (the `ProverState`'s
regions at the eighth stack word), which `prove_products_with`, `send` and the sumchecks write. -/
def Out [Kraken.Labels] (σ0 : RtState) (S : Nat) (pool wp : BitVec 64) (T : Nat) (sc : Scratches)
    (a : BalanceArgs) (m0 : MachineData) (p : BitVec 64) : Prop :=
  σ0.own p ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - fsz) p ∨
    ((DispatchMem S σ0 pool wp T sc m0 p ∨ InRegions (a.ps.regions (BitVec.ofNat 64 (stackArg m0 8))) p) ∧
      ¬InRegions (startRegions m0) p)

/-- The heap part of the frame: the runtime's memory at the entry and what was not data memory then, where the
blocks the function allocates lie. -/
def Hp (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun _ a => σ0.own a ∨ Unm m0 a

/-- The regions after the prologue: the frame with the stack arguments, the result, the GOT slots. -/
def rsF : List (Nat × Nat) := c0.rs

/-- The GOT slots' label regions. -/
def labsF : List (Label × Nat) := c0.labels

/-- The read-only regions: the GOT slots. -/
def roF : List Nat := c0.ro

/-- The return address and the six pushes: RBP, R15, R14, R13, R12, RBX. -/
def pushW : List Write :=
  [⟨0, 2464, 8, .var 16⟩, ⟨0, 2456, 8, .var 7⟩, ⟨0, 2448, 8, .var 15⟩, ⟨0, 2440, 8, .var 14⟩,
    ⟨0, 2432, 8, .var 13⟩, ⟨0, 2424, 8, .var 12⟩, ⟨0, 2416, 8, .var 1⟩]

/-- The words every cut after the prologue keeps: the GOT slots', the stack arguments', `pushW`. -/
def baseW : List Write := gotWords 1 gotSyms ++ argW ++ pushW

/-- The bytes a cut after the prologue may have changed: the frame below the return address (the pushes
too: they were the caller's stack), the result. -/
def dirtyF : List (Nat × Nat × Nat) := [(0, 0, fsz), (1, 0, 120)]

/-- The bytes that a cut before 777 may have changed: the frame below the return address. The result is as at the entry. -/
def dirtyE : List (Nat × Nat × Nat) := [(0, 0, fsz)]

/-- The frame slot `o(%rsp)`'s word: offset `o + 8` of region 0. -/
def slotW (o : Nat) (v : Sym) : Write := ⟨0, o + 8, 8, v⟩

/-- Layout `l`'s words at `1296 + 32 l` (`push`, `pull`, `count`), written by `layout` (75, 79, 83): its offsets'
capacity, buffer, length, `μ`, the ghosts `42 + 4 l` to `45 + 4 l`. -/
def layW (l : Nat) : List Write :=
  (List.range 4).map fun j => slotW (1296 + 32 * l + 8 * j) (.var (42 + 4 * l + j))

/-- The words the entry's walk leaves: the push blocks' length (`56(%rsp)`, ghost 3) and address (`208`, ghost 4),
`2^59 - 1` (`64`), the count blocks' address (`16`, ghost 9), the result's (`1288`), each `+ 8` in the frame. -/
def entryW : List Write :=
  [⟨0, 64, 8, .var 3⟩, ⟨0, 216, 8, .var 4⟩, ⟨0, 72, 8, .lit 576460752303423487⟩, ⟨0, 24, 8, .var 9⟩,
    ⟨0, 1296, 8, .ptr 1 0⟩]

/-- The tuples' block's address at `600(%rsp)` (ghost 33). -/
def blkW : Write := slotW 600 (.var 33)

/-- The layouts' words after call `l`. -/
def laysW : Nat → List Write
  | 0 => layW 0
  | 1 => layW 0 ++ layW 1
  | _ => layW 0 ++ layW 1 ++ layW 2

/-- The entry's writes: the frame below the return address. -/
def limE : List (Nat × Nat × Nat) := [(0, 0, fsz)]

end

end ProverAsm.Bus.X64.Balance
