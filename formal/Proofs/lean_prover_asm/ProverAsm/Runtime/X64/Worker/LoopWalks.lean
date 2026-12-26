module

public import ProverAsm.Runtime.X64.Worker.Atoms
public import ProverAsm.Runtime.X64.Worker.Frm
public meta import ProverAsm.Runtime.X64.Worker.Atoms
public meta import ProverAsm.Runtime.X64.Worker.Frm
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure12
public meta import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure12
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverAsm.Statement.Runtime.ThreadRun

/-!
# The wait loop of a pool worker: the walks' states

From its first wait on, a worker runs the loop of `worker_main` (233803 to 233967 of the pinned assembly, directives
`51` to `210`). Every access of a word that the dispatcher or another worker may touch is one instruction, and a CUT
stands before it. The code between two cuts touches only the worker's own memory:

- region `0` the frame, 128 bytes, and the return address; `1`, `2`, `3` `WORKER_ID`, `IN_TASK` and `CURRENT`;
- read only: `4` the pool's array (its address and length, at `576`); `5` the `Thread`'s bytes 16 to 40.

`var 0` is the worker's number `i`, `var 1` is `3 i`, `var 2` the array's address, `var 3` its length.
-/

namespace ProverAsm.Runtime.Worker.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- The registers that the loop keeps: the pool in R14, the two functions in RBX and RBP, a part of the frame in R15. -/
def kept : List (Reg64 × Sym) :=
  [(.r14, .ptr 4 (-576)), (.rbx, .label "syscall"), (.rbp, .label "__errno_location"), (.r15, .ptr 0 40)]

/-- The registers at each cut, besides: the array and `3 i` at the two swaps of `parked`, the `Thread` at its count and
its parker. -/
def cutRegs : Nat → List (Reg64 × Sym)
  | 75 => [(.rax, .var 2), (.rdx, .var 1)]
  | 83 => [(.r12, .ptr 5 0)]
  | 86 => [(.r12, .ptr 5 (-16))]
  | 89 => [(.r12, .ptr 5 (-16))]
  | 102 => [(.rcx, .var 2), (.rsi, .var 1)]
  | 154 => [(.r12, .ptr 5 (-16)), (.r13, .ptr 5 24)]
  | 160 => [(.r12, .ptr 5 (-16)), (.r13, .ptr 5 24)]
  | 174 => [(.r12, .ptr 5 (-16)), (.r13, .ptr 5 24)]
  | _ => []

/-- The words of the worker's own memory at each cut: in the frame its number, `CURRENT`'s address and `3 i`; `CURRENT`;
while it sleeps, that there is no time limit. -/
def cutWords (i : Nat) : List Write :=
  [⟨0, 16, 8, .var 0⟩, ⟨0, 24, 8, .ptr 3 0⟩, ⟨0, 64, 8, .var 1⟩, ⟨3, 0, 8, .ptr 5 0⟩] ++
    if i = 160 ∨ i = 174 then [⟨0, 32, 8, .lit 0⟩] else []

/-- The state at the cut `i`; the array's words are read-only. -/
def st (i : Nat) : SState :=
  cutS [136, 8, 1, 8, 16, 24] ((.rsp, .ptr 0 8) :: (kept ++ cutRegs i)) [] [] [4, 5]
    (cutWords i ++ [⟨4, 0, 8, .var 2⟩, ⟨4, 8, 8, .var 3⟩])

/-- The cuts of the loop, one before each access of a shared word. -/
def cuts : List Nat := [51, 63, 75, 76, 83, 86, 89, 102, 103, 154, 160, 191, 195, 201, 205, 207]

/-- Where the walks stop: at a cut, and at the first directive of code that is not reached: the call of `drop_slow`
(`92`), the loop's copy of `init_current` (`107` to `146`, the only way to the call of `LazyKey::lazy_init` at `181`),
the failures of the two bounds checks (`214`, `218`). -/
def stops : List Nat := cuts ++ [92, 107, 214, 218]

/-- A value that no memory and no register changes. -/
def isConst : Sym → Bool
  | .lit _ | .var _ | .label _ | .ptr _ _ => true
  | _ => false

/-- The leaf `S` of a walk with the words `ws` known meets the state of the cut `j`, RSP at the frame's offset `o`. -/
def edge (ws : List Write) (S : SState) (j : Nat) (o : Nat := 8) : Bool :=
  S.reg .rsp == some (.ptr 0 o) && ((kept ++ cutRegs j).all fun p ↦ S.reg p.1 == some p.2 && isConst p.2) &&
    (cutWords j).all fun w ↦ isConst w.v && ((List.range w.n).all (fun i ↦
      findWrite w.r (w.off + i) S.mem == some (w.v, i)) || (ws.contains w && misses S w.r w.off w.n))

end

end ProverAsm.Runtime.Worker.Loop
