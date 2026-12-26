module

public import ProverAsm.Runtime.X64.Worker.Frm
public import Bridge.ProverX64V3Clmul.Code.Runtime.ThreadStart
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.ThreadStart
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Runtime.X64.Worker.Frm
public meta import Bridge.ProverAsm.Statement.Runtime.ThreadRun

/-!
# `thread_start`: the walks' states

Regions, up to the `free` of the start block:

- `0` the frame, 80 bytes, and the return address; `1` the start block, 24 bytes: the `Thread` `t`, the closure, its
  vtable; `2` `CURRENT`; `3` `ID`;
- read only: `4` the `Thread`'s id, name and the name's length (`t + 16`, 24 bytes); `5` the closure's vtable;
  `6` to `10` the GOT slots `slots`.

The count of `t` and `DTORS` are in no region: the walks stop at the atomic accesses (`9`, `60` and `86`).
-/

namespace ProverAsm.Runtime.Worker.Start

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- The C library's functions that `thread_start` calls through a GOT slot. -/
def slots : List Label := ["pthread_setspecific", "pthread_self", "pthread_setname_np", "memcpy", "free"]

/-- A cell of the thread's block (`var 0`). -/
def cell (l : Label) : Sym := .bin .add .W64 (.var 0) (.label l)

/-- What is known at every cut before the `free`: the block's words, the vtable's, the slots'. -/
def known : List Write :=
  [⟨1, 0, 8, .ptr 4 (-16)⟩, ⟨1, 16, 8, .ptr 5 0⟩, ⟨5, 24, 8, .label startCallLabel⟩,
    ⟨6, 0, 8, .label "pthread_setspecific"⟩, ⟨7, 0, 8, .label "pthread_self"⟩,
    ⟨8, 0, 8, .label "pthread_setname_np"⟩, ⟨9, 0, 8, .label "memcpy"⟩, ⟨10, 0, 8, .label "free"⟩]

/-- A state before the `free`, with the registers `regs`. -/
def st (regs : List (Reg64 × Sym)) (kn : List Write := known) : SState :=
  cutS [88, 24, 8, 8, 24, 32, 8, 8, 8, 8, 8] regs
    [(gotLabel "pthread_setspecific", 6), (gotLabel "pthread_self", 7), (gotLabel "pthread_setname_np", 8),
      (gotLabel "memcpy", 9), (gotLabel "free", 10)]
    [(cell currentDtpoffLabel, 2, 0), (cell threadIdDtpoffLabel, 3, 0)] [4, 5, 6, 7, 8, 9, 10] kn
    [alignFactAt 0 24 16, alignFactAt 0 8 16]

/-- In the body: the block in RBX, this thread's thread-locals in R14, `t` in R15. -/
def body (o : Nat) (regs : List (Reg64 × Sym) := []) (kn : List Write := known) : SState :=
  st ([(.rsp, .ptr 0 o), (.rbp, .ptr 0 72), (.rbx, .ptr 1 0), (.r14, .var 0), (.r15, .ptr 4 (-16))] ++ regs) kn

def S0 : SState := st [(.rsp, .ptr 0 80), (.rdi, .ptr 1 0)]
def S10 : SState := st [(.rsp, .ptr 0 8), (.rbp, .ptr 0 72), (.rdi, .ptr 1 0), (.r15, .ptr 4 (-16))]
def S15 : SState :=
  st [(.rsp, .ptr 0 8), (.rbp, .ptr 0 72), (.rbx, .ptr 1 0), (.r15, .ptr 4 (-16)), (.rax, .var 0)]
    (known ++ [⟨2, 0, 8, .lit 0⟩, ⟨3, 0, 8, .lit 0⟩])
def S61 : SState := st [(.rsp, .ptr 0 8), (.rbp, .ptr 0 72), (.rbx, .ptr 1 0), (.r12, .ptr 5 0)]

/-- After the `free`: the frame, `CURRENT`, `ID`, the vtable. -/
def S67 : SState :=
  cutS [88, 8, 8, 32] [(.rsp, .ptr 0 8), (.r12, .ptr 3 0)] [] [] [3] [⟨3, 24, 8, .label startCallLabel⟩]

end

end ProverAsm.Runtime.Worker.Start
