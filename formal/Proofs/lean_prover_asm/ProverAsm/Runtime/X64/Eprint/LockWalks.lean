module

public import Bridge.ProverAsm.Statement.Runtime
public meta import Bridge.ProverAsm.Statement.Runtime.Setup
public import Bridge.ProverX64V3Clmul.Code.Runtime.LockContended
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.LockContended
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Mutex::lock_contended`: the walks

Regions: `0` the frame, 80 bytes below the entry's RSP and the return address; `1` the lock's word, 4 bytes; read only, `2` and `3` the GOT
slots of `syscall` and `__errno_location`, and `4` the thread's `errno`.

- `e0`: from the entry with the word `0`: the lock taken, and the return;
- `e1`: with the word `1`: the hundred rounds of the spin, and the wait;
- `e2`: with the word `2`: the wait;
- `w66`, `w68`, `w69`: from the return of `syscall` to the next wait.
-/

namespace ProverAsm.Runtime.Eprint.Lock

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime.LockContended

set_option Elab.async false

@[expose] public section

/-- A cut's state, `n` regions for `errno`. -/
def cut (n : Nat) (regs : List (Reg64 × Sym)) (kn : List Write) : SState :=
  { init ([88, 4, 8, 8] ++ List.replicate n 4) regs [(gotLabel "syscall", 2), (gotLabel "__errno_location", 3)] with
    known := [⟨2, 0, 8, .label "syscall"⟩, ⟨3, 0, 8, .label "__errno_location"⟩] ++ kn, roRegions := List.range' 2 (2 + n) }

/-- The registers at a wait. -/
def body : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .ptr 0 72), (.rbx, .ptr 1 0), (.r15, .label "syscall"), (.r12, .label "__errno_location")]

/-- The lock's word is `2`, and the time limit is none. -/
def waitK : List Write := [⟨1, 0, 4, .lit 2⟩, ⟨0, 16, 8, .lit 0⟩]

sym_walk e0 := run code jumpTargets [] 0 (cut 0 [(.rsp, .ptr 0 80), (.rdi, .ptr 1 0)] [⟨1, 0, 4, .lit 0⟩])
sym_walk e1 := run code jumpTargets [] 0 (cut 0 [(.rsp, .ptr 0 80), (.rdi, .ptr 1 0)] [⟨1, 0, 4, .lit 1⟩])
sym_walk e2 := run code jumpTargets [] 0 (cut 0 [(.rsp, .ptr 0 80), (.rdi, .ptr 1 0)] [⟨1, 0, 4, .lit 2⟩])
sym_walk w66 := run code jumpTargets [68] 66 (cut 0 body waitK)
sym_walk w68 := run code jumpTargets [] 68 (cut 0 body waitK)
sym_walk w69 := run code jumpTargets [] 69 (cut 1 (body ++ [(.rax, .ptr 4 0)]) waitK)

end

end ProverAsm.Runtime.Eprint.Lock
