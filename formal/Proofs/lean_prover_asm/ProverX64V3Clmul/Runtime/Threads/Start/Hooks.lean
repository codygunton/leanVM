module

public import ProverAsm.Heavy
public import Elf.X64.Sym
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Shim
public meta import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Shim
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure0
public meta import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure0

/-!
# The walks of the worker's closure's `call_once` shim and of its spawn hooks (threads, a thread's start)

`thread_start` calls the worker's closure through its vtable's `call_once` slot (`callq *24(%r12)`, its directive
68): the shim `Closure0Closure1Shim.code` (asm line 240702). Directive 0 is its label, 1-7 the prologue (six pushes,
`subq $120, %rsp`): the frame is 168 bytes below the return address, its base 16-byte aligned (at the entry RSP is 8
modulo 16). It copies the closure's 56 bytes at RDI into the frame (9 to 21), runs the spawn hooks
(`Closure0Closure1Closure0`, 23) and then the pool's loop (`Closure0Closure1Closure12`, 26), which does not return
(`ud2`, 27). The code after 27 is reached only by unwinding.

The spawn hooks (`Closure0Closure1Closure0.code`, frame 104 bytes below the return address): it reads the closure's
hooks (`24(%rdi)`, 9), sets the thread-local `SPAWN_HOOKS` (its state byte at `@DTPOFF+8`, 15, registered at 91 and
92 on the first use; its word at 19, 21), drops the old hooks (23: `SpawnHooks::drop` takes them, so the word it
leaves at `8(%rsp)` is `0`, and the count's `lock decq` at 27 and `drop_slow` at 30 are not reached), reads the vector
of hooks to run (its capacity, buffer and length at `0`, `8` and `16` of the closure's data, 32 to 34), drops it (72)
and returns (85; the `#APP`/`#NO_APP` markers are no directives). The stops: `panic_access_error` (96, a destroyed
`SPAWN_HOOKS`) and `ud2` (97).

**The vector is empty.** The program installs no spawn hook: the pinned file has no `add_spawn_hook`, and the
dispatcher's `SPAWN_HOOKS` is `0` at the pool's setup (`StdUsable`), so the setup's `run_spawn_hooks` collects no hook
and hands each worker `Vec::new()`: capacity `0`, length `0`. The loads of the capacity (32) and the length (34) read
those zeroes (`hkVecData`), so the loop that runs each hook (49 to 64: its box and vtable at 56 and 57, the call
through the vtable at 59, its size word at 60, `free` at 63) and the buffer's `free` (76) are not reached: from 35 the
code goes straight to the vector's drop (`hkVec0`), and from 73 to the return (`hkEnd0`). That the closure's data
holds the zeroes is the start's premise, given at the spawn.

The walks run the code between the accesses off the frame and the calls; each of those accesses is stepped alone.
-/

namespace ProverAsm.Threads.Start.Hooks

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool

@[expose] public section

/-! ## The shim -/

/-- At the shim's entry: region 0 the 168 bytes below RSP and the return address, its base 16-byte aligned; region 1
the closure's 56 bytes at RDI, read only. -/
def shEntry : SState :=
  { init [176, 56] [(.rsp, .ptr 0 168), (.rdi, .ptr 1 0)] [] [alignFact 0 16] with roRegions := [1] }

/-- After the hooks: the frame alone, RSP at its base. -/
def shFr : SState := init [176] [(.rsp, .ptr 0 0)] [] [alignFact 0 16]

/-- The shim's cuts: the two calls and the `ud2`. -/
def shCuts : List Nat := [23, 26, 27]

/-! ## The spawn hooks -/

/-- At the entry: region 0 the 104 bytes below RSP and the return address. -/
def hkEntry : SState := init [112] [(.rsp, .ptr 0 104)]

/-- After the prologue: the frame alone, RSP at its base. -/
def hkFr : SState := init [112] [(.rsp, .ptr 0 0)]

/-- At a read of the closure's words through `r`: its first 32 bytes, read only. -/
def hkData (r : Reg64) : SState := { init [32] [(r, .ptr 0 0)] with roRegions := [0] }

/-- `SPAWN_HOOKS`'s `@DTPOFF` operand. -/
def hooksDtpoffLabel : Label :=
  "_RNvNCNKNvNtNtCs8ZKwes1zzDd_3std6thread9spawnhook11SPAWN_HOOKS0023___RUST_STD_INTERNAL_VAL@DTPOFF"

/-- At the load of `SPAWN_HOOKS`'s state byte (`@DTPOFF+8(%rax)`): the 9 bytes the start touches (the word and the
state byte, `startTlsWords`), RAX plus the operand their base. -/
def hkState : SState :=
  init [9] [] [] [] [(.bin .add .W64 (.reg .rax) (.bin .add .W64 (.label hooksDtpoffLabel) (.lit 8)), 0, 8)]

/-- At an access of `SPAWN_HOOKS` through R14: the 9 bytes the start touches. -/
def hkTls : SState := init [9] [(.r14, .ptr 0 0)]

/-- At the loads of the vector's words through RBX: the closure's first 32 bytes, read only, its capacity (at `0`) and
its length (at `16`) `0`. -/
def hkVecData : SState := ((hkData .rbx).withKnownBytes 0 0 8 (.lit 0)).withKnownBytes 0 16 8 (.lit 0)

/-- After the old hooks' drop (24): the word that `SpawnHooks::drop` took, at `8(%rsp)`, `0`. -/
def hkTaken : SState := hkFr.withKnownBytes 0 8 8 (.lit 0)

/-- The cuts: the accesses off the frame, the calls, the return and the stops. The loop over the hooks and the
buffer's `free` are not reached (`hkVec0`, `hkEnd0`), nor the old hooks' count (`hkDropped`). -/
def hkCuts : List Nat := [9, 13, 15, 19, 21, 23, 32, 33, 34, 72, 85, 91, 92, 96, 97]

/-- After the vector's words are loaded (35): its capacity (R12) and length (RAX) `0`. -/
def hkEmpty : SState := init [112] [(.rsp, .ptr 0 0), (.rax, .lit 0), (.r12, .lit 0)]

/-- After the vector's drop (73): its capacity (R12) `0`. -/
def hkNoCap : SState := init [112] [(.rsp, .ptr 0 0), (.r12, .lit 0)]

end

set_option Elab.async false

sym_walk shHead := run Closure0Closure1Shim.code Closure0Closure1Shim.jumpTargets shCuts 0 shEntry
sym_walk shLoop := run Closure0Closure1Shim.code Closure0Closure1Shim.jumpTargets shCuts 24 shFr

sym_walk hkHead := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets hkCuts 0 hkEntry
sym_walk hkRead := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets hkCuts 10 hkFr
sym_walk hkGetAddr := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets hkCuts 14 hkFr
sym_walk hkState16 := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets hkCuts 16 hkFr
sym_walk hkTake := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets hkCuts 20 hkFr
sym_walk hkSet := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets hkCuts 22 hkFr
sym_walk hkDropped := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets hkCuts 24 hkTaken
sym_walk hkReg := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets hkCuts 93 hkFr
sym_walk hkVec0 := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets hkCuts 35 hkEmpty
sym_walk hkEnd0 := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets hkCuts 73 hkNoCap
sym_walk hkRet85 := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets [] 85 hkEntry

/-! The accesses at the cuts, each one instruction. -/

sym_walk data9 := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets [10] 9 (hkData .rdi)
sym_walk state15 := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets [16] 15 hkState
sym_walk tls19 := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets [20] 19 hkTls
sym_walk tls21 := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets [22] 21 hkTls
sym_walk data32 := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets [33] 32 hkVecData
sym_walk data33 := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets [34] 33 hkVecData
sym_walk data34 := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets [35] 34 hkVecData
sym_walk tls92 := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets [93] 92 hkTls

public section

/-- The capacity's load leaves R12 `0`, as `hkEmpty` and `hkNoCap` have it. -/
theorem data32_r12 : data32.S0.reg .r12 = some (.lit 0) := by decide +kernel

/-- The length's load leaves RAX `0`, as `hkEmpty` has it. -/
theorem data34_rax : data34.S0.reg .rax = some (.lit 0) := by decide +kernel

end

end ProverAsm.Threads.Start.Hooks
