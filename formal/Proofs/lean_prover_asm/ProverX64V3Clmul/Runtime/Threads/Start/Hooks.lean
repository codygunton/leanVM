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
92 on the first use; its word at 19, 21), drops the old hooks (23, 27, 30), reads the hooks' vector (32 to 34) and
runs each hook (the loop at 49 and 55, after an `align` directive at 48: its box at `-16(%rbp)` and vtable at
`-8(%rbp)`, 56 and 57; the call through the vtable, 59; its size word, 60; `free`, 63), drops the vector (72) and
frees its buffer (76), and returns (85; the `#APP`/`#NO_APP` markers are no directives). The stops:
`panic_access_error` (96, a destroyed `SPAWN_HOOKS`) and `ud2` (97).

The walks run the code between the accesses off the frame and the calls; each of those accesses is stepped alone.
-/

namespace ProverAsm.Threads.Start.Hooks

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool

@[expose] public section

/-! ## The shim -/

/-- At the shim's entry: region 0 the 168 bytes below RSP and the return address, its base 16-byte aligned; region 1
the closure's 64 bytes at RDI, read only. -/
def shEntry : SState :=
  { init [176, 64] [(.rsp, .ptr 0 168), (.rdi, .ptr 1 0)] [] [alignFact 0 16] with roRegions := [1] }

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

/-- At the load of `SPAWN_HOOKS`'s state byte (`@DTPOFF+8(%rax)`): its 16 bytes, RAX plus the operand their base. -/
def hkState : SState :=
  init [16] [] [] [] [(.bin .add .W64 (.reg .rax) (.bin .add .W64 (.label hooksDtpoffLabel) (.lit 8)), 0, 8)]

/-- At an access of `SPAWN_HOOKS` through R14: its 16 bytes. -/
def hkTls : SState := init [16] [(.r14, .ptr 0 0)]

/-- At `lock decq (%rax)`: the old hooks' count alone. -/
def hkDec : SState := init [8] [(.rax, .ptr 0 0)]

/-- At the GOT load of `free`: its slot alone, read only, holding `free`'s address. -/
def hkGot : SState :=
  ({ init [8] [] [] [] [(.label "free@GOTPCREL", 0, 0)] with roRegions := [0] }).withKnownBytes 0 0 8 (.label "free")

/-- At a hook's box and vtable words (`-16(%rbp)`, `-8(%rbp)`): the 16 bytes, read only. -/
def hkElem : SState := { init [16] [(.rbp, .ptr 0 16)] with roRegions := [0] }

/-- At a hook's vtable's size word (`8(%r13)`): the vtable's first 32 bytes, read only. -/
def hkVt : SState := { init [32] [(.r13, .ptr 0 0)] with roRegions := [0] }

/-- The cuts: the accesses off the frame, the calls, the return and the stops. -/
def hkCuts : List Nat := [9, 13, 15, 19, 21, 23, 27, 30, 32, 33, 34, 46, 56, 57, 59, 60, 63, 72, 76, 85, 91, 92, 96, 97]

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
sym_walk hkDropped := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets hkCuts 24 hkFr
sym_walk hkDecd := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets hkCuts 28 hkFr
sym_walk hkSlow := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets hkCuts 31 hkFr
sym_walk hkVec := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets hkCuts 35 hkFr
sym_walk hkGo := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets hkCuts 47 hkFr
sym_walk hkCall := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets hkCuts 58 hkFr
sym_walk hkSize := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets hkCuts 61 hkFr
sym_walk hkFreed := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets hkCuts 64 hkFr
sym_walk hkDropVec := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets hkCuts 73 hkFr
sym_walk hkEnd := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets hkCuts 77 hkFr
sym_walk hkReg := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets hkCuts 93 hkFr

/-! The accesses at the cuts, each one instruction. -/

sym_walk data9 := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets [10] 9 (hkData .rdi)
sym_walk state15 := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets [16] 15 hkState
sym_walk tls19 := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets [20] 19 hkTls
sym_walk tls21 := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets [22] 21 hkTls
sym_walk dec27 := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets [28] 27 hkDec
sym_walk data32 := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets [33] 32 (hkData .rbx)
sym_walk data33 := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets [34] 33 (hkData .rbx)
sym_walk data34 := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets [35] 34 (hkData .rbx)
sym_walk got46 := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets [47] 46 hkGot
sym_walk elem56 := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets [57] 56 hkElem
sym_walk elem57 := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets [58] 57 hkElem
sym_walk vt60 := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets [61] 60 hkVt
sym_walk tls92 := run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets [93] 92 hkTls

end ProverAsm.Threads.Start.Hooks
