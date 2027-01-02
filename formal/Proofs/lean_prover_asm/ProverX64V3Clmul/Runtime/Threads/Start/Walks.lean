module

public import ProverAsm.Heavy
public import Elf.X64.Sym
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure12
public meta import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure12
public import Bridge.ProverAsm.Statement.Runtime
public meta import Bridge.ProverAsm.Statement.Runtime
public import ProverX64V3Clmul.Runtime.Threads.Start.Places

/-!
# The walks of a worker's loop head, from its entry to the first generation load (threads, a thread's start)

The worker's loop (`Closure0Closure1Closure12.code`, asm lines 233734-234067) starts with its head: directive 0 is the
function's label, 1-7 the pushes and `subq $72, %rsp`, so its frame is 128 bytes, the return address at 120. The head
stores `WORKER_ID` and `IN_TASK` (12, 13), reads the workers' array (14, 21), takes a reference to the current
`Thread` (24, 27), checks its record's `Once` word (31), drops the reference (39, 41), loads the GOT slots of
`syscall` and `__errno_location` (48, 49) and reaches the first generation load (51).

The walks run the code between the accesses that are not the worker's frame or the pool's words: the call of
`__tls_get_addr` (11), the thread-local stores and load (12, 13, 24), the `lock` steps (27, 39), the `Once` word (31),
the call of `drop_slow` (41), the GOT loads (48, 49), the end (51) and the cold paths (240 `init_current`, 247
`OnceLock::initialize`, 252 the bounds panic, 282 the refcount overflow). The pool's words (region 1, read only) are
read only in `sArr`. So no step of a walk reads or writes any byte but the worker's frame and the pool's two words of
the workers' array.

The leaves:
- `sHead`: from the entry to the call of `__tls_get_addr` (11);
- `sArr`: after the stores, the array's bounds check and the record's address, to `CURRENT`'s load (24) or the panic;
- `sCur`: after it, to the `lock incq` (27) or `init_current` (240);
- `sInc`: after it, to the `Once` word (31) or the overflow (282);
- `sOnce`: after it, to `OnceLock::initialize` (247), the `lock decq` (39) or the GOT load (48);
- `sDec`: after the `lock decq`, to `drop_slow` (41) or the GOT load (48);
- `sDrop`: after `drop_slow` returns, to the GOT load (48);
- `sGot`: after the GOT loads, to the generation load (51).

Each access at a cut is stepped alone, its bytes the only region:
- `tls12`, `tls13`, `tls24`: the thread-local `WORKER_ID` store, `IN_TASK` store and `CURRENT` load, at RAX (the
  thread's block, `__tls_get_addr`'s result) plus the variable's `@DTPOFF` (an alias of the region's base);
- `inc27`: `lock incq` of the current `Thread`'s strong count (RAX 16 past it); `dec39`: `lock decq` of it (RDI);
- `once31`: the load of the record's `Once` word (R13 8 below it), read only;
- `got48`, `got49`: the GOT slots of `syscall` and `__errno_location` (read only, each holding its function).

The cold paths: `cInit` (240) to the call of `init_current`, `cInitRet` after it to the `Once` word's load, `once244`
that load, `cInitOnce` after it to `OnceLock::initialize`'s call or back to 34; `cOnceRet` after that call, back to
34; `cBack` from 34 (`.LBB576_4`) on, to the `lock decq` (39) or the GOT load (48); `cBounds` (252) to the call of
`panic_bounds_check`. 282 is `ud2` (the refcount overflow), a stop.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool

@[expose] public section

/-- At the entry: region 0 the 120 bytes below RSP and the return address. -/
def hEntry : SState := init [128] [(.rsp, .ptr 0 120)]

/-- After the pushes: the frame alone, RSP at its base. -/
def hFrame : SState := init [128] [(.rsp, .ptr 0 0)]

/-- The frame, and the pool's words up to the workers' array (region 1, read only), R14 at the pool. -/
def hPool : SState := { init [128, 592] [(.rsp, .ptr 0 0), (.r14, .ptr 1 0)] with roRegions := [1] }

/-- The loop's directives off the start's path (`HeadPath`'s complement, the code's 286 directives): the loop after the
first generation load (51 to 239) and after the overflow's `ud2` (283 to 285). Every walk of the start cuts at them, so
each step of a walk is on the path; no walk reaches them. -/
def hOff : List Nat := List.range' 51 189 ++ [283, 284, 285]

/-- The cuts. -/
def hCuts : List Nat := [11, 12, 13, 24, 27, 31, 39, 41, 48, 49, 51, 240, 247, 252, 282] ++ hOff

/-- **A place of the loop head on a worker's start**: a directive `j` of `HeadPath`, placed. -/
abbrev HeadPc [Host] (pc : Int64) : Prop :=
  ∃ k j, Placed Closure0Closure1Closure12.code k ∧ HeadPath j ∧ pc = Host.addrOf (k + j)

/-- At a thread-local access: the `n` bytes at RAX plus the `@DTPOFF` operand `l` alone. -/
def hTls (l : Label) (n : Nat) : SState := init [n] [] [] [] [(.bin .add .W64 (.reg .rax) (.label l), 0, 0)]

/-- At `lock incq -16(%rax)`: the strong count alone, RAX 16 past it. -/
def hInc : SState := init [8] [(.rax, .ptr 0 16)]

/-- At `lock decq (%rdi)`: the strong count alone. -/
def hDec : SState := init [8] [(.rdi, .ptr 0 0)]

/-- At `movl 8(%r13), %eax`: the record's `Once` word alone, R13 8 below it. -/
def hOnceW : SState := init [4] [(.r13, .ptr 0 (-8))]

/-- At the GOT load of `l`: its slot alone, read only, holding `l`'s address. -/
def hGot (l : Label) : SState :=
  ({ init [8] [] [] [] [(.label (l ++ "@GOTPCREL"), 0, 0)] with roRegions := [0] }).withKnownBytes 0 0 8 (.label l)

/-- The cold paths' cuts: the calls of `init_current`, `OnceLock::initialize` and `panic_bounds_check`, the `Once`
word's load, the way back (34, `.LBB576_4`), and the directives off the path (`hOff`). -/
def cCuts : List Nat := [34, 242, 244, 250, 255] ++ hOff

end

public section

set_option maxRecDepth 100000 in
theorem loop_len : Closure0Closure1Closure12.code.length = 286 := by decide

/-- **A directive that is no cut of a list holding `hOff` is on the start's path** (`HeadPath`). -/
theorem headPath_of {cuts : List Nat} (hc : ∀ j ∈ hOff, j ∈ cuts) {j : Nat} (hj : j ∉ cuts)
    (hl : j < Closure0Closure1Closure12.code.length) : HeadPath j := by
  rw [loop_len] at hl
  refine Classical.byContradiction fun h ↦ hj (hc j ?_)
  simp only [HeadPath, not_or, not_and, Nat.not_le] at h
  simp only [hOff, List.mem_append, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- A directive that is no cut of `hCuts` or of `j :: hOff` is on the start's path. -/
theorem headPath_cons {i j : Nat} (hj : j ∉ i :: hOff) (hl : j < Closure0Closure1Closure12.code.length) :
    HeadPath j :=
  headPath_of (fun _ h ↦ List.mem_cons_of_mem _ h) hj hl

/-- The loop head's places of a walk whose cuts are `i :: hOff` (the single accesses). -/
theorem headPc_cons [Host] {k i : Nat} (hp : Placed Closure0Closure1Closure12.code k) :
    ∀ j, j ∉ i :: hOff → j < Closure0Closure1Closure12.code.length → HeadPc (Host.addrOf (k + j)) :=
  fun j hj hl ↦ ⟨k, j, hp, headPath_cons hj hl, rfl⟩

end

set_option Elab.async false

sym_walk sHead := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets hCuts 0 hEntry
sym_walk sArr := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets hCuts 14 hPool
sym_walk sCur := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets hCuts 25 hFrame
sym_walk sInc := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets hCuts 28 hFrame
sym_walk sOnce := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets hCuts 32 hFrame
sym_walk sDec := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets hCuts 40 hFrame
sym_walk sDrop := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets hCuts 42 hFrame
sym_walk sGot := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets hCuts 50 hFrame

/-! The accesses at the cuts, each one instruction. -/

sym_walk tls12 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets (13 :: hOff) 12
  (hTls ProverAsm.Runtime.workerIdDtpoffLabel 8)
sym_walk tls13 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets (14 :: hOff) 13
  (hTls ProverAsm.Runtime.inTaskDtpoffLabel 1)
sym_walk tls24 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets (25 :: hOff) 24
  (hTls ProverAsm.Runtime.currentDtpoffLabel 8)
sym_walk inc27 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [28] 27 hInc
sym_walk once31 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets (32 :: hOff) 31
  { hOnceW with roRegions := [0] }
sym_walk dec39 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [40] 39 hDec
sym_walk got48 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets (49 :: hOff) 48
  (hGot "syscall")
sym_walk got49 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets (50 :: hOff) 49
  (hGot "__errno_location")

/-! The cold paths. -/

sym_walk cInit := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets cCuts 240 hFrame
sym_walk cInitRet := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets cCuts 243 hFrame
sym_walk once244 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [245] 244 hOnceW
sym_walk cInitOnce := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets cCuts 245 hFrame
sym_walk cOnceRet := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets cCuts 251 hFrame
sym_walk cBounds := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets cCuts 252 hFrame
sym_walk cBack := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets hCuts 34 hFrame

end ProverAsm.Threads.Start
