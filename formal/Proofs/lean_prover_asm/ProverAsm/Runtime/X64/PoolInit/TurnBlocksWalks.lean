module

public import ProverAsm.Runtime.X64.PoolInit.TurnWalk
public import ProverAsm.Runtime.X64.PoolInit.Walks
public meta import ProverAsm.Runtime.X64.PoolInit.Walks

/-!
# The walks of a turn's three allocations (x86-64)

From the end of the hooks' part (directive `339`) to `pthread_attr_init`'s call, region `0` the closure's frame:

- `wA1`: to `malloc(48)`, the packet;
- `wA2`: the packet written (region `1`), its count `2`, to `malloc(64)`, the closure;
- `wA3`: the closure written (region `1`), the `Thread`'s count (region `2`) from `1` to `2`, to `malloc(24)`;
- `wA4`: the start block written (region `1`), to `pthread_attr_init`;
- `wF1`, `wF2`, `wF3`, `s631`, `s636`, `s641`: an allocation failed.

The facts say what each walk leaves: its writes are allowed (`turnOk`), the words it writes and those it leaves alone.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Pool.ParallelPoolClosure02

set_option Elab.async false

@[expose] public section

/-- Before `malloc(48)`: region `1` (read-only) `malloc`'s GOT slot. `var 0` is the frame's word at `176`. -/
def packS : SState :=
  ((initRo [1] [744, 8] [(.rsp, .ptr 0 8), (.r14, .ptr 0 248)] [(gotLabel "malloc", 1)]).withKnownBytes 1 0 8
    (.label "malloc")).withKnownBytes 0 176 8 (.var 0)

/-- After `malloc(48)`: region `1` the packet, `2` (read-only) `malloc`'s GOT slot; the frame's words that the code
copies: the packet's image from `248`, an empty hook list from `192`, the `Pool` (`var 0`), the thread's number
(`var 1`). -/
def closS : SState :=
  ((((((((((((initRo [2] [744, 48, 8] [(.rsp, .ptr 0 8), (.rax, .ptr 1 0), (.r14, .ptr 0 248)] [(gotLabel "malloc", 2)]
    ).withKnownBytes 2 0 8 (.label "malloc")).withKnownBytes 0 248 8 (.lit 1)).withKnownBytes 0 256 8
    (.lit 1)).withKnownBytes 0 264 8 (.lit 0)).withKnownBytes 0 272 8 (.lit 0)).withKnownBytes 0 192 8
    (.lit 0)).withKnownBytes 0 200 8 (.lit 8)).withKnownBytes 0 208 8 (.lit 0)).withKnownBytes 0 216 8
    (.lit 0)).withKnownBytes 0 136 8 (.var 0)).withKnownBytes 0 184 8 (.var 1))

/-- After `malloc(64)`: region `1` the closure, `2` the `Thread`, `3` (read-only) `malloc`'s GOT slot; the closure's
image from `56`: the empty hooks, the `Pool` (`var 0`), the thread's number (`var 1`), the packet (`var 2`). -/
def startS : SState :=
  (((((((((initRo [3] [744, 64, 48, 8] [(.rsp, .ptr 0 8), (.rax, .ptr 1 0), (.r15, .ptr 2 0)] [(gotLabel "malloc", 3)]
    ).withKnownBytes 3 0 8 (.label "malloc")).withKnownBytes 2 0 8 (.lit 1)).withKnownBytes 0 56 8
    (.lit 0)).withKnownBytes 0 64 8 (.lit 8)).withKnownBytes 0 72 8 (.lit 0)).withKnownBytes 0 80 8
    (.lit 0)).withKnownBytes 0 88 8 (.var 0)).withKnownBytes 0 96 8 (.var 1)).withKnownBytes 0 112 8 (.var 2)

/-- After `malloc(24)`: region `1` the start block, `2` (read-only) `pthread_attr_init`'s GOT slot. -/
def attrS : SState :=
  (initRo [2] [744, 24, 8] [(.rsp, .ptr 0 8), (.rax, .ptr 1 0)] [(gotLabel "pthread_attr_init", 2)]).withKnownBytes
    2 0 8 (.label "pthread_attr_init")

/-- After a failed allocation: RAX is `0`. -/
def failS : SState := init [744] [(.rsp, .ptr 0 8), (.rax, .lit 0)]

sym_walk wA1 := run code jumpTargets [] 339 packS
sym_walk wA2 := run code jumpTargets [631, 889] 377 closS
sym_walk wA3 := run code jumpTargets [636, 889] 422 startS
sym_walk wA4 := run code jumpTargets [641] 434 attrS
sym_walk wF1 := run code jumpTargets [631] 377 failS
sym_walk wF2 := run code jumpTargets [636] 422 failS
sym_walk wF3 := run code jumpTargets [641] 434 failS
sym_walk s631 := run code jumpTargets [] 631 stopS
sym_walk s636 := run code jumpTargets [] 636 stopS
sym_walk s641 := run code jumpTargets [] 641 stopS

/-- The vtable of the thread's boxed closure. -/
def threadVtableLabel : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.19"

end

public section

theorem wA1_regs : wA1.S0.reg .rsp = some (.ptr 0 0) ∧ wA1.S0.reg .rdi = some (.lit 48) ∧
    wA1.S0.reg .r13 = some (.var 0) ∧ wA1.S0.reg .r14 = some (.ptr 0 248) := by decide +kernel
theorem wA4_mem : wA4.S1.mem = [⟨0, 0, 8, .retAddr⟩, ⟨1, 16, 8, .label threadVtableLabel⟩, ⟨1, 8, 8, .reg .r13⟩,
    ⟨1, 0, 8, .reg .r15⟩] := by decide +kernel
theorem wA4_regs : wA4.S1.reg .rsp = some (.ptr 0 0) ∧ wA4.S1.reg .rdi = some (.ptr 0 248) ∧
    wA4.S1.reg .r12 = some (.ptr 1 0) := by decide +kernel

/-- The closure's words, as `wA3` leaves them: no hook (`0`, `8`, `0`, `0`), the `Pool`, the thread's number, the
packet. -/
theorem wA3_clos : ∀ x ∈ [(0, Sym.lit 0), (8, .lit 8), (16, .lit 0), (24, .lit 0), (32, .var 0), (40, .var 1),
    (56, .var 2)], ∀ j < 8, findWrite 1 (x.1 + j) wA3.S1.mem = some (x.2, j) := by decide +kernel
/-- The packet's and the `Thread`'s strong counts are `2`. -/
theorem wA2_pack : ∀ j < 8, findWrite 1 (0 + j) wA2.S1.mem = some (.lit 2, j) := by decide +kernel
/-- The packet's other words: the weak count, no scope, no result. -/
theorem wA2_packet : ∀ x ∈ [(8, Sym.lit 1), (16, .lit 0), (24, .lit 0)], ∀ j < 8,
    findWrite 1 (x.1 + j) wA2.S1.mem = some (x.2, j) := by decide +kernel
theorem wA3_thread : ∀ j < 8, findWrite 2 (0 + j) wA3.S1.mem = some (.lit 2, j) := by decide +kernel

theorem wA1_more : wA1.S0.reg .r15 = some (.reg .r15) ∧ wA1.S0.reg .rbp = some (.reg .rbp) := by decide +kernel
theorem wA1_ok : turnOk [] wA1.S0.mem = true := by decide +kernel
theorem wA1_free : ∀ o ∈ [24, 168, 184], ∀ j < 8, findWrite 0 (o + j) wA1.S0.mem = none := by decide +kernel
theorem wA1_lits : ∀ x ∈ [(192, 0), (208, 0), (216, 0), (248, 1), (256, 1), (264, 0), (272, 0)], ∀ j < 8,
    findWrite 0 (x.1 + j) wA1.S0.mem = some (.lit x.2, j) := by decide +kernel
theorem wA1_rbx : ∀ j < 8, findWrite 0 (200 + j) wA1.S0.mem = some (.reg .rbx, j) := by decide +kernel

theorem wF_rsp : wF1.S0.reg .rsp = some (.ptr 0 8) ∧ wF2.S0.reg .rsp = some (.ptr 0 8) ∧
    wF3.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem wA2_rsp : wA2.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem wA2_regs : wA2.S1.reg .rsp = some (.ptr 0 0) ∧ wA2.S1.reg .rdi = some (.lit 64) ∧
    wA2.S1.reg .rbx = some (.ptr 1 0) ∧ wA2.S1.reg .rbp = some (.reg .r13) ∧ wA2.S1.reg .r14 = some (.reg .rbp) ∧
    wA2.S1.reg .r15 = some (.reg .r15) := by decide +kernel
theorem wA2_ok : turnOk [48] wA2.S1.mem = true := by decide +kernel
theorem wA2_free : ∀ o ∈ [24, 168], ∀ j < 8, findWrite 0 (o + j) wA2.S1.mem = none := by decide +kernel
theorem wA2_words : ∀ x ∈ [(56, Sym.lit 0), (64, .lit 8), (72, .lit 0), (80, .lit 0), (88, .var 0), (96, .var 1),
    (112, .ptr 1 0)], ∀ j < 8, findWrite 0 (x.1 + j) wA2.S1.mem = some (x.2, j) := by decide +kernel

theorem wA3_rsp : wA3.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem wA3_regs : wA3.S1.reg .rsp = some (.ptr 0 0) ∧ wA3.S1.reg .rdi = some (.lit 24) ∧
    wA3.S1.reg .r13 = some (.ptr 1 0) ∧ wA3.S1.reg .r15 = some (.ptr 2 0) ∧ wA3.S1.reg .rbx = some (.reg .rbx) ∧
    wA3.S1.reg .rbp = some (.reg .rbp) ∧ wA3.S1.reg .r14 = some (.reg .r14) := by decide +kernel
theorem wA3_ok : turnOk [64, 48] wA3.S1.mem = true := by decide +kernel
theorem wA3_free : ∀ o ∈ [24, 168], ∀ j < 8, findWrite 0 (o + j) wA3.S1.mem = none := by decide +kernel
theorem wA3_tail : ∀ j < 40, findWrite 2 (8 + j) wA3.S1.mem = none := by decide +kernel

theorem wA4_rsp : wA4.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem wA4_more : wA4.S1.reg .r13 = some (.reg .r13) ∧ wA4.S1.reg .r15 = some (.reg .r15) ∧
    wA4.S1.reg .rbx = some (.reg .rbx) ∧ wA4.S1.reg .rbp = some (.reg .rbp) ∧
    wA4.S1.reg .r14 = some (.reg .r14) := by decide +kernel
theorem wA4_ok : turnOk [24] wA4.S1.mem = true := by decide +kernel
theorem wA4_free : ∀ o ∈ [24, 168], ∀ j < 8, findWrite 0 (o + j) wA4.S1.mem = none := by decide +kernel
theorem wA4_words : ∀ x ∈ [(0, Sym.reg .r15), (8, .reg .r13), (16, .label threadVtableLabel)], ∀ j < 8,
    findWrite 1 (x.1 + j) wA4.S1.mem = some (x.2, j) := by decide +kernel

end

end ProverAsm.Runtime.X64.PoolInit
