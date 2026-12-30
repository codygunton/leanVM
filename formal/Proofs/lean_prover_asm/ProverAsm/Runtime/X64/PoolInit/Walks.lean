module

public import ProverAsm.Runtime.X64.PoolInit.Kit
public meta import ProverAsm.Runtime.X64.PoolInit.Kit
public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure02
public meta import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure02
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# The walks of `POOL`'s closure with one thread (x86-64)

`call_once_force`'s closure in `OnceLock<&Pool>::initialize` (`poolOnceClosureLabel`), ingested as
`ProverX64V3Clmul.Pool.ParallelPoolClosure02`, when `TOPOLOGY` holds one thread in all. Region `0` is always the
frame: the `736` bytes below the entry's RSP and the return address.

- `wA`, `wB`: from the entry to `malloc(24)`, with `TOPOLOGY`'s two counts `1, 0` and `0, 1`;
- `wF`: `malloc` failed, to `raw_vec::handle_error`;
- `wW`: the one `Worker` written, to `posix_memalign(out, 128, 640)`;
- `wE`: the test of `posix_memalign`'s result;
- `wR`: from its return with a block, the `Pool` written, to `ret`: the loop that spawns the workers is not entered;
- `s664`, `s670`, `s739`: the calls of the stop entries.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Pool.ParallelPoolClosure02

set_option Elab.async false

@[expose] public section

/-- The entry: regions `0` the frame, `1` the captures `c`; read-only `2` the closure's data word at RDI, `3`
`TOPOLOGY`, `4` `malloc`'s GOT slot. The word at RDI points to `c`, whose first word is `POOL`'s address (ghost `0`);
`TOPOLOGY` holds the counts `p` and `q`. -/
def entryS (p q : Sym) : SState :=
  ((((((initRo [2, 3, 4] [744, 8, 8, 20, 8] [(.rsp, .ptr 0 736), (.rdi, .ptr 2 0)]
    [(topologyLabel, 3), (gotLabel "malloc", 4)]).withKnownBytes 2 0 8 (.ptr 1 0)).withKnownBytes 1 0 8
    (.var 0)).withKnownBytes 4 0 8 (.label "malloc")).withKnownBytes 3 0 8 p).withKnownBytes 3 8 8
    q).withKnownBytes 3 16 4 (.lit 0)

/-- After `malloc` returned the workers' array: region `1` its `24` bytes, `2` (read-only) `posix_memalign`'s GOT
slot; the count of threads at `40` in the frame. -/
def arrayS : SState :=
  ((initRo [2] [744, 24, 8] [(.rsp, .ptr 0 8), (.rax, .ptr 1 0), (.r14, .lit 24), (.r15, .lit 1)]
    [(gotLabel "posix_memalign", 2)]).withKnownBytes 0 40 8 (.lit 1)).withKnownBytes 2 0 8 (.label "posix_memalign")

/-- After `posix_memalign` returned a block: region `1` `POOL`'s first word, `2` the block, its address at `248` in
the frame, `POOL`'s at `152`. -/
def poolS : SState :=
  (((init [744, 8, 640] [(.rsp, .ptr 0 8), (.r14, .lit 1), (.r15, .lit 1)]).withKnownBytes 0 40 8
    (.lit 1)).withKnownBytes 0 152 8 (.ptr 1 0)).withKnownBytes 0 248 8 (.ptr 2 0)

/-- The callee-saved registers' slots in the frame. -/
def saves : List (Reg64 × Nat) :=
  [(.rbx, 688), (.r12, 696), (.r13, 704), (.r14, 712), (.r15, 720), (.rbp, 728)]

sym_walk wA := run code jumpTargets [664] 0 (entryS (.lit 1) (.lit 0))
sym_walk wB := run code jumpTargets [664] 0 (entryS (.lit 0) (.lit 1))
sym_walk wF := run code jumpTargets [] 35 (init [744] [(.rsp, .ptr 0 8), (.rax, .lit 0)])
sym_walk wW := run code jumpTargets [739] 35 arrayS
sym_walk wE := run code jumpTargets [670, 96] 94 (init [744] [(.rsp, .ptr 0 8)])
sym_walk wR := run code jumpTargets [670] 94 poolS
sym_walk s664 := run code jumpTargets [] 664 stopS
sym_walk s670 := run code jumpTargets [] 670 stopS
sym_walk s739 := run code jumpTargets [] 739 stopS

end

public section

theorem entry_zero : entryOffset = 0 := by decide +kernel

/-- The writes from the entry to `malloc`'s call, `a` the number of threads. -/
@[expose] def mallocMem (a : Sym) : List Write :=
  [⟨0, 0, 8, .retAddr⟩, ⟨0, 152, 8, .var 0⟩, ⟨0, 40, 8, a⟩, ⟨1, 0, 8, .lit 0⟩, ⟨0, 688, 8, .reg .rbx⟩,
    ⟨0, 696, 8, .reg .r12⟩, ⟨0, 704, 8, .reg .r13⟩, ⟨0, 712, 8, .reg .r14⟩, ⟨0, 720, 8, .reg .r15⟩,
    ⟨0, 728, 8, .reg .rbp⟩]

/-- What the entry's walk leaves at `malloc`'s call: the number of threads `a`, the array's size `b`, its length `c`. -/
@[expose] def AtMallocS (Sy : SState) (a b c : Sym) : Prop :=
  Sy.mem = mallocMem a ∧ Sy.reg .rsp = some (.ptr 0 0) ∧ Sy.reg .rdi = some b ∧ Sy.reg .r14 = some b ∧
    Sy.reg .r15 = some c

/-- The bytes of a word, in turn. -/
theorem lt8 {p : Nat → Prop} (h : p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 ∧ p 6 ∧ p 7) : ∀ i < 8, p i := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  intro i hi
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | 6, _ => exact h6
  | 7, _ => exact h7

theorem find40 (a : Sym) : ∀ i < 8, findWrite 0 (40 + i) (mallocMem a) = some (a, i) :=
  lt8 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem find152 (a : Sym) : ∀ i < 8, findWrite 0 (152 + i) (mallocMem a) = some (.var 0, i) :=
  lt8 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem findSaves (a : Sym) : ∀ x ∈ saves, ∀ i < 8, findWrite 0 (x.2 + i) (mallocMem a) = some (.reg x.1, i) := by
  intro x hx
  simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact lt8 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem coverMalloc (a : Sym) : covers (mallocMem a) [(0, 0, 736), (1, 0, 8)] = true := rfl

theorem wA_call : AtMallocS wA.S1 (.lit 1) (.lit 24) (.lit 1) := by unfold AtMallocS; decide +kernel
theorem wB_call : AtMallocS wB.S1 (.lit 1) (.lit 24) (.lit 1) := by unfold AtMallocS; decide +kernel
theorem wA_rsp : wA.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem wB_rsp : wB.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem s739_rdi : s739.S0.reg .rdi = some (.lit 8) := by decide +kernel
theorem wF_rdi : wF.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem wW_mem : wW.S1.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 248, 8, .lit 0⟩, ⟨1, 16, 1, .lit 0⟩, ⟨1, 8, 4, .lit 3⟩] := by
  decide +kernel
theorem wW_regs : wW.S1.reg .rsp = some (.ptr 0 0) ∧ wW.S1.reg .rdi = some (.ptr 0 248) ∧
    wW.S1.reg .rsi = some (.lit 128) ∧ wW.S1.reg .rdx = some (.lit 640) ∧ wW.S1.reg .rbx = some (.ptr 1 0) ∧
    wW.S1.reg .r14 = some (.lit 1) ∧ wW.S1.reg .r15 = some (.lit 1) := by decide +kernel
theorem wW_rsp : wW.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem wE_rsp : wE.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem wR_rsp : wR.S0.reg .rsp = some (.ptr 0 8) ∧ wR.S1.reg .rsp = some (.ptr 0 8) ∧
    wR.S2.reg .rsp = some (.ptr 0 744) := by decide +kernel
theorem wR_mem : wR.S2.mem = [⟨1, 0, 8, .ptr 2 0⟩, ⟨2, 584, 8, .lit 1⟩, ⟨0, 136, 8, .ptr 2 0⟩,
    ⟨2, 576, 8, .reg .rbx⟩, ⟨2, 568, 8, .lit 1⟩, ⟨2, 552, 8, .lit 0⟩, ⟨2, 544, 8, .lit 0⟩, ⟨2, 536, 8, .lit 0⟩,
    ⟨2, 512, 8, .lit 0⟩, ⟨2, 384, 8, .lit 0⟩, ⟨2, 256, 8, .lit 9223372036854775808⟩, ⟨2, 128, 8, .lit 0⟩,
    ⟨2, 0, 8, .lit 0⟩] := by decide +kernel
theorem wR_saves : ∀ x ∈ saves, wR.S2.reg x.1 = some (.load 0 x.2 8) := by decide +kernel

end

end ProverAsm.Runtime.X64.PoolInit
