module

public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import Bridge.ProverAsm.Statement.Runtime.Libc
public meta import Bridge.ProverAsm.Statement.Runtime.Libc
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState

/-!
# `perf_cores`: the walks of the loop over the CPUs

Directives `2374` to `2604` and the stop at `2767`. Region 0 is the frame. The cuts: `2391` a CPU, `2387` the next one,
`2454` the key in its own block, `2465` the probe, `2535` the next group, `2486` a byte of the group that is the key's,
`2501` not this one, `2538` the key found, `2546` the slot found, `2551` the insert, `2572` its end, `2605` all done.
-/

namespace ProverAsm.Runtime.Topo.PerfCores.Siblings

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime.Topo.HashSet (wst)
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

@[expose] public section

/-- The frame's offset `o` is a multiple of 16. -/
def frAl (o : Nat) : Sym × Nat := (.bin .and .W64 (.ptr 0 (o : Int)) (.lit 15), 1)

/-- Region `r` is aligned to 16 bytes. -/
def rgAl (r : Nat) : Sym × Nat := (.bin .and .W64 (.ptr r 0) (.lit 15), 1)

/-- `x + y`. -/
def addS (x y : Sym) : Sym := .bin .add .W64 x y

/-- `-24 x`, as the code computes it. -/
def neg24 (x : Sym) : Sym :=
  .bin .mul .W64 (addS (.un .neg .W64 x) (.bin .mul .W64 (.un .neg .W64 x) (.lit 2))) (.lit 8)

/-- The bucket of the mask's lowest bit. -/
def idxS : Sym := .bin .and .W64 (addS (.reg .r15) (.un .ctz .W32 (.reg .rbx))) (.reg .rdx)

/-- A state with a range `n` bytes long that is only read, its address `a`. -/
def rdS (n : Nat) (a : Sym) (off : Int := 0) (bd : List (Sym × Nat) := []) : SState :=
  wst [840, n] [1] [(.rsp, .ptr 0 8)] [] [] [(a, 1, off)] bd

/-- The cuts of the probe. -/
def cutsP : List Nat := [2486, 2501, 2535, 2538, 2546]

end

set_option Elab.async false

sym_walk w2374 := run code jumpTargets [1338, 2391, 2605] 2374 frameS
sym_walk w2387 := run code jumpTargets [2391, 2605] 2387 frameS
sym_walk w2391 := run code jumpTargets [] 2391 (rdS 8 (.reg .r14))
sym_walk w2402 := run code jumpTargets [] 2402 frameS
sym_walk w2407 := run code jumpTargets [2411] 2407 (slotS "free")
sym_walk w2411 := run code jumpTargets [2387, 2446] 2411 frameS
sym_walk w2420 := run code jumpTargets [2454, 2596] 2420 frameS
sym_walk w2430 := run code jumpTargets [2596] 2430 (slotS "memcpy")
sym_walk w2437 := run code jumpTargets [2454] 2437 frameS
sym_walk w2454 := run code jumpTargets [] 2454 frameS
sym_walk w2462 := run code jumpTargets [2465] 2462 frameS
sym_walk w2586 := run code jumpTargets [2465] 2586 frameS
sym_walk w2596 := run code jumpTargets [] 2596 frameS
sym_walk w2465 := run code jumpTargets cutsP 2465
  (rdS 16 (addS (.load 0 328 8) (.bin .and .W64 (.reg .r15) (.load 0 336 8))) 0 [frAl 712, frAl 728])
sym_walk w2535 := run code jumpTargets cutsP 2535
  (rdS 16 (addS (.reg .r12) (.bin .and .W64 (.reg .r15) (.reg .rdx))) 0 [frAl 712, frAl 728])
sym_walk w2486 := run code jumpTargets cutsP 2486
  (wst [840, 24, 8] [1, 2] [(.rsp, .ptr 0 8)] [(gotLabel "bcmp", 2)] [⟨2, 0, 8, .label "bcmp"⟩]
    [(addS (.reg .r12) (neg24 idxS), 1, 24)])
sym_walk w2499 := run code jumpTargets cutsP 2499 frameS
sym_walk w2501 := run code jumpTargets cutsP 2501 (wst [840] [] [(.rsp, .ptr 0 8)] [] [] [] [frAl 712, frAl 728])
sym_walk w2538 := run code jumpTargets [2572] 2538 (slotS "free")
sym_walk w2545 := run code jumpTargets [2572] 2545 frameS
sym_walk w2546 := run code jumpTargets [2551, 2587] 2546 (rdS 1 (addS (.reg .r12) (.load 0 192 8)))
sym_walk w2587 := run code jumpTargets [2592] 2587 (rdS 16 (.reg .r12) 0 [rgAl 1])
sym_walk w2592 := run code jumpTargets [2551] 2592 (rdS 1 (addS (.reg .r12) (.reg .rax)))
sym_walk w2551 := run code jumpTargets [2558] 2551
  (wst [840, 1] [] [(.rsp, .ptr 0 8)] [] [] [(addS (.reg .r12) (.load 0 192 8), 1, 0)])
sym_walk w2558 := run code jumpTargets [2572] 2558
  (wst [840, 1, 24, 16] [3] [(.rsp, .ptr 0 8)] [(".LCPI584_17", 3)] []
    [(addS (.reg .r12) (.reg .rcx), 1, -16), (addS (.reg .r12) (neg24 (.reg .rsi)), 2, 24)] [rgAl 3, frAl 344])
sym_walk w2572 := run code jumpTargets [2387] 2572 (slotS "free")
sym_walk w2580 := run code jumpTargets [2387] 2580 frameS

end ProverAsm.Runtime.Topo.PerfCores.Siblings
