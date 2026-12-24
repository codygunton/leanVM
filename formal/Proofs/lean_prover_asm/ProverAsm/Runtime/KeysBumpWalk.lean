module

public import Elf.X64.Sym
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores

/-!
# `KEYS`' first key, plus one, at `KEYS + 0`: the walked fragment of `perf_cores` (untrusted)

The walked companion of `KeysBump` (whose fragment is stated, not walked). `parallel::topology::perf_cores`
(canonical `prover-x86v3clmul.s`, sha256 `643eaaae…`, from line 234810) reaches `.LBB584_182` (line 235683,
directive 841 of `TopologyPerfCores.code`) on two paths, both with RBX the calling thread's `KEYS`
(`leaq …KEYS…@DTPOFF(%rax), %rbx`, line 235678) and RAX its first key:
- `KEYS` initialized (`cmpb $1, …KEYS…@DTPOFF+16(%rax)`, 235679, equal): `movq (%rbx), %rax` (235681), the first
  key read back from `KEYS + 0`;
- not initialized (`jne .LBB584_622`): `callq hashmap_random_keys`, `movq %rdx, 8(%rbx)`, `movb $1, 16(%rbx)`,
  `jmp .LBB584_182`: RAX the first key drawn, RBX kept (callee-saved).
From the label the code runs `movabsq …, %r14`, `addq $18, %r13`, `addq $-18, %r12`, `leaq 1(%rax), %rcx` and
`movq %rcx, (%rbx)` (235684–235688). The walk `kW` runs them from directive 841 to the cut at 847 (the
`vmovups` at 235689): its one exit is the fall-through to 847, and its one write is `RAX + 1`, eight bytes, at
offset `0` of region 0, `KEYS` (`k_store`, `bumpVal_eval`). So whichever path reaches the label, the first key
plus one is stored at `KEYS + 0`.

A LOCAL test, not an end-to-end refutation. Its EXPLICIT reachability assumptions, none discharged here:
- (W1) the run is at directive 841 of the placed `perf_cores` (`KeysBump`'s (R1) and (R2): `TOPOLOGY` not
  complete at the setup's entry, the 18-byte `bcmp` matching, the thread-local access returning the calling
  thread's block), with RBX the address of `KEYS` and RAX its first key (either path above);
- (W2) the walk's environment matches that machine state, with region 0 `KEYS`' 24 bytes, data memory that
  does not wrap (the `Match` / `WFRo` bridge is not built here);
- (W3) no later write of the setup changes `KEYS + 0` back before the return (`KeysBump`'s (R3)).
Under them, `KeysBump.old_frame_forbids` applies: a byte outside the old `TopologyInitSpec` frame (`TOPOLOGY`'s
24 bytes) changes.

Directive indices from the ingestion's rules (`.cfi_`, `.loc`, `.file` dropped, unreferenced `.Ltmp` and
`.Lfunc_begin` labels dropped, the `.p2align`s listed in `prover-x86_64.aligns` for `perf_cores`, `37 2,9,22,33`,
dropped); NOT yet checked by a build (build admissions paused).
-/

namespace ProverAsm.Runtime.KeysBumpWalk

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool

@[expose] public section

/-- At `.LBB584_182` (directive 841): region 0 `KEYS`' 24 bytes, RBX its base; RAX the first key, any value
(the environment's). -/
def sK : SState := init [24] [(.rbx, .ptr 0 0)]

/-- What `movq %rcx, (%rbx)` stores: `leaq 1(%rax), %rcx`, RAX plus one. -/
def bumpVal : Sym := .bin .add .W64 (.reg .rax) (.lit 1)

end

set_option Elab.async false

sym_walk kW := run TopologyPerfCores.code TopologyPerfCores.jumpTargets [847] 841 sK

public section

/-- **From `.LBB584_182` to the cut at 847**: one path, falling through. -/
theorem k_eq : run TopologyPerfCores.code TopologyPerfCores.jumpTargets [847] 841 sK =
    some [⟨[], kW.S0, .at 847⟩] := kW

/-- **The one write**: RAX plus one, eight bytes, at `KEYS + 0`. -/
theorem k_store : kW.S0.mem = [⟨0, 0, 8, bumpVal⟩] := by decide

/-- RBX still `KEYS`' base at the cut. -/
theorem k_rbx : kW.S0.reg .rbx = some (.ptr 0 0) := by decide

/-- The stored value is the environment's RAX plus one, modulo `2 ^ 64`. -/
theorem bumpVal_eval [Kraken.Labels] (env : Env) : bumpVal.eval env = env.regs .rax + 1#64 := by
  simp [bumpVal, Sym.eval, BinOp.apply]

end

end ProverAsm.Runtime.KeysBumpWalk
