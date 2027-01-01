module

public import ProverAsm.Runtime.X64.BcmpDf
public import ProverAsm.Runtime.X64.Topology.InitDf
public import ProverX64V3Clmul.Runtime.DispKit.InitInvDef
public import ProverAsm.Runtime.X64.Budget
import ProverAsm.Runtime.Mono
public import Bridge.ProverAsm.Statement.Runtime
import ProverAsm.Heavy

/-!
# The direction flag at the library's calls

The ABI has the direction flag clear at each call and at each return. The contracts of `memcpy`, `memmove`, `memset`, the
allocator, `syscall`, `__tls_get_addr`, `__cxa_thread_atexit_impl`, `drain` and `Once::call` state both. Three contracts that
the proofs use do not state it at the return: those of `bcmp`, of `TOPOLOGY`'s setup and of `POOL`'s setup. `LibDf` is that
statement, for these three labels alone. It says nothing of the instructions in between.

**`LibDf` is an assumption on the process.** Nothing here shows it for glibc or another real library. The end theorems on the prover's run take
it, or its parts. None takes `DfKept`, that no step of the process changes the flag: glibc's `memcpy` has a path with `std`, so `DfKept` is false
of a process with glibc. Only the fixed texts that are kept as a record have it (`Frozen`), and nothing is built on them.

- `LibDf.of_kept`: from the three contracts, on a model host where every step keeps the flag (`DfKept`).
- `LibDf.of_contracts`: the same from the end theorems' `RuntimeContracts`. Both are for the consistency examples.
- `LibDf.up`, `LibDf.withBudget`: with more stack; for the runtime with another budget. The end theorems take it at the library's own budget, the
proofs below them use it at larger ones.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64
open ProverAsm.Runtime

@[expose] public section

/-- **The direction flag at the library's calls whose contracts do not state it**: `bcmp` and the two setups, called with the
flag clear, return with it clear. An assumption, for the C library's `bcmp` in any case. -/
structure LibDf [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) : Prop where
  bcmp : BcmpSpecDf S
  topology : Topo.TopologyInitDfIn (TopologyInitEnd AtStop) rt S tb
  pool : PoolInitEnds rt S tb off

/-- **The two setups return with the flag clear**, at the stacks `St` and `Sp`. -/
abbrev SetupsDf [Host] (rt : Runtime) (St Sp : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  Topo.TopologyInitDfIn (TopologyInitEnd AtStop) rt St tb ∧ PoolInitEnds rt Sp tb off

end

public section

variable [Host] {rt : Runtime} {S off : Nat} {tb : BitVec 64}

/-- **`TOPOLOGY`'s contract with the flag, on a host where every step keeps the flag.** -/
theorem _root_.ProverAsm.Runtime.Topo.TopologyInitDfIn.of_kept (hk : DfKept) (ht : TopologyInitSpec rt S tb) : Topo.TopologyInitDfIn (TopologyInitEnd AtStop) rt S tb :=
  fun σ m hm ↦ (Eventually.dfKept hk (ht σ m hm)).mono fun _ h ↦
    h.1.imp (fun ⟨h1, h2, σ', T, a, b, c, d, e, f, g, u, v⟩ ↦
      ⟨h1, h2, σ', T, a, b, c, d, e, f, g, u, v, h.2.trans hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩) id

/-- **`TOPOLOGY`'s contract with named ends and the flag, on a host where every step keeps the flag.** -/
theorem _root_.ProverAsm.Runtime.Topo.TopologyInitDfIn.of_in {Stp : MachineState → Prop} (hk : DfKept) (ht : Topo.TopologyInitIn Stp rt S tb) :
    Topo.TopologyInitDfIn Stp rt S tb :=
  fun σ m hm ↦ (Eventually.dfKept hk (ht σ m hm)).mono fun _ h ↦
    h.1.imp_left fun ⟨h1, h2, σ', T, a, b, c, d, e, f, g, u, v⟩ ↦
      ⟨h1, h2, σ', T, a, b, c, d, e, f, g, u, v, h.2.trans hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- **From the contracts, on a host where every step keeps the flag.** -/
theorem LibDf.of_kept (hk : DfKept) (hb : BcmpSpec S) (ht : TopologyInitSpec rt S tb) (hp : PoolInitSpec rt S tb off) :
    LibDf rt S tb off where
  bcmp := .of_kept hk hb
  topology := .of_kept hk ht
  pool := .of_spec hk hp

/-- **`LibDf` on a model host**: the end theorems' contracts, at the same runtime, budget, thread block and offset, give it where every step keeps
the flag. -/
theorem LibDf.of_contracts {Sw : Nat} {cell : BitVec 64} (hk : DfKept) (h : RuntimeContracts rt S Sw tb cell off) :
    LibDf rt S tb off := by
  obtain ⟨⟨-, -, -, -, -, hb, -, -, -, -, -, -, -, -, -, -, ht, hp, -, -⟩, -⟩ := h
  exact .of_kept hk hb ht hp

section
variable {E Stp : MachineState → Prop} {S' b : Nat}

/-- The setup's precondition, with less stack. -/
theorem _root_.ProverAsm.Runtime.PoolInitPre.down {σ : RtState} {T : Nat} {m : MachineData} (hle : S ≤ S') (hm : PoolInitPre rt S' σ T tb off m) : PoolInitPre rt S σ T tb off m := by
  obtain ⟨a, tl, ti, wi, t, lt, u, np, sp, ov, mp, nw, ns, ga, st, er, r⟩ := hm
  exact ⟨RtPre.down hle a, tl, ti, wi, t, lt, u, np, PoolInitSep.down a.1 hle sp, OnceVtable.down a.1 hle ov, mp, nw,
    fun p hp ↦ ⟨fun hs ↦ (ns p hp).1 (scratch_mono a.1 hle hs), (ns p hp).2⟩, ga,
    fun hT ↦ let ⟨x, y, z, sr, si, sl, im, wi⟩ := st hT
      ⟨x, y, z, StaticsReady.down a.1 hle sr, SpawnHooksIndex.down a.1 hle si, PoolSlots.down a.1 hle sl, PoolImage.down a.1 hle im,
        WorkerImage.down a.1 hle wi⟩, OnceErrnoSlot.down a.1 hle er, r⟩

/-- The setup's return, with more stack. -/
theorem _root_.ProverAsm.Runtime.PoolInitPost.up {σ : RtState} {T : Nat} {m m' : MachineData} (hle : S ≤ S') (hm : PoolInitPre rt S' σ T tb off m)
    (h : ∃ σ' p wp, PoolInitPost rt S off σ T m m' σ' p wp) : ∃ σ' p wp, PoolInitPost rt S' off σ T m m' σ' p wp := by
  obtain ⟨σ', p, wp, a, tl, b, c, d, al, cl, su, e, f, g, r⟩ := h
  exact ⟨σ', p, wp, RtPost.up hm.1.1 hle a, tl, b, c, d, al, cl, su,
        fun q hq ↦ let ⟨x, y, _⟩ := e q hq; ⟨x, y, not_scratchRet_of_fresh hm.1 x⟩, f,
        fun i h1 h2 ↦ let ⟨sa, hc, hw, hl⟩ := g i h1 h2
          ⟨sa, fun q hr ↦ let ⟨x, y, _, z, w⟩ := hc q hr
            ⟨x, y, not_scratchRet_of_fresh hm.1 x, z, w⟩,
            fun q hr ↦ let ⟨x, mp, y, _, z, w⟩ := hw q hr
            ⟨x, mp, y, not_scratchRet_of_fresh hm.1 x, z, w⟩, hl⟩, r⟩

/-- `POOL`'s contract with named ends, with more stack. -/
theorem PoolInitIn.up (h : PoolInitIn E rt S tb off) (hle : S ≤ S') : PoolInitIn E rt S' tb off :=
  fun σ T m hm ↦ (h σ T m (hm.down hle)).mono fun _ h ↦ h.imp_left fun ⟨h1, h2, h3, hdf⟩ ↦ ⟨h1, h2, PoolInitPost.up hle hm h3, hdf⟩

/-- **`POOL`'s contract with the flag, with more stack.** -/
theorem PoolInitEnds.up (h : PoolInitEnds rt S tb off) (hle : S ≤ S') : PoolInitEnds rt S' tb off :=
  fun σ T m hm ↦ (h σ T m (hm.down hle)).mono fun _ h ↦ h.imp_left fun ⟨h1, h2, h3, hdf⟩ ↦ ⟨h1, h2, PoolInitPost.up hle hm h3, hdf⟩

/-- **`TOPOLOGY`'s contract with the flag, with more stack.** -/
theorem _root_.ProverAsm.Runtime.Topo.TopologyInitDfIn.up (h : Topo.TopologyInitDfIn Stp rt S tb) (hle : S ≤ S') : Topo.TopologyInitDfIn Stp rt S' tb :=
  fun σ m hm ↦ (h σ m <| by
    obtain ⟨a, tl, mp, nw, ns, ga, w, sr, sk, u, ov, ri, ti, er, r⟩ := hm
    exact ⟨RtPre.down hle a, tl, mp, nw, fun p hp ↦ ⟨fun hs ↦ (ns p hp).1 (scratch_mono a.1 hle hs), (ns p hp).2⟩, ga, w,
      StaticsReady.down a.1 hle sr, StaticsReady.down a.1 hle sk, u, OnceVtable.down a.1 hle ov, RandomInit.down a.1 hle ri,
      TopoImage.down a.1 hle ti, OnceErrnoSlot.down a.1 hle er, r⟩).mono
    fun _ h ↦ h.imp_left fun ⟨h1, h2, σ', T, a, b⟩ ↦ ⟨h1, h2, σ', T, RtPost.up hm.1.1 hle a, b⟩

/-- **`LibDf` with more stack.** -/
theorem LibDf.up (h : LibDf rt S tb off) (hle : S ≤ S') : LibDf rt S' tb off :=
  ⟨h.bcmp.up hle, h.topology.up hle, h.pool.up hle⟩

/-- **`LibDf` for the runtime with another budget**: no contract in it reads the budget. -/
theorem LibDf.withBudget (h : LibDf rt S tb off) : LibDf (rt.withBudget b) S tb off :=
  ⟨h.bcmp, h.topology, h.pool⟩

end

end

#guard_axioms ProverAsm.Runtime.Topo.TopologyInitDfIn.of_in
#guard_axioms LibDf.of_kept
#guard_axioms LibDf.of_contracts
#guard_axioms LibDf.up
#guard_axioms LibDf.withBudget

end ProverX64V3Clmul.DispKit
