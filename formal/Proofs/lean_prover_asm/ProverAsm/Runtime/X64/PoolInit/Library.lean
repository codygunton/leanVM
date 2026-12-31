module

public import ProverAsm.Runtime.X64.PoolInit.Named
import ProverAsm.Runtime.Mono
import ProverAsm.Runtime.X64.OnceCall
import ProverAsm.Heavy

/-!
# The runtime's contracts from a C library at a smaller stack (x86-64)

The pool's setup calls the C library from below its own frames. So the setup has the stack `B` only if the library has its
contracts at some smaller `Sl`; `RuntimeContracts` at `B` gives them at `B` and above, and no contract holds at less stack because it
holds at more. The supplier here: **the library's contracts are asked at `Sl`, and those at `B` follow** (`LibraryAt.up`).

- `runtimeContracts_of_library`: `RuntimeContracts` at `B`, the premise of the end theorems, its pool contract that of the pinned
  setup, with `Sl + 400 ≤ Sc`, `416 ≤ Sc` and `Sc + 896 ≤ B`.
- `poolInitIn_of_library`: the setup with its named ends at the same `B`, from the same library.
- `budgets_fit`: for each library with `Sl` bytes that keeps `lib` bytes of a new thread's stack, `Sl + lib + 53664 ≤ 2 MiB`, there are
  budgets that meet these bounds, `StackLeft` and the end theorem's bound on a job's stack (`B + 51888 ≤ Sw`).

`B` need not be the library's true need: `Runtime.budget` is a bound that a call taken as one step has at least.

**Open**: the premises. The library's contracts at `Sl`, the contracts of `TOPOLOGY`'s setup and of `drain`, and those of the thread
loop (`SpawnExternal`; for a stop entry after a refusal also `hR`).
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn
open ProverX64V3Clmul.DispKit (PoolInitIn)

@[expose] public section

/-- **The contracts of the C library and the loader**, with `S` bytes of stack: those of `Contracts` that are about no pinned code but
rustc's `memcpy` and `memset`. -/
structure LibraryAt [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop where
  memcpy : MemcpySpec rt S
  memmove : MemmoveSpec rt S
  memset : MemsetSpec rt S
  bcmp : BcmpSpec S
  malloc : MallocSpec rt S
  calloc : CallocSpec rt S
  realloc : ReallocSpec rt S
  memalign : PosixMemalignSpec rt S
  free : FreeSpec rt S
  futexWake : FutexWakeSpec S
  tls : TlsGetAddrSpec rt S tb
  plt : PltJmp "__tls_get_addr"
  log10 : Log10Spec rt S
  cxa : CxaThreadAtexitSpec rt S

/-- **The code of the setup**: its entry function, `Once::call`, the closure and what the thread loop calls. -/
structure SetupPlaced [Host] (k : Nat) : Prop where
  entry : ∃ k0, NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0
  once : ∃ k1, NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k1
  loop : LoopPlaced k

end

public section

/-- `PoolInitPre` with less stack. -/
theorem poolInitPre_down [Host] {rt : Runtime} {S S' T off : Nat} {σ : RtState} {tb : BitVec 64} {m : MachineData}
    (hle : S ≤ S') (h : PoolInitPre rt S' σ T tb off m) : PoolInitPre rt S σ T tb off m :=
  let ⟨a, tl, ti, wi, t, lt, u, np, sp, ov, mp, nw, ns, ga, st, er, r⟩ := h
  ⟨RtPre.down hle a, tl, ti, wi, t, lt, u, np, PoolInitSep.down a.1 hle sp, OnceVtable.down a.1 hle ov, mp, nw,
    fun p hp ↦ ⟨fun hs ↦ (ns p hp).1 (scratch_mono a.1 hle hs), (ns p hp).2⟩, ga,
    fun hT ↦ let ⟨x, y, z, sr, si, sl, im, wi⟩ := st hT
      ⟨x, y, z, StaticsReady.down a.1 hle sr, SpawnHooksIndex.down a.1 hle si, PoolSlots.down a.1 hle sl, PoolImage.down a.1 hle im,
        WorkerImage.down a.1 hle wi⟩, OnceErrnoSlot.down a.1 hle er, r⟩

/-- `PoolInitPost` with more stack. -/
theorem poolInitPost_up [Host] {rt : Runtime} {S S' T off : Nat} {σ σ' : RtState} {p wp : BitVec 64} {m m' : MachineData}
    (hle : S ≤ S') (hm : RtPre rt S' σ m) (h : Runtime.PoolInitPost rt S off σ T m m' σ' p wp) :
    Runtime.PoolInitPost rt S' off σ T m m' σ' p wp :=
  let ⟨a, tl, b, c, d, al, cl, su, e, f, g, r⟩ := h
  ⟨RtPost.up hm.1 hle a, tl, b, c, d, al, cl, su,
    fun q hq ↦ let ⟨x, y, _⟩ := e q hq; ⟨x, y, not_scratchRet_of_fresh hm x⟩, f,
    fun i h1 h2 ↦ let ⟨sa, hc, hw, hl⟩ := g i h1 h2
      ⟨sa, fun q hr ↦ let ⟨x, y, _, z, w⟩ := hc q hr
        ⟨x, y, not_scratchRet_of_fresh hm x, z, w⟩,
        fun q hr ↦ let ⟨x, mp, y, _, z, w⟩ := hw q hr
        ⟨x, mp, y, not_scratchRet_of_fresh hm x, z, w⟩, hl⟩, r⟩

variable [Host] {rt : Runtime} {S S' Sl Sc B Sw lib k off : Nat} {tb cell : BitVec 64} {A : Attrs} {K : PthreadKeys}
  {E W : MachineState → Prop}

/-- **The setup with more stack**, its ends the same. -/
theorem poolInitIn_up (h : PoolInitIn E rt S tb off) (hle : S ≤ S') : PoolInitIn E rt S' tb off := fun σ T m hm ↦
  (h σ T m (poolInitPre_down hle hm)).mono fun _ h' ↦ h'.imp_left fun ⟨a, b, ⟨σ', p, wp, h1⟩, d⟩ ↦
    ⟨a, b, ⟨σ', p, wp, poolInitPost_up hle hm.1 h1⟩, d⟩

/-- `Contracts` has the library's. -/
theorem LibraryAt.of_contracts (h : Contracts rt S tb cell off) : LibraryAt rt S tb :=
  let ⟨_, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _⟩ := h
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- **The library's contracts with more stack.** -/
theorem LibraryAt.up (h : LibraryAt rt S tb) (hle : S ≤ S') : LibraryAt rt S' tb :=
  ⟨h.memcpy.up hle, h.memmove.up hle, h.memset.up hle, h.bcmp.up hle, h.malloc.up hle, h.calloc.up hle, h.realloc.up hle,
    h.memalign.up hle, h.free.up hle, h.futexWake.up hle, h.tls.up hle, h.plt, h.log10.up hle, h.cxa.up hle⟩

/-- **The runtime's contracts at `B` from the library's at `Sl`**: the pool's setup is the pinned one, proved, and calls the library with
less than `B`. `hR`: after a refusal of the library the pinned code reaches a stop entry. -/
theorem runtimeContracts_of_library (hp : SetupPlaced k) (L : LibraryAt rt Sl tb) (hl : Sl + 400 ≤ Sc) (hc : 416 ≤ Sc)
    (hB : Sc + 896 ≤ B) (hf : RuntimeFits rt B) (hcell : cell = tb + addrOf workerIdDtpoffLabel) (hT : TopologyInitSpec rt B tb)
    (hD : ∀ S', B ≤ S' → S' ≤ Sw → DrainSpec rt S' cell off) (hw : B ≤ Sw)
    (H : SpawnExternal rt Sc Sl off A K Sw lib AtStop) (hR : IdExhaustedStops AtStop ∧ ∀ σ c P T m p wp,
      ClosurePre rt Sc σ c P T m → SpawnReady Sc σ c P tb m →
        RefusedTwice k rt Sc σ c P tb off T m p wp A AtStop ∧ CreateFails k rt Sc σ c P tb off T m p wp A AtStop) :
    RuntimeContracts rt B Sw tb cell off := by
  obtain ⟨_, hp0⟩ := hp.entry
  obtain ⟨_, hp1⟩ := hp.once
  have C := L.up (S' := B) (by omega)
  have hP : PoolInitSpec rt B tb off := (poolInitSpec_of_external hp0 hp.loop H hR hl hc (OnceWalk.onceCall_spec hp1) L.malloc
    L.realloc (L.memalign.up (by omega)) L.memcpy L.cxa (L.tls.up (by omega)) L.plt).up hB
  exact ⟨⟨hf, hcell, C.memcpy, C.memmove, C.memset, C.bcmp, C.malloc, C.calloc, C.realloc, C.memalign, C.free, C.futexWake, C.tls,
    C.plt, C.log10, C.cxa, hT, hP, hD B (Nat.le_refl _) hw, OnceWalk.onceCall_spec hp1⟩, hD, fun _ ↦ OnceWalk.onceCall_spec hp1⟩

/-- **The setup with its named ends at the same `B`**, from the same library. No premise about the code after a refusal. -/
theorem poolInitIn_of_library (hp : SetupPlaced k) (L : LibraryAt rt Sl tb) (hl : Sl + 400 ≤ Sc) (hc : 416 ≤ Sc)
    (hB : Sc + 896 ≤ B) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal rt Sc Sl off A K Sw lib W) :
    PoolInitIn (PoolEnd k W) rt B tb off := by
  obtain ⟨_, hp0⟩ := hp.entry
  obtain ⟨_, hp1⟩ := hp.once
  exact poolInitIn_up (poolInitIn_named hp0 hp1 hp.loop hP H hl hc L.malloc L.realloc (L.memalign.up (by omega)) L.memcpy L.cxa
    (L.tls.up (by omega)) L.plt) hB

omit [Host] in
/-- **The bounds can be met together**, for a library that has its contracts with `Sl` bytes and keeps `lib` bytes of a thread's stack. The
last bound is the end theorem's on a job's stack. -/
theorem budgets_fit (h : Sl + lib + 53664 ≤ 2097152) : ∃ Sc B Sw, Sl + 400 ≤ Sc ∧ 416 ≤ Sc ∧ Sc + 896 ≤ B ∧ Sl ≤ B ∧
    B + 51888 ≤ Sw ∧ B = Sl + 1312 ∧ ∀ rt : Runtime, rt.budget = B → StackLeft rt Sc Sw lib :=
  ⟨Sl + 416, Sl + 1312, Sl + 53200, by omega, by omega, by omega, by omega, by omega, rfl, fun rt hb ↦ by
    unfold StackLeft threadStack
    omega⟩

end

#guard_axioms runtimeContracts_of_library
#guard_axioms poolInitIn_of_library
#guard_axioms budgets_fit

end ProverAsm.Runtime.X64.PoolInit
