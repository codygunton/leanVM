module

public import ProverAsm.Runtime.SharedLib
public import ProverX64V3Clmul.Execute.ErrNew.Spec
public import ProverX64V3Clmul.Execute.ExecOnce.CallsFrom
public import ProverX64V3Clmul.Execute.ExecOnce.PartsShared
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.OfCode
public import ProverX64V3Clmul.Execute.ExecOnce.StrRehash.Lone
public import ProverX64V3Clmul.Execute.FormatOf
public import ProverX64V3Clmul.Execute.GrowHole
public import ProverX64V3Clmul.Hints.OfLib
public import ProverAsm.Runtime.X64.Fmt.Spec
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): its callees' contracts, for every shared memory

`execute_once` calls its functions at the runtime `plainRt rt Sh` that owns the shared memory `Sh`, and `Sh` depends on the call. The C library's contracts at `rt` (`LoneLib`)
give those of the functions at each `Sh`, from the placed code (`OnceCode`):

- `once_format`: `format!`'s call; `once_errNew`: `ExecError::new`; `once_lib`: the others (`OnceLib`);
- `once_claim`: `Plan::new`'s closure in a claim, at `rt` itself.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Hints (gpowNewFrame)

@[expose] public section

/-- **The code that `execute_once` calls** is in the program, `segments::run` and `walk::<Mem>` apart. -/
structure OnceCode [Host] : Prop where
  fmt : ProverAsm.Runtime.X64.Fmt.FmtPlaced
  errNew : ∃ k, Placed ProverX64V3Clmul.Execute.ExecErrorNew.code k
  rehash : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteFoldClosure0.code k
  allocGlobal : ∃ k, Placed ProverX64V3Clmul.Std.AllocGlobal.code k
  blockGrow : ∃ k, Placed ProverX64V3Clmul.Bus.LeafBlockGrowOne.code k
  finishGrow : ∃ k, Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code k
  usizeGrow : ∃ k, Placed ProverX64V3Clmul.Runtime.GrowOneVerifier.code k
  finishGrow2 : ∃ k, Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code k
  gpow : Hints.ClosurePlaced
  memGrow : ∃ k, Placed ProverX64V3Clmul.Execute.MemGrow.code k
  cellGrow : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteCellGrowOne.code k
  plan : ∃ kc kn kg kf kr ka, PlanJob.PlanCode kc kn kg kf kr ka

/-- The stack that the callees take above the library's. -/
def onceCallRoom : Nat := 1584

end

public section

variable [Host] {rt : Runtime} {tb : BitVec 64} {S : Nat}

/-- The memory functions' contracts at the shared runtime: its fixed bytes are the runtime's own. -/
theorem mem_shared (L : LoneLib rt tb) (Sh : Shared) : MemSpecs (plainRt rt Sh) rt.budget :=
  L.mem.of_inv fun _ _ hi ↦ let ⟨r, _, d1, e, h1, _, _, h2⟩ := hi; ⟨r, d1, h1, fun q hq ↦ have h' := e ▸ .inl hq; ⟨h', h2 q h'⟩⟩

/-- The library as the executor's functions take it, for every shared memory. -/
theorem lib_shared (L : LoneLib rt tb) (Sh : Shared) : LibSpecs (plainRt rt Sh) rt.budget :=
  ⟨L.malloc.plain Sh, L.calloc.plain Sh, L.realloc.plain Sh, L.free.shared Sh _ _, (mem_shared L Sh).copy, (mem_shared L Sh).move, (mem_shared L Sh).fill⟩

theorem inner_shared (C : OnceCode) (L : LoneLib rt tb) (Sh : Shared) : FormatInnerSpec (plainRt rt Sh) (rt.budget + 416) :=
  ProverAsm.Runtime.X64.Fmt.formatInner_spec C.fmt (L.malloc.plain Sh) (L.realloc.plain Sh) (mem_shared L Sh).copy (by omega) (by omega)

/-- **`format!`'s call.** -/
theorem once_format (C : OnceCode) (L : LoneLib rt tb) (hS : rt.budget + onceCallRoom ≤ S) (Sh : Shared) : TwiceFormatSpec (plainRt rt Sh) S :=
  twiceFormatSpec_of_inner (inner_shared C L Sh) (by unfold onceCallRoom at hS; omega)

/-- **`ExecError::new`.** -/
theorem once_errNew (C : OnceCode) (L : LoneLib rt tb) (hS : rt.budget + onceCallRoom ≤ S) (Sh : Shared) : SegWalk.ExecErrorNewAllocSpec (plainRt rt Sh) S := by
  obtain ⟨S', rfl⟩ : ∃ S', S = S' + 144 := ⟨S - 144, by unfold onceCallRoom at hS; omega⟩
  obtain ⟨_, h⟩ := C.errNew
  exact ErrNew.execErrorNew_spec (rt := (plainRt rt Sh).withBudget rt.budget) h (lib_shared L Sh).seqOk (show rt.budget ≤ S' by unfold onceCallRoom at hS; omega)
    (siteFormatSpec_of_inner (inner_shared C L Sh) (by unfold onceCallRoom at hS; omega))

/-- **The other callees**: the tables' and the `Vec`s' growth, `GPow::new`, `Mem::grow`, `bcmp` and the allocator. -/
theorem once_lib (C : OnceCode) (L : LoneLib rt tb) (hb : BcmpSpecDf rt.budget) (hS : rt.budget + onceCallRoom ≤ S) (Sh : Shared) :
    OnceLib (plainRt rt Sh) S := by
  unfold onceCallRoom at hS
  obtain ⟨_, h1⟩ := C.rehash
  obtain ⟨_, h2⟩ := C.allocGlobal
  obtain ⟨_, h3⟩ := C.blockGrow
  obtain ⟨_, h4⟩ := C.finishGrow
  obtain ⟨_, h5⟩ := C.usizeGrow
  obtain ⟨_, h6⟩ := C.finishGrow2
  obtain ⟨_, h7⟩ := C.memGrow
  obtain ⟨_, h8⟩ := C.cellGrow
  obtain ⟨g1, g2⟩ := growOnes_shared (S := S) Sh L.malloc L.realloc (by omega) h3 h4 h5 h6
  exact {
    rehash := StrRehash.strRehash_spec h1 h2 (L.plain Sh) (show rt.budget + 192 ≤ S by omega)
    bcmp := hb.up (by omega)
    streams := g1
    pops := g2
    free := (L.free.shared Sh _ _).up (by omega)
    malloc := (L.malloc.plain Sh).up (by omega)
    calloc := (L.calloc.plain Sh).up (by omega)
    memcpy := (mem_shared L Sh).copy.up (by omega)
    new := ⟨S - gpowNewFrame, by unfold gpowNewFrame; omega, Hints.gpowNew_of_lib C.gpow (lib_shared L Sh) (by unfold gpowNewFrame; omega)
      (by unfold gpowNewFrame; omega)⟩
    grow := ⟨S - Grow.growFrame, by unfold Grow.growFrame; omega, Grow.growHole_spec_alloc h7 h8 h4 ((L.calloc.plain Sh).up (by unfold Grow.growFrame; omega))
      (L.malloc.plain Sh) (L.realloc.plain Sh) (by unfold Grow.growFrame; omega)⟩ }

/-- **`Plan::new`'s closure in a claim**, on each thread. Its only stop is a failed allocation. -/
theorem once_claim (C : OnceCode) {Sd : Nat} (hS : rt.budget + 656 ≤ Sd) {Stp : MachineState → Prop} (hStp : ∀ st, Runtime.AllocAbort st → Stp st)
    (tb' : BitVec 64) : PlanJob.ClosFns rt Sd tb' Stp := by
  obtain ⟨_, _, _, _, _, _, h⟩ := C.plan
  exact PlanJob.closureFns h hS hStp

end

#guard_axioms once_claim
#guard_axioms once_format
#guard_axioms once_errNew
#guard_axioms once_lib

end ProverX64V3Clmul.Execute.ExecOnce
