module

public import ProverX64V3Clmul.Whir.Ends
public import ProverX64V3Clmul.Whir.Chunks.Contract
public import Bridge.ProverAsm.Statement.Whir.X64
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirFoldLsb

/-!
# `whir::fold_lsb`: its contract (x86-64)

`fold_lsb(x, r)` folds the pairs of `x` at `r` into a new `Vec<F192>`, in parallel over chunks of `2048` outputs: the lowest variable of the polynomial `x` is set to `r`
(`ProverAsm.Model.Whir.Recursive.foldLsb`). It takes one block from `malloc`, unless `x` has fewer than two elements, and dispatches its job (`Chunks.foldLsbJob`) on the pool,
or runs it on the caller's thread.

- `FoldLsbPre`: the entry. `FoldLsbPost`: the return.
- `FoldLsbSpec`: the contract. The one end besides the return is the refused `malloc` (`foldLsbStage`).
-/

namespace ProverX64V3Clmul.Whir.FoldLsbFn

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.Statement (TablesAt tableRegions vtableRegions dispatchVtables RodataSafe tlsIndexRegions TlsIndexAt)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverX64V3Clmul.Whir.Chunks (shuffle)

@[expose] public section

/-- The function's stack: six pushes and `136` bytes. Its callees need more. -/
abbrev frame : Nat := 192

/-- The job's vtable, with its trampoline. -/
def vtables : List (Label × Label) := [(ProverAsm.Statement.Whir.X64.foldLsbVtableLabel, Chunks.foldLsbLabel)]

/-- The constants of the job: the product tables. -/
def tables : List (Label × List UInt8) := [(".LCPI723_0", shuffle ++ shuffle), (".LCPI723_1", shuffle)]

/-- What the call only reads, besides `x` and `r`. -/
def ro [Kraken.Labels] : List (BitVec 64 × Nat) :=
  tableRegions tables ++ vtableRegions (dispatchVtables vtables) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]

/-- The result's 24 bytes, `x`, `r`, and the dispatcher's `IN_TASK`. -/
def rw [Kraken.Labels] (xs : List E) (sc : Scratches) (m : MachineData) : List (BitVec 64 × Nat) :=
  [(reg m .rdi, 24), (reg m .rsi, 24 * xs.length), (reg m .rcx, 24), (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)]

/-- **The entry of `fold_lsb`**, with `S` bytes of stack:

- the calling rule, the runtime at `σ`, the pool of `T` threads set up with the workers' scratches `sc`;
- the result's 24 bytes at RDI; `xs` at RSI and RDX; `r` at RCX;
- the constants: the tables with their bytes and alignments, the job's vtable, `IN_TASK`'s `tls_index`; the dispatcher's `IN_TASK` clear;
- what is apart: `RegionsRo`, `ScratchPre`, `PanicFree`, `RodataSafe`, `SharedApart`, as for each function that dispatches. -/
structure FoldLsbPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (xs : List E) (r : E)
    (m : MachineData) : Prop where
  rt : RtPre rt S σ m
  rule : CallRule m
  ready : PoolReady σ T pool wp cell sc m.dmem
  x : EsAt m.dmem (reg m .rsi) xs
  len : (reg m .rdx).toNat = xs.length
  r : BytesAt m.dmem (reg m .rcx) r.toBytes
  result : Mapped m.dmem (reg m .rdi) 24
  tables : TablesAt m S tables
  align : ∀ t ∈ FoldLsbFn.tables, (addrOf t.1).toNat % t.2.length = 0
  vtables : VtablesAt m.dmem vtables
  index : TlsIndexAt m.dmem (addrOf inTaskTlsIndexLabel)
  inTask : WordAt m.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0
  apart : RegionsRo σ m S (rw xs sc m) ro
  scratches : ScratchPre T sc (rw xs sc m ++ ro)
  panic : PanicFree S (rw xs sc m ++ ro ++ sc.regions T) m
  rodata : RodataSafe σ pool wp T m.dmem (ro ++ [(ProverAsm.Statement.TranscriptTier.panicCountAddr, 8)])
  shared : SharedApart σ S pool wp T cell sc (rw xs sc m ++ ro) m ro
  stack : ∀ p, InRegions (sc.regions T) p → ¬ scratchRet m S p

/-- **The return of `fold_lsb`**: at RDI a `Vec<F192>` of `xs` folded at `r`. Its buffer is a fresh live block, no scratch line of a worker, unless the result is empty. The
runtime, the pool and the scratches are after one call that dispatches, and no block of the caller is gone; memory changed in the result and in what such a call may write. -/
def FoldLsbPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (xs : List E) (r : E) (m m' : MachineData) : Prop :=
  let ys := (ProverAsm.Model.Whir.Recursive.foldLsb xs.toArray r).toList
  ∃ σ' lines' ptr, DispatchRt rt σ σ' pool wp cell T sc [] lines' m m' ∧ SavedOff (RtMem σ T sc.lines m.dmem) m m' ∧ m'.df = false ∧
    SameOutside m.dmem m'.dmem (fun p ↦ DispatchMem S σ pool wp T sc m p ∨ InRange (reg m .rdi) 24 p) ∧
    VecEAt m'.dmem (reg m .rdi) ptr ys ∧ UsizeAt m'.dmem (reg m .rdi) (xs.length / 2) ∧
    (0 < xs.length / 2 → FreshD S σ σ' T sc.lines m m' ptr (24 * (xs.length / 2)) ∧
      (ptr, 24 * (xs.length / 2)) ∉ ({ sc with lines := lines' } : Scratches).blocks T)

/-- **The function's one call that may be refused**: its `malloc`. -/
def foldLsbStage [Host] (k : Nat) : Stage := allocStage k [("malloc", 18)]

/-- **The contract of `fold_lsb`**, its code at `k`, on a pool of `T` threads, the dispatcher's `WORKER_ID` at `cell`, its thread-local storage at `tb`, `SCRATCH` at its
offset `o`. -/
def FoldLsbSpec [Host] (k : Nat) (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (o : Nat) : Prop :=
  ∀ σ T pool wp (sc : Scratches) xs r, sc.tbs 0 = tb → sc.off = o →
    SpecOrStage (foldLsbStage k) (Kraken.label! Whir.WhirFoldLsb.entryLabel) (FoldLsbPre rt S σ T pool wp cell sc xs r) (FoldLsbPost rt S σ T pool wp cell sc xs r)

end

public section

/-- The form without the call's name. -/
theorem FoldLsbSpec.orAbort [Host] {k : Nat} {rt : Runtime} {S : Nat} {cell tb : BitVec 64} {o : Nat} (h : FoldLsbSpec k rt S cell tb o) {σ : RtState} {T : Nat}
    {pool wp : BitVec 64} {sc : Scratches} {xs : List E} {r : E} (h1 : sc.tbs 0 = tb) (h2 : sc.off = o) :
    ProverX64V3Clmul.Runtime.SpecOrAbort (Kraken.label! Whir.WhirFoldLsb.entryLabel) (FoldLsbPre rt S σ T pool wp cell sc xs r) (FoldLsbPost rt S σ T pool wp cell sc xs r) :=
  (h σ T pool wp sc xs r h1 h2).orAbort (allocStage_ok k [("malloc", 18)] [])

end

end ProverX64V3Clmul.Whir.FoldLsbFn
