module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Handlers
public import ProverX64V3Clmul.Hints.Dlog.Spec
public import ProverX64V3Clmul.Hints.Find.Spec
public import ProverX64V3Clmul.Hints.Init
public import ProverX64V3Clmul.Hints.Closure

/-!
# `SegWalkCallees`' `dlog` and `find` from the `TABLE` closure and `Once::call`

NOT A CLOSED WORKER LINK. `SegWalkCallees.dlog` (`DlogSpec rt Sd`, `Sd + dlogFrame = S`) and `.find`
(`FindSpec rt T`, `T + findFrame = S`) from the machine proofs that exist, in the chain
`closure_spec` (`TableClosureSpec`) → `table_init_spec` (`TableInitSpec`, needs `OnceCallSpec`, the
runtime's `RuntimeContracts` third conjunct, at every budget) → `dlog_spec` → `find_spec`.
Owner: ProofC12Alloc (WorkerSite-3); consumer: the worker line's composition. The hypotheses left, each
with its producer: `Placed` (host placement), `DfKept` (`Elf.X64.Frame`), `GPowNewAllocSpec`,
`InsertAllocSpec` (`b-gpow`/`CpuHints2`, `Hints.Contract`), `MemcpySpec` (`Contracts`), `Field.Inv`'s spec (lane A),
`OnceCallSpec` (`RuntimeContracts.2.2`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker.SiteHints

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Hints ProverX64V3Clmul.Hints.Init

public section

variable [Host] {rt : Runtime}

/-- **`SegWalkCallees.dlog`** from `TableInitSpec`: `bounded_dlog` takes `initFrame` more than the
initializer. -/
theorem dlog_of_init {k : Nat} {Sc S : Nat} (hp : Placed ProverX64V3Clmul.Execute.HintsBoundedDlog.code k)
    (hdk : DfKept) (hinit : TableInitSpec rt Sc) (hS : Sc + initFrame + dlogFrame = S) :
    ∃ Sd, Sd + dlogFrame = S ∧ DlogSpec rt Sd :=
  ⟨Sc + initFrame, hS, ProverX64V3Clmul.Hints.DlogProof.dlog_spec hp hdk hinit⟩

/-- **`SegWalkCallees.find`** from `DlogSpec`: `GPow::find` takes `findFrame` more than `bounded_dlog`. -/
theorem find_of_dlog {k : Nat} {Sd S : Nat} (hp : Placed ProverX64V3Clmul.Execute.GPowFind.code k)
    (hdk : DfKept) (hd : DlogSpec rt Sd) (hS : Sd + dlogFrame + findFrame = S) :
    ∃ T, T + findFrame = S ∧ FindSpec rt T :=
  ⟨Sd + dlogFrame, hS, ProverX64V3Clmul.Hints.FindProof.find_spec hp hdk hd⟩

/-- **`TableInitSpec`** from `Once::call`'s contract and the closure's. -/
theorem tableInit_of_once {k : Nat} {Sc : Nat}
    (hp : Placed ProverX64V3Clmul.Execute.HintsGPowClosure0.code k) (hdk : DfKept)
    (honce : OnceCallSpec rt (Sc + closureFrame)) (hcl : TableClosureSpec rt Sc) :
    TableInitSpec rt (Sc + closureFrame + onceFrame) :=
  ProverX64V3Clmul.Hints.Init.table_init_spec hp hdk honce hcl

end

end ProverX64V3Clmul.Execute.SegRun.Worker.SiteHints
