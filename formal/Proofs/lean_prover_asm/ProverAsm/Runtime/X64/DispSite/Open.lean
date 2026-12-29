module

public import ProverAsm.Runtime.X64.DispSite.Cfg
public import ProverAsm.Runtime.PoolCarry
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.ThereOf
public import ProverX64V3Clmul.Mle.FillTab.Claims
public import ProverX64V3Clmul.Trace.Append.Body.Dispatch

/-!
# A pool's dispatch inlined in a function: from the publication to the opening (x86-64)

- `Pt`: what a dispatch needs before the publication: the function's entry (`EntryOk`), what changed since
(`CallSince`), the runtime, the pool
  between two dispatches, the frame at `F` and the stack below it.
- `Pt.pool_byte`: the pool's bytes there.
- `AtOpen`, `at_open`: the store that opens the dispatch, reached by the publication (`pub_run`).
-/

namespace ProverAsm.Runtime.X64.DispSite

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Trace.Append.Body (stack_since)

@[expose] public section

/-- What a dispatch reads and nobody writes: the statics, the words of the threads' code, the entry in the job's
vtable, `GLOBAL_PANIC_COUNT`. -/
def ReadOnly [Kraken.Labels] (cell : BitVec 64) (vt : Label) (q : BitVec 64) : Prop :=
  DispatchStatics cell q ∨ ThreadRo q ∨ InRange (addrOf vt + BitVec.ofNat 64 vtableCall) 8 q ∨ InRange
      (addrOf globalPanicCountLabel) 8 q

/-- A byte of the frame's words that the publication writes. -/
def FrW (C : SiteC) (F : BitVec 64) (q : BitVec 64) : Prop := ∃ s ∈ C.frW, InRange (F + BitVec.ofNat 64 s.1) s.2 q

end

public section

section
variable [Kraken.Labels] {C : SiteC} {rt : Runtime} {S Sd : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell F : BitVec
    64} {sc : Scratches}
  {mE s : MachineData} {rs : List (BitVec 64 × Nat)} {l : Nat → BitVec 64 × Nat} {q : BitVec 64}

omit [Kraken.Labels] in
theorem frW_frame (hC : C.Ok) (hq : FrW C F q) : InRange F C.N q := by
  obtain ⟨x, hx, hin⟩ := hq
  exact BarFix.sub hin (hC.frW x hx).1 hC.size

end

section
variable [Host] {C : SiteC} {k : Nat} {rt : Runtime} {S Sd : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell F : BitVec
    64} {sc : Scratches}
  {mE : MachineData} {rs : List (BitVec 64 × Nat)} {l : Nat → BitVec 64 × Nat} {s : MachineState}

end

end

end ProverAsm.Runtime.X64.DispSite
