module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Hints.ClosureAll
public import ProverX64V3Clmul.Hints.Dlog.Spec

/-!
# `bounded_dlog` from the allocator and `TABLE`'s `Once` (x86-64)

`dlog_run_all`: `bounded_dlog` under a run `C`, `TABLE` found published or built by the call, from the moves at the `Once` word
(`TableRun`); `dlog_spec_all`: its contract in the program's own run, from `Once::call`'s.
-/

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Statement.TranscriptTier
open DlogProof (DlogIn DlogOut dlogStack)

public section

/-- The code that `bounded_dlog` runs, each function placed. -/
structure DlogPlaced [Host] : Prop extends ClosurePlaced where
  dlog : ∃ k, Placed ProverX64V3Clmul.Execute.HintsBoundedDlog.code k
  init : ∃ k, Placed ProverX64V3Clmul.Execute.HintsGPowClosure0.code k

variable [Host] {S : Nat}

/-- **`bounded_dlog` under the run `C`**, given the moves at `TABLE`'s `Once` word, `S` bytes of stack for the closure. -/
theorem dlog_run_all {C : RunCfg} {V : TableView} (P : DlogPlaced) (hC : C.Ok) (hS : C.rt.budget + 1584 ≤ S) (T : TableRun C V S)
    (σ : RtState) (tb : Option GPowHdr) :
    C.FnS AllocAbort (dlogStack S) (Kraken.label! boundedDlogLabel) (DlogIn C V S σ tb)
      (fun m m' ↦ m'.df = false ∧ ∃ σ' h, DlogOut C V S σ σ' tb h m m') := by
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := And.intro P.dlog P.init
  exact DlogProof.dlog_run hC h1 T
    (Init.table_init_run hC h2 T fun C' h' hb ↦ closure_in P.toClosurePlaced h' (by rw [hb]; exact hS)) σ tb

/-- **`bounded_dlog` meets its contract** in the program's own run, given `Once::call`'s. -/
theorem dlog_spec_all {rt : Runtime} (P : DlogPlaced) (hC : (seqCfg rt).Ok) (hS : rt.budget + 1584 ≤ S)
    (honce : OnceCallSpec rt (S + closureFrame)) : DlogSpec rt (Init.initStack S) := by
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := And.intro P.dlog P.init
  exact DlogProof.dlog_spec hC h1 h2 honce fun C' h' hb ↦ closure_in P.toClosurePlaced h' (by rw [hb]; exact hS)

end

#guard_axioms dlog_run_all
#guard_axioms dlog_spec_all

end ProverX64V3Clmul.Hints
