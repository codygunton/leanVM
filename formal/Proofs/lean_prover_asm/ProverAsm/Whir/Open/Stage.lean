module

public import ProverAsm.Contract.Prove.Cut
public import ProverAsm.Contract.Whir.X64
public import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked
import ProverAsm.Heavy

/-!
# The opening's named ends (x86-64)

`openStage`: the allocations of `open_batch_mixed_whir_stacked`, by their names and through a register, the functions that it calls, and the claims of the recursive prover's jobs. A stretch of the code ends
at its next cut or at a refused allocation of this stage.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)

set_option Elab.async false

@[expose] public section

/-- **The opening's stage**, its code at `k`. `calls` are the calls by which a claim of the recursive prover's jobs can fail. The opening's own jobs allocate nothing. The recursive prover has the C library's end too (`dtorsOf`). -/
def openStage [Host] (k : Nat) (calls : List LibSite) : Stage :=
  { stageOf code k 0 code.length with libs := allocsOf code k 0 code.length ++ regAllocsOf code k, disps := [⟨Kraken.label! recursiveLabel, calls⟩] }

end

public section

variable [Host] {k : Nat} {calls : List LibSite}

/-- **A call of `malloc` by its name** is one of the stage's. -/
theorem malloc_site {i : Nat} (h : (i, some "malloc@GOTPCREL") ∈ callsIn code 0 code.length) : LibSite.c "malloc" (Host.addrOf (k + (i + 1))) RefusedExit ∈ (openStage k calls).libs :=
  List.mem_append_left _ (List.mem_filterMap.mpr ⟨(i, "malloc@GOTPCREL"), List.mem_map.mpr ⟨_, h, rfl⟩, rfl⟩)

/-- The two calls of `malloc` in the ring switch. -/
theorem ring_mallocs : ∀ e ∈ [89, 167], ∃ exit, LibSite.c "malloc" (Host.addrOf (k + e)) exit ∈ (openStage k calls).libs ∧ ∀ st, FailStop st → exit st := fun e he ↦ by
  have h1 : ((88, some "malloc@GOTPCREL") : Nat × Option Label) ∈ callsIn code 0 code.length := by decide +kernel
  have h2 : ((166, some "malloc@GOTPCREL") : Nat × Option Label) ∈ callsIn code 0 code.length := by decide +kernel
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨_, malloc_site h1, fun _ h ↦ .inl h⟩
  · exact ⟨_, malloc_site h2, fun _ h ↦ .inl h⟩

end

end ProverAsm.Whir.Open
