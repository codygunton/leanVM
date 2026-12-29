module

public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.Execute.SegRun.Repr
public import Elf.X64.Sym.ReplaceLow
public import ProverX64V3Clmul.Pool.Basic

/-!
# Part of `LoopEnv` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.LoopEnv`:
`allOf_forall`.
-/

namespace ProverX64V3Clmul.Execute.LoopEnv

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

theorem allOf_forall {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ a ∈ l, P a) → AllOf P l
  | [], _ => trivial
  | a :: _, h => ⟨h a List.mem_cons_self, allOf_forall fun b hb ↦ h b (List.mem_cons_of_mem _ hb)⟩

end

end ProverX64V3Clmul.Execute.LoopEnv
