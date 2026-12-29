module

public import ProverAsm.Model.Segments.LinkBound
public import ProverX64V3Clmul.Runtime.FailStopDef
public import ProverX64V3Clmul.Execute.WalkMem.Contract

/-!
# Part of `Handler` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.WalkMem.Handler`:
`Ctx`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Plan Stop)
open ProverX64V3Clmul.Hints

@[expose] public section

/-- **A call of `walk::<Mem>`**: the kit, the runtime and the callees' stack `S`, the entry state
`m0`, the plan, its program, its layout `ph`, the stop; and the pc `pc` of the pass the loop is in,
if its words are in place (`Ctx.pcWords`, `Held.pcAt`): `none` in the head's tests, which write
them, `some` the pc from there to the pass's end. -/
structure Ctx where
  K : MemWalkKit
  rt : Runtime
  S : Nat
  m0 : MachineData
  plan : Plan
  prog : LeanIsaProgram
  ph : PlanHdr
  stop : Stop
  pc : Option Nat

end

end ProverX64V3Clmul.Execute.WalkMem
