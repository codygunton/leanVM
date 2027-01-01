module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.CarveEnd
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# C9.01

`Deployment.C9.Target.StateCapacity`: at directive 1038 of `prove_execution`, where the build has carved the stack into the columns' windows, the window of `q_keccak` has room for the states of all KECCAK
rows, and its bytes are mapped and not the runtime's. The row checks `BuildPre` at the build's start (118), and `XEnd` and `RtAt` at the first arrival of its thread at 1038.

The variables, and how each is read from the record:

- `rt : Runtime`: the model's runtime; its invariant is a free predicate, taken at 118 (`BuildPre`) and at 1038 (`RtAt`). `S : ℕ`: all of the thread's stack below RSP (`buildStack`).
- `σs`, `T`, `pool`, `wp`, `cell`, `tb`, `sc`, `m0`: the runtime's state, the pool and the state at 118, as `Pool.lean` chooses them.
- `a : BuildArgs`: the arguments in memory at 118 (`buildArgsOf`, `onFoot`), with the layout there.
- `σ : RtState`, `d : MachineData`: the runtime's state (`Stop.σP`) and the state at 1038.
- `g : ℕ → BitVec 64`: computed at 1038 from the registers and the words of the frame where the proof's cut has the ghosts (`endGhost`). All premises on `g` are then checks on memory.

What the theorem claims: the numbers and the window. That the window and its rest are apart is a claim, no premise. The lemmas: `buildPre_of`, and `CarveEndOf.lean`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)

@[expose] public section

def rowC9_01 : Row :=
  let code := ProverX64V3Clmul.Prove.CpuProveExecution.code
  let f := match code.head? with | some (.label l) => l | _ => ""
  let start := s!"{f}@118"; let carved := s!"{f}@1038=<{start}"
  let sizes := fun (s : Stop) ↦ s!"{usizeOf s (off (s.reg .rbx) 16)} blocks, {usizeOf s (off (off s.execPtr 56) 184)} rows"
  { id := "C9.01"
    thm := "Deployment.C9.Target.StateCapacity"
    work := ["C9.01"]
    stops := [{ id := start, sym := some f, directive := some 118 }, { id := carved, sym := some f, directive := some 1038, after := some start, sameThread := true }]
    premises := [
      { codeAt f start with name := "+ the code of prove_execution in memory" },
      buildPremise "BuildPre" start,
      .notChecked "+ BuildPre.RtPre: rt.Inv at the start (118)" "free: rt.Inv, a free predicate; the lemma buildPre_of takes it",
      endPremise "XEnd.X829" start carved fun p ↦ p.startsWith "X829" || p == "Blks",
      atHost carved "XEnd.eq_g" (fun h s ↦ letI : Host := h; decide (endGhost s 165 = addrOf ".LCPI325_1")) (fun _ _ ↦ "") "g 165 := the label's address",
      endPremise "XEnd.Blks" start carved (· == "Blks"),
      endPremise "XEnd.Or" start carved (· == "Or"),
      endPremise "XEnd.exists" start carved (· == "exists"),
      .notChecked "RtAt.Inv" "a free predicate",
      rtPrePremise "RtAt.LiveApart & RtAt.GotSlots" carved 8,
      atStop start "LanesHeld" (fun s ↦ decide (vecPtr s (s.reg .rbx) ≠ 0)) fun s ↦ s!"the lanes are at {vecPtr s (s.reg .rbx)}",
      atStop start "size" (fun s ↦ decide (usizeOf s (off (s.reg .rbx) 16) = usizeOf s (off (off s.execPtr 56) 184))) sizes,
      layoutPremise "exists" start (fun s L ↦ keccakWindowB L (usizeOf s (off (s.reg .rbx) 16))) fun s L ↦
        s!"{sizes s}, q_keccak: {(L.placements.getD LeanVM.Protocol.Verifier.qkeccak none).map fun p ↦ (p.index, p.variableCount)}"] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
