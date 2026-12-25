module

public import ProverAsm.Commit.X64.Within
public import ProverAsm.Commit.X64.RunLayers.Under

/-!
# What `run_layers` reads and writes

`RunLayersRd`: the bytes `run_layers` reads, entered at `m`; it writes the buffer, its stack and its return address.
`DriverRun tr S a m0`: a step relation `tr` that takes every step within some `Rd` and `Wr` that hold these. Every
step lemma of the driver is stated under it.
-/

namespace ProverAsm.Commit.X64.RunLayers

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- **What `run_layers` reads**, entered at `m` with `S` bytes of stack: the buffer, its stack and return address, its
stack arguments, the source, the live rows, the table of `standard(dim)` at RDI, its tables and its closures', and
`memcpy`'s slot. -/
def RunLayersRd [Kraken.Labels] (S : Nat) (a : RunLayersArgs) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange a.bufPtr (8 * a.buf.length) q ∨ scratchRet m S q ∨ InRange (runLayersArgs m).1 (runLayersArgs m).2 q ∨
    (∃ p xs, a.src = some (p, xs) ∧ InRange p (8 * xs.length) q) ∨
    (∃ p rs, a.live = some (p, rs) ∧ InRange p (8 * rs.length) q) ∨
    (∃ ev tb, NttAt m.dmem (reg m .rdi) ev tb a.dim ∧ ∃ r ∈ nttRegions (reg m .rdi) ev tb a.dim, InRange r.1 r.2 q) ∨
    (∃ t ∈ tableRegions runLayersTables, InRange t.1 t.2 q) ∨ InRange (gotAddr "memcpy") 8 q

/-- **A step relation the driver's run goes under**: `tr` takes every step within `Rd` and `Wr`, which hold what
`run_layers` accesses. -/
class DriverRun [Host] (tr : StepRel) (S : Nat) (a : RunLayersArgs) (m0 : MachineData) where
  Rd : BitVec 64 → Prop
  Wr : BitVec 64 → Prop
  lift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P
  sub : ∀ q, Wr q → Rd q
  rd : ∀ q, RunLayersRd S a m0 q → Rd q
  wr : ∀ q, InRange a.bufPtr (8 * a.buf.length) q ∨ scratchRet m0 S q → Wr q

/-- The machine's step takes every step. -/
@[reducible] def DriverRun.step1 [Host] {S : Nat} {a : RunLayersArgs} {m0 : MachineData} :
    DriverRun (step1 Host.exe) S a m0 :=
  ⟨fun _ => True, fun _ => True, fun _ _ h => Kraken.Effects.AllAcc.all h, fun _ _ => trivial, fun _ _ => trivial,
    fun _ _ => trivial⟩

end

end ProverAsm.Commit.X64.RunLayers
