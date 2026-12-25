module

public import ProverAsm.Commit.X64.Within

/-!
# The step relation the closures of `run_layers` run under

`Foot`: what a closure of `run_layers` accesses is within `Rd` and `Wr`: it writes its block, its stack and its
return address; it reads these, the regions of its captures and of its shuffle table (`os`), `twiddle`'s tables, the
table of `standard(N)` and the block of its source. `Under tr S blk n sf N os src m0`: a step relation `tr` that
takes every step within some such `Rd` and `Wr`. Every step lemma of the closures is stated under it.
-/

namespace ProverAsm.Commit.X64.RunLayers

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- **What a closure accesses is within `Rd` and `Wr`**, entered at `m0` with `S` bytes of stack: its block, `n` bytes
at `blk`; the read-only regions `os`; the table of `standard(N)` at `sf`; its source's block, `n` bytes at `src`,
when there is one. -/
structure Foot [Kraken.Labels] (S : Nat) (blk : BitVec 64) (n : Nat) (sf : BitVec 64) (N : Nat)
    (os : List (BitVec 64 × Nat)) (src : Option (BitVec 64)) (m0 : MachineData) (Rd Wr : BitVec 64 → Prop) : Prop where
  sub : ∀ q, Wr q → Rd q
  blk : ∀ q, InRange blk n q → Wr q
  stk : ∀ q, scratchRet m0 S q → Wr q
  os : ∀ x ∈ os, ∀ q, InRange x.1 x.2 q → Rd q
  tabs : ∀ t ∈ tableRegions twiddleTables, ∀ q, InRange t.1 t.2 q → Rd q
  ntt : ∀ ev tb, NttAt m0.dmem sf ev tb N → ∀ r ∈ nttRegions sf ev tb N, ∀ q, InRange r.1 r.2 q → Rd q
  src : ∀ p, src = some p → ∀ q, InRange p n q → Rd q

/-- Every access is within the whole memory. -/
theorem Foot.all [Kraken.Labels] {S : Nat} {blk : BitVec 64} {n : Nat} {self : BitVec 64} {N : Nat}
    {os : List (BitVec 64 × Nat)} {src : Option (BitVec 64)} {m0 : MachineData} :
    Foot S blk n self N os src m0 (fun _ => True) fun _ => True :=
  ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial,
    fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩

/-- **A step relation a closure's run goes under**: `tr` takes every step within `Rd` and `Wr`, which hold what the
closure accesses. -/
class Under [Host] (tr : StepRel) (S : Nat) (blk : BitVec 64) (n : Nat)
    (sf : outParam (BitVec 64)) (N : outParam Nat) (os : outParam (List (BitVec 64 × Nat)))
    (src : outParam (Option (BitVec 64))) (m0 : MachineData) where
  Rd : BitVec 64 → Prop
  Wr : BitVec 64 → Prop
  lift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P
  foot : Foot S blk n sf N os src m0 Rd Wr

/-- The machine's step takes every step. -/
@[reducible] def Under.step1 [Host] {S : Nat} {blk : BitVec 64} {n : Nat} {sf : BitVec 64} {N : Nat}
    {os : List (BitVec 64 × Nat)} {src : Option (BitVec 64)} {m0 : MachineData} :
    Under (step1 Host.exe) S blk n sf N os src m0 :=
  ⟨fun _ => True, fun _ => True, fun _ _ h => Kraken.Effects.AllAcc.all h, .all⟩

end

end ProverAsm.Commit.X64.RunLayers
