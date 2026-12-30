module

public import ProverAsm.Contract.Prove.ColdArms
public import ProverAsm.Layout.X64.Build.Hole
public import ProverAsm.Layout.X64.Build.S4.Fills
public import ProverAsm.Contract.Prove.ColdRun
import ProverAsm.Heavy

/-!
# The start with no pool, with the hole owned

The build leaves the hole alone (`HoleKept`, in `BuildPostTabs`). As for a pool that is set up (`WarmStart.nested`), the
proof takes the run at the
runtime `holeRt rt m.dmem`, which also owns the hole's bytes that are unmapped at the start `m`. Here the start's facts
are moved there:

- `ColdAt.hole_owned`: the process with no pool;
- `WarmStartAt.hole_owned`: the start's facts, for each pool.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build ProverX64V3Clmul.Runtime
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

public section

section
variable [Kraken.Labels] {I : Image} {rt : Runtime} {σ : RtState} {tb : BitVec 64} {off : Nat} {line : BitVec 64 × Nat}
    {m : MachineData}

/-- **A process with no pool, with the hole owned.** -/
theorem ColdAt.hole_owned (h : ColdAt I rt σ tb off line m) : ColdAt I (holeRt rt m.dmem)
    (withHole σ m.dmem) tb off line m :=
  have hn : ∀ q, HoleFree m.dmem q → (m.dmem.get? q).isNone := fun _ h ↦ h.2
  { h with
    run := rtAt_withHole h.run hn
    scratch := tlsScratch_hole h.scratch hn
    image := fun r hr ↦ ⟨(h.image r hr).1, fun q hq ↦
      ⟨not_own_withHole hn (BarFix.mapped (h.image r hr).1 hq) ((h.image r hr).2 q hq).1, ((h.image r hr).2 q hq).2⟩⟩ }

end

section
variable [Host] {cold : Option Nat} {rt : Runtime} {S : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {prog
    : LeanIsaProgram}
  {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {T : Nat} {pool wp : BitVec 64} {sc : Scratches}
      {m : MachineData}

/-- **The start's facts, with the hole owned.** -/
theorem WarmStartAt.hole_owned (F : WarmStartAt cold rt S σ tb tlsOff prog img steps a T pool wp sc m) :
    WarmStartAt cold (holeRt rt m.dmem) S (withHole σ m.dmem) tb tlsOff prog img steps a T pool wp sc m :=
  have hn : ∀ q, HoleFree m.dmem q → (m.dmem.get? q).isNone := fun _ h ↦ h.2
  { F with
    frame := ⟨F.frame.low, F.frame.top, F.frame.map, fun i hi ↦ by
      have hin : InRange (rspOf m - BitVec.ofNat 64 8) (2888 + 8) (ProverAsm.Statement.Commit.off
          (rspOf m - BitVec.ofNat 64 8) i) :=
        ProverAsm.Runtime.inRange_add hi
      exact not_own_withHole hn (F.frame.isSome F.runtime.1 F.eight hin) (F.frame.own i hi), F.frame.got, F.frame.live⟩
    runtime := rtPre_withHole F.runtime
    image := fun r hr ↦ ⟨(F.image r hr).1, fun q hq ↦
      ⟨not_own_withHole hn (BarFix.mapped (F.image r hr).1 hq) ((F.image r hr).2 q hq).1, ((F.image r hr).2 q hq).2⟩⟩
    tables := ⟨fun i hi ↦ not_own_withHole hn (BarFix.mapped (F.image _ (Obj.region (tb := tb) (o := .static
        (gPowTablesLabel, 56))
      (by decide +kernel : (Obj.static (gPowTablesLabel, 56)).In proveImageAll))).1 (ProverAsm.Runtime.inRange_add hi))
          (F.tables.1 i hi), F.tables.2⟩
    regions := regions_hole F.regions (fun r hr i hi ↦ ((F.mine hr).2.2 _ (ProverAsm.Runtime.inRange_add hi)).some) hn
    ready := poolAtStart_hole F.ready hn
    places := fun hT ↦ ⟨(F.places hT).start, (F.places hT).lines, (F.places hT).cells, (F.places hT).words⟩
    placed := ⟨F.placed.scratch, F.placed.starts, F.placed.tables, F.placed.buffers⟩ }

end

end

#guard_axioms WarmStartAt.hole_owned

end ProverAsm.Contract.Prove.EntryImage
