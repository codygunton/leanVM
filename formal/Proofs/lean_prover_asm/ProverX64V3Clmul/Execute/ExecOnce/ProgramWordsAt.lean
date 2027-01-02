module

public import ProverX64V3Clmul.Execute.ExecOnce.ProgramWords
import ProverAsm.Heavy

/-!
# P.08 for each smaller stack of `layout_of` (x86-64)

The text of P.08 gives `layout_of` any stack `Sl` with `Sl + 3968 ≤ T`, for the stack `T` below the call. `program_words` has `T - 3968` only.

- **`ProgramCall.down`**: a call that has the stack `T` has each smaller one;
- **`program_words_at`**: so the words hold for each such `Sl`, if the library's bounds hold at the stack `Sl + 3968` (`B`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (ValidInput)
open ProverAsm.Model.End (HeapBlock ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (InCall NoneYet OrOff SetupsEnd Trace stopLabels)
open ProverX64V3Clmul.Wave0 (Completed publishedRun PublishedWords LayoutWords BuildWords)

public section

variable [Host] {r : Nat → MachineState} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc kp ke T : Nat} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}
  {Et Ep Ef : MachineState → Prop} {rt : Runtime} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {H : BitVec 64 → Prop} {m : MachineData}

/-- **A call with the stack `T` below it is one with each smaller stack.** -/
theorem ProgramCall.down [shape : ProverAsm.Model.End.Repr.CallShape] {T' : Nat} (hle : T' ≤ T) (h : ProgramCall shape rt T σ x program bl tb off H m) : ProgramCall shape rt T' σ x program bl tb off H m := by
  have hs := h.pre.1.1
  have up : ∀ {q}, scratchRet m T' q → scratchRet m T q := fun hq ↦ ProverAsm.Runtime.scratch_mono hs hle hq
  have upc : ∀ {q}, callMine T' m q → callMine T m q := fun hq ↦ hq.imp_left up
  have offr : ∀ {R : BitVec 64 → Prop} {buf : BitVec 64} {unit cap : Nat} {q : BitVec 64}, OffRun σ T unit R buf cap m q → OffRun σ T' unit R buf cap m q := fun h ↦
    ⟨h.1, h.2.1, fun hc ↦ h.2.2 (hc.imp_right (·.imp_right (·.imp_right up)))⟩
  obtain ⟨p1, p2, p3, p4, p5, p6, ⟨wbl, p7, p8⟩, p9, p10, p11, p12, p13, p14⟩ := h.pre
  obtain ⟨i1, wbl', i2, i3⟩ := h.shared.inputs
  exact {
    pre := ⟨p1.down hle, p2, p3, p4, fun b hb i hi hx ↦ p5 b hb i hi (up hx), p6, ⟨wbl, p7, fun b hb ↦ ⟨(p8 b hb).1, fun i hi hx ↦ (p8 b hb).2 i hi (up hx)⟩⟩, p9, p10, p11,
      fun q hq ↦ ⟨(p12 q hq).1, (p12 q hq).2.1, fun i hi ↦ ⟨((p12 q hq).2.2 i hi).1, fun hx ↦ ((p12 q hq).2.2 i hi).2 (up hx)⟩⟩, p13, p14⟩
    shared := {
      shared := ⟨h.shared.shared.1, fun p hp ↦ ⟨fun hx ↦ (h.shared.shared.2 p hp).1 (up hx), (h.shared.shared.2 p hp).2⟩⟩
      inputs := ⟨i1, wbl', i2, fun b hb ↦ ⟨(i3 b hb).1, (i3 b hb).2.1, fun i hi ↦ ⟨fun hx ↦ ((i3 b hb).2.2 i hi).1 (up hx), ((i3 b hb).2.2 i hi).2⟩⟩⟩
      hole := h.shared.hole
      image := { h.shared.image with held := { h.shared.image.held with
        held := fun r hr ↦ ⟨(h.shared.image.held.held r hr).1, fun q hq ↦ offr ((h.shared.image.held.held r hr).2 q hq)⟩
        cells := fun r hr ↦ ⟨(h.shared.image.held.cells r hr).1, fun q hq ↦ offr ((h.shared.image.held.cells r hr).2 q hq)⟩ } }
      off := fun q hq ↦ h.shared.off q (hq.imp_left (·.imp_left up))
      live := fun q hq ↦ h.shared.live q (hq.imp_left up) }
    apart := h.apart
    loaded := { h.loaded with off := fun q hq hx ↦ h.loaded.off q hq (hx.imp_right (·.imp_right (·.imp_right (·.imp_left upc)))) }
    tables := h.tables }

/-- **`program_words` for each stack `Sl` of `layout_of`** with `Sl + 3968 ≤ T`.  For the program in the layout `shape`. -/
theorem program_words_at_on [shape : ProverAsm.Model.End.Repr.CallShape] {Sl : Nat} (hSl : Sl + 3968 ≤ T) {y : WalkState GPow} {es : List Emit}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt (Sl + 3968) Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall shape rt T σ x program bl tb off H m) (hM : ProverX64V3Clmul.Shim.StartProgram x program)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- The serial run halts in `y`, with the instructions `es`.
    (hcomp : Completed x program y es)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- The ends of the two setups that are allowed: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`. Asked where the pool is not set up at the call.
    (hN : PoolUninit m.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) rt tb off)
    -- They are stop entries, the setup's own entry, or the places of its named ends: `topoOwn_kind`, `poolOwn_kind`.
    (ht : SetupKind (Kraken.label! topologyInitLabel) Et) (hp : PoolKind Ep) :
    PublishedCall PagesOf r Et Ep (LayoutStop r rt Sl ke) kp ke (progCtx kp rt (Sl + 3968) σ m) tb off x σ program bl m 0 H false y es := by
  have h := program_words_on hf hl hm hke hkp L E B hge h1 h2 h3 hv hρ (I.down hSl) hM hrep hcomp hr hbase h0 hN ht hp
  rwa [Nat.add_sub_cancel] at h

/-- **`program_words` for each stack `Sl` of `layout_of`** with `Sl + 3968 ≤ T`.  The C entry's layout (`shimShape`): `program_words_at_on`. -/
theorem program_words_at {Sl : Nat} (hSl : Sl + 3968 ≤ T) {y : WalkState GPow} {es : List Emit}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt (Sl + 3968) Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall ProverAsm.Model.End.Repr.shimShape rt T σ x program bl tb off H m) (hM : ProverX64V3Clmul.Shim.StartProgram x program)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- The serial run halts in `y`, with the instructions `es`.
    (hcomp : Completed x program y es)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- The ends of the two setups that are allowed: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`. Asked where the pool is not set up at the call.
    (hN : PoolUninit m.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) rt tb off)
    -- They are stop entries, the setup's own entry, or the places of its named ends: `topoOwn_kind`, `poolOwn_kind`.
    (ht : SetupKind (Kraken.label! topologyInitLabel) Et) (hp : PoolKind Ep) :
    PublishedCall PagesOf r Et Ep (LayoutStop r rt Sl ke) kp ke (progCtx kp rt (Sl + 3968) σ m) tb off x σ program bl m 0 H false y es :=
  program_words_at_on hSl hf hl hm hke hkp L E B hge h1 h2 h3 hv hρ I hM hrep hcomp hr hbase h0 hN ht hp


end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_words_at_on
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_words_at
