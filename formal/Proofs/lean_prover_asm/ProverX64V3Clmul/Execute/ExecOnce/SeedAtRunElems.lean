module

public import ProverX64V3Clmul.Execute.ExecOnce.SeedAtRun
import ProverX64V3Clmul.Shim.EntryImage
import ProverAsm.Heavy

/-!
# The witness's own blocks at the call of `execute_once` (x86-64)

`ExecuteOncePre` says that some blocks hold the witness. It does not say that they are the blocks that the elements' words name (`elemsBlocks`). A word that names a buffer of
capacity `n` and length `0` is not read, so the clause leaves it free. `SeedOwn` gives the fact in the run.

- `witness_array`: the elements' 48 bytes are in the blocks that hold the witness;
- **`seed_at_run_elems`**: `seed_closed` for each buffer of the lanes' `Vec`, where the elements' own blocks are live, have no shared byte and are none of the buffer.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Layout (TablesBuilt)
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput SliceAt)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (Plan WalkState planNew maxCells Compiled)
open ProverAsm.Model.End (HeapBlock elemsBlocks elemBlocks)
open ProverAsm.Model.End.Repr (restrict_eq)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (WitnessIn)
open LeanVM.Parameters (E)

public section

variable {d : DataMem} {p : BitVec 64} {ws : List (String × List (List E))} {wb : List HeapBlock}

open ProverX64V3Clmul.Shim.EntryImage in
/-- **The elements' 48 bytes are in the blocks that hold the witness.** -/
theorem witness_array [CallShape] (hw : WitnessIn callRepr d p.toNat ws wb) {i j : Nat} (hi : i < ws.length) (hj : j < 48) :
    InRegions wb (p + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 j) := by
  refine Classical.byContradiction fun hn ↦ ?_
  have he := elem_at (hw (d.erase (p + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 j)) fun b hb k hk ↦
    get?_erase_ne fun e ↦ hn ⟨b, hb, e ▸ inRange_offset hk⟩) hi
  have hm : ProverAsm.Model.End.Repr.ElemAt _ _ _ := he
  have h1 := hm.1 j hj
  rw [restrict_eq h1, get?_erase_self] at h1
  cases h1

variable [Host] {rt : Runtime} {tb : BitVec 64} {off S0 S : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {ρ : Nat} {σ0 : RtState}
  {H0 : BitVec 64 → Prop} {m0 : MachineData}

/-- **`seed_closed` at each call in the run of `cpu::prove` from `m0`**, for each buffer of the lanes' `Vec`. `hb`: `start` built `TABLES`; `hel`: the elements' own blocks. -/
theorem seed_at_run_elems [CallShape] {Sl Sw Sc k ks ke : Nat} {seg : Bool} {Stp Cs : MachineState → Prop} (hpl : Placed ExecuteExecuteOnce.code k)
    (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke) (hcode : OnceCode)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hb : TablesBuilt m0.dmem) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hmf : program.decoded.mainFrame < maxCells)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hcs : ∀ st, Cs st → Stp st) (hca : ∀ st, AllocAbort st → Cs st) (hst : StopsOk Cs) (hset : PlanJob.StartStops AllocAbort Stp (rt.withBudget Sl) tb off m0)
    {σ : RtState} {H : BitVec 64 → Prop} {bl : List HeapBlock} {m : MachineData}
    (h : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 callRepr (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H
      x program bl seg m)
    (hel : ∀ b ∈ elemsBlocks m.dmem (reg m .rdx) 0 program.decoded.witness.length, b ∈ σ.live ∧ ¬ Meets H b ∧ b ∉ onceBuf m) :
    ∃ P : PoolSt, P.At σ tb (tb + addrOf workerIdDtpoffLabel) off m.dmem ∧
      Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ (T : Nat) (r : RtState) (t : Option Hints.GPowHdr),
        (GPowTablesAt r st.data.dmem ∧ ProverAsm.Runtime.WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧
          ∀ q, InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m.dmem) q → st.data.dmem.get? q = m.dmem.get? q) ∧
        EndAt (rt.withBudget Sl) (callOf (rt.withBudget Sl) (S + segRunFrame) σ program m)
          (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
          x.prog (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)
          (DispatchWr σ tb P m.dmem T)
          (fun R bl ↦ CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 (EntryWr tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 m.dmem σ H m (· ∈ onceBuf m)) S T r t st.data R bl ∧ TightAt R (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data)
          S T k ke ks seg r t st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨P, hP⟩ := h.pool
  obtain ⟨wb, hw, hwb⟩ := h.witness
  have hn : (program.decoded.witness.map (·.1)).length = program.decoded.witness.length := List.length_map _
  have off_ : ∀ {b : HeapBlock}, b ∈ σ.live → ¬ Meets H b → ∀ {q}, InRange b.1 b.2 q → ¬ HeldMem σ H q := fun hl hm _ hx ↦ free_off h.rt.2.2.1 hl hm hx
  refine ⟨P, hP, (seed_blocks hpl hks hke hcode hs loaded hsp hv hmf hRC hdk henv h1 h2 h3 hcs hca hst hset h hel (fun V w keep ↦ ?_) (h.tabled hb) hP).mono
    fun st a ↦ a.imp_right fun ⟨T, r, t, ht, he⟩ ↦ ⟨T, r, t, ht, ?_⟩⟩
  · -- the elements' bytes and blocks are off the shared memory
    have hsame : ∀ b ∈ wb, ∀ j < b.2, w.get? (b.1 + BitVec.ofNat 64 j) = m.dmem.get? (b.1 + BitVec.ofNat 64 j) := fun b hm j hj ↦
      keep _ (off_ (hwb b hm).1 (hwb b hm).2.1 (inRange_offset hj))
    have hlen : ∀ i < program.decoded.witness.length, ∀ b ∈ (reg m .rdx + BitVec.ofNat 64 (48 * i), 48) :: elemBlocks m.dmem (reg m .rdx + BitVec.ofNat 64 (48 * i)),
        ∀ j < b.2, w.get? (b.1 + BitVec.ofNat 64 j) = m.dmem.get? (b.1 + BitVec.ofNat 64 j) := fun i hi b hm j hj ↦ by
      rcases List.mem_cons.mp hm with rfl | hm
      · obtain ⟨c, hc, hx⟩ := witness_array hw hi hj
        exact keep _ (off_ (hwb c hc).1 (hwb c hc).2.1 hx)
      · obtain ⟨g1, g2, -⟩ := hel b (List.mem_flatMap.mpr ⟨i, List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩, hm⟩)
        exact keep _ (off_ g1 g2 (inRange_offset hj))
    have e := elems_same h.slice hlen
    rw [← e]
    exact hn ▸ witSrc_seed (c := onceCall V (rt.withBudget Sl) (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }) (fun b hm ↦ by
      have hm : b ∈ elemsBlocks w (reg m .rdx) 0 program.decoded.witness.length := hn ▸ hm
      exact (h.rt.2.2.1.2.2 b (hel b (e ▸ hm)).1).2.1) rfl (hw w hsame)
  · rw [← hn] at he
    exact endAtOf_elems.1 he

end

#guard_axioms witness_array
#guard_axioms seed_at_run_elems

end ProverX64V3Clmul.Execute.ExecOnce
