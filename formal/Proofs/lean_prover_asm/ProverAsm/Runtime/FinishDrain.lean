module

public import ProverAsm.Runtime.FinishSite

/-!
# `segments::finish`'s dispatches under the pool's contract

`finishFixups_site`, `finishCounts_site`: under the pool's dispatch contract and the trampoline's (`JobSpec`), `drain`
leaves each element's words as the element alone leaves them, and every other byte as it was, outside the scratch stack
and the counter. `finishFixups_site_env`, `finishCounts_site_env` instantiate the job's invariant.
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open Classical

public section

/-- **`finish`'s fixups**: under the pool's contract for race-free jobs and the trampoline's
contract (from the job's invariant `Inv`, which reads no segment's words, and a stack apart from the
job's bytes `J`), `drain`, entered with the job published, the counter at `0`, the invariant
holding, the runtime's state and the workers' scratches in place, the job's bytes and its stack off
them (`OffRt`), and its stack apart from `J`, leaves each segment's words as its fixups leave them
(`FinishFixupsPost`). `finishFixups_site_env` instantiates the invariant. -/
theorem finishFixups_site [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt S cell off) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat}
    {T w0 w L : Nat} (hw : 0 < w) {data vt : BitVec 64} {fx : Nat → List (BitVec 64 × Nat)}
    (hf : FixupsApart fx L cell) {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    (hinv : InvFrame Inv (fixupsW fx w L))
    (hjob : JobSpec rt S T tbs off (finishFixupsJob data vt w L) cell Inv J
      (fun _ _ ↦ True) (regionsEff (fixupsTask fx w L) ((L + w - 1) / w)) Eq (fun _ ↦ []))
    (hcg : CellsGot T tbs off) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (finishFixupsJob data vt w L) cell 0 w0 m ∧ Inv m.dmem ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ J p)
      (fun m m' ↦ FinishFixupsPost fx L S σ T lines m m' ∧
        ∃ σ' lines', RtStep rt T tbs off σ lines σ' lines' m m') := by
  have ht := (segs_taskRegions hf).ranges (chunks_disjoint w L) ((L + w - 1) / w)
  intro m hP
  refine (regions_site_rt hd rfl ht hinv hjob hcg m hP).mono ?_
  refine fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, ⟨hpost, hsv⟩, hrt⟩
  exact ⟨hpc, hsp, ⟨fixupsBytes_of_tasksRun hw hf hpost, hsv⟩, hrt⟩

/-- **`finish`'s fixups, from their environment**: `finishFixups_site` with the job's invariant
`FixupsInv` and the job's bytes `FixupsLayout.J`. -/
theorem finishFixups_site_env [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt S cell off) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat}
    {T w0 : Nat} {F : FixupsLayout} (hw : 0 < F.w) {vt : BitVec 64}
    {fx : Nat → List (BitVec 64 × Nat)} (hf : FixupsApart fx F.L cell)
    (hjob : JobSpec rt S T tbs off (finishFixupsJob F.data vt F.w F.L) cell (FixupsInv fx F) (F.J fx)
      (fun _ _ ↦ True) (regionsEff (fixupsTask fx F.w F.L) ((F.L + F.w - 1) / F.w)) Eq
      (fun _ ↦ []))
    (hcg : CellsGot T tbs off) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (finishFixupsJob F.data vt F.w F.L) cell 0 w0 m ∧
        FixupsInv fx F m.dmem ∧ RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, F.J fx p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ F.J fx p)
      (fun m m' ↦ FinishFixupsPost fx F.L S σ T lines m m' ∧
        ∃ σ' lines', RtStep rt T tbs off σ lines σ' lines' m m') :=
  finishFixups_site hd hw hf (fixupsInv_frame fx F) hjob hcg

/-- **`finish`'s count pass**: under the pool's contract for race-free jobs and the trampoline's
contract (from the job's invariant `Inv`, which reads no count, and a stack apart from the job's
bytes `J`), `drain`, entered with the job published, the counter at `0`, the invariant holding, the
runtime's state and the workers' scratches in place, the job's bytes and its stack off them
(`OffRt`), and its stack apart from `J`, makes every pc's counts serial (`FinishCountsPost`).
`finishCounts_site_env` instantiates the invariant. -/
theorem finishCounts_site [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt S cell off) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat}
    {T w0 K P : Nat} {data vt tot : BitVec 64} {seg : Nat → BitVec 64}
    (hc : CountsApart tot seg K P cell) {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    (hinv : InvFrame Inv (countsW tot seg K P))
    (hjob : JobSpec rt S T tbs off (finishCountsJob data vt P) cell Inv J
      (fun _ _ ↦ True) (regionsEff (countsTask tot seg K P) ((P + 4096 - 1) / 4096)) Eq
      (fun _ ↦ []))
    (hcg : CellsGot T tbs off) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (finishCountsJob data vt P) cell 0 w0 m ∧ Inv m.dmem ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ J p)
      (fun m m' ↦ FinishCountsPost tot seg K P S σ T lines m m' ∧
        ∃ σ' lines', RtStep rt T tbs off σ lines σ' lines' m m') := by
  have ht := (slots_taskRegions hc).ranges (chunks_disjoint 4096 P) ((P + 4096 - 1) / 4096)
  intro m hP
  refine (regions_site_rt hd rfl ht hinv hjob hcg m hP).mono ?_
  refine fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, ⟨hpost, hsv⟩, hrt⟩
  exact ⟨hpc, hsp, ⟨countsBytes_of_tasksRun hc hpost, hsv⟩, hrt⟩

/-- **`finish`'s count pass, from its environment**: `finishCounts_site` with the job's invariant
`CountsInv` and the job's bytes `CountsLayout.J`. -/
theorem finishCounts_site_env [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt S cell off) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat}
    {T w0 : Nat} {vt : BitVec 64} {C : CountsLayout} (hc : CountsApart C.tot C.seg C.K C.P cell)
    (hjob : JobSpec rt S T tbs off (finishCountsJob C.data vt C.P) cell (CountsInv C) C.J
      (fun _ _ ↦ True) (regionsEff (countsTask C.tot C.seg C.K C.P) ((C.P + 4096 - 1) / 4096)) Eq
      (fun _ ↦ []))
    (hcg : CellsGot T tbs off) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (finishCountsJob C.data vt C.P) cell 0 w0 m ∧ CountsInv C m.dmem ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, C.J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ C.J p)
      (fun m m' ↦ FinishCountsPost C.tot C.seg C.K C.P S σ T lines m m' ∧
        ∃ σ' lines', RtStep rt T tbs off σ lines σ' lines' m m') :=
  finishCounts_site hd hc (countsInv_frame C) hjob hcg

end

end ProverAsm.Runtime
