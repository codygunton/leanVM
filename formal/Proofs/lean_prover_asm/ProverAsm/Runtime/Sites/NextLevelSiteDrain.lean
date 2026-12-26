module

public import ProverAsm.Runtime.Sites.NextLevelSite

/-!
# `next_level`'s dispatch on the pool

`next_site`: the pool's `drain`, entered with `next_level`'s job, leaves the level's products (`NextPost`).
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement.Bus
open ProverAsm.Statement.Commit (off)
open Classical

public section

/-- **`next_level`'s dispatch on the pool** (directives 748 to 853): under the pool's contract for
race-free jobs, the job's contract and the claims' footprints, `drain`, entered with the job
published, the counter at `0`, the job's invariant, the runtime's state and the workers' scratches in
place, the job's bytes and its stack off them, and its stack apart from the job's bytes, leaves the
destination holding the level's products (`NextPost`, outside `DrainFrame`), the runtime gone to
some `σ'` and `lines'` (`RtStep`). -/
theorem next_site [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt S cell off) (hjob : NextLevelJobSpec rt S off cell) {y : ChunksView}
    {vt a h cp : BitVec 64} {cur : List E} {inputs : BitVec 64 → Prop} (hok : NextOk y a h cp cur inputs)
    (hcell : ∀ i < 8, ¬ y.Dst (cell + BitVec.ofNat 64 i)) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat} {T w0 : Nat} (hcg : CellsGot T tbs off) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (nextJob y vt) cell 0 w0 m ∧ NextInv y cp cur inputs m.dmem ∧
        ProverAsm.Runtime.RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, NextJ y inputs p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ NextJ y inputs p)
      (fun m m' ↦ NextPost y cur (DrainFrame S σ T lines) m m' ∧
        ∃ σ' lines', RtStep rt T tbs off σ lines σ' lines' m m') := by
  have hcur : 4 * y.len ≤ cur.length := by rw [hok.len]; omega
  have hj := hjob y vt a h cp cur inputs hok.chain hok.nw hok.rodata hok.width hok.align hcur hok.small T tbs
  intro m hP
  have hlt := hP.2.1.1.2.2.1
  obtain ⟨hu, hh, hc, hinv, hrf, his, hrs, hff, hrace, hat, hcomm⟩ :=
    ChunksView.admissible (nextVals_fits y cur hcur) hlt hcell (fun d ↦ EsAt d cp cur) inputs
  refine (hd T _ 0 w0 _ Eq _ _ _ _ _ _ _ _ _ σ tbs lines _ (fun _ ↦ True) hu (hj.in (fun _ ↦ rfl) _) hh hc hinv hrf
    his hrs hff hrace hat hcomm hcg m
    ⟨hP.1, hP.2.1, allReady_true _ _ _ _, heapPre_nil, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2,
      fun _ _ ↦ trivial⟩).mono ?_
  refine fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, hpost⟩
  refine ⟨hpc, hsp, ?_⟩
  obtain ⟨_, _, _, σ', lines', -, -, -, -, hstep, -⟩ := hpost.1
  obtain ⟨⟨cs, d, ht, rfl, hso⟩, hsv⟩ := hpost.inOrder hu hcomm
  refine ⟨⟨fun p hp ↦ ?_, hsv⟩, σ', lines', hstep⟩
  rw [hso p fun h ↦ hp (show DrainFrame S σ T lines m p from
      h.imp_right (·.imp_right (·.resolve_left id))), ChunksView.eff, ht.runClaims_loop, Nat.sub_zero]
  refine (get?_nextTasks y cur hcur hlt 0 _ m.dmem p).trans ?_
  rw [Nat.zero_add]
  have hiff := inChunks_tasks (y := y) (by rw [hok.width]; omega) p
  by_cases hD : y.Dst p
  · rw [ite_eq_left (hiff.mpr hD), ite_eq_left hD]
  · rw [ite_eq_right (fun h' ↦ hD (hiff.mp h')), ite_eq_right hD]

end

end ProverAsm.Bus.X64.Products
