module

public import ProverAsm.Layout.TableFill.Drain

/-!
# `Table::fill`: `drain` on a fill's job

`fill_drain`: under the pool's contract for linearizable jobs (`DrainSpecLinearizable`) and the fills' trampolines'
(`FillJobSpec`), `drain` on a fill's job, entered with the job's invariant (`FillInv`, its `Fresh` the memory the
runtime could hand out there) and `drain`'s other premises (`FillDrainPre`), meets the kit's `DispPost` with
`FillVal`, the output's bytes `Bf` holding the windows of the height and, `TABLES` not built at the call, its 56
bytes.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout ProverX64V3Clmul.DispKit
open ProverAsm.Statement.Commit (KsAt)
open ProverAsm.Model.Witness.Tables (TableKind runRows)

@[expose] public section

section
variable [Host] {kind : TableKind} {y : FillEnv} {a : FillArgs}

/-- **`drain` on a fill's job**, in the kit's `DispPost` shape with `FillVal`.

The precondition's `StepsRealized`, the trampoline's code realizing the claims' steps, is decision 10's open item,
as the Merkle sink's `SinkStepsRealized` is. -/
theorem fill_drain {rt : Runtime} {S off : Nat} {cell : BitVec 64} (hdrain : DrainSpecLinearizable rt S cell off)
    (hjob : FillJobSpec rt S off cell) {v : TableVtable} (hk : (v, kind) ∈ tableKinds)
    {T : Nat} {tbs : Nat → BitVec 64} {vt : BitVec 64} {w0 : Nat}
    {Bf : BitVec 64 → Prop} {σ : RtState} {lines : Nat → BitVec 64 × Nat}
    (hcg : CellsGot T tbs off) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (fillJob kind y.data vt a.height) cell 0 w0 m ∧
        FillDrainPre rt S T tbs off cell kind y a Bf σ lines m ∧
        StepsRealized rt S T tbs off (fillJob kind y.data vt a.height) cell fillWords [] (fillSteps kind a)
          (fun _ ↦ ()) (FillSame kind y a (RtMem σ T lines m.dmem) m.dmem)
          (FillInv kind y a (RtMem σ T lines m.dmem) m.dmem) (FillJ kind y a) (fun _ _ ↦ True) (fun _ ↦ False)
          σ lines gPowBlocks m)
      (fun m m' ↦ DispPost (S + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8) Bf rt σ T tbs
        off lines (FillVal kind a T) m m') := by
  intro m ⟨hdp, ⟨hinv, hheap, hrt, htls, hoff, hnj, hT56, hcell, hal, hcnt, hBf⟩, hreal⟩
  have hl : FillLayout kind a := FillLayout.of_columnsOut hinv.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨B, P, W, R, hu, hjs, hhr, hcf, hif, hrs, his, hrsm, hff, hL, hlin⟩ :=
    fillJob_admissible hjob hk T tbs y vt a (RtMem σ T lines m.dmem) m.dmem hl hT56 hcell hal
  refine (hdrain T _ 0 w0 _ _ B P W R fillWords [] Unit (fillSteps kind a) (fun _ ↦ ()) _ _ _ _ _ σ tbs lines
    gPowBlocks (RtMem σ T lines m.dmem) hu hjs hhr hcf hif hrs his hrsm hff hL (fun _ h ↦ nomatch h) hlin hcg m
    ⟨hdp, hinv, hinv, allReady_true _ _ _ _, hheap, hrt, htls, hoff, hnj, fun p h hj ↦ hcnt p (.inl hj) h, hreal,
      fun _ h ↦ h⟩).mono ?_
  rintro st (⟨hpc, hsp, ⟨cs, π, d, σ', lines', ht, hp, hs, hso, hst, hjh, -, -⟩, hsv, hdf⟩ | hstop)
  swap
  · exact .inr hstop
  have hstk : ∀ q, scratch m (S + drainFrame) q →
      ¬ FillJ kind y a q ∧ ¬ InRegions (gPowBlocks m.dmem) q ∧ ¬ RtMem σ T lines m.dmem q := fun q hq ↦ by
    have hr : scratchRet m (S + drainFrame) q := Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _)
    refine ⟨hnj q hr, fun ⟨b, hb, hin⟩ ↦ hheap.2 b hb q hin hr, ?_⟩
    obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hr
    exact not_rtMem (hoff _ (.inr hr)) (hdp.1.2.2 j hj)
  obtain ⟨hso', hval⟩ := fill_core (X := fun q ↦ scratch m (S + drainFrame) q ∨
      InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q) hinv hheap.1 hrt htls (fun p h ↦ hoff p (.inl h))
    (fun p hp ↦ hp.elim (hstk p) fun h ↦ ⟨fun hj ↦ hcnt p (.inl hj) h, fun hb ↦ hcnt p (.inr (.inl hb)) h,
      fun hr ↦ hcnt p (.inr (.inr hr)) h⟩) hT56 hBf ht hp hs
    (fun q hq ↦ hso q fun h ↦ hq (by
      rcases h with h | h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact h.elim
      · exact .inr h)) hjh
  exact .inl ⟨hpc, hsp, hsv, hdf, σ', lines', hst, fun q hq ↦ hso' q fun h ↦ hq (by
    rcases h with (h | h) | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))), hval⟩

end

end

end ProverAsm.Layout.TableFill
