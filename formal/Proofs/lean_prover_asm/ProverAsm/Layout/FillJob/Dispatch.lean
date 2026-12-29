module

public import ProverAsm.Layout.FillJob.Tramp.Window
public import ProverAsm.Heavy

/-!
# A fill's dispatch from the pool's one contract (x86-64)

`fill_dispatch`: the dispatch of a table's fill's job (`fillJob kind`) under `DrainSpecMachine`, from its trampoline's
confined claims (`ClaimRunIn`), from the opening of the dispatch to the end of the site's wait. One proof for the five
fills: the claims are confined to their rows of the windows (`fill_confined`), rows of disjoint ranges are apart
(`fillW_apart`), the windows are off what the claims read (`fillW_not_rd`), and the invariant needs only what the
claims read and the windows mapped (`fillInv_transfer`).
-/

namespace ProverAsm.Contract.Layout

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Witness.Tables (TableKind)

public section

section
variable [Kraken.Labels] {kind : TableKind} {y : FillEnv} {a : FillArgs} {tb : List (BitVec 64 × Nat)} {d : DataMem}

theorem FillInv32.layout (h : FillInv32 kind y a tb d) : FillLayout kind a :=
  FillLayout.of_columnsOut h.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- **A window of the height is one of the job's bytes.** -/
theorem FillInv32.win_bytes (h : FillInv32 kind y a tb d) {p : BitVec 64} (hp : InRegions (fillColRegions kind a) p) :
    FillBytes kind y a tb p :=
  .inl (.inl (FillTramp.fillColRegions_regions h.layout h.2.2.2.2.1 hp))

/-- **The claims write nothing that a claim reads.** -/
theorem fillW_not_rd (h : FillInv32 kind y a tb d) {c : Claim} {p : BitVec 64} (hp : fillW kind a c p) :
    ¬ FillRd kind y a tb p := by
  have hw : InRegions (fillColRegions kind a) p := fillW_windows hp
  rintro (hr | hb | hg)
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hw hr
  · exact (h.2.2.2.2.2.2.2.2.1.not_blocks hb).2 hw
  · exact hg.not_apart (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p hw)

end

/-- **A fill's dispatch from the pool's one contract**, from the opening of the dispatch to the end of the site's
wait. -/
theorem fill_dispatch [Host] {Stp : MachineState → Prop} {rt : Runtime} {S T off : Nat} {cell wp : BitVec 64}
    {kind : TableKind} {y : FillEnv}
    {vt : BitVec 64} {a : FillArgs} {tb : List (BitVec 64 × Nat)}
    (hrun : ClaimRunIn rt S T (fillJob kind y.data vt a.height) cell (FillInv32 kind y a tb) (FillBytes kind y a tb)
      (fillEff kind a) (fillW kind a) (fun _ ↦ FillRd kind y a tb) Stp)
    (hd : DrainSpecMachine rt S cell off) {σ : RtState} {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat}
    {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I : MachineState → Prop}
    (hA : DispatchAt rt S T tbs off (fillJob kind y.data vt a.height) cell σ lines wp o m slot priv out J₀ I Stp)
    (hinv : FillInv32 kind y a tb m.dmem)
    (hcell : ∀ i < 8, ¬ FillBytes kind y a tb (cell + BitVec.ofNat 64 i) ∧ ¬ CallGot (cell + BitVec.ofNat 64 i))
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off (fillJob kind y.data vt a.height) cell σ lines 0 m slot priv Stp stk
      mem) (FillBytes kind y a tb) (fun _ ↦ FillRd kind y a tb) (fillW kind a)) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T (fillJob kind y.data vt a.height) 0 (fillEff kind a) (LateFree σ wp T tbs) rt σ tbs off
        lines m { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o := by
  have h0 := fill_confined (cell := cell) hinv.layout fun i hi h ↦ (hcell i hi).1 (hinv.win_bytes h)
  have hrd : ∀ {p}, FillRd kind y a tb p → FillBytes kind y a tb p ∨ CallGot p := fun h ↦
    h.elim (fun h ↦ .inl (.inl (.inr h))) fun h ↦ h.imp_left .inr
  exact hrun.dispatch hd hA
    ⟨h0.1, fun c d d' hdd ↦ h0.2.1 c d d' fun p hp ↦ hdd p (hp.imp_left False.elim),
      fun c i hi ↦ ⟨(h0.2.2 c i hi).1, fun h ↦ (hrd h).elim (hcell i hi).1 (hcell i hi).2⟩⟩
    (fun c c' _ _ hra q hw ↦ ⟨fillW_apart hinv.layout hra hw, fillW_not_rd hinv hw⟩) hJ
    fun c d _ hag hm ↦ fillInv_transfer hinv (fun p hp ↦ hag p (.inl (hp.imp_right .inl)))
      fun p hp ↦ hm p (hinv.win_bytes hp)

#guard_axioms fill_dispatch

end

end ProverAsm.Contract.Layout
