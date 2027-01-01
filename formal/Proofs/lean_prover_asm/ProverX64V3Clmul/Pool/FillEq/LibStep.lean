module

public import ProverX64V3Clmul.Pool.FillEq.Local
public import ProverAsm.Runtime.LibcWitness.DrainStep

/-! # An experiment: `fill_eq_table`'s dispatch beside an abstract `drain` -/

namespace ProverX64V3Clmul.Pool.FillEq

open NativeRustcX64 NativeRustcX64.LibStep ProverAsm.Runtime ProverX64V3Clmul.Pool

public section

/-- **`fill_eq_table`'s dispatch beside the library**, `drain` one step. -/
theorem fill_dispatchL [Host] {L : Lib} {Hm : Int64 → Host} {Out : Int64 → Int64} (U : ∀ out, Under ‹Host› (Hm out)) {k : Nat} {rt : Runtime} {S T off : Nat}
    {cell wp : BitVec 64} (hd : DrainStep.DrainSpecAt L Hm Out rt S cell off) (hS : 24 ≤ S) {σ : RtState}
    {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {vt : BitVec 64} {y : FillLayout}
    {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}
    (hp : @Placed (Hm out) Closure0Closure02.code k) (he : DrainStep.Ends (Hm out) out stop) (hout : out = Out (retOf m))
    (hA : @DispatchAt (Hm out) rt S T tbs off (fillJob y vt) cell σ lines wp o m slot priv out J₀ I stop) (hinv : FillInv y m.dmem)
    (hcell : ∀ i < 8, ¬ y.Out (cell + BitVec.ofNat 64 i) ∧ ¬ FillR y (cell + BitVec.ofNat 64 i))
    (happ : ∀ p, FillR y p → ¬ y.Out p)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off (fillJob y vt) cell σ lines 0 m slot priv stop stk mem) (FillJ y) (fun _ ↦ FillR y)
      (fillW y)) :
    Eventually L.step (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T (fillJob y vt) 0 (fillEff fieldMul y) (LateFree σ wp T tbs) rt σ tbs off lines m
        { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o := by
  have h0 := fill_confined fieldMul (cell := cell) hinv.ok fun i hi ↦ ⟨(hcell i hi).1, fun h ↦ (hcell i hi).2 (.inl h)⟩
  have hr := @fill_run (Hm out) _ hp rt _ T hS y vt cell stop
  rw [(U out).labels] at hr
  refine DrainStep.dispatchL U hd he hout hA hr
    ⟨h0.1, fun c d d' hdd ↦ h0.2.1 c d d' fun p hp ↦ hdd p (hp.imp_left .inl), fun c i hi ↦ ⟨(h0.2.2 c i hi).1, (hcell i hi).2⟩⟩
    (fun c c' _ _ hra q hw ↦ ⟨fun hw' ↦ ?_, fun hr ↦ happ q hr (FInTasks.out hw)⟩) hJ
    fun c d _ hag hm ↦ fillInv_of_mapped hinv (fun q hq ↦ hag q (.inl hq)) hm
  simp only [fillW, FInTasks] at hw hw'
  rcases hra with h | h
  · have := fLo_mono y h; omega
  · have := fLo_mono y h; omega


end

#guard_axioms fill_dispatchL

end ProverX64V3Clmul.Pool.FillEq
