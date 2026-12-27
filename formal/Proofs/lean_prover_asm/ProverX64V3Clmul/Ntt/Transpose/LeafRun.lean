module

public import ProverX64V3Clmul.Ntt.Transpose.Walks
public import Elf.X64.Sym.Cfg.AccRo
public import Elf.X64.Sym.AccFrame

/-!
# `transpose_lane_major`'s task closure: a walk's leaves, run two ways

`LeafTo k A g d R`: the walk from the cut `A` ends, and each of its leaves is a state of `R`. A step of the closure
that ends at its walk's leaves is one such fact, and it gives the run in the machine's steps (`LeafTo.steps`) and in
the steps confined to given bytes (`LeafTo.stepsIn`). For the second the walk is run again with more regions
read-only, so its writes are in the other regions only.

`Eventually.accSame`: a confined run leaves the bytes that it may not write.
-/

namespace NativeRustcX64.Sym

public section

/-- **A confined run leaves every byte outside its write set as it was.** -/
theorem _root_.Eventually.accSame [Host] {Rd Wr : BitVec 64 → Prop} {P : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1Acc Rd Wr Host.exe) P s) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s' ↦ P s' ∧ SameOutside s.data.dmem s'.data.dmem Wr) s := by
  induction h with
  | done s h => exact .done _ ⟨h, fun _ _ ↦ rfl⟩
  | step s mid h _ ih =>
    exact .step _ _ (step1Acc_frame h) fun s1 ⟨hm, hs⟩ ↦
      (ih s1 hm).monoR fun _ ⟨hp, hs'⟩ ↦ ⟨hp, fun q hq ↦ (hs' q hq).trans (hs q hq)⟩

end

end NativeRustcX64.Sym

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

@[expose] public section

/-- **The walk from the cut `A` ends at states of `R`**: from `A` at ghosts `g` and data `d`, each leaf that holds is a
state of `R`. -/
def LeafTo [Host] (k : Nat) (A : Cut2) (g : Nat → BitVec 64) (d : MachineData) (R : MachineState → Prop) : Prop :=
  ∃ lv, run code (jumpTable code) cuts A.i A.S = some lv ∧
    AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g d) k) lv ∧
      AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g d) k st' → R st') lv

end

public section

variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)} {R : MachineState → Prop}

/-- The walk's run in the machine's steps. -/
theorem LeafTo.steps (h : LeafTo k A g st.data R) (hp : Placed code k) (hA : At2 k m0 fsz Out H A P g st rel) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨lv, hw, hret, hR⟩ := h
  exact At2.walk hp hA hw hret (allOf_of_forall fun lf hlf st' hl ↦ .done _ (mem_of_allOf hR hlf st' hl))

/-- **The walk's run in confined steps**: the regions `ro` read-only, `Rd` holds every region's bytes and `Wr` those
of the regions not in `ro`. -/
theorem LeafTo.stepsIn {Rd Wr : BitVec 64 → Prop} (h : LeafTo k A g st.data R) (hp : Placed code k)
    (hA : At2 k m0 fsz Out H A P g st rel) {ro : List Nat}
    (hro : runRo code (jumpTable code) cuts A.i A.S ro = run code (jumpTable code) cuts A.i A.S)
    (hsub : ∀ r ∈ A.ro, r ∈ ro) (hin : Cut.In Rd Wr { A.toCut with ro := ro } g) :
    Eventually (step1Acc Rd Wr Host.exe) R st := by
  obtain ⟨lv, hw, hret, hR⟩ := h
  exact At2.walkRo (fun _ _ h ↦ h) hp hA hsub hin (hro.trans hw) hret
    (allOf_of_forall fun lf hlf st' hl ↦ .done _ (mem_of_allOf hR hlf st' hl))

end

end ProverX64V3Clmul.Ntt.Transpose
