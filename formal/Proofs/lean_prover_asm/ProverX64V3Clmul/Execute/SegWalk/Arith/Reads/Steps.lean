module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Plan
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Next

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `reads`: the steps

One lemma per cut (`from_*`): from the cut under its facts (`Plan`), `ReadsSpec`'s goal, given
the goal from the cuts its walk reaches. Each is the walk (`Reads.Walks`) and, per leaf, the
edge's check (`RC.next`), a callee's contract (`At2.callS`), the bounds panic (`RC.stop`), or a
leaf the cut's facts exclude.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

/-- **The goal from cut `B`** under its facts `q`. -/
def RC.From [Host] (k : Nat) (r : RC) (B : Cut2) (q : (Nat → BitVec 64) → MachineData → Prop) :
    Prop :=
  ∀ g st, r.At k B q g st → Eventually (step1 Host.exe) (r.Goal k) st

end

public section

-- wip: the steps' sorries, removed with the last of them.
set_option warningAsError false

variable [Host] {k : Nat} {r : RC}

namespace RC

theorem from_X (H : r.Hyp k)  : r.From k X r.qX := by
  sorry

theorem from_B (H : r.Hyp k) (hX : r.From k X r.qX) : r.From k B r.qB := by
  sorry

theorem from_A (H : r.Hyp k) (hB : r.From k B r.qB) : r.From k A r.qA := by
  sorry

theorem from_M (H : r.Hyp k) (hA : r.From k A r.qA) : r.From k M r.qM := by
  sorry

theorem from_H2 (H : r.Hyp k) (hM : r.From k M r.qM) (hX : r.From k X r.qX) : r.From k H2 r.qH2 := by
  sorry

theorem from_G2 (H : r.Hyp k) (hH2 : r.From k H2 r.qH2) : r.From k G2 r.qG2 := by
  sorry

theorem from_F2 (H : r.Hyp k) (hG2 : r.From k G2 r.qG2) : r.From k F2 r.qF2 := by
  sorry

theorem from_O4 (H : r.Hyp k) (hG2 : r.From k G2 r.qG2) (hF2 : r.From k F2 r.qF2) : r.From k O4 r.qO4 := by
  sorry

theorem from_Q2 (H : r.Hyp k) (hO4 : r.From k O4 r.qO4) : r.From k Q2 r.qQ2 := by
  sorry

theorem from_C2v (H : r.Hyp k) (hQ2 : r.From k Q2 r.qQ2) : r.From k C2v r.qC2v := by
  sorry

theorem from_O3 (H : r.Hyp k) (hC2v : r.From k C2v r.qC2v) : r.From k O3 r.qO3 := by
  sorry

theorem from_V2 (H : r.Hyp k) (hO3 : r.From k O3 r.qO3) : r.From k V2 r.qV2 := by
  sorry

theorem from_C2o (H : r.Hyp k) (hM : r.From k M r.qM) (hX : r.From k X r.qX) : r.From k C2o r.qC2o := by
  sorry

theorem from_P2 (H : r.Hyp k) (hC2o : r.From k C2o r.qC2o) : r.From k P2 r.qP2 := by
  sorry

theorem from_J (H : r.Hyp k) (hP2 : r.From k P2 r.qP2) (hV2 : r.From k V2 r.qV2) : r.From k J r.qJ := by
  sorry

theorem from_H1 (H : r.Hyp k) (hJ : r.From k J r.qJ) : r.From k H1 r.qH1 := by
  sorry

theorem from_G1 (H : r.Hyp k) (hH1 : r.From k H1 r.qH1) : r.From k G1 r.qG1 := by
  sorry

theorem from_F1 (H : r.Hyp k) (hG1 : r.From k G1 r.qG1) : r.From k F1 r.qF1 := by
  sorry

theorem from_O2 (H : r.Hyp k) (hG1 : r.From k G1 r.qG1) (hF1 : r.From k F1 r.qF1) : r.From k O2 r.qO2 := by
  sorry

theorem from_Q1 (H : r.Hyp k) (hO2 : r.From k O2 r.qO2) : r.From k Q1 r.qQ1 := by
  sorry

theorem from_C1v (H : r.Hyp k) (hQ1 : r.From k Q1 r.qQ1) : r.From k C1v r.qC1v := by
  sorry

theorem from_O1 (H : r.Hyp k) (hC1v : r.From k C1v r.qC1v) : r.From k O1 r.qO1 := by
  sorry

theorem from_V1 (H : r.Hyp k) (hO1 : r.From k O1 r.qO1) : r.From k V1 r.qV1 := by
  sorry

theorem from_C1o (H : r.Hyp k) (hJ : r.From k J r.qJ) : r.From k C1o r.qC1o := by
  sorry

theorem from_P1 (H : r.Hyp k) (hC1o : r.From k C1o r.qC1o) : r.From k P1 r.qP1 := by
  sorry

theorem from_E (H : r.Hyp k) (hP1 : r.From k P1 r.qP1) (hV1 : r.From k V1 r.qV1) : r.From k E r.qE := by
  sorry

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads
