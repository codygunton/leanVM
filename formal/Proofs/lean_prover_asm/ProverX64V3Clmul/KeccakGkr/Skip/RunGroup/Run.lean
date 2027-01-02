module

public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Templates
public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.CofStep
import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.PassRun
import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.PassValue
import ProverAsm.Heavy

/-!
# `run_group`'s machine run (x86-64)

`runGroup_run`: from the prologue `b90` (`.LBB236_113`) at the template `T90 half`, the machine reaches `b124` at a template whose block is the model's. The parts:

1. the prologue to the cofactor loop (`head_run`);
2. the cofactor loop (`cof_step`), to `T92 half`, the cofactors the model's;
3. the sums of packs and the first pass (`first_run`);
4. the second pass (`second_run`), over the first one's values as variables (`rebase`).

`final_word`: the values at the end are `runGroupSY`'s. So the template at `b124` (`Tfin half`) has these as the block's words.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverAsm.Model.KeccakGkr.Clmul
open ProverAsm.Runtime (WordAt)

/-- **The template at `b124`**: the frame's words of `Tend`, and the block's words the model's. -/
def Tfin (half : Nat) : CutT :=
  ⟨[], (Tend half).words ++ (List.range 3752).map fun i ↦ ⟨1, 8 * i, 8, (runGroupSY sbV half wSY).word (8 * i)⟩, []⟩

theorem tend_S124 : ∀ half < 2, (Tend half).words.all (fun w ↦ w.r == 0 && w.n == 8 && w.off == 8 * (w.off / 8) && decide (w.off / 8 < 788) &&
    ((S124 half).f (w.off / 8) == some w.v) && noBlk w.v) = true := by
  decide +kernel

theorem blockOk_fin (half : Nat) (hh : half < 2) : blockOk half (Tfin half) = true := by
  have e : (Tfin half).words.filter (·.r == 1) = (List.range 3752).map fun i ↦ (⟨1, 8 * i, 8, (runGroupSY sbV half wSY).word (8 * i)⟩ : Write) := by
    simp only [Tfin, List.filter_append]
    rw [List.filter_eq_nil_iff.mpr fun w hw ↦ ?_, List.nil_append, List.filter_eq_self.mpr fun w hw ↦ ?_]
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hw
      rfl
    · have h := List.all_eq_true.mp (tend_S124 half hh) w hw
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp [h.1.1.1.1.1]
  simp only [blockOk, e, Bool.and_eq_true, beq_iff_eq, List.length_map, List.length_range, true_and]
  refine List.all_eq_true.mpr fun p hp ↦ ?_
  obtain ⟨w, i⟩ := p
  have h := List.mem_zipIdx_iff_getElem?.mp hp
  simp only [List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨j, hj, rfl⟩ := h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  simp [xeq_refl]

section
variable [Host] {C : Conf} {V : Nat → BitVec 64} {half k : Nat} {m m' : MachineData}

/-- The jumps' targets do not depend on the block's words. -/
theorem JtOk.re (hJ : JtOk V) {env : Env} : JtOk (reV half env V) := fun t ht j hj e he ↦ by
  rw [← hJ t ht j hj { e with vars := V } rfl]
  refine congrArg _ (eval_noBlk (e1 := e) (e2 := { e with vars := V }) (fun i hi ↦ ?_) rfl _ ?_)
  · rw [he, reV_off hi]
  · simp [jtSym, noBlk, jtVar, show ¬ 4540 + 4 * t + j < 4540 by omega]

/-- **At `b124` the machine is at `Tfin`**, over the variables of the prologue. -/
theorem at_Tfin (hh : half < 2) (hat : lay.at m' V = lay.at m V) (hQ : AtSt (Q1 half) V m) (hA : AtSt (S124 half) (reV half (lay.env m V) V) m') :
    AtCut lay (Tfin half) V m' := by
  have hv2 : (lay.env m' (reV half (lay.env m V) V)).vars =
      fun i ↦ if 788 ≤ i ∧ i < 4540 then (block1 half 9 (i - 788)).eval (lay.env m' V) else V i := by
    funext i
    show reV half (lay.env m V) V i = _
    unfold reV
    split
    · next hi =>
      refine (eval_closed_at hat (hQ.2 i hi.2 _ ?_)).symm
      simp only [Q1, f1]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · rfl
  refine AtCut.of ⟨hA.1.1.noWrap, hA.1.1.mapped, hA.1.1.disjointOf⟩ (fun _ hp ↦ nomatch hp) (fun w hw t ht ↦ ?_) (fun _ hp ↦ nomatch hp) fun q hq ↦ hA.1.align hq
  rcases List.mem_append.mp hw with hw | hw
  · have h := List.all_eq_true.mp (tend_S124 half hh) w hw
    obtain ⟨r, off, n, v⟩ := w
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, ho⟩, hi⟩, hf⟩, hb⟩ := h
    have h1 := hA.1.word (List.mem_append_left _ (wordsOf_mem (List.mem_range.mpr (by omega : off / 8 < 4540)) hf)) (i := t)
    simp only [wAt, hi, ite_true] at h1
    rw [← ho] at h1
    refine (h1 ht).trans (congrArg (fun x ↦ some (byteOf x t)) (eval_noBlk (e1 := lay.env m' (reV half (lay.env m V) V)) (e2 := lay.env m' V) (fun i hi ↦ reV_off hi) rfl v hb))
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    have hi := List.mem_range.mp hi
    have hf : (S124 half).f (788 + i) = some (block2 half 36 i) := by
      simp only [S124, f2]
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    have h1 := hA.1.word (List.mem_append_left _ (wordsOf_mem (List.mem_range.mpr (by omega : 788 + i < 4540)) hf)) (i := t)
    simp only [wAt, show ¬ 788 + i < 788 by omega, ite_false, Nat.add_sub_cancel_left] at h1
    refine (h1 ht).trans (congrArg (fun x ↦ some (byteOf x t)) (final_word hh (env := lay.env m' V) rfl hv2 hi))

end

public section

section
variable [Host] {C : Conf} {V : Nat → BitVec 64} {half k : Nat}

/-- **`run_group`'s machine run**: from `b90` at `T90 half` to `b124` at a template with the words of `Tend half`, whose block is the model's; the
regions where they were and the memory outside them kept. -/
theorem runGroup_run (hp : Placed code k) (hh : half < 2) (hJ : JtOk V) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + b90Offset)) (hA : AtCut lay (T90 half) V st.data) (hC : RgIn C.Rd C.Wr lay V st.data) :
    ∃ T, blockOk half T = true ∧ (∀ w ∈ (Tend half).words, w ∈ T.words) ∧
      Eventually C.tr (fun st' ↦ st'.pc = Host.addrOf (k + b124Offset) ∧
        AtCut lay T V st'.data ∧ Keeps lay V st.data st'.data) st := by
  refine ⟨Tfin half, blockOk_fin half hh, fun w hw ↦ List.mem_append_left _ hw, ?_⟩
  refine (head_run hp hh st hpc hA hC).bindR fun st1 ⟨hpc1, hA1, hk1⟩ ↦ ?_
  refine (cof_step hp hh st1 hpc1 hA1 (hC.keeps hk1)).bindR fun st2 ⟨hpc2, hA2, hk2⟩ ↦ ?_
  refine (first_run hp hh hJ st2 hpc2 hA2 ((hC.keeps hk1).keeps hk2)).bindR fun st3 ⟨hpc3, hA3, hk3⟩ ↦ ?_
  refine (second_run hp hh (hJ.re (half := half) (env := lay.env st3.data V)) 35 (Nat.le_refl _) st3 hpc3 (rebase hh hA3)
    (((hC.keeps hk1).keeps hk2).keeps hk3)).monoR fun st4 ⟨hpc4, hA4, hk4⟩ ↦ ?_
  have hk4 : Keeps lay V st3.data st4.data := hk4
  exact ⟨hpc4, at_Tfin hh hk4.1 hA3 hA4, ((hk1.trans hk2).trans hk3).trans hk4⟩

end

end

end ProverX64V3Clmul.KeccakGkr.Skip
