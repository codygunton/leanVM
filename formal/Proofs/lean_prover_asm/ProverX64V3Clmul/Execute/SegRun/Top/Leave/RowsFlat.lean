module

public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.RowCounts
public import ProverX64V3Clmul.Execute.SegRun.Contract
import ProverAsm.Heavy

/-!
# `finish`'s rows segment by segment, and their sizes

`finRows_flat`: the rows `finish` leaves are, segment after segment, the segment's rows with the fixups of its
merge (`outFix`: the deltas of the overlay `mergedSeg` keeps, which are the ones the outputs hold) and with the
bytecode counts of the segments before it as offset. `countRows_lt`: a step's row's counts are below the counts
after all steps, so they are `u32`s where those are.
-/

namespace ProverAsm.Model.Trace

public section

/-- **A row's counts are below the counts after the steps.** -/
theorem countRows_lt : ∀ (E : List Emit) (f b : Nat → Nat), ∀ r ∈ countRows E f b,
    (∀ v ∈ r.reads, ∃ k, v < f k + esCnt E k) ∧ r.br < b r.emit.pc.toNat + esBc E r.emit.pc.toNat
  | [], _, _, r, h => by cases h
  | e :: E, f, b, r, h => by
    have hE : ∀ k, esCnt (e :: E) k = e.cells.count k + esCnt E k := fun k ↦ by
      simp only [esCnt, List.flatMap_cons, List.count_append]
    have hB : ∀ i, esBc (e :: E) i = esBc E i + if e.pc.toNat = i then 1 else 0 := fun i ↦ by
      simp only [esBc, List.countP_cons, decide_eq_true_eq]
    unfold countRows at h
    rcases List.mem_cons.1 h with rfl | h
    · refine ⟨fun v hv ↦ ?_, ?_⟩
      · have key : ∀ (cs : List Nat) (g : Nat → Nat), ∀ v ∈ readCountsN cs g, ∃ k, v < g k + cs.count k := by
          intro cs
          induction cs with
          | nil => intro g v hv; cases hv
          | cons c cs ih =>
            intro g v hv
            unfold readCountsN at hv
            rcases List.mem_cons.1 hv with rfl | hv
            · exact ⟨c, by rw [List.count_cons_self]; omega⟩
            · obtain ⟨k, hk⟩ := ih _ v hv
              refine ⟨k, ?_⟩
              unfold cntBump at hk
              by_cases e : k = c
              · subst e
                rw [List.count_cons_self]
                simp only [↓reduceIte] at hk
                omega
              · rw [List.count_cons_of_ne (Ne.symm e)]
                simp only [e, ↓reduceIte] at hk
                exact hk
        obtain ⟨k, hk⟩ := key _ _ v hv
        exact ⟨k, by rw [hE]; omega⟩
      · dsimp only
        rw [hB, ite_eq_left rfl]
        omega
    · obtain ⟨h1, h2⟩ := countRows_lt E _ _ r h
      refine ⟨fun v hv ↦ ?_, ?_⟩
      · obtain ⟨k, hk⟩ := h1 v hv
        refine ⟨k, ?_⟩
        rw [hE]
        unfold cntAdd at hk
        omega
      · rw [hB]
        unfold cntBump at h2
        by_cases e' : r.emit.pc.toNat = e.pc.toNat
        · rw [e'] at h2 ⊢
          simp only [↓reduceIte] at h2 ⊢
          omega
        · simp only [e', Ne.symm e', ↓reduceIte] at h2 ⊢
          exact h2

end

end ProverAsm.Model.Trace

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave

open ProverAsm.Model.Execute (WalkState Plan PassRow)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
open ProverX64V3Clmul.Execute.SegRun (mergedSeg mergeMems)

@[expose] public section

/-- **The fixup of a count on cell `k`** of the output `g`, merged into the memory `m`: its overlay entry's delta,
zero on its own cells. -/
def outFix (m : ProverAsm.Model.Execute.Mem GPow) (g : SegOut) (last : Bool) (k : Nat) : Nat :=
  if g.2.1.ownIn k then 0 else (((mergedSeg m g last).overlay k).map (·.delta)).getD 0

end

public section

theorem mergeFix_eq (m : WalkState GPow) (g : SegOut) (last : Bool) : mergeFix m g last = outFix m.1 g last := by
  funext k
  unfold mergeFix outFix mergedSeg mergeOverlay mergeSkip
  rfl

/-- A memory before each merge and after the last. -/
theorem mergeMems_length {plan : Plan} {p : Prediction Arg} {bs : List Nat} {segs : Nat} :
    ∀ (gs : List SegOut) {c : Nat} {m w : WalkState GPow}, mergeAll (segMachine plan) p bs segs c m gs = some w →
      (mergeMems plan p bs segs c m gs).length = gs.length + 1
  | [], _, _, _, _ => rfl
  | g :: gs, c, m, w, h => by
    unfold mergeAll at h
    obtain ⟨m', hm', h⟩ := Option.bind_eq_some_iff.1 h
    unfold mergeMems
    rw [hm', List.length_cons, mergeMems_length gs h, List.length_cons]

/-- **`finish`'s rows, segment by segment.** -/
theorem finRows_flat {plan : Plan} {p : Prediction Arg} {bs : List Nat} {segs : Nat} {R : Nat → List PassRow} :
    ∀ (gs : List SegOut) {c : Nat} {m w : WalkState GPow} {acc : Nat → Nat},
      mergeAll (segMachine plan) p bs segs c m gs = some w →
      finRows p bs segs R c m acc gs = (List.range gs.length).flatMap fun j ↦
        (R (c + j)).map (fixRow (match gs[j]? with
            | some g => outFix ((mergeMems plan p bs segs c m gs).getD j m.1) g (Nat.beq (c + j + 1) segs)
            | none => fun _ ↦ 0)
          fun i ↦ m.2.1.bytecodeCount i + (acc i + ((gs.take j).map (·.1.bytecodeCount i)).sum))
  | [], c, m, w, acc, _ => rfl
  | g :: gs, c, m, w, acc, h => by
    unfold mergeAll at h
    obtain ⟨m', hm', h⟩ := Option.bind_eq_some_iff.1 h
    have hm1 : segMerge m g p (bs.getD (c + 1) 0) (Nat.beq (c + 1) segs) = some m' := hm'
    have hbc : m'.2.1.bytecodeCount = m.2.1.bytecodeCount := by
      obtain ⟨_, -, -, -, -, -, -, e⟩ := segMerge_some hm1
      rw [e]
      rfl
    have hms : mergeMems plan p bs segs c m (g :: gs) = m.1 :: mergeMems plan p bs segs (c + 1) m' gs := by
      conv => lhs; unfold mergeMems
      rw [hm']
    unfold finRows
    rw [hm1, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    dsimp only
    rw [finRows_flat gs h]
    refine congrArg₂ _ ?_ ?_
    · rw [mergeFix_eq, hms]
      simp only [Nat.add_zero, List.getElem?_cons_zero, List.getD_cons_zero, List.take_zero, List.map_nil,
        List.sum_nil]
    · refine List.flatMap_congr fun j hj ↦ ?_
      have hj := List.mem_range.1 hj
      rw [hms, hbc]
      simp only [Nat.succ_eq_add_one, List.getElem?_cons_succ, List.getD_cons_succ, List.take_succ_cons,
        List.map_cons, List.sum_cons]
      rw [show c + (j + 1) = c + 1 + j by omega, show ((mergeMems plan p bs segs (c + 1) m' gs).getD j m.1) =
        (mergeMems plan p bs segs (c + 1) m' gs).getD j m'.1 from ?_]
      · refine congrArg (fun f ↦ (R (c + 1 + j)).map (fixRow _ f)) ?_
        funext i
        omega
      · have hl : j < (mergeMems plan p bs segs (c + 1) m' gs).length := by
          rw [mergeMems_length gs h]
          omega
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
        rfl

end

#guard_axioms finRows_flat

end ProverX64V3Clmul.Execute.SegRun.Top.Leave
