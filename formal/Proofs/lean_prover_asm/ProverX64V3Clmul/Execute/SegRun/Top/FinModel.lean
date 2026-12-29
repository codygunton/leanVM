module

public import ProverX64V3Clmul.Execute.SegRun.Top.FixedRows
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.RowCounts
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.RowsFlat
import ProverAsm.Heavy

/-!
# A dispatch's rows, output by output (x86-64)

`dispatch_rows`: a dispatch merged from the segments' rows `R` has rows (`SegsCountRows`), whose steps' rows on
each table are the outputs' rows one after the other, output `k`'s with the deltas `finD k` of its merged overlay
and the offsets `finOff k` (the run's counts and the earlier outputs'), each count below `2 ^ 32`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open ProverAsm.Model.Execute (WalkState Plan PassRow maxSteps)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
open ProverAsm.Model.Trace (Emit CountRow esCnt esBc countRows countRows_lt)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave
open ProverX64V3Clmul.Execute.WalkMem (CountsOk stepRows cntFields tableOf)

@[expose] public section

/-- Output `k`'s deltas: its merged overlay's, by cell. -/
def finD (plan : Plan) (p : Prediction Arg) (bs : List Nat) (segs : Nat) (s' : WalkState GPow)
    (gs : List SegOut) (k : Nat) : Nat → Nat :=
  match gs[k]? with
  | some g => outFix ((mergeMems plan p bs segs 0 s' gs).getD k s'.1) g (Nat.beq (k + 1) segs)
  | none => fun _ ↦ 0

/-- Output `k`'s offset at a pc: the run's count of it and the earlier outputs'. -/
def finOff (s' : WalkState GPow) (gs : List SegOut) (k i : Nat) : Nat :=
  s'.2.1.bytecodeCount i + ((List.range k).map fun j ↦ (gs.map (·.1.bytecodeCount i)).getD j 0).sum

end

public section

theorem take_sum (l : List Nat) {k : Nat} (h : k ≤ l.length) :
    ((List.range k).map fun j ↦ l.getD j 0).sum = (l.take k).sum := by
  refine congrArg List.sum (List.ext_getElem (by simp [h]) fun j h1 h2 ↦ ?_)
  have hj : j < l.length := by
    rw [List.length_map, List.length_range] at h1
    omega
  rw [List.getElem_map, List.getElem_range, List.getElem_take, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj, Option.getD_some]

/-- **A merge of a segment or more ends within the step limit.** -/
theorem mergeAll_maxSteps {plan : Plan} {p : Prediction Arg} {bs : List Nat} {segs : Nat} :
    ∀ (gs : List SegOut) {c : Nat} {m w : WalkState GPow}, gs ≠ [] →
      mergeAll (segMachine plan) p bs segs c m gs = some w → w.2.1.steps ≤ maxSteps
  | [], _, _, _, h, _ => absurd rfl h
  | g :: gs, c, m, w, _, h => by
    unfold mergeAll at h
    obtain ⟨m', hm', h⟩ := Option.bind_eq_some_iff.1 h
    have hm1 : segMerge m g p (bs.getD (c + 1) 0) (Nat.beq (c + 1) segs) = some m' := hm'
    match gs, h with
    | [], h =>
      cases h
      obtain ⟨_, -, hle, -, -, -, -, e⟩ := segMerge_some hm1
      rw [e]
      exact Nat.le_of_not_lt hle
    | g' :: gs', h => exact mergeAll_maxSteps (g' :: gs') (by simp) h

/-- **A dispatch's rows by its outputs.** -/
theorem dispatch_rows {plan : Plan} {prog : LeanVM.Semantics.LeanIsaProgram} {threads : Nat}
    {s v s' w : WalkState GPow} {p : Prediction Arg} {n : Nat} {gs : List SegOut} {es : List Emit}
    (hsz : plan.prog.size ≤ ProverAsm.Model.Execute.maxIndex) (h32 : plan.prog.size ≤ 2 ^ 32)
    (hq : prep (execDriver plan) threads s (.ready p n v)) (hv : CountsOk v.1 v.2.1)
    (hcnt : (dispatchStart plan v p n).1.cnt = esCnt es)
    (hbc : (dispatchStart plan v p n).2.1.bytecodeCount = esBc es) (hpos : 0 < gs.length)
    (hr : RunSegs (segMachine plan) p (bounds n (segmentCount n threads)) 0
      (dispatchStart plan v p n) (some (s', gs)))
    (hm : mergeAll (segMachine plan) p (bounds n (segmentCount n threads)) (segmentCount n threads) 0 s' gs =
      some w)
    {R : Nat → List PassRow}
    (hR : ∀ j < segmentCount n threads, SegRows plan prog
      (p.stop ((bounds n (segmentCount n threads)).getD (j + 1) 0))
      (segInit (dispatchStart plan v p n) p (bounds n (segmentCount n threads)) j) (R j)) :
    ∃ rows : List CountRow,
      SegsCountRows plan prog p (bounds n (segmentCount n threads)) (segmentCount n threads) 0
        (dispatchStart plan v p n) s' (fun _ ↦ 0) rows ∧
      (∀ t, stepRows t es (rows.map (·.emit)) = (List.range gs.length).flatMap fun k ↦
        fixedRows t (finD plan p (bounds n (segmentCount n threads)) (segmentCount n threads) s' gs k)
          (finOff s' gs k) (R k)) ∧
      ∀ k < gs.length, ∀ r ∈ R k,
        (∀ x ∈ (fixRow (finD plan p (bounds n (segmentCount n threads)) (segmentCount n threads) s' gs k)
          (fun _ ↦ 0) r).reads, x < 2 ^ 32) ∧
        r.bc r.emit.pc.toNat + finOff s' gs k r.emit.pc.toNat < 2 ^ 32 := by
  obtain ⟨⟨hvl, hc30, hbcl⟩, hvc⟩ := hv
  obtain ⟨hrows, hE, hS⟩ := finRows_step hsz h32 hq hvl hc30 hvc hcnt hbc hr hm hR
  have hflat := finRows_flat (R := R) (acc := fun _ ↦ 0) gs hm
  have hflat : finRows p (bounds n (segmentCount n threads)) (segmentCount n threads) R 0 s' (fun _ ↦ 0) gs =
      (List.range gs.length).flatMap fun k ↦ (R k).map (fixRow
        (finD plan p (bounds n (segmentCount n threads)) (segmentCount n threads) s' gs k) (finOff s' gs k)) := by
    rw [hflat]
    refine List.flatMap_congr fun k hk ↦ ?_
    have hk := List.mem_range.1 hk
    rw [Nat.zero_add]
    refine congrArg (fun f ↦ (R k).map (fixRow _ f)) (funext fun i ↦ ?_)
    unfold finOff
    rw [take_sum _ (by rw [List.length_map]; omega), ← List.map_take, Nat.zero_add]
  generalize finRows p (bounds n (segmentCount n threads)) (segmentCount n threads) R 0 s' (fun _ ↦ 0) gs = rows
    at hrows hE hS hflat
  refine ⟨rows, hrows, fun t ↦ ?_, fun k hk r hr' ↦ ?_⟩
  · rw [hS t, hflat, List.filter_flatMap, List.map_flatMap]
    rfl
  · -- the row is one of the dispatch's, whose counts are below the merged state's
    have hmem : fixRow (finD plan p (bounds n (segmentCount n threads)) (segmentCount n threads) s' gs k)
        (finOff s' gs k) r ∈ rows := by
      rw [hflat]
      exact List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, List.mem_map_of_mem hr'⟩
    rw [hE] at hmem
    obtain ⟨h1, h2⟩ := countRows_lt _ _ _ _ hmem
    have hst := mergeAll_maxSteps gs (by rintro rfl; exact absurd hpos (by simp)) hm
    have hmax : 30 * maxSteps < 2 ^ 32 := by decide
    obtain ⟨J, j1, j2⟩ := CntInv.merged h32 hq hvl hvc hr hrows .here (Nat.zero_le _)
      (by rw [List.drop_zero]; exact hm) (CntInv.start hvl hc30 hvc hr)
    rw [List.drop_zero] at j1 j2
    have hno : ∀ k, ¬ Later p (bounds n (segmentCount n threads)) (segmentCount n threads) k :=
      fun k ⟨j, h1, h2, _⟩ ↦ by rw [bounds_length] at h2; omega
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · obtain ⟨c, hc⟩ := h1 x hx
      have a1 := J.out c (hno c)
      have a2 := J.le c (hno c)
      have a3 := J.bound
      have a4 : ((dispatchStart plan v p n).1.cells c).count = esCnt es c := congrFun hcnt c
      rw [List.nil_append] at a1
      have a5 : 30 * w.2.1.steps ≤ 30 * maxSteps := Nat.mul_le_mul_left _ hst
      omega
    · have h2 : r.bc r.emit.pc.toNat + finOff s' gs k r.emit.pc.toNat <
          esBc es r.emit.pc.toNat + esBc (rows.map (·.emit)) r.emit.pc.toNat := h2
      have b1 := congrFun hbc r.emit.pc.toNat
      have b2 : v.2.1.bytecodeCount r.emit.pc.toNat ≤ v.2.1.steps := hbcl _
      have b3 : (dispatchStart plan v p n).2.1.bytecodeCount r.emit.pc.toNat =
        v.2.1.bytecodeCount r.emit.pc.toNat := rfl
      have b4 : s'.2.1.steps = v.2.1.steps := by rw [(runSegs_get hr).1]; rfl
      have b5 := j2 r.emit.pc.toNat
      omega

end

#guard_axioms dispatch_rows

end ProverX64V3Clmul.Execute.SegRun.Top
