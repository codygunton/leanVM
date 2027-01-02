module

public import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.Values
public import ProverAsm.Model.Segments.SegEmits
import ProverAsm.Model.Execute.Dlog
import ProverAsm.Model.Segments.Indep
import ProverAsm.Heavy

/-!
# A loop that `segments::run` cuts into two segments: the dispatch

The values of `Values.lean` at the tests before the dispatch, in the two segments and in their merge.

- **`ready`**: from `St 0` the tests lead to the dispatch of `pred`, from `St 5`; `prepared`: the dispatch's reserve changes nothing;
- **`segs_run`**: the segments `5..13` and `13..21` succeed, with the results `outK 5` and `outK 13`;
- **`segs_merge`**: their merge succeeds.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute hiding Stop
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments

@[expose] public section

/-- The segment that starts at iteration `a`, after `j` of its iterations. -/
def segK (a j : Nat) : Segment where
  own := ((F a, F (a + 8)), (N0, N0))
  next := (F (a + 8), F (a + 9))
  parLo := F 5
  seeds := []
  overlay := fun _ ↦ none
  overlayKeys := []
  links := fun _ ↦ []
  events := #[]
  fixups := #[]
  pending := #[]
  nbump := 0
  rows := fun t ↦ if t = 4 then j else 0
  used := if j = 0 then 0 else F (a + j)
  counts := cntK j
  abandoned := false
  cache := fun _ ↦ none

/-- The result of the segment that starts at iteration `a`. -/
def outK (a : Nat) : SegOut := (runK (a + 8) 8 8, segK a 8, #[])

/-- The state of the walk of the segment from `a`, after `j` of its iterations. -/
noncomputable def SegSt (a j : Nat) : WalkState GPow × SegOut := ((M (cellsK (a + j)) 2, runK 5 5 5, #[]), (runK (a + j) j j, segK a j, #[]))

end

public section

/-! ## The serial iterations -/

theorem reached_at {k pops s b : Nat} {cs : Nat → Cell} {n : Nat} : reached (execDriver thePlan).toInterp (.at 0 0 pops) (M cs n, runK k s b, #[]) = (k == pops) := by
  simp [reached, execDriver, execInterp, interpHasHints, interpPc, interpCursors, thePlan, runK]

theorem cursors_eq {k s b : Nat} {cs : Nat → Cell} {n : Nat} {ks : Array KeccakState} : interpCursors (M cs n, runK k s b, ks) = [k] := by
  simp [interpCursors, runK]

theorem head_ok {k s b : Nat} {cs : Nat → Cell} {n : Nat} : (execDriver thePlan).toInterp.head (M cs n, runK k s b, #[]) = .ok false := by
  show walkHead thePlan (runK k s b) = _
  unfold walkHead
  rw [ite_eq_right (fun h ↦ absurd h.2 (by show F k ≠ 0; unfold F; omega)), ite_eq_right (by show ¬ (1 - 1 < 0); omega)]
  rfl

/-- The serial walk from iteration `k` to iteration `k + 1`. -/
theorem walk_one {k : Nat} (hk : k < 22) : Walk (execDriver thePlan).toInterp (.at 0 0 (k + 1)) (St k) (.ok (true, St (k + 1))) :=
  .next head_ok (reached_at.trans (by simp)) (serial_step hk) (.stopped head_ok (reached_at.trans (by simp)))

theorem start_of (k : Nat) : (execDriver thePlan).startOf (St k) = ⟨F k, N0, [k]⟩ := by
  show (⟨F k, N0, interpCursors (St k)⟩ : Start) = _
  rw [St, cursors_eq]

theorem bounds_eq : bounds 22 (segmentCount 22 2) = [5, 13, 21] := by decide

theorem pred_start {k : Nat} (h2 : 2 ≤ k) (hk : k < 30) : pred.start k = ⟨F k, N0, [k]⟩ := by
  have h1 : (2 + (k - 2) * 1) % 2 ^ 64 = k := by omega
  have h3 : F 2 + (k - 2) * 2 = F k := by unfold F; omega
  have h4 : N0 + (k - 2) * 0 = N0 := by omega
  show (⟨F 2 + (k - 2) * 2, N0 + (k - 2) * 0, [(2 + (k - 2) * 1) % 2 ^ 64]⟩ : Start) = _
  rw [h1, h3, h4]

theorem cells_above {k c : Nat} (h : F k ≤ c) : touched (cellsK k c) = false := by
  rw [cellsK_at h]
  rfl

/-- **The tests before the dispatch.** -/
theorem ready : prep (execDriver thePlan) 2 (St 0) (.ready pred 22 (St 5)) := by
  have hn : (execDriver thePlan).streamLen (St 0) 0 = 22 := by
    show ents.size = 22
    unfold ents
    rw [Array.size_ofFn]
  have hmk : (execDriver (T := GPow) thePlan).mark ((execDriver (T := GPow) thePlan).pc (St 0)) = some 0 := by
    show (thePlan.lists 0).bind (·.mark) = some 0
    rfl
  unfold prep
  rw [hmk]
  refine ⟨_, walk_one (k := 0) (by decide), ?_⟩
  dsimp only
  rw [ite_eq_right (by simp only [start_of]; show ¬ low < F 1 - F 0; decide)]
  refine ⟨_, walk_one (k := 1) (by decide), ?_⟩
  dsimp only
  simp only [start_of]
  have hfp : (execDriver thePlan).fp (St 0) = F 0 := rfl
  have hnf : (execDriver thePlan).nextFree (St 0) = N0 := rfl
  have hpc : (execDriver thePlan).pc (St 0) = 0 := rfl
  have hfr : (execDriver thePlan).cells (St 1) (F 1) (F 1 + (F 1 - F 0)) = [cellsK 1 (F 1), cellsK 1 (F 1 + 1)] := rfl
  have hargs : (execDriver thePlan).predictArgs (St 2) ⟨F 1, N0, [1]⟩ [cellsK 1 (F 1), cellsK 1 (F 1 + 1)] ⟨F 2, N0, [2]⟩ = some [] := by
    have c : ∀ o < 2, predictOffset (St 2).1 ⟨F 1, N0, [1]⟩ ⟨F 2, N0, [2]⟩ [cellsK 1 (F 1), cellsK 1 (F 1 + 1)] o = some none := by
      intro o ho
      unfold predictOffset
      have h1 : [cellsK 1 (F 1), cellsK 1 (F 1 + 1)].getD o Cell.unwritten = .unwritten := by
        rw [cellsK_at (Nat.le_refl _), cellsK_at (Nat.le_succ _)]
        match o, ho with
        | 0, _ => rfl
        | 1, _ => rfl
      have h2 : (St 2).1.cells (F 2 + o) = .unwritten := cellsK_at (by omega)
      dsimp only
      rw [h1, h2, ite_eq_right (by unfold F lowCell low; omega)]
      rfl
    have h0 := c 0 (by decide)
    have h1 := c 1 (by decide)
    show ProverAsm.Model.Segments.predictArgs (T := GPow) (St 2) ⟨F 1, N0, [1]⟩ [cellsK 1 (F 1), cellsK 1 (F 1 + 1)] ⟨F 2, N0, [2]⟩ = some []
    unfold predictArgs
    rw [show List.range (F 2 - F 1) = [0, 1] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, Option.bind_some, h0, h1, Option.map_some, Option.toList_none, List.append_nil]
  simp only [hfp, hnf, hpc, hfr, hargs, hn, List.length_cons, List.length_nil]
  have hp : predict 0 0 (⟨F 1, N0, [1]⟩ : Start) 2 ⟨F 2, N0, [2]⟩ (some ([] : List Arg)) = some pred := rfl
  simp only [hp]
  rw [ite_eq_right (by
    show ¬ (qualifies pred 22 N0 (N0 - N0) (segmentCount 22 2) maxCells = false)
    decide)]
  have chk : ∀ k, 2 ≤ k → k < 22 → ∀ (rest : WalkState GPow → Prep (WalkState GPow) ExecError Arg → Prop) q, rest (St (k + 1)) q →
      walkThen (execDriver thePlan).toInterp (pred.stop (k + 1)) (St k) (fun t q ↦
        if (execDriver thePlan).startOf t = pred.start (k + 1) ∧ (execDriver thePlan).argsHold t pred (k + 1) = true then rest t q else q = .exit (.cont t)) q := by
    intro k h2 hk rest q h
    refine ⟨_, walk_one hk, ?_⟩
    dsimp only
    rw [ite_eq_left ⟨by rw [start_of, pred_start (by omega) (by omega)], rfl⟩]
    exact h
  refine chk 2 (by decide) (by decide) _ _ (chk 3 (by decide) (by decide) _ _ (chk 4 (by decide) (by decide) _ _ ?_))
  show (if _ then _ else _)
  rw [bounds_eq, ite_eq_left]
  show unseenIsEmpty (St 5) pred [5, 13, 21] = true
  unfold unseenIsEmpty
  simp only [List.headD_cons, Bool.and_eq_true]
  refine ⟨List.all_eq_true.2 fun k _ ↦ rfl, List.all_eq_true.2 fun k hk ↦ ?_⟩
  obtain rfl : k = 13 := by simpa using hk
  refine List.all_eq_true.2 fun c hc ↦ ?_
  rw [pred_start (by decide) (by decide)] at hc
  have hc := List.mem_range'_1.1 hc
  show (!touched (cellsK 5 c)) = true
  rw [cells_above (Nat.le_trans (by decide) hc.1)]
  rfl

/-- The dispatch's reserve changes nothing. -/
theorem prepared : (execDriver thePlan).prepare (St 5) (reach pred 22) = St 5 := by
  have h : reach pred 22 = N0 := rfl
  show (((M (cellsK 5) 2).reserve (reach pred 22)).gGrow (reach pred 22), (St 5).2) = _
  rw [h]
  have h2 : (M (cellsK 5) 2).reserve N0 = M (cellsK 5) 2 := rfl
  rw [h2, M_grow (Nat.le_refl _)]
  rfl

/-- The first test of the loop: `St 0` is at the marked `pc`, whose stream has popped nothing. -/
theorem first : Walk (execDriver thePlan).toInterp .first (St 0) (.ok (true, St 0)) := .stopped head_ok (by
  show reached (execDriver thePlan).toInterp .first (M (cellsK 0) (cntK 0), runK 0 0 0, #[]) = true
  simp [reached, execDriver, execInterp, interpHasHints, interpPc, interpCursors, interpMark, thePlan, runK])

/-! ## A segment -/

/-- A segment on such a memory: what the iteration changes. -/
@[expose] noncomputable def SM (cs : Nat → Cell) (a u n b r : Nat) : SegMem GPow :=
  ⟨M cs 2, { segK a 0 with used := u, counts := n, nbump := b, rows := fun t ↦ if t = 4 then r else 0 }⟩

theorem SM_own {cs : Nat → Cell} {a u n b r c : Nat} (h1 : F a ≤ c) (h2 : c < F (a + 8)) : (SM cs a u n b r).own c = true := by
  show (Nat.ble (F a) c && Nat.blt c (F (a + 8)) || _) = true
  rw [Nat.ble_eq_true_of_le h1, show Nat.blt c (F (a + 8)) = true from Nat.ble_eq_true_of_le h2]
  rfl

theorem SM_put {cs : Nat → Cell} {a u n b r c : Nat} {v : E} (h1 : F a ≤ c) (h2 : c < F (a + 8)) (hs : (cs c).state = .unwritten) :
    (SM cs a u n b r).put c v = SM (upd cs c ⟨v, (cs c).count, .written⟩) a (max u (c + 1)) n b r := by
  have ho : (SM cs a (max u (c + 1)) n b r).own c = true := SM_own h1 h2
  have e : (SM cs a u n b r).ensure c = SM cs a (max u (c + 1)) n b r := rfl
  have sl : (SM cs a (max u (c + 1)) n b r).slot c = (cs c, SM cs a (max u (c + 1)) n b r) := by
    unfold SegMem.slot
    rw [ho]
    rfl
  have st : (SM cs a (max u (c + 1)) n b r).store c v = (false, SM (upd cs c ⟨v, (cs c).count, .written⟩) a (max u (c + 1)) n b r) := by
    unfold SegMem.store
    rw [sl, ho]
    simp only [hs, reduceCtorEq, false_and, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true]
    unfold SegMem.setSlot
    rw [ho]
    rfl
  unfold SegMem.put
  simp only [e, st]
  rfl

theorem SM_read {cs : Nat → Cell} {a u n b r c : Nat} (h1 : F a ≤ c) (h2 : c < F (a + 8)) (hs : (cs c).state = .written) :
    (SM cs a u n b r).read c = ((cs c).word, (cs c).count, SM (upd cs c ⟨(cs c).word, (cs c).count + 1, .written⟩) a (max u (c + 1)) (max n ((cs c).count + 1)) (b + 1) r) := by
  have ho : (SM cs a (max u (c + 1)) n b r).own c = true := SM_own h1 h2
  have e : (SM cs a u n b r).ensure c = SM cs a (max u (c + 1)) n b r := rfl
  have e' : (SM cs a (max u (c + 1)) n b r).ensure c = SM cs a (max u (c + 1)) n b r := by
    show SM cs a (max (max u (c + 1)) (c + 1)) n b r = _
    rw [Nat.max_assoc, Nat.max_self]
  have sl : (SM cs a (max u (c + 1)) n b r).slot c = (cs c, SM cs a (max u (c + 1)) n b r) := by
    unfold SegMem.slot
    rw [ho]
    rfl
  have bp : (SM cs a (max u (c + 1)) n b r).bump c = ((cs c).count, SM (upd cs c ⟨(cs c).word, (cs c).count + 1, .written⟩) a (max u (c + 1)) (max n ((cs c).count + 1)) (b + 1) r) := by
    unfold SegMem.bump
    rw [e']
    simp only [sl, ho]
    unfold SegMem.setSlot
    rw [ho]
    simp only [hs, ↓reduceIte]
    rfl
  unfold SegMem.read
  simp only [e, sl, hs, ne_eq, not_true_eq_false, ↓reduceIte, bp]

/-- A logarithm that the segment has announced. For any table, so that no check evaluates the search. -/
theorem segLog_of {T : Type} [GPowTable T] [SharedGPowTable T] {s : SegMem T} {k bd : Nat} {x : K} {f : Fault} (h : (SharedGPowTable.lookup s.mem.g x).or (s.seg.cache x) = some k) (hb : k < bd) :
    Machine.gLogOrS (M := SegMem T) x bd f s = .ok (k, s) := by
  have e : s.gLogBelow x bd = (some k, s) := by
    unfold SegMem.gLogBelow
    rw [h]
    dsimp only
    rw [ite_eq_left hb]
  show (match s.gLogBelow x bd with | (o, s) => (match o with | some k => pure k | none => throw f : MachineM (SegMem T) Nat) s) = _
  rw [e]
  rfl

theorem SM_log {cs : Nat → Cell} {a u n b r k bd : Nat} {x : K} {f : Fault} (h : T0.lookup x = some k) (hb : k < bd) :
    Machine.gLogOrS (M := SegMem GPow) x bd f (SM cs a u n b r) = .ok (k, SM cs a u n b r) :=
  segLog_of (s := SM cs a u n b r) (by
    show (T0.lookup x).or none = _
    rw [h]
    rfl) hb

theorem SM_row {cs : Nat → Cell} {a u n b r : Nat} : (SM cs a u n b r).row 4 = SM cs a u n 0 (r + 1) := by
  unfold SegMem.row SM segK
  simp only [Array.map_empty, Array.append_empty]
  congr 2
  funext t
  unfold setAt
  by_cases h : t = 4
  · simp [h]
  · simp [h]

theorem SM_grow {cs : Nat → Cell} {a u n b r k : Nat} (hk : k ≤ N0) : (SM cs a u n b r).gGrow k = SM cs a u n b r := by
  unfold SegMem.gGrow
  exact ite_eq_left (T0_covers hk)

theorem SegSt_eq (a j : Nat) : toSegMem (SegSt a j) = SM (cellsK (a + j)) a (if j = 0 then 0 else F (a + j)) (cntK j) 0 j := rfl

theorem sbind {Mc α β : Type} {x : MachineM Mc α} {f : α → MachineM Mc β} {s s' : Mc} {a : α} (h : x s = .ok (a, s')) : (x >>= f) s = f a s' := by
  show (x s >>= fun y ↦ f y.1 y.2) = _
  rw [h]
  rfl

theorem lift_ok {Mc α : Type} {e : Except ProverAsm.Model.Execute.Fault α} {a : α} {s : Mc} (h : e = .ok a) : (liftM e : MachineM Mc α) s = .ok (a, s) := by
  rw [h]
  rfl

theorem reads_ok {s s' : SegMem GPow} {c n : Nat} {v : E} (h : s.read c = (v, n, s')) : Machine.readS (M := SegMem GPow) c s = .ok (v, s') := by
  show Except.ok ((s.read c).1, (s.read c).2.2) = _
  rw [h]

theorem inK_one : inK 1 = .ok 1 := by rw [one_ofK, inK_ofK]

/-- What one iteration of a segment does in memory: its hint, and its three reads. -/
theorem seg_parts {a j : Nat} (hj : j < 8) (ha : a + 8 < 23) :
    (runHintS (M := SegMem GPow) (runK (a + j) j j) theHint 0 (SM (cellsK (a + j)) a (if j = 0 then 0 else F (a + j)) (cntK j) 0 j) =
      .ok ({ runK (a + j) j j with streams := #[⟨some ents, a + j + 1⟩] }, SM (cellsP (a + j)) a (F (a + (j + 1))) (cntK j) 0 j)) ∧
    ((SM (cellsP (a + j)) a (F (a + (j + 1))) (cntK j) 0 j).read (F (a + j)) =
      (1, 0, SM (upd (cellsP (a + j)) (F (a + j)) ⟨1, 1, .written⟩) a (F (a + (j + 1))) (max (cntK j) 1) 1 j)) ∧
    ((SM (upd (cellsP (a + j)) (F (a + j)) ⟨1, 1, .written⟩) a (F (a + (j + 1))) (max (cntK j) 1) 1 j).read (F (a + j)) =
      (1, 1, SM (upd (upd (cellsP (a + j)) (F (a + j)) ⟨1, 1, .written⟩) (F (a + j)) ⟨1, 2, .written⟩) a (F (a + (j + 1))) (max (max (cntK j) 1) 2) 2 j)) ∧
    ((SM (upd (upd (cellsP (a + j)) (F (a + j)) ⟨1, 1, .written⟩) (F (a + j)) ⟨1, 2, .written⟩) a (F (a + (j + 1))) (max (max (cntK j) 1) 2) 2 j).read (F (a + j) + 1) =
      (ofK (g ^ F (a + j + 1)), 0, SM (cellsK (a + j + 1)) a (F (a + (j + 1))) 2 3 j)) := by
  obtain ⟨r0, c0, c1, h1, h0, hm⟩ := frame_ok (k := a + j) (by omega)
  have o0 : F a ≤ F (a + j) := by unfold F; omega
  have o1 : F (a + j) + 1 < F (a + 8) := by unfold F; omega
  let u := if j = 0 then 0 else F (a + j)
  have hu : u ≤ F (a + j) := by show (if j = 0 then 0 else F (a + j)) ≤ _; split <;> omega
  have hu' : max u (F (a + j) + 1) = F (a + j) + 1 := Nat.max_eq_right (by omega)
  have hu2 : max (F (a + j) + 1) (F (a + j) + 1 + 1) = F (a + (j + 1)) := by unfold F; omega
  have hu3 : max (F (a + (j + 1))) (F (a + j) + 1) = F (a + (j + 1)) := by unfold F; omega
  have hu4 : max (F (a + (j + 1))) (F (a + j) + 1 + 1) = F (a + (j + 1)) := by unfold F; omega
  have e0 : cellsK (a + j) (F (a + j)) = .unwritten := cellsK_at (Nat.le_refl _)
  have e1 : upd (cellsK (a + j)) (F (a + j)) ⟨1, 0, .written⟩ (F (a + j) + 1) = .unwritten := by
    rw [upd, ite_eq_right (Nat.succ_ne_self _), cellsK_at (Nat.le_succ _)]
  have p0 : (SM (cellsK (a + j)) a u (cntK j) 0 j).put (F (a + j)) 1 = SM (upd (cellsK (a + j)) (F (a + j)) ⟨1, 0, .written⟩) a (F (a + j) + 1) (cntK j) 0 j := by
    rw [SM_put o0 (by omega) (by rw [e0]; rfl), e0, hu']
    rfl
  have p1 : (SM (upd (cellsK (a + j)) (F (a + j)) ⟨1, 0, .written⟩) a (F (a + j) + 1) (cntK j) 0 j).put (F (a + j) + 1) (ofK (g ^ F (a + j + 1))) = SM (cellsP (a + j)) a (F (a + (j + 1))) (cntK j) 0 j := by
    rw [SM_put (by omega) o1 (by rw [e1]; rfl), e1, hu2]
    rfl
  have hint : runHintS (M := SegMem GPow) (runK (a + j) j j) theHint 0 (SM (cellsK (a + j)) a u (cntK j) 0 j) =
      .ok ({ runK (a + j) j j with streams := #[⟨some ents, a + j + 1⟩] }, SM (cellsP (a + j)) a (F (a + (j + 1))) (cntK j) 0 j) := by
    have hp : putRunS (M := SegMem GPow) (F (a + j)) (ent (a + j)) (SM (cellsK (a + j)) a u (cntK j) 0 j) =
        .ok ((), ((SM (cellsK (a + j)) a u (cntK j) 0 j).put (F (a + j)) 1).put (F (a + j) + 1) (ofK (g ^ F (a + j + 1)))) := rfl
    rw [p0, p1] at hp
    unfold runHintS theHint
    exact (sbind (lift_ok r0)).trans ((sbind (lift_ok (pop_ok (by omega)))).trans ((sbind hp).trans rfl))
  have rd0 : (SM (cellsP (a + j)) a (F (a + (j + 1))) (cntK j) 0 j).read (F (a + j)) =
      (1, 0, SM (upd (cellsP (a + j)) (F (a + j)) ⟨1, 1, .written⟩) a (F (a + (j + 1))) (max (cntK j) 1) 1 j) := by
    rw [SM_read o0 (by omega) (by rw [cellsP_0]), cellsP_0, hu3]
  have rd1 : (SM (upd (cellsP (a + j)) (F (a + j)) ⟨1, 1, .written⟩) a (F (a + (j + 1))) (max (cntK j) 1) 1 j).read (F (a + j)) =
      (1, 1, SM (upd (upd (cellsP (a + j)) (F (a + j)) ⟨1, 1, .written⟩) (F (a + j)) ⟨1, 2, .written⟩) a (F (a + (j + 1))) (max (max (cntK j) 1) 2) 2 j) := by
    have e : upd (cellsP (a + j)) (F (a + j)) ⟨1, 1, .written⟩ (F (a + j)) = ⟨1, 1, .written⟩ := ite_eq_left rfl
    rw [SM_read o0 (by omega) (by rw [e]), e, hu3]
  have rd2 : (SM (upd (upd (cellsP (a + j)) (F (a + j)) ⟨1, 1, .written⟩) (F (a + j)) ⟨1, 2, .written⟩) a (F (a + (j + 1))) (max (max (cntK j) 1) 2) 2 j).read (F (a + j) + 1) =
      (ofK (g ^ F (a + j + 1)), 0, SM (cellsK (a + j + 1)) a (F (a + (j + 1))) 2 3 j) := by
    have e : upd (upd (cellsP (a + j)) (F (a + j)) ⟨1, 1, .written⟩) (F (a + j)) ⟨1, 2, .written⟩ (F (a + j) + 1) = ⟨ofK (g ^ F (a + j + 1)), 0, .written⟩ := by
      rw [upd, ite_eq_right (Nat.succ_ne_self _), upd, ite_eq_right (Nat.succ_ne_self _), cellsP_1]
    have e2 : max (max (max (cntK j) 1) 2) (0 + 1) = 2 := by unfold cntK; split <;> rfl
    rw [SM_read (by omega) o1 (by rw [e]), e, hu4, e2, ← cells_read (a + j)]
  exact ⟨hint, rd0, rd1, rd2⟩

/-- **One iteration of a segment.** -/
theorem seg_step {a j : Nat} (hj : j < 8) (ha : a + 8 < 23) : (segInterp thePlan).step (SegSt a j) = .ok (SegSt a (j + 1)) := by
  obtain ⟨r0, c0, c1, h1, h0, hm⟩ := frame_ok (k := a + j) (by omega)
  obtain ⟨hint, rd0, rd1, rd2⟩ := seg_parts hj ha
  let u := if j = 0 then 0 else F (a + j)
  let r1 : Run := ⟨0, F (a + j), N0, j, #[⟨some ents, a + j + 1⟩], fun i ↦ if i = 0 then j + 1 else 0⟩
  have hbc : (fun i ↦ if i = 0 then (runK (a + j) j j).bytecodeCount i + 1 else (runK (a + j) j j).bytecodeCount i) = r1.bytecodeCount := by
    funext i
    by_cases hi : i = 0 <;> simp [runK, r1, hi]
  have jump : runOpS (M := SegMem GPow) thePlan #[] r1 (.jump 0 0 1) (SM (cellsP (a + j)) a (F (a + (j + 1))) (cntK j) 0 j) =
      .ok (({ r1 with fp := F (a + j + 1) }, #[]), SM (cellsK (a + j + 1)) a (F (a + (j + 1))) 2 0 (j + 1)) := by
    unfold runOpS
    refine (sbind (lift_ok c0)).trans ((sbind (lift_ok c0)).trans ((sbind (lift_ok c1)).trans ((sbind (reads_ok rd0)).trans ((sbind (lift_ok inK_one)).trans ((sbind (reads_ok rd1)).trans
      ((sbind (lift_ok inK_one)).trans ((sbind (reads_ok rd2)).trans ((sbind (lift_ok (inK_ofK _))).trans ((sbind (a := ()) (s' := SM (cellsK (a + j + 1)) a (F (a + (j + 1))) 2 0 (j + 1)) ?_).trans ?_)))))))))
    · show Except.ok ((), (SM (cellsK (a + j + 1)) a (F (a + (j + 1))) 2 3 j).row 4) = _
      rw [SM_row]
    · rw [ite_eq_left (by decide)]
      exact (sbind (SM_log T0_lookup0 (by decide))).trans ((sbind (SM_log (T0_lookup (by omega)) hm)).trans rfl)
  have hst : stepAtS (M := SegMem GPow) thePlan #[] (runK (a + j) j j) (SM (cellsK (a + j)) a u (cntK j) 0 j) =
      .ok (({ r1 with fp := F (a + j + 1) }, #[]), SM (cellsK (a + j + 1)) a (F (a + (j + 1))) 2 0 (j + 1)) := by
    unfold stepAtS
    refine (sbind (a := { runK (a + j) j j with streams := #[⟨some ents, a + j + 1⟩] }) (s' := SM (cellsP (a + j)) a (F (a + (j + 1))) (cntK j) 0 j) ?_).trans
      ((sbind (a := ()) (s' := SM (cellsP (a + j)) a (F (a + (j + 1))) (cntK j) 0 j) ?_).trans ?_)
    · show (runHintS (M := SegMem GPow) (runK (a + j) j j) theHint 0 (SM (cellsK (a + j)) a u (cntK j) 0 j) >>= pure) = _
      rw [hint]
      rfl
    · show Except.ok ((), (SM (cellsP (a + j)) a (F (a + (j + 1))) (cntK j) 0 j).gGrow (max 2 (F (a + j)))) = _
      rw [SM_grow (by unfold N0 at h0 ⊢; omega)]
    · show runOpS (M := SegMem GPow) thePlan #[] ⟨0, F (a + j), N0, j, #[⟨some ents, a + j + 1⟩], fun i ↦ if i = 0 then (runK (a + j) j j).bytecodeCount i + 1 else (runK (a + j) j j).bytecodeCount i⟩ (.jump 0 0 1) _ = _
      rw [hbc]
      exact jump
  have hw : walkStepM (M := SegMem GPow) thePlan #[] (SM (cellsK (a + j)) a u (cntK j) 0 j) (runK (a + j) j j) =
      .ok (SM (cellsK (a + j + 1)) a (F (a + (j + 1))) 2 0 (j + 1), runK (a + (j + 1)) (j + 1) (j + 1), #[]) := by
    unfold walkStepM
    rw [ite_eq_right (by
      rintro (h | h)
      · have h : maxSteps ≤ j := h
        have : 1000 ≤ maxSteps := by decide
        omega
      · exact absurd h (by show ¬ (false = true); decide)), hst]
    rfl
  show (walkStepM (M := SegMem GPow) thePlan #[] (SM (cellsK (a + j)) a u (cntK j) 0 j) (runK (a + j) j j)).map _ = _
  rw [hw]
  rfl

theorem seg_head {a j : Nat} : (segMachine thePlan).interp.head (SegSt a j) = .ok false := by
  show walkHead thePlan (runK (a + j) j j) = _
  unfold walkHead
  rw [ite_eq_right (fun h ↦ absurd h.2 (by show F (a + j) ≠ 0; unfold F; omega)), ite_eq_right (by show ¬ (1 - 1 < 0); omega)]
  rfl

theorem seg_reached {a j pops : Nat} : reached (segMachine thePlan).interp (.at 0 0 pops) (SegSt a j) = (a + j == pops) := by
  simp [reached, segMachine, segInterp, interpHasHints, thePlan, runK, SegSt]

/-- **A segment's walk** from iteration `j` to its stop. -/
theorem seg_walk {a : Nat} (ha : a + 8 < 23) : ∀ n j, j + n = 8 → Walk (segMachine thePlan).interp (.at 0 0 (a + 8)) (SegSt a j) (.ok (true, SegSt a 8))
  | 0, j, h => by
    obtain rfl : j = 8 := by omega
    exact .stopped seg_head (seg_reached.trans (by simp))
  | n + 1, j, h => by
    exact .next seg_head (seg_reached.trans (by simp; omega)) (seg_step (by omega) ha) (seg_walk ha n (j + 1) (by omega))

/-- The state where a segment starts is the model's, from any cells. -/
theorem seg_init_of {c : Nat} (hc : c < 2) (cs : Nat → Cell) : (segMachine thePlan).init (M cs 2, runK 5 5 5, #[]) pred [5, 13, 21] c = ((M cs 2, runK 5 5 5, #[]), (SegSt (5 + 8 * c) 0).2) := by
  have hc' : c = 0 ∨ c = 1 := by omega
  have e1 : [5, 13, 21].getD c 0 = 5 + 8 * c := by rcases hc' with rfl | rfl <;> rfl
  have e2 : [5, 13, 21].getD (c + 1) 0 = 5 + 8 * c + 8 := by rcases hc' with rfl | rfl <;> rfl
  have p1 := pred_start (k := 5 + 8 * c) (by omega) (by omega)
  have p2 := pred_start (k := 5 + 8 * c + 8) (by omega) (by omega)
  have pa : predArgs pred (5 + 8 * c) = [] := rfl
  have pl : parLo pred [5, 13, 21] = F 5 := by decide
  have m1 : ∀ k, max (F k) low = F k := fun k ↦ by unfold F low; omega
  have m2 : max N0 low = N0 := by decide
  have m3 : F (5 + 8 * c + 8) + pred.stride = F (5 + 8 * c + 9) := by unfold F; show _ + 2 = _; omega
  show segInit _ _ _ _ = _
  unfold segInit SegSt segK runK cntK
  simp only [e1, e2, p1, p2, pa, pl, m1, m2, m3, List.foldl_nil, List.filter_nil, ite_self, ↓reduceIte, Nat.add_zero]
  simp [List.zipWith_toArray, pred]

/-- The state where a segment starts is the model's. -/
theorem seg_init {c : Nat} (hc : c < 2) : (segMachine thePlan).init (M (cellsK (5 + 8 * c)) 2, runK 5 5 5, #[]) pred [5, 13, 21] c = SegSt (5 + 8 * c) 0 := seg_init_of hc _

/-- Below the frame `j` the cells are those of each later iteration. -/
theorem cells_below {j k c : Nat} (hjk : j ≤ k) (h : c < F j) : cellsK k c = cellsK j c := by
  have hF : F j ≤ F k := by unfold F; omega
  have e : (65536 ≤ c ∧ c < F k) = (65536 ≤ c ∧ c < F j) := propext ⟨fun h' ↦ ⟨h'.1, h⟩, fun h' ↦ ⟨h'.1, by omega⟩⟩
  unfold cellsK
  simp only [e]

/-- **A segment's walk from the dispatch's memory**: its result is the same, and its own cells are those of the last iteration. -/
theorem seg_walk_from {c : Nat} (hc : c < 2) : ∃ y : WalkState GPow, Walk (segMachine thePlan).interp (.at 0 0 (5 + 8 * c + 8)) ((segMachine thePlan).init (St 5) pred [5, 13, 21] c) (.ok (true, (y, outK (5 + 8 * c)))) ∧
    (∀ k, F 5 + 16 * c ≤ k → k < F 5 + 16 * c + 16 → y.1.cells k = cellsK 21 k) ∧
    ∀ prog rs, SegRows thePlan prog (.at 0 0 (5 + 8 * c + 8)) (SegSt (5 + 8 * c) 0) rs → SegRows thePlan prog (.at 0 0 (5 + 8 * c + 8)) ((segMachine thePlan).init (St 5) pred [5, 13, 21] c) rs := by
  have hw := seg_walk (a := 5 + 8 * c) (by omega) 8 0 rfl
  have hsz : thePlan.prog.size ≤ maxIndex := by show 1 ≤ maxIndex; decide
  have hF : ∀ k, F k = 65536 + 2 * k := fun _ ↦ rfl
  let A : Nat → Prop := fun k ↦ ¬ (F 5 ≤ k ∧ k < F (5 + 8 * c))
  have e := seg_init_of hc (cellsK 5)
  have hs : Same A (toSegMem ((segMachine thePlan).init (St 5) pred [5, 13, 21] c)) (toSegMem (SegSt (5 + 8 * c) 0)) := by
    show Same A (toSegMem ((segMachine thePlan).init (M (cellsK 5) 2, runK 5 5 5, #[]) pred [5, 13, 21] c)) _
    rw [e]
    refine ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · show cellsK 5 k = cellsK (5 + 8 * c) k
      by_cases h : k < F 5
      · exact (cells_below (by omega) h).symm
      · rw [cellsK_at (by omega), cellsK_at (by have hk : ¬ (F 5 ≤ k ∧ k < F (5 + 8 * c)) := hk; omega)]
    · have hk : (Nat.ble (F (5 + 8 * c)) k && Nat.blt k (F (5 + 8 * c + 8)) || Nat.ble N0 k && Nat.blt k N0) = true := hk
      simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hk
      show ¬ (F 5 ≤ k ∧ k < F (5 + 8 * c))
      omega
    · have hk : ¬ (low ≤ k ∧ F 5 ≤ k) := hk
      have : low ≤ F 5 := by decide
      show ¬ (F 5 ≤ k ∧ k < F (5 + 8 * c))
      omega
  have h1 : ((segMachine thePlan).init (St 5) pred [5, 13, 21] c).2 = (SegSt (5 + 8 * c) 0).2 := by
    show ((segMachine thePlan).init (M (cellsK 5) 2, runK 5 5 5, #[]) pred [5, 13, 21] c).2 = _
    rw [e]
  obtain ⟨⟨y, g⟩, hw', hs', hg⟩ := segWalk_same hsz hw rfl hs (congrArg Prod.fst h1) (congrArg (fun x ↦ x.2.2) h1)
  obtain rfl : g = outK (5 + 8 * c) := hg
  refine ⟨y, hw', fun k h1 h2 ↦ ?_, fun prog rs h ↦ segRows_same hsz hw rfl h hs (congrArg Prod.fst h1) (congrArg (fun x ↦ x.2.2) h1)⟩
  have hc := hs'.cells k (by have := hF 5; have := hF (5 + 8 * c); show ¬ (F 5 ≤ k ∧ k < F (5 + 8 * c)); omega)
  refine hc.trans (show cellsK (5 + 8 * c + 8) k = cellsK 21 k from (cells_below (by omega) ?_).symm)
  have := hF 5
  have := hF (5 + 8 * c + 8)
  omega

/-- **The segments run to their stops.** -/
theorem segs_run : RunSegs (segMachine thePlan) pred (bounds 22 (segmentCount 22 2)) 0 (St 5) (some ((M (cellsK 21) 2, runK 5 5 5, #[]), [outK 5, outK 13])) := by
  rw [bounds_eq]
  have h0 := seg_walk (a := 5) (by decide) 8 0 rfl
  have h1 := seg_walk (a := 13) (by decide) 8 0 rfl
  rw [← seg_init (c := 0) (by decide)] at h0
  rw [← seg_init (c := 1) (by decide)] at h1
  exact .ran (by decide) h0 rfl (.ran (by decide) h1 rfl (.done (by decide)))

/-- The merge of a segment. -/
theorem merge_one {c : Nat} (hc : c < 2) : (segMachine thePlan).merge (M (cellsK 21) 2, runK (5 + 8 * c) (5 + 8 * c) 5, #[]) (outK (5 + 8 * c)) pred ([5, 13, 21].getD (c + 1) 0) (Nat.beq (c + 1) 2) =
    some (M (cellsK 21) 2, runK (5 + 8 * (c + 1)) (5 + 8 * (c + 1)) 5, #[]) := by
  have hc' : c = 0 ∨ c = 1 := by omega
  have e2 : [5, 13, 21].getD (c + 1) 0 = 5 + 8 * c + 8 := by rcases hc' with rfl | rfl <;> rfl
  have p2 := pred_start (k := 5 + 8 * c + 8) (by omega) (by omega)
  have pa : predArgs pred (5 + 8 * c + 8) = [] := rfl
  have hst : runStart (outK (5 + 8 * c)).1 = ⟨F (5 + 8 * c + 8), N0, [5 + 8 * c + 8]⟩ := by simp [runStart, outK, runK]
  have hmx : ¬ maxSteps < 5 + 8 * c + 8 := by
    have : 1000 ≤ maxSteps := by decide
    omega
  have e3 : 5 + 8 * (c + 1) = 5 + 8 * c + 8 := by omega
  rw [e2, e3]
  show segMerge (T := GPow) (M (cellsK 21) 2, runK (5 + 8 * c) (5 + 8 * c) 5, #[]) (outK (5 + 8 * c)) pred (5 + 8 * c + 8) (Nat.beq (c + 1) 2) = _
  unfold segMerge
  simp only [p2, pa, hst]
  have hs : (outK (5 + 8 * c)).2.1.seeds = [] := rfl
  have ho : (outK (5 + 8 * c)).2.1.overlay = fun _ ↦ none := rfl
  have hk : (outK (5 + 8 * c)).2.1.overlayKeys = [] := rfl
  have he : (outK (5 + 8 * c)).2.1.events = #[] := rfl
  have hl : (outK (5 + 8 * c)).2.1.links = fun _ ↦ [] := rfl
  have hu : ¬ N0 < (outK (5 + 8 * c)).2.1.used := by show ¬ N0 < F (5 + 8 * c + 8); unfold N0 F; omega
  have hct : (outK (5 + 8 * c)).2.1.counts = 2 := rfl
  have hsp : (outK (5 + 8 * c)).1.steps = 8 := rfl
  have hr : (runK (5 + 8 * c) (5 + 8 * c) 5).steps = 5 + 8 * c := rfl
  have hmu : (M (cellsK 21) 2).used = N0 := rfl
  have hany : ∀ l : List Nat, (l.any fun _ ↦ (Cell.unwritten != Cell.unwritten)) = false := fun l ↦ by simp
  simp only [hs, ho, hk, he, hl, hsp, hr, hmu, hct, hu, hmx, List.any_nil, Bool.false_eq_true, ne_eq, not_true_eq_false, or_self, ↓reduceIte, Option.map_none, Option.getD_none, List.find?_nil, hany, Bool.and_false,
    List.all_nil, Bool.not_true, List.foldlM_toArray, List.foldl_nil, ite_self, List.append_nil]
  simp [M, runK]

/-- **The merges succeed.** -/
theorem segs_merge : mergeAll (segMachine thePlan) pred (bounds 22 (segmentCount 22 2)) ((bounds 22 (segmentCount 22 2)).length - 1) 0 (M (cellsK 21) 2, runK 5 5 5, #[]) [outK 5, outK 13] =
    some (M (cellsK 21) 2, runK 21 21 5, #[]) := by
  rw [bounds_eq]
  show ((segMachine thePlan).merge (M (cellsK 21) 2, runK 5 5 5, #[]) (outK 5) pred ([5, 13, 21].getD (0 + 1) 0) (Nat.beq (0 + 1) 2)).bind _ = _
  rw [merge_one (c := 0) (by decide)]
  show ((segMachine thePlan).merge (M (cellsK 21) 2, runK 13 13 5, #[]) (outK 13) pred ([5, 13, 21].getD (1 + 1) 0) (Nat.beq (1 + 1) 2)).bind _ = _
  rw [merge_one (c := 1) (by decide)]
  rfl

end

#guard_axioms ready
#guard_axioms prepared
#guard_axioms first
#guard_axioms segs_run
#guard_axioms segs_merge

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
