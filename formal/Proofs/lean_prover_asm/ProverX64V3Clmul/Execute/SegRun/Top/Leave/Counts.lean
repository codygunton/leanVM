module

public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Entry
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Fit
public import ProverAsm.Model.Segments.MergeCounts
public import ProverAsm.Model.Segments.DispatchRows
public import ProverAsm.Model.Segments.FinRows
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# A merged dispatch keeps the counts (the model)

`dispatchCounts`: `DispatchCounts c`. After the merges, memory's access counts are the dispatch's
start's and one for each time the segments' rows name a cell, the bytecode counts the start's and the
rows' at each pc; both in range, nothing past `used`.

The argument asks no serial run beside the merges (after an unwritten read there is none that the
statement's run tracks). `CntInv c m E`: segments `0` to `c - 1` merged into `m`, their rows' emits `E`,
from the dispatch's start `s0`, the segments' memory `s'`:

- a cell of no later segment counts `s0`'s and `E`'s; one of a later segment is still as the segments
  left it (`s'`);
- segment `c`'s cells: the count it started from (`segInit`, its predicted arguments in place) is
  `s0`'s and `E`'s, since the merge before checked that segment `c - 1` left there what was predicted;
- a cell only later segments own is not in `E`: a segment that touches one gives up.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave

open ProverAsm.Model.Execute (WalkState Plan Run Mem Cell arms maxSteps)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
open ProverAsm.Model.Trace (Emit esCnt esBc)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (segWalk_grow)

/-- Segment `c`'s own ranges (the worker's contract has a `segOwn` too). -/
local notation "sOwn" => ProverAsm.Model.Segments.segOwn

@[expose] public section

/-- **The counts after `c` merges** into `m`, the merged segments' rows' emits `E`. -/
structure CntInv (p : Prediction Arg) (bs : List Nat) (s0 s' : WalkState GPow) (c : Nat)
    (m : WalkState GPow) (E : List Emit) : Prop where
  out : ∀ k, ¬ Later p bs c k → (m.1.cells k).count = (s0.1.cells k).count + esCnt E k
  late : ∀ k, Later p bs c k → (m.1.cells k).count = (s'.1.cells k).count
  lateU : ∀ k, Later p bs c k → m.1.used ≤ k → m.1.cells k = s'.1.cells k
  clean : ∀ k, ¬ Later p bs c k → m.1.used ≤ k → m.1.cells k = .unwritten
  now : c + 1 < bs.length → ∀ k, SegCells p bs c k →
    (s0.1.cells k).count + esCnt E k = ((segInit s0 p bs c).1.1.cells k).count
  nowU : c + 1 < bs.length → ∀ k, SegCells p bs c k → m.1.used ≤ k →
    (segInit s0 p bs c).1.1.cells k = .unwritten
  after : ∀ k, Later p bs (c + 1) k → ¬ SegCells p bs c k → esCnt E k = 0
  used : s0.1.used ≤ m.1.used
  le : ∀ k, ¬ Later p bs c k → (m.1.cells k).count ≤ m.1.counts
  ge : s0.1.counts ≤ m.1.counts
  bound : m.1.counts ≤ 30 * m.2.1.steps
  bc : m.2.1.bytecodeCount = s0.2.1.bytecodeCount

end

public section

theorem esCnt_append (E F : List Emit) (k : Nat) : esCnt (E ++ F) k = esCnt E k + esCnt F k := by
  simp only [esCnt, List.flatMap_append, List.count_append]

theorem esBc_append (E F : List Emit) (i : Nat) : esBc (E ++ F) i = esBc E i + esBc F i := by
  simp only [esBc, List.countP_append]

variable {plan : Plan} {prog : LeanVM.Semantics.LeanIsaProgram} {threads : Nat} {s v si si' : WalkState GPow}
  {p : Prediction Arg} {n c : Nat} {g : SegOut}

/-- An argument predicted at `k`, at or above `low`, is the next segment's first frame's, which the
merge skips. -/
theorem skip_of_arg (hq : prep (execDriver plan) threads s (.ready p n v))
    (hc : c + 1 < segmentCount n threads) {stop : Stop} {b : Bool}
    (hw : Walk (segInterp plan) stop (segInit si p (bounds n (segmentCount n threads)) c)
      (.ok (b, (si', g)))) {k : Nat} (hlow : low ≤ k) {x : Nat × Cell}
    (hx : x ∈ predArgs p ((bounds n (segmentCount n threads)).getD (c + 1) 0)) (hxk : x.1 = k) :
    mergeSkip g.2.1 (Nat.beq (c + 1) (segmentCount n threads)) k = true := by
  have hb : (bounds n (segmentCount n threads)).getD (c + 1) 0 =
      bound n (segmentCount n threads) (c + 1) := bounds_getD (by omega)
  have hnext : g.2.1.next = ((max (p.start (bound n (segmentCount n threads) (c + 1))).fp low),
      (p.start (bound n (segmentCount n threads) (c + 1))).fp + p.stride) := by
    have := congrArg Prod.snd (segWalk_fixed hw)
    rw [← hb]
    exact this
  have hlast : Nat.beq (c + 1) (segmentCount n threads) = false := by
    cases hbq : Nat.beq (c + 1) (segmentCount n threads)
    · rfl
    · have := Nat.eq_of_beq_eq_true hbq
      omega
  obtain ⟨a, ha, hxa⟩ := List.mem_map.1 hx
  have hx1 : x.1 = (p.start (bound n (segmentCount n threads) (c + 1))).fp + a.1 := by
    rw [← hxa, ← hb]
  have := (prep_args hq a ha).1
  simp only [mergeSkip, hlast, Bool.false_eq_true, ↓reduceIte, hnext, inRange, Bool.and_eq_true,
    Nat.ble_eq, Nat.blt_eq]
  omega

/-- **A later segment's start**: its predicted arguments at and above `low`, and memory's cells. -/
theorem segInit_succ_cell (hq : prep (execDriver plan) threads s (.ready p n v)) (s0 : WalkState GPow)
    (bs : List Nat) (k : Nat) :
    (segInit s0 p bs (c + 1)).1.1.cells k =
      if low ≤ k ∧ ((predArgs p (bs.getD (c + 1) 0)).find? (·.1 == k)).isSome then
        predCell p (bs.getD (c + 1) 0) k else s0.1.cells k := by
  have hinit : (segInit s0 p bs (c + 1)).1.1 = (predArgs p (bs.getD (c + 1) 0)).foldl
      (fun (m : Mem GPow) x ↦ if low ≤ x.1 then m.setCell x.1 x.2 else m) s0.1 := by
    simp only [segInit, Nat.add_one_ne_zero, ↓reduceIte]
  have hnd : ((predArgs p (bs.getD (c + 1) 0)).map (·.1)).Nodup := by
    have heq : (predArgs p (bs.getD (c + 1) 0)).map (·.1) =
        (p.args.map (·.1)).map ((p.start (bs.getD (c + 1) 0)).fp + ·) := by
      simp [predArgs, Function.comp_def]
    rw [heq]
    exact (prep_args_nodup hq).map fun _ _ h ↦ Nat.add_left_cancel h
  rw [hinit]
  rcases hf : (predArgs p (bs.getD (c + 1) 0)).find? (·.1 == k) with _ | x
  · rw [ite_eq_right fun h ↦ absurd h.2 (by rw [hf]; decide)]
    exact foldl_setArgs_other k _ _ fun x hx _ hxk ↦ by
      have := List.find?_eq_none.1 hf x hx
      simp [hxk] at this
  · have hx := List.mem_of_find?_eq_some hf
    have hxk : x.1 = k := by simpa using List.find?_some hf
    by_cases hlow : low ≤ k
    · rw [ite_eq_left ⟨hlow, by rw [hf]; rfl⟩]
      have hset := foldl_setArgs_mem _ s0.1 hnd x hx (hxk ▸ hlow)
      rw [hxk] at hset
      rw [hset]
      unfold predCell
      rw [hf]
      rfl
    · rw [ite_eq_right fun h ↦ hlow h.1]
      exact foldl_setArgs_other k _ _ fun y _ hy hyk ↦ hlow (hyk ▸ hy)

/-- The segments' own cells are apart. -/
theorem own_unique (hq : prep (execDriver plan) threads s (.ready p n v)) {i j k : Nat}
    (hi : i < segmentCount n threads) (hj : j < segmentCount n threads)
    (h1 : ownIn (sOwn p (bounds n (segmentCount n threads)) i) k = true)
    (h2 : ownIn (sOwn p (bounds n (segmentCount n threads)) j) k = true) : i = j :=
  owns_unique (ready_of_prep hq) hi hj ((ownIn_segOwn hi).1 h1) ((ownIn_segOwn hj).1 h2)

/-- **The counts a segment starts from** are at most the dispatch start's highest: `si` is the start
`s0` but for earlier segments' cells, which the segment sees unwritten. -/
theorem segStart_le (hq : prep (execDriver plan) threads s (.ready p n v)) (hv : v.1.CountsLe)
    (hc : c < segmentCount n threads)
    (hsi : MemOff (fun k ↦ ∃ j, j < c ∧ SegCells p (bounds n (segmentCount n threads)) j k)
      (dispatchStart plan v p n).1 si.1) (k : Nat) :
    (toSegMem (segInit si p (bounds n (segmentCount n threads)) c)).cnt k ≤ v.1.counts := by
  set bs := bounds n (segmentCount n threads) with hbs
  have hargs := predArgs_count_le (ready_of_prep hq) hv (m := v) (t := v) (Nat.le_refl _) rfl (bs.getD c 0)
  have hcell : (∀ j, j < c → ¬ SegCells p bs j k) →
      ((segInit si p bs c).1.1.cells k).count ≤ v.1.counts := fun hn ↦ by
    have h1 : si.1.cells k = (dispatchStart plan v p n).1.cells k :=
      hsi.1 k fun ⟨j, hj, hjk⟩ ↦ hn j hj hjk
    rcases segInit_cells_cases si p bs c k with e | ⟨x, hx, e⟩
    · rw [e, h1]; exact hv k
    · rw [e]; exact hargs x hx
  show ((toSegMem (segInit si p bs c)).view k).count ≤ _
  cases ho : (toSegMem (segInit si p bs c)).own k with
  | true =>
    rw [SegMem.view_of_own ho]
    refine hcell fun j hj hjk ↦ ?_
    have := own_unique hq (by omega) hc (segCells_ownIn (ready_of_prep hq) (by omega : j < _) k hjk) ho
    omega
  | false =>
    rw [SegMem.view_of_none ho rfl]
    unfold SegMem.fresh
    split
    · rename_i seed hs
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hs
      have hxs : x ∈ (predArgs p (bs.getD c 0)).filter (·.1 < low) := List.mem_of_find?_eq_some hx
      exact hargs x (List.mem_filter.mp hxs).1
    · split
      · exact Nat.zero_le _
      · rename_i hnf
        split
        · refine hcell fun j hj hjk ↦ hnf ?_
          have hjN : j < segmentCount n threads := by omega
          have hO := segCells_owns (ready_of_prep hq) hjN hjk
          have h1 := owns_low hO
          have h2 : parLo p bs ≤ k := parLo_le hjN hO
          cases hnx : inRange (toSegMem (segInit si p bs c)).seg.next k with
          | true => rfl
          | false =>
            have hf : (toSegMem (segInit si p bs c)).foreign k = true := by
              unfold SegMem.foreign
              rw [hnx]
              have h3 : (toSegMem (segInit si p bs c)).seg.parLo = parLo p bs := rfl
              rw [h3]
              simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq]
              exact ⟨h1, h2⟩
            rw [hf]
            rfl
        · exact Nat.zero_le _

/-- A cell of the next segment's first frame enters the overlay unwritten. -/
theorem fresh_next (bs : List Nat) {k : Nat} (hlow : low ≤ k)
    (hn : inRange (toSegMem (segInit si p bs c)).seg.next k = true) :
    (toSegMem (segInit si p bs c)).fresh k = .unwritten := by
  unfold SegMem.fresh
  split
  · rename_i seed hs
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hs
    have hxs : x ∈ (predArgs p (bs.getD c 0)).filter (·.1 < low) := List.mem_of_find?_eq_some hx
    have h1 := (List.mem_filter.mp hxs).2
    have h2 : x.1 = k := by simpa using List.find?_some hx
    simp only [decide_eq_true_eq] at h1
    omega
  · rw [hn]
    rfl

/-- **The merge of segment `c`** keeps the counts. -/
theorem CntInv.step (hsz : plan.prog.size ≤ 2 ^ 32)
    (hq : prep (execDriver plan) threads s (.ready p n v)) (hvl : v.1.CountsLe) (hvc : v.1.Clean)
    {s' m m' : WalkState GPow} {E : List Emit} (hc : c < segmentCount n threads)
    (hw : Walk (segInterp plan) (p.stop ((bounds n (segmentCount n threads)).getD (c + 1) 0))
      (segInit si p (bounds n (segmentCount n threads)) c) (.ok (true, (si', g))))
    (hab : g.2.1.abandoned = false)
    (hsi : MemOff (fun k ↦ ∃ j, j < c ∧ SegCells p (bounds n (segmentCount n threads)) j k)
      (dispatchStart plan v p n).1 si.1)
    (hoff : MemOff (Later p (bounds n (segmentCount n threads)) (c + 1)) si'.1 s'.1)
    {rs : List ProverAsm.Model.Execute.PassRow}
    (hrs : SegRows plan prog (p.stop ((bounds n (segmentCount n threads)).getD (c + 1) 0))
      (segInit si p (bounds n (segmentCount n threads)) c) rs)
    (I : CntInv p (bounds n (segmentCount n threads)) (dispatchStart plan v p n) s' c m E)
    (hm : segMerge m g p ((bounds n (segmentCount n threads)).getD (c + 1) 0)
      (Nat.beq (c + 1) (segmentCount n threads)) = some m') :
    CntInv p (bounds n (segmentCount n threads)) (dispatchStart plan v p n) s' (c + 1) m'
      (E ++ rs.map (·.emit)) := by
  set N := segmentCount n threads with hN
  set bs := bounds n N with hbs
  set s0 := dispatchStart plan v p n with hs0
  set last := Nat.beq (c + 1) N with hlast
  set r := esCnt (rs.map (·.emit)) with hr
  have hlen : bs.length = N + 1 := bounds_length _ _
  have hcnt : ∀ k, (toSegMem (si', g)).cnt k = (toSegMem (segInit si p bs c)).cnt k + r k :=
    (segWalk_counts hsz hw hrs).1
  have hOF := segWalk_overFrom hw
  have hKM := segWalk_keysMax hw
  have hK := segWalk_keep hw (segInit_LB si bs c)
  have hMC := merge_counts hm
  obtain ⟨m1, -, -, -, -, hchk, hinit, hm'⟩ := segMerge_some hm
  have hsteps : m'.2.1.steps = m.2.1.steps + g.1.steps := by rw [hm']; rfl
  have hbc : m'.2.1.bytecodeCount = m.2.1.bytecodeCount := by rw [hm']; rfl
  have hstart := segStart_le (si := si) hq hvl hc hsi
  obtain ⟨-, -, hgrow⟩ := segWalk_grow hw (Nat.zero_le _)
  have hr10 : ∀ k, r k ≤ 10 * g.1.steps := fun k ↦ by
    have h1 : (toSegMem (si', g)).cnt k ≤
        (toSegMem (segInit si p bs c)).cnt k + 10 * (g.1.steps - 0) := hgrow k
    have h2 := hcnt k
    omega
  -- whose cells are whose
  have hownE : ∀ k, (toSegMem (si', g)).own k = (toSegMem (segInit si p bs c)).own k :=
    fun k ↦ by rw [hKM.own]
  have hownO : ∀ k, (toSegMem (segInit si p bs c)).own k = ownIn (sOwn p bs c) k := fun _ ↦ rfl
  have hLN : ∀ {j k}, Later p bs j k → ∃ i, j ≤ i ∧ i < N ∧ SegCells p bs i k := fun ⟨i, h1, h2, h3⟩ ↦
    ⟨i, h1, by omega, h3⟩
  have hLsucc : ∀ {k}, Later p bs (c + 1) k → Later p bs c k := fun ⟨i, h1, h2, h3⟩ ↦
    ⟨i, by omega, h2, h3⟩
  have hLc : ∀ {k}, SegCells p bs c k → Later p bs c k := fun h ↦ ⟨c, Nat.le_refl _, by omega, h⟩
  have hnotown : ∀ {k}, Later p bs (c + 1) k → ownIn (sOwn p bs c) k = false := fun {k} h ↦ by
    cases hk : ownIn (sOwn p bs c) k
    · rfl
    · exact absurd h (ownIn_not_later (ready_of_prep hq) hc k hk)
  have hsplit : ∀ {k}, ¬ Later p bs (c + 1) k → ownIn (sOwn p bs c) k = false → ¬ Later p bs c k := by
    rintro k h1 h2 ⟨i, hi, hi', hik⟩
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · rw [segCells_ownIn (ready_of_prep hq) hc k hik] at h2; cases h2
    · exact h1 ⟨i, hi, hi', hik⟩
  have hov : ∀ k o, g.2.1.overlay k = some o → ¬ Later p bs (c + 1) k ∨ mergeSkip g.2.1 last k = true :=
    hovG_of (ready_of_prep hq) hw hab
  have hovO : ∀ {k o}, g.2.1.overlay k = some o → ownIn (sOwn p bs c) k = false := fun h ↦
    (hKM.keys _ _ h).1
  -- an own cell: what it started at and what the segments left
  have hsik : ∀ {k}, ownIn (sOwn p bs c) k = true → si.1.cells k = s0.1.cells k := fun {k} hk ↦
    hsi.1 k fun ⟨j, hj, hjk⟩ ↦ by
      have := own_unique hq (by omega) hc (segCells_ownIn (ready_of_prep hq) (by omega : j < _) k hjk) hk
      omega
  have hs'k : ∀ {k}, ownIn (sOwn p bs c) k = true → s'.1.cells k = si'.1.cells k := fun {k} hk ↦
    hoff.1 k (ownIn_not_later (ready_of_prep hq) hc k hk)
  have hOwn : ∀ {k}, ownIn (sOwn p bs c) k = true →
      (s'.1.cells k).count = ((segInit s0 p bs c).1.1.cells k).count + r k := fun {k} hk ↦ by
    have h1 := hcnt k
    unfold SegMem.cnt at h1
    rw [SegMem.view_of_own ((hownE k).trans hk),
      SegMem.view_of_own (y := toSegMem (segInit si p bs c)) hk] at h1
    rw [hs'k hk, ← segInit_cells_congr (hsik hk)]
    exact h1
  -- a cell not its own: what it added
  have hNone : ∀ {k}, ownIn (sOwn p bs c) k = false → g.2.1.overlay k = none → r k = 0 :=
    fun {k} hk ho ↦ by
      have h1 := hcnt k
      unfold SegMem.cnt at h1
      rw [SegMem.view_of_none (y := toSegMem (si', g)) ((hownE k).trans hk) ho,
        SegMem.view_of_none (y := toSegMem (segInit si p bs c)) hk rfl,
        SegMem.fresh_eq hOF.grows hOF.fixed hOF.parLo hk] at h1
      omega
  have hSome : ∀ {k o}, g.2.1.overlay k = some o →
      o.cell.count = o.init + r k ∧ o.init ≤ v.1.counts := fun {k o} ho ↦ by
    have hk := hovO ho
    have h1 := hcnt k
    have h2 := (hOF.new k o ho rfl).2.1
    have h3 := hstart k
    unfold SegMem.cnt at h1 h3
    rw [SegMem.view_of_none (y := toSegMem (segInit si p bs c)) hk rfl, ← h2] at h1 h3
    rw [SegMem.view_of_over (y := toSegMem (si', g)) ((hownE k).trans hk) ho] at h1
    exact ⟨h1, h3⟩
  -- the merge's check of the next segment's arguments
  have hskipL : ∀ {k}, mergeSkip g.2.1 last k = true →
      Later p bs (c + 1) k ∧ c + 1 < N ∧ low ≤ k ∧ inRange g.2.1.next k = true ∧
        (((g.2.1.overlay k).map (·.cell)).getD .unwritten = predCell p (bs.getD (c + 1) 0) k) ∧
        (s0.1.cells k).count = 0 := fun {k} hk ↦ by
    obtain ⟨h1, h2⟩ := mergeSkip_next hc hw hk
    have hl : last = false := by
      cases hb : last
      · rfl
      · have := Nat.eq_of_beq_eq_true (hlast.symm.trans hb)
        omega
    have h3 : inRange g.2.1.next k = true := by
      have h := hk
      unfold mergeSkip at h
      rw [hl] at h
      exact h
    refine ⟨held_later hc hw k hk, h1, ?_, h3, ?_, (held_untouched (ready_of_prep hq) hc hw k hk).2⟩
    · unfold Prediction.InNext at h2
      omega
    · refine hchk hl k ?_
      simp only [inRange, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h3
      simp only [cellRange, List.mem_range'_1]
      omega
  -- a later segment's cell: what the segments so far added is nothing but its predicted count
  have hE0 : ∀ {k}, Later p bs (c + 1) k → esCnt E k = 0 := fun {k} hk ↦
    I.after k hk fun h ↦ by
      have := segCells_ownIn (ready_of_prep hq) hc k h
      rw [hnotown hk] at this
      cases this
  constructor
  case out =>
    intro k hk
    rw [esCnt_append]
    cases ho : ownIn (sOwn p bs c) k with
    | true =>
      have hon : g.2.1.overlay k = none := by
        cases h : g.2.1.overlay k with
        | none => rfl
        | some o => rw [hovO h] at ho; cases ho
      have hS : SegCells p bs c k := .inl ho
      rw [hMC.other k (.inl hon), I.late k (hLc hS), hOwn ho, ← I.now (by omega) k hS]
      exact Nat.add_assoc _ _ _
    | false =>
      have hL := hsplit hk ho
      have h1 := I.out k hL
      cases hoo : g.2.1.overlay k with
      | none =>
        rw [hMC.other k (.inl hoo), h1]
        have := hNone ho hoo
        show _ = _ + (_ + r k)
        omega
      | some o =>
        have hs : mergeSkip g.2.1 last k = false := by
          cases h : mergeSkip g.2.1 last k
          · rfl
          · exact absurd (hskipL h).1 hk
        have hkey := (hKM.keys k o hoo).2
        obtain ⟨h2, -⟩ := hSome hoo
        have h3 := hinit k hkey hs o hoo
        have h4 : (memCell m.1 k).count = (m.1.cells k).count := by
          rw [memCell_count]
          split
          · rfl
          · rw [I.clean k hL (by omega)]; rfl
        rw [(hMC.over k o hoo hs hkey).1]
        show _ = _ + (_ + r k)
        rw [h4] at h3 ⊢
        split <;> omega
  case late =>
    intro k hk
    have hn : g.2.1.overlay k = none ∨ mergeSkip g.2.1 last k = true := by
      cases h : g.2.1.overlay k with
      | none => exact .inl rfl
      | some o => exact .inr ((hov k o h).resolve_left fun h' ↦ h' hk)
    rw [hMC.other k hn, I.late k (hLsucc hk)]
  case lateU =>
    intro k hk hu
    rw [hMC.above k hu, I.lateU k (hLsucc hk) (Nat.le_trans hMC.used.1 hu)]
  case clean =>
    intro k hk hu
    rw [hMC.above k hu]
    cases ho : ownIn (sOwn p bs c) k with
    | true =>
      have hS : SegCells p bs c k := .inl ho
      have hu1 := Nat.le_trans hMC.used.1 hu
      have h1 : si'.1.cells k = (segInit si p bs c).1.1.cells k := by
        by_contra hne
        have h2 : k < g.2.1.used := hK.cells k hne
        have := hMC.used.2
        omega
      rw [I.lateU k (hLc hS) hu1, hs'k ho, h1, segInit_cells_congr (hsik ho)]
      exact I.nowU (by omega) k hS hu1
    | false => exact I.clean k (hsplit hk ho) (Nat.le_trans hMC.used.1 hu)
  case now =>
    intro hl k hS
    have hL : Later p bs (c + 1) k := ⟨c + 1, Nat.le_refl _, hl, hS⟩
    have ho := hnotown hL
    rw [esCnt_append, hE0 hL, Nat.zero_add, segInit_succ_cell hq]
    show _ + r k = _
    split
    · rename_i hf
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hf.2
      have hs := skip_of_arg hq (by omega) hw hf.1 (List.mem_of_find?_eq_some hx)
        (by simpa using List.find?_some hx)
      obtain ⟨-, -, -, -, h5, h6⟩ := hskipL hs
      rw [h6, ← h5]
      cases hoo : g.2.1.overlay k with
      | none => rw [hNone ho hoo]; rfl
      | some o =>
        have h7 := held_overlay_init hw k o hs hoo
        have h8 := (hSome hoo).1
        show 0 + r k = o.cell.count
        omega
    · rename_i hf
      suffices r k = 0 by omega
      cases hoo : g.2.1.overlay k with
      | none => exact hNone ho hoo
      | some o =>
        have hs := (hov k o hoo).resolve_left fun h' ↦ h' hL
        obtain ⟨-, -, h3, -, h5, -⟩ := hskipL hs
        have h6 : (predArgs p (bs.getD (c + 1) 0)).find? (·.1 == k) = none := by
          cases h : (predArgs p (bs.getD (c + 1) 0)).find? (·.1 == k) with
          | none => rfl
          | some x => exact absurd ⟨h3, by rw [h]; rfl⟩ hf
        rw [hoo] at h5
        unfold predCell at h5
        rw [h6] at h5
        have h7 : o.cell = Cell.unwritten := h5
        have h8 := (hSome hoo).1
        rw [h7] at h8
        have h9 : (Cell.unwritten).count = 0 := rfl
        omega
  case nowU =>
    intro hl k hS hu
    have hL : Later p bs (c + 1) k := ⟨c + 1, Nat.le_refl _, hl, hS⟩
    have ho := hnotown hL
    rw [segInit_succ_cell hq]
    split
    · rename_i hf
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hf.2
      have hxm := List.mem_of_find?_eq_some hx
      have hs := skip_of_arg hq (by omega) hw hf.1 hxm (by simpa using List.find?_some hx)
      obtain ⟨-, -, h3, h4, h5, -⟩ := hskipL hs
      cases hoo : g.2.1.overlay k with
      | none => rw [← h5, hoo]; rfl
      | some o =>
        exfalso
        rw [hoo] at h5
        have h6 : o.cell = predCell p (bs.getD (c + 1) 0) k := h5
        have h7 : (predCell p (bs.getD (c + 1) 0) k).state = .written := by
          unfold predCell
          rw [hx]
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hxm
          exact (prep_args hq a ha).2
        have h8 : ((toSegMem (si', g)).view k).state = .written := by
          rw [SegMem.view_of_over (y := toSegMem (si', g)) ((hownE k).trans ho) hoo, h6]
          exact h7
        have hnx : (toSegMem (segInit si p bs c)).seg.next = g.2.1.next :=
          (congrArg Prod.snd (segWalk_fixed hw)).symm
        rcases hK.newW k h8 with h9 | h9
        · rw [SegMem.view_of_none (y := toSegMem (segInit si p bs c)) ho rfl,
            fresh_next bs h3 (by rw [hnx]; exact h4)] at h9
          cases h9
        · have h10 : k < g.2.1.used := h9
          have := hMC.used.2
          omega
    · exact hvc k (Nat.le_trans I.used (Nat.le_trans hMC.used.1 hu))
  case after =>
    intro k hk hS
    have hL : Later p bs (c + 1) k := by
      obtain ⟨i, h1, h2, h3⟩ := hk
      exact ⟨i, by omega, h2, h3⟩
    rw [esCnt_append, hE0 hL, Nat.zero_add]
    have ho := hnotown hL
    cases hoo : g.2.1.overlay k with
    | none => exact hNone ho hoo
    | some o =>
      have hs := (hov k o hoo).resolve_left fun h' ↦ h' hL
      exact absurd (held_segCells hc hw k hs) hS
  case used => exact Nat.le_trans I.used hMC.used.1
  case le =>
    intro k hk
    cases ho : ownIn (sOwn p bs c) k with
    | true =>
      have hon : g.2.1.overlay k = none := by
        cases h : g.2.1.overlay k with
        | none => rfl
        | some o => rw [hovO h] at ho; cases ho
      have hS : SegCells p bs c k := .inl ho
      rw [hMC.other k (.inl hon), I.late k (hLc hS), hs'k ho]
      have h1 : (toSegMem (si', g)).cnt k ≤ Nat.max g.2.1.counts
        ((toSegMem (segInit si p bs c)).cnt k) := hKM.max k ho
      have h2 : (toSegMem (si', g)).cnt k = (si'.1.cells k).count := by
        unfold SegMem.cnt
        rw [SegMem.view_of_own ((hownE k).trans ho)]
        rfl
      rw [h2] at h1
      refine Nat.le_trans h1 (Nat.max_le.mpr ⟨hMC.counts.2, ?_⟩)
      exact Nat.le_trans (hstart k) (Nat.le_trans I.ge hMC.counts.1)
    | false =>
      have h1 := I.le k (hsplit hk ho)
      cases hoo : g.2.1.overlay k with
      | none => rw [hMC.other k (.inl hoo)]; exact Nat.le_trans h1 hMC.counts.1
      | some o =>
        cases hs : mergeSkip g.2.1 last k with
        | true => rw [hMC.other k (.inr hs)]; exact Nat.le_trans h1 hMC.counts.1
        | false =>
          obtain ⟨h2, h3⟩ := hMC.over k o hoo hs (hKM.keys k o hoo).2
          rw [h2]
          split
          · exact h3 ‹_›
          · exact Nat.le_trans h1 hMC.counts.1
  case ge => exact Nat.le_trans I.ge hMC.counts.1
  case bound =>
    have hge : v.1.counts ≤ m.1.counts := I.ge
    have hb := I.bound
    rw [hsteps]
    refine hMC.bound _ (by omega) ?_ fun k o hoo hs ↦ ?_
    · rcases segWalk_countsSeen hw with h1 | ⟨k, h1⟩
      · have : g.2.1.counts = 0 := h1
        omega
      · have h2 : g.2.1.counts ≤ (toSegMem (si', g)).cnt k := h1
        have h3 := hcnt k
        have h4 : (toSegMem (segInit si p bs c)).cnt k ≤ v.1.counts := hstart k
        have h5 := hr10 k
        omega
    · obtain ⟨h1, h2⟩ := hSome hoo
      have h3 := hr10 k
      have hL := hsplit ((hov k o hoo).resolve_right (by rw [hs]; decide)) (hovO hoo)
      have h4 := I.le k hL
      have h5 : (memCell m.1 k).count ≤ (m.1.cells k).count := by
        rw [memCell_count]
        split
        · exact Nat.le_refl _
        · exact Nat.zero_le _
      omega
  case bc => rw [hbc]; exact I.bc

/-- **After all merges**, by the segments' rows. -/
theorem CntInv.merged (hsz : plan.prog.size ≤ 2 ^ 32)
    (hq : prep (execDriver plan) threads s (.ready p n v)) (hvl : v.1.CountsLe) (hvc : v.1.Clean)
    {s' : WalkState GPow} {gs : List SegOut}
    (hr : RunSegs (segMachine plan) p (bounds n (segmentCount n threads)) 0
      (dispatchStart plan v p n) (some (s', gs))) {mf : WalkState GPow} :
    ∀ {c : Nat} {si m : WalkState GPow} {acc : Nat → Nat} {rows : List ProverAsm.Model.Trace.CountRow},
      SegsCountRows plan prog p (bounds n (segmentCount n threads)) (segmentCount n threads) c si m
        acc rows →
      ∀ {E : List Emit}, RunSegsAt (segMachine plan) p (bounds n (segmentCount n threads)) 0
        (dispatchStart plan v p n) c si → c ≤ segmentCount n threads →
      mergeAll (segMachine plan) p (bounds n (segmentCount n threads)) (segmentCount n threads) c m
        (gs.drop c) = some mf →
      CntInv p (bounds n (segmentCount n threads)) (dispatchStart plan v p n) s' c m E →
      CntInv p (bounds n (segmentCount n threads)) (dispatchStart plan v p n) s'
        (segmentCount n threads) mf (E ++ rows.map (·.emit)) ∧
      mf.2.1.steps = m.2.1.steps + ((gs.drop c).map (·.1.steps)).sum ∧
      ∀ i, ((gs.drop c).map (·.1.bytecodeCount i)).sum = esBc (rows.map (·.emit)) i ∧
        ((gs.drop c).map (·.1.bytecodeCount i)).sum ≤ ((gs.drop c).map (·.1.steps)).sum := by
  have hlen : gs.length = segmentCount n threads := by
    rw [hr.length, bounds_length]
    omega
  intro c si m acc rows h
  induction h with
  | @done c s m acc hle =>
    intro E _ hcN hmf I
    rw [bounds_length] at hle
    have hcN : c = segmentCount n threads := by omega
    subst hcN
    rw [← hlen, List.drop_length] at hmf ⊢
    cases hmf
    rw [hlen]
    exact ⟨by simpa using I, by simp, fun i ↦ by simp [esBc]⟩
  | @ran c s s1 m m' acc g r rs rest hlt hw ho hrs hm hrest ih =>
    intro E hat hcN hmf I
    have hc : c < segmentCount n threads := by rw [bounds_length] at hlt; omega
    have hgc := runSegs_out hr hat hlt hw ho
    obtain ⟨sj, sj', hw2, hab, -, hsi, -, hoff, -, hat2⟩ := runSegs_getAt hr c g hgc
    simp only [Nat.zero_add] at hw2 hsi hoff
    obtain rfl := RunSegsAt.unique hat hat2
    have hoff' : MemOff (Later p (bounds n (segmentCount n threads)) (c + 1)) sj'.1 s'.1 :=
      hoff.mono fun k ⟨j, hj, hj', hk⟩ ↦ ⟨j, hj, hj', hk⟩
    have hsi' := hsi.mono (Y := fun k ↦ ∃ j, j < c ∧
      SegCells p (bounds n (segmentCount n threads)) j k) fun k ⟨j, _, hj', hk⟩ ↦ ⟨j, hj', hk⟩
    have I' := I.step hsz hq hvl hvc hc hw2 hab hsi' hoff' hrs hm
    have hcl : c < gs.length := by omega
    have hge : gs[c] = g := by
      rw [List.getElem?_eq_getElem hcl] at hgc
      exact Option.some.inj hgc
    have hd : gs.drop c = g :: gs.drop (c + 1) := by rw [List.drop_eq_getElem_cons hcl, hge]
    rw [hd] at hmf ⊢
    unfold mergeAll at hmf
    have hm2 : (segMachine plan).merge m g p ((bounds n (segmentCount n threads)).getD (c + 1) 0)
      (Nat.beq (c + 1) (segmentCount n threads)) = some m' := hm
    rw [hm2] at hmf
    obtain ⟨J, j1, j2⟩ := ih (hat.snoc (M := segMachine plan) (by simpa [segMachine] using hw) ho)
      (by omega) hmf I'
    have hsteps : m'.2.1.steps = m.2.1.steps + g.1.steps := by
      obtain ⟨_, -, -, -, -, -, -, e⟩ := segMerge_some hm
      rw [e]; rfl
    obtain ⟨-, hbc⟩ := segWalk_counts hsz hw2 hrs
    have hemit : (rs.map (fixRow (mergeFix m g (Nat.beq (c + 1) (segmentCount n threads))) fun i ↦
        m.2.1.bytecodeCount i + acc i) ++ rest).map (·.emit) = rs.map (·.emit) ++ rest.map (·.emit) := by
      simp only [List.map_append, List.map_map]
      rfl
    rw [hemit]
    refine ⟨by rw [← List.append_assoc]; exact J, ?_, fun i ↦ ?_⟩
    · rw [j1, hsteps, List.map_cons, List.sum_cons]
      exact Nat.add_assoc _ _ _
    · obtain ⟨b1, b2⟩ := hbc i
      obtain ⟨b3, b4⟩ := j2 i
      have b5 : (segInit s p (bounds n (segmentCount n threads)) c).2.1.bytecodeCount i = 0 := rfl
      have b6 : (segInit s p (bounds n (segmentCount n threads)) c).2.1.steps = 0 := rfl
      rw [b5] at b1 b2
      rw [b6] at b2
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, esBc_append]
      dsimp only at b1 b2
      omega

/-- **A pass's merged dispatch keeps the counts' facts**: `DispatchCounts`, the program's pcs `u32`. -/
theorem dispatchCounts [Kraken.Labels] {c : Ctx} (hsz : c.plan.prog.size ≤ 2 ^ 32) :
    DispatchCounts c := by
  intro s t v p n yp w s' gs rows es hP hy hgo hr hd hrows
  obtain ⟨⟨⟨hvl, hc30, hbc⟩, hvc⟩, ⟨hcnt, hbcE⟩, -, -, -⟩ := hgo
  have hq := hP.prep
  subst hy
  generalize hx : (some w : Option (WalkState GPow)) = x at hd
  cases hd with
  | failed => cases hx
  | @ran s2 gs2 hr2 =>
    have he := RunSegs.det hr hr2
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨mf, hmf, rfl⟩ := Option.map_eq_some_iff.mp hx.symm
    have hN : (Pass.bs n c.threads).length - 1 = segmentCount n c.threads := by
      unfold Pass.bs
      rw [bounds_length]
      omega
    rw [hN] at hmf
    obtain ⟨hrun, hoff, -⟩ := runSegs_get hr
    obtain ⟨hcells, hrest⟩ := hoff
    have hused : s'.1.used = v.1.used := by
      have := congrArg Mem.used hrest; exact this
    have hcounts : s'.1.counts = v.1.counts := by
      have := congrArg Mem.counts hrest; exact this
    have hcells' : ∀ k, ¬ Later p (bounds n (segmentCount n c.threads)) 0 k →
        s'.1.cells k = v.1.cells k := fun k hk ↦ hcells k fun ⟨j, h1, h2, h3⟩ ↦ hk ⟨j, h1, h2, h3⟩
    have e0 : ∀ k, esCnt [] k = 0 := fun k ↦ by simp [esCnt]
    have I0 : CntInv p (bounds n (segmentCount n c.threads)) (dispatchStart c.plan v p n) s' 0 s' [] :=
      { out := fun k hk ↦ by rw [hcells' k hk, e0]; rfl
        late := fun _ _ ↦ rfl
        lateU := fun _ _ _ ↦ rfl
        clean := fun k hk hu ↦ by rw [hcells' k hk]; exact hvc k (hused ▸ hu)
        now := fun _ k _ ↦ by rw [segInit_zero, e0]; rfl
        nowU := fun _ k _ hu ↦ by rw [segInit_zero]; exact hvc k (hused ▸ hu)
        after := fun k _ _ ↦ e0 k
        used := Nat.le_of_eq hused.symm
        le := fun k hk ↦ by rw [hcells' k hk, hcounts]; exact hvl k
        ge := Nat.le_of_eq hcounts.symm
        bound := by rw [hcounts, hrun]; exact hc30
        bc := by rw [hrun] }
    obtain ⟨J, j1, j2⟩ := CntInv.merged hsz hq hvl hvc hr hrows .here (Nat.zero_le _)
      (by rw [List.drop_zero]; exact hmf) I0
    rw [List.drop_zero] at j1 j2
    rw [List.nil_append] at J
    have hno : ∀ k, ¬ Later p (bounds n (segmentCount n c.threads)) (segmentCount n c.threads) k :=
      fun k ⟨j, h1, h2, _⟩ ↦ by rw [bounds_length] at h2; omega
    have hst : s'.2.1.steps = v.2.1.steps := by rw [hrun]; rfl
    refine ⟨⟨⟨fun k ↦ J.le k (hno k), J.bound, fun i ↦ ?_⟩, fun k hk ↦ J.clean k (hno k) hk⟩, ?_, ?_⟩
    · show mf.2.1.bytecodeCount i + (gs.map (·.1.bytecodeCount i)).sum ≤ mf.2.1.steps
      have h1 : v.2.1.bytecodeCount i ≤ v.2.1.steps := hbc i
      have h2 : mf.2.1.bytecodeCount i = v.2.1.bytecodeCount i := congrFun J.bc i
      have := (j2 i).2
      omega
    · funext k
      have h1 : (v.1.cells k).count = esCnt es k := congrFun hcnt k
      have h2 : (mf.1.cells k).count = (v.1.cells k).count + esCnt (rows.map (·.emit)) k :=
        J.out k (hno k)
      rw [esCnt_append, ← h1]
      exact h2
    · funext i
      have h1 : v.2.1.bytecodeCount i = esBc es i := congrFun hbcE i
      have h2 : mf.2.1.bytecodeCount i = v.2.1.bytecodeCount i := congrFun J.bc i
      show mf.2.1.bytecodeCount i + (gs.map (·.1.bytecodeCount i)).sum = _
      rw [esBc_append, h2, h1, (j2 i).1]

/-- `DispatchCounts` from the call's entry: its shared plan's program is short enough. -/
theorem dispatchCounts_of_entry [Host] {c : Ctx} (hpre : EntryPre c) : DispatchCounts c := by
  obtain ⟨ph, hsh, -⟩ := hpre.shared
  have h := c.K.shared_size _ _ _ _ _ hsh
  have hm : ProverAsm.Model.Hints.maxIndex ≤ 2 ^ 32 := by decide
  exact dispatchCounts (by omega)

end

#guard_axioms dispatchCounts_of_entry

end ProverX64V3Clmul.Execute.SegRun.Top.Leave
