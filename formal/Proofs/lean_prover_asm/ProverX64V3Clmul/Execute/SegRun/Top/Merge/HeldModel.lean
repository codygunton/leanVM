module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsTab
public import ProverX64V3Clmul.Execute.SegWalk.GLog.CacheModel

/-!
# `merge`'s checks after the seeds' in `segments::run` (x86-64): the model's side, the overlay

- `HeldOk`: the fourth check (`segments.rs:383-391`): what segment `j` wrote in the next segment's
  first frame is the arguments that one assumed; vacuous for the last segment (`heldOk_last`);
- `DeltaOk`: the fifth (`segments.rs:393-397`): every overlay cell's count at least the count the
  segment found, but in that frame;
- `mergeChecks_of`: with `HeadOk` and `SeedsOk`, the merge's checks (`MergeChecks`), as `Mid` asks;
- `OverF`: output `j`'s overlay's table as its scan and its probes read it (`TabF`, 48-byte buckets,
  the entries, the map); `HeadB.overF`: `HeadB` gives it.

Each check is stated of any merge of the segments' runs up to `j`, as `SeedsOk`: the runs are unique
(`RunSegs.det`), so no write of the code touches it.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Mem Cell)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs mergeAll segMachine memCell predArgs
  Over segmentCount cellRange inRange)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Execute.SegRun (slot outBytes CellAt)

@[expose] public section

/-- `held` (`segments.rs:384`): the next segment's first frame, none after the last segment. -/
def heldOf (g : SegOut) (last : Bool) : Nat × Nat := if last then (0, 0) else g.2.1.next

/-- **The fourth check passed for output `j`.** -/
def HeldOk [Kraken.Labels] (c : Ctx) (p : Prediction Arg) (n j : Nat) (yp : WalkState GPow) :
    Prop :=
  ∀ (s' : WalkState GPow) (gs : List SegOut) (g : SegOut),
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) → gs[j]? = some g →
    lastOf j gs.length = false → ∀ k ∈ cellRange g.2.1.next.1 g.2.1.next.2,
      ((g.2.1.overlay k).map (·.cell)).getD .unwritten =
        (((predArgs p (bnd n c.threads j)).find? (·.1 == k)).map (·.2)).getD .unwritten

/-- **The fifth check passed for output `j`.** -/
def DeltaOk [Kraken.Labels] (c : Ctx) (p : Prediction Arg) (n j : Nat) (yp : WalkState GPow) :
    Prop :=
  ∀ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (g : SegOut),
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) → gs[j]? = some g →
    mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s'
      (gs.take j) = some w →
    ∀ k ∈ g.2.1.overlayKeys, inRange (heldOf g (lastOf j gs.length)) k = false →
      ∀ o, g.2.1.overlay k = some o → o.init ≤ (memCell w.1 k).count

/-- **`end`'s and `held`'s words in the frame**: `end`'s `fp` and `next_free` (`EndW`); `held`'s first
cell at the word `160`, its end at `36` (four bytes each). -/
def HeldW [Kraken.Labels] (c : Ctx) (p : Prediction Arg) (n j : Nat) (yp : WalkState GPow)
    (d : DataMem) : Prop :=
  EndW c p (bnd n c.threads j) d ∧ ∀ (s' : WalkState GPow) (gs : List SegOut) (g : SegOut),
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) → gs[j]? = some g →
    WordAt d (c.R + 160#64) 4 (heldOf g (lastOf j gs.length)).1 ∧
      WordAt d (c.R + 36#64) 4 (heldOf g (lastOf j gs.length)).2

/-- **Output `j`'s overlay's table**, the output at `o`: `t` as a scan of its full buckets reads it
(`TabF`), each full bucket's key, cell and starting count, the map it holds, and a group with an
`EMPTY` byte on every probe sequence. -/
structure OverF [Kraken.Labels] (c : Ctx) (p : Prediction Arg) (n j : Nat) (yp : WalkState GPow)
    (own : List Region) (d : DataMem) (o ctrl : BitVec 64)
    (t : ProverAsm.Model.Segments.RawTable Over) : Prop where
  tab : TabF c.KS.ro own d (o + 408#64) ctrl 48 (tview (·.cell) t)
  entry : ∀ i ≤ t.mask, (t.ctrl i).toNat < 0x80 →
    WordAt d (bucketAt ctrl i) 4 (t.key i) ∧ CellAt d (bucketAt ctrl i + 8#64) (t.val i).cell ∧
      WordAt d (bucketAt ctrl i + 40#64) 4 (t.val i).init
  full : ∀ i < t.mask + 16, (t.ctrl i).toNat < 0x80 → (t.ctrl (i &&& t.mask)).toNat < 0x80
  rep : ∀ (s' : WalkState GPow) (gs : List SegOut) (g : SegOut),
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) → gs[j]? = some g →
    t.Rep g.2.1.overlay
  ends : ∀ h, ∃ n < t.mask + 1, SegWalk.GLog.HasEmpty (tview (·.cell) t)
    (SegWalk.GLog.stepPos t.mask n (h &&& t.mask) 0)

end

public section

section

variable [Kraken.Labels] {c : Ctx} {p : Prediction Arg} {n j : Nat} {yp s' w : WalkState GPow}
  {gs : List SegOut} {g : SegOut}

/-- The number of the segments' outputs. -/
theorem runSegs_len (hrs : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs))) :
    gs.length = segmentCount n c.threads := by
  rw [hrs.length, Pass.bs, ProverAsm.Model.Segments.bounds_length]
  omega

omit [Kraken.Labels] in
/-- After the last segment nothing is held. -/
theorem lastOf_eq {L : Nat} (h : j + 1 = L) : lastOf j L = true := Nat.beq_eq.mpr h

/-- The fourth check of the last segment. -/
theorem heldOk_last (h : j + 1 = segmentCount n c.threads) : HeldOk c p n j yp := by
  intro s' gs g hrs _ hl
  rw [lastOf_eq (h.trans (runSegs_len hrs).symm)] at hl
  cases hl

/-- **`HeldOk` from one merge** (`RunSegs.det`). -/
theorem heldOk_of_model
    (hrs : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)))
    (hg : gs[j]? = some g)
    (h : ∀ k ∈ cellRange g.2.1.next.1 g.2.1.next.2,
      ((g.2.1.overlay k).map (·.cell)).getD .unwritten =
        (((predArgs p (bnd n c.threads j)).find? (·.1 == k)).map (·.2)).getD .unwritten) :
    HeldOk c p n j yp := by
  intro s2 gs2 g2 hrs2 hg2 _
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrs.det hrs2))
  obtain rfl := Option.some.inj (hg.symm.trans hg2)
  exact h

/-- **`DeltaOk` from one merge.** -/
theorem deltaOk_of_model
    (hrs : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)))
    (hg : gs[j]? = some g)
    (hmg : mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0
      s' (gs.take j) = some w)
    (h : ∀ k ∈ g.2.1.overlayKeys, inRange (heldOf g (lastOf j gs.length)) k = false →
      ∀ o, g.2.1.overlay k = some o → o.init ≤ (memCell w.1 k).count) : DeltaOk c p n j yp := by
  intro s2 gs2 w2 g2 hrs2 hg2 hm2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrs.det hrs2))
  obtain rfl := Option.some.inj (hg.symm.trans hg2)
  obtain rfl := Option.some.inj (hmg.symm.trans hm2)
  exact h

/-- **The merge's checks**, each passed. -/
theorem mergeChecks_of (h1 : HeadOk c p n j yp) (h2 : SeedsOk c p n j yp) (h3 : HeldOk c p n j yp)
    (h4 : DeltaOk c p n j yp)
    (hrs : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)))
    (hg : gs[j]? = some g)
    (hmg : mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0
      s' (gs.take j) = some w) :
    MergeChecks w g p (bnd n c.threads j) (lastOf j gs.length) := by
  obtain ⟨a1, a2⟩ := h1 s' gs w g hrs hg hmg
  refine ⟨?_, ?_, List.all_eq_true.mpr fun k hk ↦ ?_⟩
  · rintro (h | h | h)
    · exact absurd h (Nat.not_lt.mpr a1)
    · exact h a2
    · obtain ⟨x, hx, hne⟩ := List.any_eq_true.mp h
      exact bne_iff_ne.mp hne (h2 s' gs w g hrs hg hmg x hx)
  · cases hl : lastOf j gs.length with
    | true => rfl
    | false =>
      refine Bool.eq_false_iff.mpr fun h ↦ ?_
      obtain ⟨k, hk, hne⟩ := List.any_eq_true.mp h
      exact bne_iff_ne.mp hne (h3 s' gs g hrs hg hl k hk)
  · cases hi : inRange (heldOf g (lastOf j gs.length)) k with
    | true => exact Bool.or_eq_true_iff.mpr (.inl hi)
    | false =>
      refine Bool.or_eq_true_iff.mpr (.inr ?_)
      cases ho : g.2.1.overlay k with
      | none => rfl
      | some o => exact Nat.ble_eq.mpr (h4 s' gs w g hrs hg hmg k hk hi o ho)

end

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own xb : List Region} {tb : Option GPowHdr}
  {σ : RtState} {d : DataMem}

/-- **The overlay's table** from `HeadB`, output `j` at the frame's word `176`. -/
theorem HeadB.overF [ObPin] (hH : HeadB c s t yp p n j es' bl own xb σ tb d) {o : BitVec 64}
    (h176 : WordAt d (c.R + 176#64) 8 o.toNat) :
    ∃ (ctrl : BitVec 64) (T : ProverAsm.Model.Segments.RawTable Over),
      OverF c p n j yp own d o ctrl T := by
  obtain ⟨s', gs, w, g, ob, obl, hrs, -, hgj, -, -, -, hoth, -, hobl, -, -, -, -, h176'⟩ := hH.model
  obtain rfl : o = slot ob j := BitVec.eq_of_toNat_eq (h176.2.symm.trans h176'.2)
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hgj).1
  have ho := hoth j g hgj
  dsimp only at ho
  rw [ite_eq_right (Nat.lt_irrefl j)] at ho
  obtain ⟨-, hHp, -⟩ := ho
  have hHp' : SegWalk.Kit.HeapAt SegRun.walkConsts d (slot ob j) (slot ob j + 288#64)
      (slot ob j + 560#64) g.1 g.2.1 g.2.2 (obl j) := hHp
  obtain ⟨_, _, _, _, x, h, _, _, -, hseg, hP, -, hE⟩ := hHp'
  have ea : slot ob j + 288#64 + 120#64 = slot ob j + 408#64 := by
    rw [BitVec.add_assoc]
    rfl
  have hG := hP.overGen
  have hS := hseg.overlay
  rw [ea] at hG hS
  -- the table's block is output `j`'s, so the function's
  have hblk : x.over.mask ≠ 0 → tabBlk 48 x.overCtrl x.over.mask ∈ own := fun h0 ↦
    hobl.sub j hj ((heap_tabBlk hHp).2 _ _ hS.hdr.ptr (by
      have h1 := hS.hdr.mask
      rw [BitVec.add_assoc] at h1
      exact h1) h0)
  -- a table of one bucket is hashbrown's static one
  have hro : x.over.mask = 0 → ∀ q, InRange x.overCtrl 16 q → InRegions c.KS.ro q := fun h0 ↦ by
    have h1 : x.overCtrl ∈ SegWalk.emptyCtrls h := by
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      rw [hP.hx, ite_eq_left h0]
      exact List.mem_singleton.mpr rfl
    exact hE _ h1
  refine ⟨x.overCtrl, x.over, tabF_of hG hS.hdr (·.cell) hblk hro, fun i hi hf ↦ ?_, gen_full hG,
    fun s2 gs2 g2 hrs2 hg2 ↦ ?_, fun h' ↦ ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := hS.full i hi hf
    exact ⟨h1, h2, h3⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrs.det hrs2))
    obtain rfl := Option.some.inj (hgj.symm.trans hg2)
    exact hS.rep
  · obtain ⟨g', -, hgm, -, hgc, -, -, mp, hrep, -⟩ := hG
    obtain ⟨n', hn', i, hi, he⟩ := SegWalk.GLog.hasEmpty_of_rep hrep h'
    rw [hgm] at hn' he
    exact ⟨n', hn', i, hi, (hgc _).symm.trans he⟩

end

#guard_axioms mergeChecks_of

#guard_axioms HeadB.overF

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
