module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsP
public import ProverX64V3Clmul.Execute.SegRun.Worker.FixupsMirror
public import ProverX64V3Clmul.Execute.WalkMem.LinksLt
public import ProverAsm.Model.Segments.E1
public import ProverAsm.Model.Segments.SegAt

/-!
# `merge`'s seeds check in `segments::run`: the model's side

The merge's third check (`segments.rs:374-381`): every seed of segment `j` is the memory's cell
(`SeedsOk`, on the model, of any merge of the segments' runs up to `j`, as `HeadOk`). The code reads
the seeds' table's full buckets, the model the list `seeds`:

- `seeds_nodup`: a segment's seeds' keys are distinct (`ArgsFit`), so the table's map (`seedMap`)
  gives each seed its cell (`seedMap_mem`) and only them (`of_seedMap`);
- `rep_bucket`: a key of a table's map has a full bucket; `rep_full`: a full bucket's key maps to
  its value;
- `seedsOk_of`, `not_seedsOk_of`: `SeedsOk` from every full bucket's comparison, its negation from
  one that fails;
- `linksLt_ensured`: memory's links stay below `used` across the merge's `ensure`
  (`WalkMem.MemFullAt.linksLt`, for the cut past it).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Mem Cell)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs mergeAll segMachine memCell predArgs
  low runSegs_getAt segWalk_fixed RawTable foldHash)
open ProverAsm.Model.Segments.RawTable (h2_lt)
open ProverX64V3Clmul.Execute.SegRun (seedMap)

public section

/-- **The merge of output `j` passed its seeds' check**: with the segments run (`gs`, the shared
state `s'`) and the first `j` merged into `w`, every seed of segment `j` is memory's cell. -/
@[expose] def SeedsOk [Kraken.Labels] (c : Ctx) (p : Prediction Arg) (n j : Nat)
    (yp : WalkState GPow) : Prop :=
  ∀ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (g : SegOut),
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) → gs[j]? = some g →
    mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s'
      (gs.take j) = some w →
    ∀ x ∈ g.2.1.seeds, memCell w.1 x.1 = x.2

/-! ## A segment's seeds -/

/-- **A segment's seeds' keys are distinct**: its walk keeps its seeds, iteration `bs[j]`'s predicted
arguments below `LOW`, at distinct offsets (`ArgsFit`) of one frame. -/
theorem seeds_nodup [Kraken.Labels] {c : Ctx} {p : Prediction Arg} {bs : List Nat} {j : Nat}
    {yp s' : WalkState GPow} {gs : List SegOut} {g : SegOut} (hp : (p.args.map (·.1)).Nodup)
    (hrs : RunSegs (segMachine c.plan) p bs 0 yp (some (s', gs))) (hg : gs[j]? = some g) :
    (g.2.1.seeds.map Prod.fst).Nodup := by
  obtain ⟨_, _, hw, -⟩ := runSegs_getAt hrs j g hg
  have e : g.2.1.seeds = (predArgs p (bs.getD (0 + j) 0)).filter (·.1 < low) :=
    (Prod.mk.inj (segWalk_fixed hw)).1
  have h1 : (predArgs p (bs.getD (0 + j) 0)).map Prod.fst =
      (p.args.map (·.1)).map ((p.start (bs.getD (0 + j) 0)).fp + ·) := by
    simp [predArgs, Function.comp_def]
  have h2 : ((predArgs p (bs.getD (0 + j) 0)).map Prod.fst).Nodup := by
    rw [h1]
    exact hp.map fun _ _ h ↦ Nat.add_left_cancel h
  rw [e]
  exact h2.sublist (List.Sublist.map _ List.filter_sublist)

/-- **A seed is in the seeds' map**, the keys distinct. -/
theorem seedMap_mem {l : List (Nat × Cell)} (h : (l.map Prod.fst).Nodup) {x : Nat × Cell}
    (hx : x ∈ l) : seedMap l x.1 = some x.2 := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    unfold seedMap
    rcases List.mem_cons.mp hx with e | hx
    · subst e
      simp
    · have hne : a.1 ≠ x.1 := fun e ↦ h.1 (by rw [e]; exact List.mem_map_of_mem hx)
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact ih h.2 hx

/-- What the seeds' map holds is a seed. -/
theorem of_seedMap {l : List (Nat × Cell)} {k : Nat} {v : Cell} (h : seedMap l k = some v) :
    ∃ x ∈ l, x.1 = k ∧ x.2 = v := by
  unfold seedMap at h
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.mp h
  exact ⟨x, List.mem_of_find?_eq_some hx, by simpa using List.find?_some hx, e⟩

/-! ## A table's buckets -/

section
variable {V : Type} {t : RawTable V} {mp : Nat → Option V}

/-- **A full bucket's key maps to its value**, the table's size a power of two. -/
theorem rep_full (hr : t.Rep mp) (hp : ∃ n, t.mask + 1 = 2 ^ n) {i : Nat} (hi : i ≤ t.mask)
    (hf : (t.ctrl i).toNat < 0x80) : mp (t.key i) = some (t.val i) := by
  obtain ⟨n, hn⟩ := hp
  have h := hr.full i (by omega) hf
  rwa [Worker.and_mask_eq_mod hn, Nat.mod_eq_of_lt (by omega)] at h

/-- **A key of the map has a full bucket**, holding its value; `hm`: a full control byte past the
buckets is its bucket's (`Worker.full_and_mask`). -/
theorem rep_bucket (hr : t.Rep mp) (hm : ∀ i < t.mask + 16, (t.ctrl i).toNat < 0x80 →
      (t.ctrl (i &&& t.mask)).toNat < 0x80) {k : Nat} {v : V} (h : mp k = some v) :
    ∃ i ≤ t.mask, (t.ctrl i).toNat < 0x80 ∧ t.key i = k ∧ t.val i = v := by
  obtain ⟨n, -, u, hu, hc, hk, -⟩ := hr.reach k v h
  have hle := t.probeAt_le (foldHash k) n
  have hlt : t.probeAt (foldHash k) n + u < t.mask + 16 := by omega
  have hf : (t.ctrl (t.probeAt (foldHash k) n + u)).toNat < 0x80 := by
    rw [hc]
    exact h2_lt k
  have he := hr.full _ hlt hf
  rw [hk, h] at he
  exact ⟨_, Nat.and_le_right, hm _ hlt hf, hk, (Option.some.inj he).symm⟩

end

/-! ## The check -/

section
variable [Kraken.Labels] {c : Ctx} {p : Prediction Arg} {n j : Nat} {yp s' w : WalkState GPow}
  {gs : List SegOut} {g : SegOut} {t : RawTable Cell}

/-- **`SeedsOk` from one merge** (`RunSegs.det`, as `headOk_of`). -/
theorem seedsOk_of_model
    (hrs : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)))
    (hg : gs[j]? = some g)
    (hmg : mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0
      s' (gs.take j) = some w)
    (h : ∀ x ∈ g.2.1.seeds, memCell w.1 x.1 = x.2) : SeedsOk c p n j yp := by
  intro s2 gs2 w2 g2 hrs2 hg2 hm2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrs.det hrs2))
  obtain rfl := Option.some.inj (hg.symm.trans hg2)
  obtain rfl := Option.some.inj (hmg.symm.trans hm2)
  exact h

/-- **`SeedsOk` from the table**: every full bucket's value is memory's cell at its key. -/
theorem seedsOk_of (hp : (p.args.map (·.1)).Nodup)
    (hrs : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)))
    (hg : gs[j]? = some g)
    (hmg : mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0
      s' (gs.take j) = some w)
    (hr : t.Rep (seedMap g.2.1.seeds))
    (hm : ∀ i < t.mask + 16, (t.ctrl i).toNat < 0x80 → (t.ctrl (i &&& t.mask)).toNat < 0x80)
    (h : ∀ i ≤ t.mask, (t.ctrl i).toNat < 0x80 → memCell w.1 (t.key i) = t.val i) :
    SeedsOk c p n j yp := by
  refine seedsOk_of_model hrs hg hmg fun x hx ↦ ?_
  obtain ⟨i, hi, hf, hk, hv⟩ := rep_bucket hr hm (seedMap_mem (seeds_nodup hp hrs hg) hx)
  rw [← hk, ← hv]
  exact h i hi hf

/-- **`SeedsOk` fails** at a full bucket whose value is not memory's cell at its key. -/
theorem not_seedsOk_of
    (hrs : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)))
    (hg : gs[j]? = some g)
    (hmg : mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0
      s' (gs.take j) = some w)
    (hr : t.Rep (seedMap g.2.1.seeds)) (hp2 : ∃ n, t.mask + 1 = 2 ^ n) {i : Nat} (hi : i ≤ t.mask)
    (hf : (t.ctrl i).toNat < 0x80) (h : memCell w.1 (t.key i) ≠ t.val i) :
    ¬ SeedsOk c p n j yp := fun hok ↦ by
  obtain ⟨x, hx, hk, hv⟩ := of_seedMap (rep_full hr hp2 hi hf)
  rw [← hk, ← hv] at h
  exact h (hok s' gs w g hrs hg hmg x hx)

end

/-! ## Memory's cells -/

/-- A cell below `used`. -/
theorem memCell_lt {T : Type} {m : Mem T} {k : Nat} (h : k < m.used) : memCell m k = m.cells k := by
  simp [memCell, Mem.covered, h]

/-- A cell past `used`: unwritten. -/
theorem memCell_ge {T : Type} {m : Mem T} {k : Nat} (h : m.used ≤ k) :
    memCell m k = Cell.unwritten := by
  simp [memCell, Mem.covered, Nat.not_lt.mpr h]

/-- **Memory's links stay below `used` across the merge's `ensure`** (`ensured`). -/
theorem linksLt_ensured {m : Mem GPow} {g : SegOut} (h : ∀ k, ∀ q ∈ m.links k, q < m.used) :
    ∀ k, ∀ q ∈ (ensured m g).links k, q < (ensured m g).used := by
  unfold ensured
  split
  · exact WalkMem.linksLt_ensure h _
  · exact h

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
