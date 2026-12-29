module

public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts

/-!
# The merge in `segments::run` (x86-64): the cut between its checks and its writes

The merge of output `j` (`segments.rs:370`, directives `2241`–`3624`) is proved in two halves.
The first (`Merge.Head` … `Merge.Delta`) runs from `Top.MergeHead j` through the checks (the step
count, `start_of(r) == end`, the seeds, the next segment's first frame, the overlay's counts), the
deltas and `m.ensure(seg.used - 1)` to `Mid` (directive `2767`, `.LSegmentsRun_410`, the links'
move next). The second (`Merge.Links` … `Merge.Tail`) runs from `Mid` to `MergeHead (j+1)`,
`AtCut` or `MergeFail`.

The model's merge splits there too (`segMerge_eq_rest`): once its checks pass (`MergeChecks`),
`segMerge` is `mergeRest` of the memory `ensure` grew, the run with the segment's steps, and the
segment with its deltas set (`midSeg`). A failed check (`segMerge_eq_none`) leaves the first half
at `4332` (`FailB`: `start_of(r)`'s block `B` and `end`'s block `A` live) or `4339` (`FailA`: `A`
live), whose frees the second half proves down to `MergeFail`.

`end.cursors` (`Prediction::start(b)`'s, `b = bounds[j+1]`) is `A`, a block of `8 nn` bytes
(`nn = min(at2.cursors.len(), dcur.len())`) at the frame's word `128`, none for `nn = 0`: the
list `ab` (`AEnd`), which the merge frees at its end.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open LeanVM LeanVM.Parameters LeanVM.Semantics

open ProverAsm.Model.Execute (Mem Run Plan ExecError WalkState maxSteps)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Loops Walk Prediction Arg SegOut RunSegs mergeAll prep bounds
  segmentCount reach execDriver segMachine segMerge memCell inRange cellRange predArgs replay
  putCount runStart Segment Over)

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Execute.ExecOnce

open ProverX64V3Clmul.Execute.SegRun (slot OutAt OutHdrs mergedSeg mergeMems MemAt PredAt ArgsAt
  RunAt outBytes ErrAt ErrIs WalkKit)

open ProverAsm.Runtime (SegFixupsAt SegFixupsReads)

@[expose] public section

/-! ## The model's merge, split at the cut -/

section Model

variable {T : Type}

/-- **Segment `g` at the cut**: its deltas set (`mergedSeg`'s overlay), its links not yet taken. -/
def midSeg (m : Mem T) (g : SegOut) (last : Bool) : Segment :=
  { mergedSeg m g last with links := g.2.1.links }

/-- **The merge's checks** (`segments.rs:372-397`), of segment `g` into `s` up to iteration `b`:
the step limit, `start_of(r) == stop`, the seeds, the next segment's first frame (unless `last`),
and every overlay cell's count at least the count the segment found (but in `held`). -/
def MergeChecks (s : WalkState T) (g : SegOut) (p : Prediction Arg) (b : Nat) (last : Bool) :
    Prop :=
  let held := if last then (0, 0) else g.2.1.next
  ¬ (maxSteps < s.2.1.steps + g.1.steps ∨ runStart g.1 ≠ p.start b ∨
      g.2.1.seeds.any (fun x ↦ memCell s.1 x.1 != x.2)) ∧
    (!last && (cellRange held.1 held.2).any (fun c ↦
      ((g.2.1.overlay c).map (·.cell)).getD .unwritten !=
        (((predArgs p b).find? (·.1 == c)).map (·.2)).getD .unwritten)) = false ∧
    g.2.1.overlayKeys.all (fun c ↦ inRange held c ||
      (g.2.1.overlay c).all fun o ↦ Nat.ble o.init (memCell s.1 c).count) = true

/-- Memory after `m.ensure(seg.used - 1)` when the segment used more than memory
(`segments.rs:400`). -/
def ensured (m : Mem T) (g : SegOut) : Mem T :=
  if m.used < g.2.1.used then m.ensure (g.2.1.used - 1) else m

/-- **The merge past the cut** (`segments.rs:401-446`): the segment's links into memory for its
own cells, its events replayed (`replay`, `none` on a failed check), its overlay's counts made
serial (`putCount`), memory's counts, the run at the stop. -/
def mergeRest (m : Mem T) (run : Run) (ks : Array KeccakState) (seg : Segment)
    (p : Prediction Arg) (b : Nat) (last : Bool) : Option (WalkState T) :=
  let stop := p.start b
  let held := if last then (0, 0) else seg.next
  let skip := inRange held
  let own k := inRange seg.own.1 k || inRange seg.own.2 k
  let m := { m with links := fun k ↦ if own k then m.links k ++ seg.links k else m.links k }
  match seg.events.foldlM (replay skip) m with
  | none => none
  | some m =>
    let m := seg.overlayKeys.foldl (putCount skip seg.overlay) m
    let m := { m with counts := max m.counts seg.counts }
    let run := { run with
      fp := stop.fp
      nextFree := stop.nextFree
      streams := run.streams.mapIdx fun i st ↦
        match stop.cursors[i]? with
        | some n => { st with next := n }
        | none => st }
    some (m, run, ks)

/-- **The merge splits at the cut**: once its checks pass, `segMerge` is `mergeRest` of the
ensured memory, the run with the segment's steps and the segment at the cut. -/
theorem segMerge_eq_rest {s : WalkState T} {g : SegOut} {p : Prediction Arg} {b : Nat}
    {last : Bool} (h : MergeChecks s g p b last) :
    segMerge s g p b last = mergeRest (ensured s.1 g) { s.2.1 with steps := s.2.1.steps + g.1.steps }
      s.2.2 (midSeg s.1 g last) p b last := by
  obtain ⟨m, run, ks⟩ := s
  obtain ⟨r, seg, gk⟩ := g
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3
  unfold segMerge
  dsimp only
  rw [ite_eq_right h1]
  simp only [h2, h3, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

/-- **A merge that does not fail passed its checks.** -/
theorem mergeChecks_of_ne_none {s : WalkState T} {g : SegOut} {p : Prediction Arg} {b : Nat}
    {last : Bool} (hne : segMerge s g p b last ≠ none) : MergeChecks s g p b last := by
  obtain ⟨m, run, ks⟩ := s
  obtain ⟨r, seg, gk⟩ := g
  unfold segMerge at hne
  dsimp only at hne
  dsimp only [MergeChecks]
  refine ⟨fun c1 ↦ hne (by rw [ite_eq_left c1]), Bool.eq_false_iff.mpr fun c2 ↦ ?_, ?_⟩
  · simp [c2] at hne
  · cases c3 : seg.overlayKeys.all fun c ↦ inRange (if last = true then (0, 0) else seg.next) c ||
        (seg.overlay c).all fun o ↦ Nat.ble o.init (memCell m c).count
    · simp [c3] at hne
    · rfl

/-- **A failed check fails the merge.** -/
theorem segMerge_eq_none {s : WalkState T} {g : SegOut} {p : Prediction Arg} {b : Nat}
    {last : Bool} (h : ¬ MergeChecks s g p b last) : segMerge s g p b last = none :=
  Classical.byContradiction fun hne ↦ h (mergeChecks_of_ne_none hne)

/-- **The merge memory at `j`** (`mergeMems`): the memory of the state the first `j` merges reach
(`mergeAll` of `gs.take j`), for `j ≤ gs.length`, whatever the default. -/
theorem mergeMems_getD {plan : Plan} {p : Prediction Arg} {bs : List Nat} {segs : Nat} :
    ∀ (j : Nat) (gs : List SegOut) (c : Nat) (s w : WalkState GPow) (m : Mem GPow),
      j ≤ gs.length → mergeAll (segMachine plan) p bs segs c s (gs.take j) = some w →
      (mergeMems plan p bs segs c s gs).getD j m = w.1
  | 0, gs, c, s, w, m, _, h => by
    simp only [List.take_zero, mergeAll, Option.some.injEq] at h
    subst h
    cases gs with
    | nil =>
      rw [mergeMems]
      exact List.getD_cons_zero
    | cons g gs =>
      rw [mergeMems]
      split <;> exact List.getD_cons_zero
  | j + 1, [], _, _, _, _, hj, _ => absurd hj (Nat.not_succ_le_zero j)
  | j + 1, g :: gs, c, s, w, m, hj, h => by
    rw [List.take_succ_cons, mergeAll] at h
    rw [mergeMems]
    split
    · next s1 hs =>
      rw [hs, Option.bind_some] at h
      rw [List.getD_cons_succ]
      exact mergeMems_getD j gs (c + 1) s1 w m (Nat.le_of_succ_le_succ hj) h
    · next hs =>
      rw [hs, Option.bind_none] at h
      cases h

end Model

/-! ## The machine at the cut -/

/-- **`end`'s block** (`Prediction::start(b).cursors`, at the frame's word `128`): `8 nn` bytes at
`a` holding `start(b)`'s cursors, the list `ab` (none for `nn = 0`). -/
def AEnd [Kraken.Labels] (c : Ctx) (p : Prediction Arg) (b : Nat) (ab : List Region)
    (d : DataMem) : Prop :=
  let nn := min p.at2.cursors.length p.dcur.length
  ∃ a : BitVec 64, WordAt d (c.R + 128#64) 8 a.toNat ∧ (nn = 0 → ab = []) ∧
    (0 < nn → ab = [(a, 8 * nn)]) ∧
    ∀ i < nn, WordAt d (a + BitVec.ofNat 64 (8 * i)) 8 ((p.start b).cursors.getD i 0)

/-- **The merge's state the cuts share**: `MergeHead`'s facts but its pc, its model and its
outputs, with the extra blocks `xb` (`end`'s, `start_of`'s) in the function's own. -/
structure MergeEnv [Host] (c : Ctx) (i : Nat) (s t yp : WalkState GPow) (p : Prediction Arg)
    (n : Nat) (bl own xb : List Region) (σ : RtState) (tb : Option GPowHdr) (st : MachineState) :
    Prop where
  base : Base c i σ (bl ++ own ++ xb) tb st
  pass : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n)
  site : SiteAt c σ tb (bl ++ own ++ xb) st.data.dmem
  slots : ∃ it, HeadSlots c it st.data.dmem
  env : RunEnv c σ tb st.data.dmem ∧ ArgsEnv c σ st.data.dmem
  fit : StartsFit p (Pass.bs n c.threads) ∧ ArgsFit p (Pass.bs n c.threads)
  pred : ∃ hc hd ha, PredAt st.data.dmem (c.R + 328#64) hc hd p ∧
    ArgsAt st.data.dmem (c.R + 384#64) ha p.args ∧
    hc.block 8 ⊆ own ∧ hd.block 8 ⊆ own ∧ ha.block 48 ⊆ own ∧
    WordAt st.data.dmem (c.R + 480#64) 8 hc.ptr.toNat ∧ WordAt st.data.dmem (c.R + 256#64) 8 hd.ptr.toNat
  setup : let nn := min p.at2.cursors.length p.dcur.length
    nn < 2 ^ 60 ∧ WordAt st.data.dmem (c.R + 224#64) 8 nn ∧
    WordAt st.data.dmem (c.R + 312#64) 8 (8 * nn) ∧
    WordAt st.data.dmem (c.R + 952#64) 8 (nn &&& 1152921504606846968) ∧
    WordAt st.data.dmem (c.R + 248#64) 8 ((8 * nn) &&& 9223372036854775744) ∧
    WordAt st.data.dmem (c.R + 896#64) 4 p.at2.fp ∧ WordAt st.data.dmem (c.R + 696#64) 4 p.at2.nextFree ∧
    WordAt st.data.dmem (c.R + 700#64) 4 p.stride ∧ WordAt st.data.dmem (c.R + 692#64) 4 p.dnf
  bounds : ∃ bp : BitVec 64,
    WordAt st.data.dmem (c.R + 112#64) 8 bp.toNat ∧
    WordAt st.data.dmem (c.R + 80#64) 8 (segmentCount n c.threads + 1) ∧
    (∀ i < segmentCount n c.threads + 1, WordAt st.data.dmem (bp + BitVec.ofNat 64 (8 * i)) 8
      ((Pass.bs n c.threads).getD i 0)) ∧
    (bp, 8 * (segmentCount n c.threads + 1)) ∈ own ∧
    WordAt st.data.dmem (c.R + 424#64) 8 (segmentCount n c.threads) ∧
    WordAt st.data.dmem (c.R + 72#64) 8 (segmentCount n c.threads)
  ownLive : ∀ b ∈ own ++ xb, b ∈ σ.live ∧ 0 < b.2
  disj : Disjoint (bl ++ own ++ xb)
  objs : Disjoint ([(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes), (c.ra, runBytes),
      (c.la, 24)] ++ bl ++ own ++ xb) ∧ Mapped st.data.dmem (c.R - 8#64) 2456 ∧
    Mapped st.data.dmem c.ma memBytes ∧ Mapped st.data.dmem c.ra runBytes

/-- **The merge's model and outputs at output `j`**: the segments ran (`gs`, `L` of them), the
first `j` merged into `w`, `g` is segment `j`, `b` its bound, `last` whether it is the last; the
merge memories (`mergeMems`) through `j`; outputs other than `j` as at `MergeHead`, each owning
its blocks `obl i`; output `j` holding `gj` (`OutAt`, `Heap`, `SegFixupsAt`); the frame's words
of the outputs, `j + 1` at `240` (the head writes it first: `Merge.limH`). -/
structure MergeOuts [ObPin] [Host] (c : Ctx) (yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (own : List Region) (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow)
    (g : SegOut) (ob : BitVec 64) (obl : Nat → List Region) (gj : SegOut) (d : DataMem) : Prop where
  segs : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs))
  len : gs.length = segmentCount n c.threads
  gj' : gs[j]? = some g
  merged : mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1)
    0 s' (gs.take j) = some w
  mm : (mergeMems c.plan p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s' gs).getD j
    s'.1 = w.1
  fits : Fits w.1 w.2.1 (gs.drop j)
  others : ∀ i (g : SegOut), i ≠ j → gs[i]? = some g →
    let g' : SegOut := if i < j then (g.1, mergedSeg ((mergeMems c.plan p (Pass.bs n c.threads)
      ((Pass.bs n c.threads).length - 1) 0 s' gs).getD i s'.1) g
      (Nat.beq (i + 1) gs.length), g.2.2) else g
    (∃ x : OutHdrs, OutAt d (slot ob i) x g' ∧ x.seg.seedCtrl.toNat % 16 = 0 ∧
      x.seg.overCtrl.toNat % 16 = 0 ∧ (j ≤ i → x.seg.linkCtrl.toNat % 16 = 0)) ∧
    c.KS.Heap d (slot ob i) (slot ob i + 288#64) (slot ob i + 560#64) g'.1 g'.2.1 g'.2.2 (obl i) ∧
    ∃ fx fp ctrl tt cp nch addr, SegFixupsAt d (slot ob i) g'.2.1 fp ctrl tt cp nch addr fx ∧
      ∀ q, SegFixupsReads (slot ob i) fp ctrl g'.2.1.fixups.size tt.mask cp nch q →
        InRange (slot ob i) outBytes q ∨ InRegions (obl i) q
  out : (∃ x : OutHdrs, OutAt d (slot ob j) x gj ∧ x.seg.seedCtrl.toNat % 16 = 0 ∧
      x.seg.overCtrl.toNat % 16 = 0 ∧ x.seg.linkCtrl.toNat % 16 = 0) ∧
    c.KS.Heap d (slot ob j) (slot ob j + 288#64) (slot ob j + 560#64) gj.1 gj.2.1 gj.2.2 (obl j) ∧
    ∃ fx fp ctrl tt cp nch addr, SegFixupsAt d (slot ob j) gj.2.1 fp ctrl tt cp nch addr fx ∧
      ∀ q, SegFixupsReads (slot ob j) fp ctrl gj.2.1.fixups.size tt.mask cp nch q →
        InRange (slot ob j) outBytes q ∨ InRegions (obl j) q
  blocks : (ob, outBytes * gs.length) ∈ own ∧ OutsPin c yp p n own ob obl gs.length d
  words : WordAt d (c.R + 24#64) 8 ob.toNat ∧
    WordAt d (c.R + 104#64) 8 (ob + BitVec.ofNat 64 (outBytes * gs.length)).toNat ∧
    WordAt d (c.R + 16#64) 8 gs.length ∧ WordAt d (c.R + 240#64) 8 (j + 1) ∧
    WordAt d (c.R + 176#64) 8 (slot ob j).toNat

/-- Segment `j`'s bound, `bounds[j+1]`. -/
abbrev bnd (n threads j : Nat) : Nat := (Pass.bs n threads).getD (j + 1) 0

/-- Whether output `j` is the last of `L`. -/
abbrev lastOf (j L : Nat) : Bool := Nat.beq (j + 1) L

/-- **`Mid` (2767, `.LSegmentsRun_410`)**: output `j`'s checks passed, its deltas set, memory
ensured; the links' move next. `MergeEnv` with `end`'s block `ab`; the objects hold (`ObjsHeld`)
memory `ensured w.1 g` (with the placeholder table), `w`'s run with the segment's steps and `w`'s
Keccak steps, with the steps `es0 ++ es'`; output `j` holds
`midSeg`; the model's merge of `j` is `mergeRest` from there. -/
structure Mid [ObPin] [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own ab : List Region) (σ : RtState) (tb : Option GPowHdr) (st : MachineState) : Prop where
  env : MergeEnv c 2767 s t yp p n bl own ab σ tb st
  passE : PassE c p n yp es'
  aEnd : AEnd c p (bnd n c.threads j) ab st.data.dmem
  model : ∃ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (g : SegOut)
      (ob : BitVec 64) (obl : Nat → List Region),
    MergeOuts c yp p n j own s' gs w g ob obl
      (g.1, midSeg w.1 g (lastOf j gs.length), g.2.2) st.data.dmem ∧
    segMerge w g p (bnd n c.threads j) (lastOf j gs.length) =
      mergeRest (ensured w.1 g) { w.2.1 with steps := w.2.1.steps + g.1.steps } w.2.2
        (midSeg w.1 g (lastOf j gs.length)) p (bnd n c.threads j) (lastOf j gs.length) ∧
    ObjsHeld c σ tb st.data.dmem
      (ensured w.1 g, { w.2.1 with steps := w.2.1.steps + g.1.steps }, w.2.2) (c.es0 ++ es') bl

/-- **A failed check of output `j`** at `4339` (`FailA`, `xb = ab`) or `4332` (`FailB`,
`xb = ab ++ bb`, `start_of(r)`'s block `bb` in R12, its length in R14): the merge is `none`;
the objects hold some memory (the merged one before `ensure`; a failed event leaves the replayed one) and
some run (its steps may be written); output `j` some out (its deltas may be half written). -/
structure MergeFailed [ObPin] [Host] (c : Ctx) (i : Nat) (s t yp : WalkState GPow) (p : Prediction Arg)
    (n j : Nat) (es' : List ProverAsm.Model.Trace.Emit) (bl own ab xb : List Region) (σ : RtState) (tb : Option GPowHdr)
    (st : MachineState) : Prop where
  env : MergeEnv c i s t yp p n bl own xb σ tb st
  passE : PassE c p n yp es'
  /-- The kit's data is in none of the extra blocks, which the exit frees. -/
  kitOff : ∀ b ∈ xb, ∀ q, InRange b.1 b.2 q → ¬ InRegions c.KS.ro q ∧ ¬ c.KS.reads q
  aEnd : AEnd c p (bnd n c.threads j) ab st.data.dmem
  model : ∃ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (g gj : SegOut)
      (ob : BitVec 64) (obl : Nat → List Region),
    MergeOuts c yp p n j own s' gs w g ob obl gj st.data.dmem ∧
    segMerge w g p (bnd n c.threads j) (lastOf j gs.length) = none ∧
    ∃ r : Mem GPow × Run, ObjsHeld c σ tb st.data.dmem (r.1, r.2, w.2.2) (c.es0 ++ es') bl

/-- **`4339`**: a failed check with `end`'s block live. -/
abbrev FailA [ObPin] [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own ab : List Region) (σ : RtState)
    (tb : Option GPowHdr) (st : MachineState) : Prop :=
  MergeFailed c 4339 s t yp p n j es' bl own ab ab σ tb st

/-- **`4332`**: a failed check with `end`'s and `start_of(r)`'s blocks live: `start_of`'s,
`8 len` bytes at R12 (`len` in R14), the list `bb` (none for `len = 0`). -/
structure FailB [ObPin] [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own ab bb : List Region) (σ : RtState)
    (tb : Option GPowHdr) (st : MachineState) : Prop where
  failed : MergeFailed c 4332 s t yp p n j es' bl own ab (ab ++ bb) σ tb st
  b : (reg st.data .r14 = 0#64 → bb = []) ∧
    (reg st.data .r14 ≠ 0#64 → bb = [(reg st.data .r12, 8 * (reg st.data .r14).toNat)])

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
