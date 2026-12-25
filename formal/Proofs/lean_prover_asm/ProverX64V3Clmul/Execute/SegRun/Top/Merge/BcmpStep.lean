module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CmpStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadRun
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsP

/-!
# `merge`'s head in `segments::run` (x86-64): `free(B)`, from `cBcmp` to the seeds' check

`wBcmp` from `cBcmp` (`BcmpP`) tests `bcmp`'s result: not zero, `cFailB` (`FailBP`); zero, the run
starts at `start(b)` (`StartOk`) and `start_of(r)`'s block `B` is freed, unless there is none
(`len = 0`), before the seeds' check (`cSeedsIn`, `SeedsP`).

- `RunEnv.swapOn`, `ArgsEnv.swapOn`, `ObjsHeld.swapOff`: the callees' environments and the objects
  with the runtime after a free: it owns also the freed block's bytes, which none of them reads;
- `HeadB.free`: `HeadB` across a free of its last extra block;
- `bcmp_free`: the call; `bcmp_walk`: the step;
- `mergeHead_toSeeds`: from `MergeHead j` to `cSeedsIn`, `FailA`, `FailB` or a stop.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow babyTable)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt ConstByte TableMem inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegRun (slot outBytes)
open ProverX64V3Clmul.Execute.WalkMem (memBytes links_words lanesBytes)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.KeccakGkr (Frame Frame.of_post Frame.mono Frame.get_eq)
open ProverAsm.Commit.X64 (InRange.exists inRange_sub not_inRange_of_apart')

public section

variable [Host] {c : Ctx} {σ σ' : RtState} {tb : Option GPowHdr} {d d' : DataMem}

/-! ## The runtime after a free -/

/-- **The callees' environment with the runtime at `σ'`**, memory fixed, when `σ'` owns none of the
bytes the environment is about (`RunFoot`, the workers' kit's) and `TABLE`'s blocks are live. -/
theorem RunEnv.swapOn (h : RunEnv c σ tb d)
    (hno : ∀ q, RunFoot c tb q ∨ InRegions c.KS.ro q ∨ c.KS.reads q → ¬ σ'.own q)
    (hlt : ∀ g, tb = some g → ∀ x ∈ g.blocks babyTable, x ∈ σ'.live) : RunEnv c σ' tb d := by
  obtain ⟨hl, hf, hfa⟩ := h.consts.1
  have f5 : ∀ q, ConstByte q → ¬ σ'.own q := fun q hq ↦
    hno q (.inl (.inr (.inr (.inr (.inr (.inl hq))))))
  refine ⟨h.shared, fun q hq ↦ ?_, h.jt, h.wconsts, h.roTable, h.constsTable, fun r hr ↦ ?_,
    ⟨⟨fun l hlm ↦ ⟨(hl l hlm).1, (hl l hlm).2.1, (hl l hlm).2.2.1, (hl l hlm).2.2.2.1, fun i hi ↦
        f5 _ (.inl ⟨l, hlm, inRange_off0 hi⟩)⟩,
      hf, hfa.1, hfa.2.1, fun i hi ↦ f5 _ (.inr (inRange_off0 hi))⟩, h.consts.2.1,
      ⟨h.consts.2.2.1.1, h.consts.2.2.1.2.1, fun i hi ↦
        hno _ (.inl (.inr (.inr (.inr (.inr (.inr (.inl (inRange_off0 hi))))))))⟩, h.consts.2.2.2⟩,
    ⟨DlogTableAt.swap h.table.1 (fun q ⟨r, hr, hin⟩ ↦ ?_) hlt, h.table.2.1, h.table.2.2⟩,
    ⟨⟨h.errConsts.1.1, fun r hr ↦ ⟨(h.errConsts.1.2 r hr).1, (h.errConsts.1.2 r hr).2.1, fun i hi ↦
      hno _ (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨r, hr, inRange_off0 hi⟩))))))))⟩⟩,
      h.errConsts.2⟩, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨h1, -, h3, h4⟩ := h.readsOk q hq
    exact ⟨h1, hno q (.inl (.inl hq)), h3, h4⟩
  · obtain ⟨h1, h2, h3, -⟩ := h.ro r hr
    exact ⟨h1, h2, h3, fun i hi ↦
      hno _ (.inl (.inr (.inr (.inr (.inl ⟨r, hr, inRange_off0 hi⟩)))))⟩
  · rw [List.mem_singleton] at hr
    subst hr
    exact hno q (.inl (.inr (.inl (.inl hin))))
  · obtain ⟨⟨h1, h2, h3, -⟩, h4⟩ := h.runRo q hq
    refine ⟨⟨h1, h2, h3, fun i hi ↦
      hno _ (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨q, hq, ?_⟩))))))))⟩, h4⟩
    rw [runRoData_len q hq]
    exact inRange_off0 hi
  · obtain ⟨h1, -, h3⟩ := h.kitSafe q hq
    exact ⟨h1, hno q (.inr hq), h3⟩

/-- **`Prediction::args`' environment with the runtime at `σ'`**, which owns none of its bytes. -/
theorem ArgsEnv.swapOn (h : ArgsEnv c σ d) (hno : ∀ q, ArgsFoot q → ¬ σ'.own q) :
    ArgsEnv c σ' d := by
  refine ⟨⟨h.table.1, h.table.2.1, h.table.2.2.1, fun i hi ↦ hno _ (.inl (inRange_off0 hi))⟩,
    h.tableWords, fun q hq ↦ ?_, h.groupPool⟩
  obtain ⟨⟨h1, h2, h3, -⟩, h4⟩ := h.consts q hq
  refine ⟨⟨h1, h2, h3, fun i hi ↦ hno _ (.inr ⟨q, hq, ?_⟩)⟩, h4⟩
  rw [argsConsts_len q hq]
  exact inRange_off0 hi

/-- **The objects with the runtime after a free of `b`**, memory fixed: it owns also `b`'s bytes
(`hown`), which the objects do not read (`hoff`); the live blocks are the same but `b` (`hl1`,
`hl2`), none of the objects' or `TABLE`'s. As `ObjsHeld.swap`. -/
theorem ObjsHeld.swapOff {w : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {bl : List Region} (ho : ObjsHeld c σ tb d w es bl) {b : Region}
    (hown : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone ∨ InRange b.1 b.2 q)
    (hl1 : ∀ x ∈ σ.live, x ≠ b → x ∈ σ'.live) (hl2 : ∀ x ∈ σ'.live, x ∈ σ.live)
    (hbl : ∀ x ∈ bl, x ≠ b) (htb : ∀ g, tb = some g → ∀ x ∈ g.blocks babyTable, x ≠ b)
    (hoff : ∀ q, ObjsFoot c tb d bl q → ¬ InRange b.1 b.2 q) : ObjsHeld c σ' tb d w es bl := by
  obtain ⟨hm, hs', ent, hc, pcs, rh, hk, hM, hR, hE, h240, hRS, hV, hH, hbe, hEG⟩ := ho
  have hmb : ∀ x ∈ hm.blocks (gless w.1), x ∈ bl := fun x hx ↦ by
    rw [hbe]
    simp only [List.mem_append]
    exact .inl (.inl (.inl (.inl hx)))
  refine ⟨hm, hs', ent, hc, pcs, rh, hk, ?_, hR, hE, h240, hRS, hV, hH, hbe, ?_⟩
  · refine hM.frame (d' := d) (fun _ h ↦ h) (fun _ _ ↦ rfl)
      (fun x hx ↦ hl1 x (hM.live x hx).1 (hbl x (hmb x hx)))
      (fun g hg x hx ↦ hl1 x ?_ (htb g hg x hx)) (fun x hx hnx ↦ absurd (hl2 x hx) hnx) hown
      fun q hq ↦ ⟨fun hf ↦ ?_, fun ht ↦ hoff q (.inr (.inr (.inr (.inr (.inr (.inl ht)))))) hq⟩
    · subst hg
      exact ((tableBlocks_live hM.table) x hx).1
    · rcases hf with ⟨r, hr, hin⟩ | ⟨hz, hin⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hoff q (.inl hin) hq
        · exact hoff q (.inr (.inr (.inr (.inl ⟨r, hmb r hr, hin⟩)))) hq
      · obtain ⟨h1, h2⟩ := links_words hM.full
        rw [hz] at h2
        exact hoff q (.inr (.inr (.inr (.inr (.inr (.inr ⟨hm.ctrl, h1, h2, hin⟩)))))) hq
  · intro ctrl h1 h2
    obtain ⟨a1, a2, a3, a4, a5⟩ := hEG ctrl h1 h2
    refine ⟨a1, a2, fun q hq hoq ↦ ?_, a4, fun r hr ↦ ?_⟩
    · obtain ⟨r, hr, hin⟩ := id hq
      rw [List.mem_singleton] at hr
      subst hr
      rcases hown q hoq with h | h | h
      · exact a3 q hq h
      · obtain ⟨i, hi, rfl⟩ := InRange.exists hin
        refine isSome_isNone ?_ h
        rw [a2 i (by simpa using hi)]
        rfl
      · exact hoff q (.inr (.inr (.inr (.inr (.inr (.inr ⟨ctrl, h1, h2, hin⟩)))))) h
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact a5 _ (List.mem_append_left _ List.mem_cons_self)
        · exact a5 _ (List.mem_append_left _ (List.mem_cons_of_mem _ (hl2 r hr)))
      · exact a5 _ (List.mem_append_right _ hr)

/-- **The frame across a free** from RSP `R - 8` of `b`, a block of the call's (`Sofar.frame_word`,
byte by byte). -/
theorem Sofar.free_frame {lv : List Region} (h : Sofar c σ lv tb d) {b : Region}
    (F : Frame c.rt σ σ' c.callStk (InRange b.1 b.2) (c.virt d) (c.virt d')) (hb : b ∈ lv) {u : Nat}
    (hu : u < 2448) : d'.get? (c.R + BitVec.ofNat 64 u) = d.get? (c.R + BitVec.ofNat 64 u) := by
  have hbσ := h.live_of_lv hb
  have hin : InRange c.R 2448 (c.R + BitVec.ofNat 64 u) := inRange_off0 hu
  have hst := h.frame_stack (h.frame_hi hin)
  exact F.get_eq (h.rtPre.2.2.2.1 _ hst) (h.not_callStk hin)
    (fun hb' ↦ not_inRange_of_apart' (h.stackLive b hbσ) (h.apart.2.2 b hbσ).2.1 h.stack_noWrap hb'
      hst) (h.stack_mapped hst)

/-! ## `HeadB` across `free(B)` -/

section
variable {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region}
  {lines : Nat → BitVec 64 × Nat}

/-- **`HeadB` across a free of its last extra block `b`** (`start_of(r)`'s `B`; the free's `Frame`,
the live blocks without `b`): `Sofar.free`; the frame is above the callee's stack
(`Sofar.free_frame`), the function's other blocks and the objects apart from `b`, the environments'
and the kit's bytes off it (`XbOff`). -/
theorem HeadB.free (hL : Layout c) {ab : List Region} {b : Region}
    (hH : HeadB c s t yp p n j es' bl own (ab ++ [b]) σ tb d)
    (hoff : ∀ q, InRange b.1 b.2 q → XbOff c tb q)
    (F : Frame c.rt σ σ' c.callStk (InRange b.1 b.2) (c.virt d) (c.virt d'))
    (hlive : σ'.live = σ.live.erase b) (hhole : HoleKept (c.virt d) (c.virt d')) :
    HeadB c s t yp p n j es' bl own ab σ' tb d' := by
  have hso := hH.sofar
  have hbx : b ∈ ab ++ [b] := List.mem_append_right _ (List.mem_singleton_self _)
  have hb : b ∈ ab ++ [b] ++ (bl ++ own) := List.mem_append_left _ hbx
  have hpos : 0 < b.2 := (hH.ownLive b (List.mem_append_right _ hbx)).2
  have hk : Kept d d' := F.1
  have hnwO := hH.objs.1.1
  have hpw := List.pairwise_append.mp hH.objs.1.2
  have hnwB : NoWrap b.1 b.2 := hnwO _ (List.mem_append_right _ hbx)
  -- the frame, the objects and the function's other blocks: apart from `b`
  have notB : ∀ r ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes),
      (c.ra, runBytes), (c.la, 24)] ++ bl ++ own, ∀ x, InRange r.1 r.2 x → ¬ InRange b.1 b.2 x :=
    fun r hr x hx ↦ not_inRange_of_apart' (hpw.2.2 r hr _ hbx) (hnwO r (List.mem_append_left _ hr))
      hnwB hx
  have neB : ∀ r : Region, Apart r.1 r.2 b.1 b.2 → r ≠ b := fun r ha e ↦ by
    subst e
    exact not_apart_self hpos ha
  have memF : ∀ r ∈ bl ++ own, r ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes),
      (c.ra, runBytes), (c.la, 24)] ++ bl ++ own := fun r hr ↦ by
    rw [List.append_assoc]
    exact List.mem_append_right _ hr
  have neO : ∀ r ∈ bl ++ own, r ≠ b := fun r hr ↦ neB r (hpw.2.2 r (memF r hr) _ hbx)
  have neA : ∀ r ∈ ab, r ≠ b := fun r hr ↦
    neB r ((List.pairwise_append.mp hpw.2.1).2.2 r hr _ (List.mem_singleton_self _))
  have neT : ∀ g, tb = some g → ∀ x ∈ g.blocks babyTable, x ≠ b := fun g hg x hx e ↦ by
    subst e
    exact not_apart_self hpos (((hso.fresh x hb).2.2.1 x (List.mem_singleton_self _)).2 g hg x hx)
  have hmem' : ∀ x, x ∈ σ'.live ↔ x ∈ σ.live ∧ x ≠ b := fun x ↦ by
    rw [hlive, (nodup_live hso.apart).mem_erase_iff, and_comm]
  have hbl : ∀ r ∈ bl ++ own, r ∈ σ.live := fun r hr ↦ hso.live_of_lv (List.mem_append_right _ hr)
  -- a safe byte off `b`: kept, and not the runtime's after
  have hfs : ∀ x, Safe c σ d x → ¬ InRange b.1 b.2 x → d'.get? x = d.get? x := fun x hx hn ↦
    free_get_eq F hx.1.1 hx.2 hn hx.1.2
  have hno : ∀ x, Safe c σ d x → ¬ InRange b.1 b.2 x → ¬ σ'.own x := fun x hx hn ↦
    free_not_own F hx.1.1 hx.1.2 hn
  -- the frame's bytes
  have agFr : ∀ u, u < 2448 →
      d'.get? (c.R + BitVec.ofNat 64 u) = d.get? (c.R + BitVec.ofNat 64 u) := fun u hu ↦
    Sofar.free_frame hso F hb hu
  have fw : ∀ {o k v : Nat}, WordAt d (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      WordAt d' (c.R + BitVec.ofNat 64 o) k v := fun hw hon ↦
    WordAt.of_agree hw fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact agFr _ (by omega)
  have fa : ∀ {o k : Nat}, o + k ≤ 2448 → SegWalk.AgreeAt d d' (c.R + BitVec.ofNat 64 o) k :=
    fun hon i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact agFr _ (by omega)
  -- the function's blocks, the environments' and the kit's bytes
  have agLive : ∀ r ∈ bl ++ own, ∀ x, InRange r.1 r.2 x → d'.get? x = d.get? x := fun r hr x hx ↦
    hfs x (hso.live_safe (hbl r hr) hx) (notB r (memF r hr) x hx)
  have inOwn : ∀ L : List Region, L ⊆ own → ∀ x, InRegions L x → d'.get? x = d.get? x :=
    fun L hL x ⟨r, hr, hin⟩ ↦ agLive r (List.mem_append_right _ (hL hr)) x hin
  have nR : ∀ x, RunFoot c tb x → ¬ InRange b.1 b.2 x := fun x hx hin ↦ (hoff x hin).1 hx
  have nA : ∀ x, ArgsFoot x → ¬ InRange b.1 b.2 x := fun x hx hin ↦ (hoff x hin).2.1 hx
  have nK : ∀ x, InRegions c.KS.ro x ∨ c.KS.reads x → ¬ InRange b.1 b.2 x := fun x hx hin ↦
    hx.elim (hoff x hin).2.2.1 (hoff x hin).2.2.2
  have agK : ∀ x, InRegions c.KS.ro x ∨ c.KS.reads x → d'.get? x = d.get? x := fun x hx ↦
    hfs x (hH.env.1.kit_safe hx) (nK x hx)
  have henv : RunEnv c σ' tb d' ∧ ArgsEnv c σ' d' :=
    ⟨(RunEnv.swapOn hH.env.1 (fun x hx ↦ hx.elim
          (fun h ↦ hno x (RunFoot.safe hL hso hH.env.1 h) (nR x h))
          fun h ↦ hno x (hH.env.1.kit_safe h) (nK x h))
        fun g hg x hx ↦ (hmem' x).mpr ⟨((tableBlocks_live (hg ▸ hH.env.1.table.1)) x hx).1,
          neT g hg x hx⟩).agree hk
      fun x hx ↦ hfs x (RunFoot.safe hL hso hH.env.1 hx) (nR x hx),
    (ArgsEnv.swapOn hH.env.2 fun x hx ↦ hno x (ArgsFoot.safe hH.env.2 hx) (nA x hx)).agree hk
      fun x hx ↦ hfs x (ArgsFoot.safe hH.env.2 hx) (nA x hx)⟩
  have sub : ∀ L : List Region, Disjoint (L ++ (ab ++ [b])) → Disjoint (L ++ ab) := fun L h ↦
    (LoopEntry.disjoint_append_iff.mp (by rw [List.append_assoc]; exact h)).1
  refine ⟨hso.free hH.env.1 hb (fun x ↦ ?_)
      (F.mono (fun x hx ↦ c.call_scratch hx) fun _ hx ↦ hx) hlive hhole hL, ?_, hH.pass, hH.passE,
    ?_, henv, hH.fit, ?_, ?_, ?_, ?_, fun x hx ↦ ?_, sub _ hH.disj, ?_, ?_⟩
  · -- the call's blocks: without `b`
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (h | h)
      · exact ⟨.inl (.inl h), neA x h⟩
      · exact ⟨.inr h, neO x (List.mem_append.mpr h)⟩
    · rintro ⟨(h | h) | h, hne⟩
      · exact .inl h
      · exact absurd h hne
      · exact .inr h
  · -- the saved words
    exact saved_of_frame (fun hw hon _ ↦ fw hw hon) hH.saved
  · -- the slots
    obtain ⟨it, h⟩ := hH.slots
    exact ⟨it, slots_of_frame (fun hw hon _ ↦ fw hw hon) h⟩
  · -- the prediction
    obtain ⟨hc, hd, ha, hP, hA, hcs, hds, has, h480, h256, hpo⟩ := hH.pred
    refine ⟨hc, hd, ha, hP.agree (fa (by omega)) (fun i hi k hk ↦ ?_) (fun i hi k hk ↦ ?_),
      hA.agree (fa (by omega)) (fun i hi k hk ↦ ?_), hcs, hds, has, fw h480 (by omega),
      fw h256 (by omega), fun ob L h24 h16 ↦ hpo ob L
        (WordAt.of_agree h24 fun i hi ↦ (fa (o := 24) (k := 8) (by omega) i hi).symm)
        (WordAt.of_agree h16 fun i hi ↦ (fa (o := 16) (k := 8) (by omega) i hi).symm)⟩
    · exact inOwn _ hcs _ (vec_elem_in hP.cursors hi hk)
    · exact inOwn _ hds _ (vec_elem_in hP.dcurs hi hk)
    · exact inOwn _ has _ (vec_elem_in hA.hdr hi hk)
  · -- the setup's words
    exact setup_of_frame (fun hw hon _ ↦ fw hw hon) hH.setup
  · -- the bounds
    exact bounds_of_frame (fun hw hon _ ↦ fw hw hon)
      (fun _ hbo x hx ↦ agLive _ (List.mem_append_right _ hbo) x hx) hH.bounds
  · -- the model
    obtain ⟨s', gs, w, g, ob, obl, hrs, hlen, hg, hmg, hfits, hobj, hoth, hob, hobl, h24, h104,
      h16, h240, h176⟩ := hH.model
    have hagO : ∀ i < gs.length, ∀ x, InRange ob (outBytes * gs.length) x ∨
        InRegions (obl i) x ∨ InRegions c.KS.ro x ∨ c.KS.reads x →
        d'.get? x = d.get? x := fun i hi x hx ↦ by
      rcases hx with hx | hx | hx | hx
      · exact agLive _ (List.mem_append_right _ hob) x hx
      · exact inOwn _ (hobl.sub i hi) x hx
      · exact agK x (.inl hx)
      · exact agK x (.inr hx)
    -- what the objects read is off `b`
    have nO : ∀ x, ObjsFoot c tb d bl x → ¬ InRange b.1 b.2 x := fun x hx ↦ by
      rcases hx with hx | hx | hx | ⟨r, hr, hx⟩ | hx | hx | ⟨ctrl, h1, h2, hx⟩
      · exact notB (c.ma, memBytes) (by simp) x hx
      · exact notB (c.ra, runBytes) (by simp) x hx
      · exact notB (c.la, 24) (by simp) x hx
      · exact notB r (memF r (List.mem_append_left _ hr)) x hx
      · exact nR x (.inl hx)
      · exact nR x (.inr (.inl hx))
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hEG⟩ := hobj
        obtain ⟨a1, -, -, -, a5⟩ := hEG ctrl h1 h2
        exact not_inRange_of_apart' (a5 _ (List.mem_append_left _ (List.mem_cons_of_mem _
          (hso.live_of_lv hb)))) a1 hnwB hx
    have hobj' := (ObjsHeld.swapOff hobj F.2.2.2.2.1 (fun x hx hne ↦ (hmem' x).mpr ⟨hx, hne⟩)
      (fun x hx ↦ ((hmem' x).mp hx).1) (fun x hx ↦ neO x (List.mem_append_left _ hx)) neT nO).agree
      hk fun x hx ↦ hfs x (ObjsFoot.safe hL hso hH.env.1 hobj
        (fun r hr ↦ hbl r (List.mem_append_left _ hr)) hx) (nO x hx)
    refine ⟨s', gs, w, g, ob, obl, hrs, hlen, hg, hmg, hfits, hobj', fun i g hg ↦ ?_,
      hob, OutsHeld.agree hobl (fa (by decide)) (fa (by decide)) inOwn,
      fw h24 (by omega), fw h104 (by omega), fw h16 (by omega), fw h240 (by omega),
      fw h176 (by omega)⟩
    have hi : i < gs.length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at hg
      cases hg
    have ho := hoth i g hg
    dsimp only at ho ⊢
    obtain ⟨⟨x, hO, hx⟩, hHp, fx, fp, ctrl, tt, cp, nch, addr, hF, hin⟩ := ho
    exact ⟨⟨x, outAt_keep hi hHp hO (hagO i hi), hx⟩, heap_keep hi hHp (hagO i hi), fx, fp,
      ctrl, tt, cp, nch, addr,
      fixups_keep hi hF hin fun x hx ↦ hagO i hi x
        (hx.elim .inl fun h ↦ .inr (h.elim .inl fun h ↦ .inr (.inl h))), hin⟩
  · -- the blocks left are live
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨h1, h2⟩ := hH.ownLive x (List.mem_append_left _ h)
      exact ⟨(hmem' x).mpr ⟨h1, neO x (List.mem_append_right _ h)⟩, h2⟩
    · obtain ⟨h1, h2⟩ := hH.ownLive x (List.mem_append_right _ (List.mem_append_left _ h))
      exact ⟨(hmem' x).mpr ⟨h1, neA x h⟩, h2⟩
  · obtain ⟨hdj, hm1, hm2, hm3⟩ := hH.objs
    exact ⟨sub _ hdj, fun i hi ↦ hk _ (hm1 i hi), fun i hi ↦ hk _ (hm2 i hi),
      fun i hi ↦ hk _ (hm3 i hi)⟩
  · -- output `j`'s streams' block: the frame's words `24`, `16` and the outputs' block kept
    obtain ⟨_, _, _, _, _, _, -, -, hg, -, -, -, -, hob, -, h24, -, -, -, -⟩ := hH.model
    exact StreamsOff.agree hH.strOff (fa (o := 24) (k := 8) (by omega))
      (fa (o := 16) (k := 8) (by omega)) h24 (List.getElem?_eq_some_iff.mp hg).1
      fun x hx ↦ agLive _ (List.mem_append_right _ hob) x hx

/-! ## `wBcmp` -/

/-- **`wBcmp`'s call of `free(B)`** from `cBcmp` (`BlkP`), `len ≠ 0`, the merge's first two checks
passed (`StepsOk`, `StartOk`): it returns to `cSeedsIn` with `SeedsP`, `B` freed (`HeadB.free`).
The callee writes its own stack, the runtime's memory and `B`: outer memory, off the template's
regions. -/
theorem bcmp_free (hL : Layout c) (hfree : FreeSpec c.rt (c.S + WalkMem.walkFrame))
    {it : BitVec 64} {g : Nat → BitVec 64} (hg : BaseG c it g) {st st1 : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cBcmp (BcmpP c s t yp p n j es' bl own tb lines)
      g st) (hst : StepsOk c p n j yp) (hok : StartOk c p n j yp) (h52 : g 52 ≠ 0#64)
    (hm : Match (cBcmp.envAt c.k g st.data) wBcmp.S2 st1.data)
    (hpc : Stop.Ok (cBcmp.envAt c.k g st.data) c.k st1 (.call "free" 2462)) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 c.k c.m0 Serial.frameSize (Out c) NoH cSeedsIn
      (SeedsP c s t yp p n j es' bl own tb lines) g st2) st1 := by
  obtain ⟨hrspS, hrdiS⟩ := wBcmp_callRegs
  have hR0 : cBcmp.regions g = Top.baseRegions c ++ [(g 45, 584)] :=
    hg.regions 2456 ((.r12, bS) :: startRegs.filter fun q ↦ q.1 != .rbx && q.1 != .r15) hw [outR]
      [outAl] [] [] [] 2462 [] [] []
  have hreg0 : (cBcmp.regions g)[0]? = some (c.R - 8#64, 2456) := by rw [hR0]; rfl
  have hb0 : (cBcmp.envAt c.k g st.data).base 0 = c.R - 8#64 := (sc_at hA rfl).2
  obtain ⟨h50, hdf1, σ, ab, bb, hbb, hH1, hAE1, hlo, hoff, h176⟩ := hA.p.1.leaf hL hA hreg0 hm
    wBcmp_within.2.2 (by decide) (by decide) (by decide) (by decide)
  obtain rfl : bb = [(g 73, 8 * (g 52).toNat)] := by
    rcases hbb with ⟨h0, -⟩ | ⟨-, -, e⟩
    · exact absurd h0 h52
    · exact e
  have hso1 := hH1.sofar
  have hbx : (g 73, 8 * (g 52).toNat) ∈ ab ++ [(g 73, 8 * (g 52).toNat)] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hb := List.mem_append_left (bl ++ own) hbx
  have hbσ := hso1.live_of_lv hb
  obtain ⟨hmB, hnwB, hB0, -, hposB, -⟩ := hso1.apart.2.2 _ hbσ
  -- RSP and RDI at the call
  have hrsp1 : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrspS]
    show (cBcmp.envAt c.k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  have hrdi1 : reg st1.data .rdi = g 73 := hm.regs .rdi _ hrdiS
  have hPc : FreePre c.rt (c.S + WalkMem.walkFrame) σ (8 * (g 52).toNat) st1.data ∧
      st1.data.df = false :=
    ⟨⟨hso1.rtPre_callee hrsp1, .inr ⟨by rw [hrdi1]; exact hbσ, by rw [hrdi1]; exact hmB,
      by rw [hrdi1]; exact hnwB⟩⟩, hdf1⟩
  -- the template's regions: data memory, neither the runtime's, on the callee's stack nor `B`'s
  have hmapped : ∀ (r : Nat) (b : BitVec 64) (N : Nat),
      (cBcmp.envAt c.k g st.data).regions[r]? = some (b, N) →
      ∀ i < N, (st1.data.dmem.get? (b + BitVec.ofNat 64 i)).isSome :=
    fun r b N hr i hi ↦ hm.kept_ro hA.wf _ (hA.wf.mapped r b N hr i hi)
  have hRS : cSteps.regions g = Top.baseRegions c ++ [(g 45, 584)] :=
    hg.regions 2317 headRegs hw [outR] [outAl] [] [] [] 2339 [] [] []
  have happ : ∀ (r : Nat) (b : BitVec 64) (N : Nat),
      (cBcmp.envAt c.k g st.data).regions[r]? = some (b, N) → ∀ i < N,
      ¬ (σ.own (b + BitVec.ofNat 64 i) ∨
        scratch st1.data (c.S + WalkMem.walkFrame) (b + BitVec.ofNat 64 i) ∨
        InRange (g 73) (8 * (g 52).toNat) (b + BitVec.ofNat 64 i)) := by
    intro r b N hr i hi h
    have hr' : (Top.baseRegions c ++ [(g 45, 584)])[r]? = some (b, N) := by rw [← hR0]; exact hr
    by_cases hwi : r ∈ wIdx
    · rw [List.getElem?_append_left (by rw [baseRegions_length]; exact wIdx_lt r hwi)] at hr'
      refine not_out_of_wIdx hwi hr' hi ?_
      rcases h with h | h | h
      · exact hso1.out_of_own h
      · exact hso1.out_of_calleeScratch hL hrsp1 h
      · exact hH1.out_xb hL hbx h
    · obtain ⟨h1, h2⟩ := cSteps_ro hL hso1 hH1.env.1 hg (hH1.out_live h176) r b N
        (by rw [hRS]; exact hr') hwi i hi
      rcases h with h | h | h
      · exact h1 h
      · exact h2 (scratchRet_of_scratch (scratch_callee hrsp1 h))
      · by_cases hr13 : r < 13
        · rw [List.getElem?_append_left (by rw [baseRegions_length]; exact hr13)] at hr'
          have hbm := List.mem_of_getElem? hr'
          exact not_inRange_of_apart' (apart_base hL hso1 hb hbσ hposB (hH1.wrs_xb hbx) _ hbm) hnwB
            (hL.noWrap _ hbm) h (inRange_off0 hi)
        · -- output `j`: in the outputs' block
          rw [List.getElem?_append_right (by rw [baseRegions_length]; omega), baseRegions_length]
            at hr'
          have hr0 : r - 13 = 0 := Nat.lt_one_iff.mp (List.getElem?_eq_some_iff.mp hr').1
          rw [hr0] at hr'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj
            (show some (g 45, 584) = some (b, N) from hr'))
          obtain ⟨_, gs, _, _, ob, _, -, -, hgj, -, -, -, -, hob, -, -, -, -, -, h176'⟩ := hH1.model
          have e45 : g 45 = slot ob j := BitVec.eq_of_toNat_eq (h176.2.symm.trans h176'.2)
          have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hgj).1
          refine hH1.streams_off hob _ ?_ h
          rw [e45]
          exact slot_in hj (by unfold outBytes; omega)
  refine (At2.call (B := cSeedsIn) (P' := SeedsP c s t yp p n j es' bl own tb lines) (H' := NoH) hA
    hm hpc (hfree σ (8 * (g 52).toNat)) hPc rfl (σ := []) (res := []) (resM := []) (p := 14)
    (lim := Serial.writable) (clim := []) (cp := [])
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data (c.S + WalkMem.walkFrame) a ∨
      InRange (g 73) (8 * (g 52).toNat) a ∨ (st1.data.dmem.get? a).isNone) wBcmp_edges.2.2
    fun st2 ⟨⟨σ', hcase, hhole⟩, hdf2⟩ ↦ ?_).mono fun st2 h ↦ by
      rw [gC_nil] at h
      exact h
  rw [gC_nil]
  rcases hcase with ⟨h0, -⟩ | ⟨-, hpost, hlive⟩
  · rw [hrdi1] at h0
    exact absurd h0 hB0
  rw [hrdi1] at hpost hlive
  have hS : ∀ q, scratch st1.data (c.S + WalkMem.walkFrame) q → c.callStk q :=
    fun _ hq ↦ c.callStk_of_scratch hrsp1 hq
  have F : Frame c.rt σ σ' c.callStk (InRange (g 73) (8 * (g 52).toNat)) (c.virt st1.data.dmem)
      (c.virt st2.data.dmem) := (Frame.of_post hpost).mono hS fun _ hq ↦ hq
  have hH2 := hH1.free hL (hoff _ hbx) F hlive hhole
  have h176' : WordAt st2.data.dmem (c.R + 176#64) 8 (g 45).toNat :=
    h176.of_agree fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact Sofar.free_frame (b := (g 73, 8 * (g 52).toNat)) hso1 F hb (by omega)
  have hAE2 : AEnd c p (bnd n c.threads j) ab st2.data.dmem :=
    hAE1.agree (fun i hi ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact Sofar.free_frame (b := (g 73, 8 * (g 52).toNat)) hso1 F hb (by omega))
      fun x ⟨r, hr, hin⟩ ↦ by
        have hsf := hso1.live_safe
          (hso1.live_of_lv (List.mem_append_left _ (List.mem_append_left _ hr))) hin
        have hpw := List.pairwise_append.mp hH1.objs.1.2
        exact free_get_eq (b := (g 73, 8 * (g 52).toNat)) F hsf.1.1 hsf.2
          (not_inRange_of_apart' ((List.pairwise_append.mp hpw.2.1).2.2 r hr _
            (List.mem_singleton_self _)) (hH1.objs.1.1 r (List.mem_append_right _
              (List.mem_append_left _ hr))) hnwB hin) hsf.1.2
  have htm := out_tmpl hL hg (B := cSeedsIn) rfl h176'
  refine ⟨CallEff.of_rtpost hpost hso1.kept (fun _ ha ↦ .inl (hso1.out_of_own ha))
      (fun _ ha ↦ .inl (hso1.out_of_calleeScratch hL hrsp1 ha))
      (fun _ ha ↦ .inl (hH1.out_xb hL hbx ha)) hmapped happ,
    (fun q hq ↦ by cases hq), fresh2_none (by decide), htm.1, htm.2, fun a h ↦ ?_,
    ⟨h50, hdf2, fun s' gs w gj h1 h2 h3 ↦ ⟨hst s' gs w gj h1 h2 h3, hok s' gs gj h1 h2⟩, h176', σ',
      ab, hH2, hAE2, hlo, fun b hb ↦ hoff b (List.mem_append_left _ hb)⟩⟩
  rw [List.append_nil] at h
  exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) wBcmp_cov.2
    (fun _ h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h)

/-- **`wBcmp` from `cBcmp`** (`BcmpP`), the steps within `MAX_STEPS` (`StepsOk`): a result of
`bcmp` other than zero reaches `cFailB` with `FailBP` (`kF`); zero, the seeds' check at `cSeedsIn`
with `SeedsP` (`kS`), `start_of(r)`'s block freed (`bcmp_free`) if there is one. -/
theorem bcmp_walk (hp : Placed code c.k) (hL : Layout c)
    (hfree : FreeSpec c.rt (c.S + WalkMem.walkFrame)) {it : BitVec 64} {g : Nat → BitVec 64}
    (hg : BaseG c it g) (hst : StepsOk c p n j yp) {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cBcmp (BcmpP c s t yp p n j es' bl own tb lines)
      g st) {R : MachineState → Prop}
    (kF : ∀ st' : MachineState, At2 c.k c.m0 Serial.frameSize (Out c) NoH cFailB
      (FailBP c s t yp p n j es' bl own tb lines) g st' → Eventually (step1 Host.exe) R st')
    (kS : ∀ st' : MachineState, At2 c.k c.m0 Serial.frameSize (Out c) NoH cSeedsIn
      (SeedsP c s t yp p n j es' bl own tb lines) g st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hR0 : cBcmp.regions g = Top.baseRegions c ++ [(g 45, 584)] :=
    hg.regions 2456 ((.r12, bS) :: startRegs.filter fun q ↦ q.1 != .rbx && q.1 != .r15) hw [outR]
      [outAl] [] [] [] 2462 [] [] []
  have hreg0 : (cBcmp.regions g)[0]? = some (c.R - 8#64, 2456) := by rw [hR0]; rfl
  -- `bcmp`'s result decides the start check
  have hax : ∀ b : Bool, (SBool.not (.cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax))
      (.lit 0))).eval (cBcmp.envAt c.k g st.data) = b → (StartOk c p n j yp ↔ b = false) :=
    fun b hb ↦ (hA.p.2.symm.trans (setWidth32_eq_zero _)).trans (cond_eax hb)
  have hcv : ∀ {B : Cut2} {st' : MachineState},
      (cBcmp.dirty ++ Serial.writable).all (covered [] [] cBcmp B) = true →
      ∀ a, InLim (cBcmp.envAt c.k g st.data) (cBcmp.dirty ++ Serial.writable) a ∨ NoH g a →
        InLim (B.envAt c.k (gOf [] (cBcmp.envAt c.k g st.data)) st'.data) B.dirty a ∨
          NoH (gOf [] (cBcmp.envAt c.k g st.data)) a ∨ Out c a := fun hck a h ↦
    (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) hck
      (fun _ h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h)
  refine At2.walk hp hA wBcmp ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `4332` (`cFailB`): the cursors differ
    have hno : ¬ StartOk c p n j yp := fun h ↦ absurd ((hax _ hc.1).mp h) (by decide)
    have hB1 := hA.p.1.leaf hL hA hreg0 hm wBcmp_within.1 (by decide) (by decide) (by decide)
      (by decide)
    obtain ⟨-, -, _, _, _, -, -, -, -, -, h176⟩ := id hB1
    have h := out_next (B := cFailB) hL hg hA hm rfl hpc (σ := [])
      (fun q hq ↦ absurd hq List.not_mem_nil) wBcmp_edges.1 (hcv wBcmp_cov.1) h176
      (P' := FailBP c s t yp p n j es' bl own tb lines) ⟨hB1, hno⟩
    rw [gOf_nil] at h
    exact kF st' h
  · -- `2462` (`cSeedsIn`): no streams, so no block
    have hok : StartOk c p n j yp := (hax _ hc.2.1).mpr rfl
    have h52 : g 52 = 0#64 := (cond_nz hc.1).mpr rfl
    obtain ⟨h50, hdf, σ, ab, bb, hbb, hH, hAE, hlo, hoff, h176⟩ := hA.p.1.leaf hL hA hreg0 hm
      wBcmp_within.2.1 (by decide) (by decide) (by decide) (by decide)
    obtain rfl : bb = [] := by
      rcases hbb with ⟨-, e⟩ | ⟨h, -⟩
      · exact e
      · exact absurd h52 h
    rw [List.append_nil] at hH hoff
    have h := out_next (B := cSeedsIn) hL hg hA hm rfl hpc (σ := [])
      (fun q hq ↦ absurd hq List.not_mem_nil) wBcmp_edges.2.1 (hcv wBcmp_cov.2) h176
      (P' := SeedsP c s t yp p n j es' bl own tb lines)
      ⟨h50, hdf, fun s' gs w gj h1 h2 h3 ↦ ⟨hst s' gs w gj h1 h2 h3, hok s' gs gj h1 h2⟩, h176, σ,
        ab, hH, hAE, hlo, hoff⟩
    rw [gOf_nil] at h
    exact kS st' h
  · -- `free(B)`
    exact (bcmp_free hL hfree hg hA hst ((hax _ hc.2.1).mpr rfl)
      (fun h ↦ absurd ((cond_nz hc.1).mp h) (by decide)) hm hpc).bind kS

/-! ## The merge's head -/

/-- **From `MergeHead j` to the seeds' check**: the merge's first two checks. The run stops on a
null allocation (`hR`), reaches `4339` with `FailA` past `MAX_STEPS` (`kA`), `4332` with `FailB`
when segment `j` does not stop where `b` starts (`kB`), or `cSeedsIn` with `SeedsP` (`kS`). The
workers' lines off the function's blocks (`hlo`) and live (`hlines`): from `MergeHead`'s caller. -/
theorem mergeHead_toSeeds (hp : Placed code c.k) (hL : Layout c)
    (hRA : RustAllocSpec c.rt (c.S + WalkMem.walkFrame))
    (hfree : FreeSpec c.rt (c.S + WalkMem.walkFrame))
    (hbc : BcmpSpec (c.S + WalkMem.walkFrame)) (hdk : DfKept) {st : MachineState}
    (hM : MergeHead c s t yp p n j es' bl own σ tb st)
    (hlo : LinesOffLv c.threads lines (bl ++ own))
    (hlines : ∀ i < c.threads, 0 < (lines i).2 → lineBlock (lines i) ∈ σ.live)
    {R : MachineState → Prop} (hR : ∀ st', AtAllocFailure st' → R st')
    (kA : ∀ (σ1 : RtState) (ab : List Region) (st' : MachineState),
      FailA c s t yp p n j es' bl own ab σ1 tb st' → Eventually (step1 Host.exe) R st')
    (kB : ∀ (σ1 : RtState) (ab bb : List Region) (st' : MachineState),
      FailB c s t yp p n j es' bl own ab bb σ1 tb st' → Eventually (step1 Host.exe) R st')
    (kS : ∀ (it : BitVec 64) (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cSeedsIn (SeedsP c s t yp p n j es' bl own tb lines)
        g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine mergeHead_toSteps hp hL hRA hM hlo hlines hR fun it g st1 hg hA ↦ ?_
  have kF : ∀ (g' : Nat → BitVec 64) (st' : MachineState),
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cFailB (FailBP c s t yp p n j es' bl own tb lines)
        g' st' → Eventually (step1 Host.exe) R st' := fun g' st' h ↦ by
    obtain ⟨σ1, ab, bb, h⟩ := failBP_failB hL h
    exact kB σ1 ab bb st' h
  have kC : StepsOk c p n j yp → ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cCmp (CmpBP c s t yp p n j es' bl own tb lines)
        g' st' → Eventually (step1 Host.exe) R st' := fun hst g' st' hg' h ↦
    cmp_walk hp hL hbc hdk hg' h (kF g') fun st2 h2 ↦
      bcmp_walk hp hL hfree hg' hst h2 (kF g') fun st3 h3 ↦ kS it g' st3 hg' h3
  refine steps_walk hp hL hRA hg hA (fun st' h ↦ ?_) (fun hst st' h ↦ ?_) fun hst st2 h ↦ ?_
  · obtain ⟨σ1, ab, h⟩ := failAP_failA hL h
    exact kA σ1 ab st' h
  · have hg' : BaseG c it (gOf [(73, .lit 8)] (cSteps.envAt c.k g st1.data)) :=
      hg.of_gOf (fun q hq ↦ by
        rw [List.mem_singleton] at hq
        subst hq
        decide) fun _ ↦ rfl
    exact kC hst _ st' hg' (cmpB_at hg' h)
  · have hg' : BaseG c it (gC [] [(.rax, 73)] [] (cSteps.envAt c.k g st1.data) st2.data) :=
      baseG_of_low hg fun i hi ↦ gC_rax (fun _ ↦ rfl) (by omega)
        fun q hq ↦ absurd hq List.not_mem_nil
    exact allocB_toCmp hp hL hg' h hR (kC hst)

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
