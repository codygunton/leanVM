module

public import ProverAsm.Contract.Prove.PoolStays
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.LockJob
import ProverAsm.Contract.Prove.HoldShared
import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Facts
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the real runtime after `Plan::new`'s job, `IN_TASK` clear

`JobDone`: the state after the job at the real runtime, against the dispatch's head: the shared memory's state holds with the memory `H2`, the parts are in their slots,
their blocks `bs` are the function's, and all other memory of the function's is as at the head. Both paths of the dispatch end so.

- **`site_done`**: from the site's end (`SiteTo`) and the clear of `IN_TASK`: the workers' lines may be other ones (`VocabSt.dispatched`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.X64.DispSite
open ProverAsm.Contract.Prove (RtMove Source)
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady DispatchRt)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)
open ProverAsm.Model.Execute (RHint numberTask)
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Execute.ExecOnce.Disp (initKr eoVt)

open ProverX64V3Clmul.DispKit (isNone_of_kept)

@[expose] public section

/-- **The state `m` after the job**, from the head `d1` with the runtime at `r1` and the shared memory `H1`. `Fd`: the shared blocks that the job may free; `Wr`: the
slots; `Nm`: the names' bytes. -/
structure JobDone [Kraken.Labels] (rt : Runtime) (c : Call) (V : ExecVocab) (Fd : HeapBlock → Prop) (Wr Nm : BitVec 64 → Prop) (tasks : Nat) (slot : Nat → BitVec 64)
    (part : Nat → List (String × Nat) × List Nat × Bool) (r1 : RtState) (H1 : BitVec 64 → Prop) (d1 : MachineData) (r2 : RtState) (H2 : BitVec 64 → Prop)
    (bs : List Region) (ph : Nat → PartHdr) (m : MachineData) : Prop where
  freed : ∀ b, Fd b → b ∈ r1.live ∧ Meets H1 b
  mv : ∃ W, RtMove W Fd r1 d1 r2 m
  rt : RtAt rt r2 m.dmem
  sh : V.Sh.At r2 m.dmem H2
  freesV : ∀ b, Fd b → V.frees r1 d1.dmem H1 b
  wr : ∀ q, ¬ Source r1 d1 Fd q → ¬ OnStk c q → ¬ Wr q → ¬ V.writes r1 d1.dmem H1 q → m.dmem.get? q = d1.dmem.get? q
  next : ∀ q, V.writes r2 m.dmem H2 q → V.writes r1 d1.dmem H1 q ∨ Source r1 d1 Fd q
  nextF : ∀ b, V.frees r2 m.dmem H2 b → V.frees r1 d1.dmem H1 b ∨ ∀ i < b.2, Source r1 d1 Fd (b.1 + BitVec.ofNat 64 i)
  up : ∀ q, H1 q → (∀ b, Fd b → ¬ InRange b.1 b.2 q) → H2 q
  grow : ∀ q, H2 q → H1 q ∨ Source r1 d1 Fd q
  acct : ∀ b ∈ r2.live, (b ∈ r1.live ∧ ¬ Meets H1 b) ∨ b ∈ bs ∨ Meets H2 b
  nodup : bs.Nodup
  new : ∀ b ∈ bs, b ∈ r2.live ∧ ¬ Meets H2 b ∧ (b ∉ r1.live ∨ Meets H1 b)
  perm : bs.Perm (prevBlocks ph 0 tasks)
  parts : ∀ t < tasks, PartIn Nm m.dmem (slot t) (ph t) (part t)
  same : ∀ q, (d1.dmem.get? q).isSome → ¬ r1.own q → ¬ H1 q → ¬ Wr q → (OnStk c q → c.fr.base.toNat + 48 ≤ q.toNat) → m.dmem.get? q = d1.dmem.get? q
  topo : TopoIs d1.dmem m.dmem
  /-- `POOL` is as before the job. -/
  pool : ∀ q, InRange (addrOf poolLabel) 16 q → m.dmem.get? q = d1.dmem.get? q
  /-- The workers' address in a pool that is set up is as before the job. -/
  workers : WorkersStay d1.dmem m.dmem

end

public section

section
variable [Kraken.Labels] {d d' : DataMem} {a : BitVec 64}

omit [Kraken.Labels] in
/-- A byte `0` is the word `0`. -/
theorem wordAt_zero_byte (h : d.get? a = some 0) : WordAt d a 1 0 := by
  have e : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · obtain rfl : i = 0 := by omega
    rw [e, h]
    rfl
  · have h' : d[a + BitVec.ofNat 64 0]? = some 0 := by rw [e, ← Std.ExtHashMap.get?_eq_getElem?]; exact h
    simp only [wordOf, List.range_one, List.map_cons, List.map_nil]
    simp only [Std.ExtHashMap.get?_eq_getElem?, h']
    rfl

end

section
variable [Kraken.Labels] {rt : Runtime} {c : Call} {tb cell : BitVec 64} {off T : Nat} {σs : RtState} {ms : MachineData} {r1 : RtState}
  {H1 M : BitVec 64 → Prop} {d1 : MachineData} {t : Option GPowHdr} {p wp : BitVec 64} {sc : Scratches} {q : BitVec 64} {Sh : Shared}

/-- The dispatcher's thread-locals are objects of the setups. -/
theorem own_obj (hv : VocabSt tb cell off σs ms r1 d1.dmem M t) (hoff : ScratchDtpoff off) (hq : OwnThread tb cell off q) :
    ∃ o ∈ setupObjs, InRange (o.at tb).1 (o.at tb).2 q := by
  rcases hq with hq | hq | hq | hq
  · exact ⟨_, scratch_obj, by rw [scratchCell_obj hoff] at hq; exact hq⟩
  · exact ⟨_, worker_obj, show InRange (tb + addrOf workerIdDtpoffLabel) 8 q from hv.cellEq ▸ hq⟩
  · exact ⟨_, inTask_obj, hq⟩
  · exact ⟨.cell (spawnHooksDtpoffLabel, 16), by decide +kernel, hq⟩

/-- **The statics and the dispatcher's thread-locals are in no live block.** -/
theorem stat_off_live (R : RealAt rt c tb off Sh r1 H1 d1.dmem) (hv : VocabSt tb cell off σs ms r1 d1.dmem M t) (hq : StatByte tb q ∨ OwnThread tb cell off q) :
    ∀ b ∈ r1.live, ¬ InRange b.1 b.2 q := by
  obtain ⟨g, hg, hin⟩ : ∃ g ∈ imageRegions proveImage tb, InRange g.1 g.2 q := by
    rcases hq with hq | hq
    · obtain ⟨g, hg, hin⟩ := stat_image hq
      refine ⟨g, ?_, hin⟩
      rcases List.mem_append.1 hg with hg | hg
      · exact List.mem_append_left _ (List.mem_append_right _ hg)
      · exact List.mem_append_right _ hg
    · obtain ⟨o, ho, hin⟩ := own_obj hv R.img.loader.scratch hq
      exact ⟨_, Obj.region (setupObj_in R.img.sub ho), hin⟩
  exact ((R.img.image g hg).2 q hin).2

/-- A byte of the stack from the frame's base up is one of the frame. -/
theorem stk_frame (he : Entry c) (hs : OnStk c q) (h : c.fr.base.toNat ≤ q.toNat) : ∃ o < frameSize + 8, q = c.fr.base + BitVec.ofNat 64 o ∧ q.toNat = c.fr.base.toNat + o := by
  obtain ⟨b1, n2, n3⟩ := base_nums he
  have hb := (onStk_iff he).1 hs
  have hF : frameSize = 2896 := rfl
  obtain ⟨o, ho, rfl⟩ : ∃ o < frameSize + 8, q = c.fr.base + BitVec.ofNat 64 o := by
    refine range_exists ?_
    show InRange c.fr.base (2896 + 8) q
    rw [Sym.inRange_iff (by omega)]
    omega
  exact ⟨o, ho, rfl, toNat_add_ofNat _ _ (by omega)⟩

/-- The names' lines are live. -/
theorem line_live (hn : PoolNames r1 tb cell off M d1.dmem T p wp sc) {i : Nat} (hi : i < T) (hq : InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q) :
    lineBlock (sc.lines i) ∈ r1.live := (hn.2.2.1.1.2.2.2.1 i hi).2.1 (line_ne hq)

/-- What the threads and the publication may write is of the shared memory. -/
theorem lateFree_held (hm : ∀ q, H1 q ↔ vocabMem tb M t q)
    (hn : PoolNames r1 tb cell off M d1.dmem T p wp sc) (hT : 2 ≤ T) (hq : LateFree r1 wp T sc.tbs q) :
    (PoolHeld r1 T p wp sc d1.dmem q ∨ StartStatic q) ∧ H1 q := by
  have key : PoolHeld r1 T p wp sc d1.dmem q ∨ StartStatic q := by
    rcases hq with hq | ⟨i, h0, hi, hq⟩
    · exact (lateMem_iff.1 hq).imp (fun hq ↦ .inr (.inr (.inr ⟨hT, hq⟩))) id
    · refine .inl (.inl ⟨hT, .inr (.inl ?_)⟩)
      have hle : workerBytes * (i + 1) ≤ workerBytes * T := Nat.mul_le_mul_left _ hi
      rw [Nat.mul_succ] at hle
      have hnw : NoWrap wp (workerBytes * T) := (hn.2.2.1.1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.2.1
      have hw : wp.toNat + workerBytes * T ≤ 2 ^ 64 := hnw
      have := wp.isLt
      exact Next.inRange_sub hq hle (by omega)
  exact ⟨key, key.elim (names_held hm hn) fun hq ↦ (hm q).2 (.inl (.inr (.inr (.inl hq))))⟩

end

section
variable [Host] {rt : Runtime} {k : Nat} {c : Call} {tb cell : BitVec 64} {off T n Sd : Nat} {σs : RtState} {ms : MachineData} {r1 σ1 : RtState}
  {H1 M : BitVec 64 → Prop} {d1 m : MachineData} {t : Option GPowHdr} {p wp : BitVec 64} {sc : Scratches} {Sh : Shared} {s st1 : MachineState}
  {l1 : Nat → BitVec 64 × Nat} {e : PlanEnv} {ls : List (List RHint × Nat)} {hp : Nat → BitVec 64}

/-- **The real runtime and the shared memory after the site**, `IN_TASK` cleared. -/
theorem site_done (he : Entry c) (R : RealAt rt c tb off Sh r1 H1 d1.dmem) (A : AtLock k c tb cell off σs ms n T r1 H1 d1 p wp sc M t s) (hSd : Sd + drainFrame ≤ c.S)
    (X : SiteTo site k rt T p wp cell sc (siteF c) Sd sc.lines r1 (planJ s.data.dmem e ls hp)
      (fun _ d σ' l' ↦ PlanEnd s.data.dmem e ls hp T r1 sc.lines d σ' l') (e.Slots 0 e.tasks) s.data σ1 l1 st1)
    (hJ : ∀ q, planJ s.data.dmem e ls hp q → ¬ H1 q) (hslot : ∀ t < e.tasks, ∀ q, InRange (e.slot t) 56 q → e.Slots 0 e.tasks q)
    (hc : ∀ q, q ≠ tb + addrOf inTaskDtpoffLabel → m.dmem.get? q = st1.data.dmem.get? q) (hc0 : m.dmem.get? (tb + addrOf inTaskDtpoffLabel) = some 0) :
    ∃ H2 bs ph, JobDone rt c (readyVocab tb cell off σs ms) (LineOf sc.lines T) (e.Slots 0 e.tasks) (HintNames s.data.dmem ls hp) e.tasks e.slot
      (fun t ↦ numberTask (taskHints ls t)) r1 H1 d1 σ1 H2 bs ph m := by
  have hv := A.voc
  have hm := A.mem
  have hn := A.names
  have hT := A.T2
  have hS := A.st
  obtain ⟨l1', l2, l3⟩ := lock_ready hS R hv hm hn hT
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := X.step
  obtain ⟨i1, i2, i3⟩ := it_img R
  have itL : ∀ b ∈ r1.live, ¬ InRange b.1 b.2 (tb + addrOf inTaskDtpoffLabel) := stat_off_live R hv (.inr (.inr (.inr (.inl (ProverAsm.Runtime.inRange_self Nat.one_pos)))))
  have offstk : ∀ q, H1 q → ¬ OnStk c q := fun q hq hs ↦ (R.stk q hs).2.2.1 hq
  have H1it : H1 (tb + addrOf inTaskDtpoffLabel) := (hm _).2 (.inl (obj_held hv R.img.loader.scratch inTask_obj (ProverAsm.Runtime.inRange_self Nat.one_pos)))
  have lineM : ∀ {q}, InLines sc.lines T q → M q ∧ ¬ Still tb d1.dmem q := fun {q} ⟨i, hi, hq⟩ ↦
    hn.2.2.2.2 q (.inr (.inl ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hq⟩))
  have rm : ∀ {q}, RtMem r1 T sc.lines s.data.dmem q → RtMem r1 T sc.lines d1.dmem q := fun hq ↦
    hq.imp_right fun hq ↦ hq.imp_left fun hx ↦ isNone_of_kept hS.kept hx
  have src : ∀ {q}, RtMem r1 T sc.lines d1.dmem q → Source r1 d1 (LineOf sc.lines T) q := fun hq ↦
    hq.imp_right fun hq ↦ hq.imp_right fun ⟨i, hi, hx⟩ ↦ ⟨_, ⟨i, hi, line_ne hx, rfl⟩, hx⟩
  have ofLine : ∀ {b q}, LineOf sc.lines T b → InRange b.1 b.2 q → InLines sc.lines T q := fun ⟨i, hi, _, he⟩ hq ↦ ⟨i, hi, he ▸ hq⟩
  have it_ns : ¬ Source r1 d1 (LineOf sc.lines T) (tb + addrOf inTaskDtpoffLabel) := fun hx ↦ by
    rcases hx with hx | hx | ⟨b, ⟨i, hi, _, he⟩, hx⟩
    · exact i2 hx
    · exact isNone_absurd i1 hx
    · subst he
      exact itL _ (line_live hn hi hx) hx
  have own1 : ¬ σ1.own (tb + addrOf inTaskDtpoffLabel) := fun hx ↦ it_ns (src (rm (g5 _ hx)))
  have hkm : Kept st1.data.dmem m.dmem := fun q hq ↦ by
    by_cases e : q = tb + addrOf inTaskDtpoffLabel
    · rw [e, hc0]
      rfl
    · rw [hc q e]
      exact hq
  have hrt2 : RtAt rt σ1 m.dmem := by
    refine ProverX64V3Clmul.Runtime.RtAt.of_same (W := (· = tb + addrOf inTaskDtpoffLabel)) g1 hkm hc (fun q hq ↦ by subst hq; exact own1) fun l hl i hi hq ↦ ?_
    exact i3 l hl i hi (by rw [hq]; exact ProverAsm.Runtime.inRange_self Nat.one_pos)
  -- what the job writes of the program's bytes
  let W : BitVec 64 → Prop := fun q ↦ OnStk c q ∨ q = tb + addrOf inTaskDtpoffLabel ∨ InRange p poolBytes q ∨ LateFree r1 wp T sc.tbs q ∨ e.Slots 0 e.tasks q
  have siteoff : ∀ q, ¬ OnStk c q → ¬ InRange p poolBytes q → ¬ LateFree r1 wp T sc.tbs q → ¬ RtMem r1 T sc.lines s.data.dmem q → ¬ e.Slots 0 e.tasks q →
      st1.data.dmem.get? q = s.data.dmem.get? q := fun q h1 h2 h3 h4 h5 ↦ by
    obtain ⟨o1, o2⟩ := offstk_site he hSd h1
    exact X.off q h2 h3 o1 h4 h5 o2
  have mv : RtMove W (LineOf sc.lines T) r1 d1 σ1 m := by
    refine ⟨fun q hq hs ↦ hkm q (X.kept q (fun hx ↦ hq (src (rm hx))) (hS.kept q hs)), fun q hq ↦ ?_, fun q hq ↦ src (rm (g5 q hq)),
      fun b hb hl q hq ↦ src (rm (g6 b hb hl q hq)), fun b hb hl ↦ g4 b hb fun i hi e ↦ ?_, ?_⟩
    · have n1 : ¬ OnStk c q := fun hx ↦ hq (.inr (.inl hx))
      have n2 : q ≠ tb + addrOf inTaskDtpoffLabel := fun hx ↦ hq (.inr (.inr (.inl hx)))
      exact (hc q n2).trans ((siteoff q n1 (fun hx ↦ hq (.inr (.inr (.inr (.inl hx))))) (fun hx ↦ hq (.inr (.inr (.inr (.inr (.inl hx)))))) (fun hx ↦ hq (.inl (src (rm hx))))
        fun hx ↦ hq (.inr (.inr (.inr (.inr (.inr hx)))))).trans (hS.same q n1 n2))
    · refine hl ⟨i, hi, Nat.pos_of_ne_zero fun h0 ↦ ?_, e⟩
      have := (R.rt.2.1.2.2 b hb).2.2.2.2.1
      rw [e] at this
      simp [lineBlock, h0] at this
    · refine (HoleKept.of_sameOutside (R := fun q ↦ OnStk c q ∨ q = tb + addrOf inTaskDtpoffLabel) (fun q hq ↦ hS.same q (fun hx ↦ hq (.inl hx)) fun hx ↦ hq (.inr hx))
        fun q hq ↦ hq.elim (fun hq ↦ (R.stk q hq).1) fun hq ↦ hq ▸ i1).trans (X.hole.trans ?_)
      refine HoleKept.of_sameOutside (R := (· = tb + addrOf inTaskDtpoffLabel)) hc fun q hq ↦ ?_
      subst hq
      exact X.kept _ (fun hx ↦ it_ns (src (rm hx))) (hS.kept _ i1)
  -- the pool after the site
  have hlineP : ∀ i < T, ∀ q, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q → ¬ PoolMem p wp T s.data.dmem q := fun i hi q hq ↦ (l3.lines i hi q hq).1
  have plive := l1'.1.2.2.2.2.2.2.1 hT
  have hthr : ∀ i, 0 < i → i < T → ∀ j < T, (r1.thr i, threadBytes) ≠ lineBlock (sc.lines j) := fun i h0 hi j hj e ↦ by
    have hx : InRange (r1.thr i) threadBytes (r1.thr i) := ProverAsm.Runtime.inRange_self (by decide)
    have hy : InRange (lineBlock (sc.lines j)).1 (lineBlock (sc.lines j)).2 (r1.thr i) := by rw [← e]; exact hx
    exact (l3.lines j hj _ hy).2 i h0 hi hx
  have D : DispatchRt rt r1 σ1 p wp cell T sc [] l1 s.data st1.data := by
    refine ⟨g1, fun b hb hn _ ↦ g4 b hb fun i hi e ↦ hn (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, e.symm⟩),
      PoolReady.carry (sc := sc) (lines' := l1) l1' g7 g1.2.1 g1.2.2 g2 (fun b hb ⟨q, hq, hm⟩ ↦ g4 b hb fun i hi e ↦ hlineP i hi q (e ▸ hq) hm)
        (fun i h0 hi ↦ g4 _ (plive.2.2.2 i h0 hi).1 (hthr i h0 hi))
        (fun _ ↦ ⟨X.idle.lock, X.idle.panicLock, X.idle.payload, X.idle.workers, X.idle.len, X.idle.closed⟩)
        (fun q hq ↦ hq.elim (fun hq ↦ X.statics q (.inl hq)) fun hq ↦ hq.elim (fun hq ↦ X.statics q (.inr hq)) fun hq ↦ X.arr0 q hq.2) (fun _ ↦ X.woken) X.ids,
      fun q hq ↦ PoolMem.back (fun _ ↦ X.woken) (fun _ ↦ X.arr0) hq, fun i hi q hq ↦ .inl (g3 i hi q hq), fun b hb hn q hq ↦ .inl (g6 b hb hn q hq), fun q hq ↦ ?_, g7⟩
    refine (g5 q hq).imp_right fun hx ↦ hx.imp_right fun ⟨i, hi, hx⟩ ↦ ⟨_, ?_, hx⟩
    exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  have places1 : PoolPlaces σ1 T p wp cell { sc with lines := l1 } st1.data.dmem :=
    l3.of_dispatchRt hT (hS.rtAt R).2.1 l1' D fun q ⟨b, hb, _⟩ ↦ absurd hb List.not_mem_nil
  have pm1 : ∀ q, PoolMem p wp T st1.data.dmem q → q ≠ tb + addrOf inTaskDtpoffLabel := fun q hq e ↦ by
    rcases D.2.2.2.1 q hq with hq | ⟨i, h0, hi, hq⟩
    · exact (l1'.1.2.1 hT).itApart (by rw [hn.1]; exact e ▸ hq)
    · exact itL _ (plive.2.2.2 i h0 hi).1 (e ▸ hq)
  have hPM : ∀ q, PoolMem p wp T m.dmem q ↔ PoolMem p wp T st1.data.dmem q :=
    ProverX64V3Clmul.Runtime.poolMem_congr fun q hq ↦ hc q (pm1 q ⟨hT, .inr (.inl hq)⟩)
  have obne : ∀ {o : Obj}, o ∈ setupObjs → o ≠ .cell (inTaskDtpoffLabel, 1) → ∀ q, InRange (o.at tb).1 (o.at tb).2 q → q ≠ tb + addrOf inTaskDtpoffLabel := fun ho hne q hq ↦
    it_obj_ne R.img.link R.img.sub ho hne hq
  have ready2 : PoolReady σ1 T p wp cell { sc with lines := l1 } m.dmem := by
    refine ProverAsm.Runtime.PoolReady.of_agree D.2.2.1 ⟨rfl, rfl⟩ hrt2.2.1 (fun q _ hq ↦ hkm q hq) (fun q hq _ ↦ hc q ?_) (fun _ ↦ id) (fun _ ↦ id)
      (fun _ ↦ .inl) fun q ⟨i, h0, hi, hq⟩ ↦ hc q fun e ↦ (D.2.2.1.2.2.2.1 hT).1 (by rw [hn.1, ← e]; exact .inr ⟨i, h0, hi, hq⟩)
    rcases hq with (hq | hq | hq | hq | hq) | ⟨i, hi, hq⟩
    · exact pm1 q hq
    · exact obne topology_obj nofun q (Nat.lt_of_lt_of_le hq (show topoBytes ≤ 24 by decide))
    · exact obne pool_obj nofun q (Nat.lt_of_lt_of_le hq (show poolStaticBytes ≤ 16 by decide))
    · exact obne worker_obj (by decide +kernel) q (show InRange (tb + addrOf workerIdDtpoffLabel) 8 q from hv.cellEq ▸ hq)
    · exact obne panic_obj nofun q hq
    · have hq : InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q := hq
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · rw [hn.1, hn.2.1, scratchCell_obj R.img.loader.scratch] at hq
        exact obne scratch_obj (by decide +kernel) q hq
      · exact fun e ↦ l3.cells i h0 hi q hq (.inr (.inr (.inl (by rw [hn.1]; exact e))))
  -- what the job writes is off what the state reads
  have pool_still : ∀ {q}, PoolHeld r1 T p wp sc d1.dmem q → ¬ (Still tb d1.dmem q ∨ TableMem t q) := fun {q} hq hx ↦ by
    have hy := hn.2.2.2.2 q hq
    exact hx.elim hy.2 (hv.apart q (.inl hy.1))
  have objX : ∀ {o : Obj}, o ∈ setupObjs → (∀ l ∈ readyStatics, o ≠ .static l) → o ≠ .cell (workerIdDtpoffLabel, 8) → o ≠ .cell (spawnHooksDtpoffLabel, 16) →
      ∀ {q}, InRange (o.at tb).1 (o.at tb).2 q → ¬ (DispStill tb cell d1.dmem q ∨ TableMem t q) := fun {o} ho h1 h2 h3 {q} hq hx ↦ by
    have hi := setupObj_in R.img.sub ho
    rcases hx with (⟨l, hl, hx⟩ | ⟨b, hb, hx⟩ | hx | hx) | hx
    · exact obj_disjoint R.img.link hi (b := .static l) (proveImage_statics.statics l hl) (h1 l hl) hq hx
    · exact ((R.img.image _ (Obj.region hi)).2 q hq).2 b (table_live hv b hb) hx
    · exact obj_disjoint R.img.link hi (setupObj_in R.img.sub worker_obj) h2 hq (show InRange (tb + addrOf workerIdDtpoffLabel) 8 q from hv.cellEq ▸ hx)
    · exact obj_disjoint R.img.link hi (b := .cell (spawnHooksDtpoffLabel, 16)) proveImage_statics.hooks h3 hq hx
    · exact image_table R.img hv ho hq hx
  have still_ds : ∀ {q}, DispStill tb cell d1.dmem q ∨ TableMem t q → (Still tb d1.dmem q ∨ TableMem t q) ∨ InRange cell 8 q := fun hq ↦ by
    rcases hq with (hq | hq | hq | hq) | hq
    · exact .inl (.inl (.inr (.inl hq)))
    · exact .inl (.inl (.inl hq))
    · exact .inr hq
    · exact .inl (.inl (.inr (.inr hq)))
    · exact .inl (.inr hq)
  have stillH : ∀ q, DispStill tb cell d1.dmem q ∨ TableMem t q → H1 q := fun q hq ↦ (hm q).2 (by
    rcases hq with (⟨l, hl, hq⟩ | hq | hq | hq) | hq
    · exact .inl (.inr (.inl ⟨l, hl, hq⟩))
    · exact .inl (.inl (hv.ready.tablesMem q hq))
    · exact .inl (.inl (hv.ready.thread q (.inr (.inl hq))))
    · exact .inl (.inl (hv.ready.thread q (.inr (.inr (.inr hq)))))
    · exact .inr hq)
  have hW : ∀ q, DispStill tb cell d1.dmem q ∨ TableMem t q → ¬ W q := fun q hq hw ↦ by
    have pool : PoolHeld r1 T p wp sc d1.dmem q → InRange cell 8 q := fun hx ↦ (still_ds hq).resolve_left (pool_still hx)
    rcases hw with hw | hw | hw | hw | hw
    · exact offstk q (stillH q hq) hw
    · subst hw
      exact objX inTask_obj (fun _ _ ↦ nofun) (by decide +kernel) (by decide +kernel) (ProverAsm.Runtime.inRange_self Nat.one_pos) hq
    · have hx := pool (.inl ⟨hT, .inl hw⟩)
      exact ((hn.2.2.1.1.2.1 hT).statics q ⟨hT, .inl hw⟩).1 (.inr (.inr hx))
    · rcases (lateFree_held hm hn hT hw).1 with hy | ⟨l, hl, hy⟩
      · have hx := pool hy
        rcases hw with hw | ⟨i, h0, hi, hw⟩
        · exact (hn.2.2.1.2.2.1 hT q hw).2.2.1 (.inr (.inr hx))
        · rcases lateFree_held hm hn hT (.inr ⟨i, h0, hi, hw⟩) with ⟨-, -⟩
          have hw' : PoolMem p wp T d1.dmem q := by
            refine ⟨hT, .inr (.inl ?_)⟩
            have hle : workerBytes * (i + 1) ≤ workerBytes * T := Nat.mul_le_mul_left _ hi
            rw [Nat.mul_succ] at hle
            have hnw : wp.toNat + workerBytes * T ≤ 2 ^ 64 := (hn.2.2.1.1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.2.1
            have := wp.isLt
            exact Next.inRange_sub hw hle (by omega)
          exact ((hn.2.2.1.1.2.1 hT).statics q hw').1 (.inr (.inr hx))
      · refine objX (start_obj l hl) (fun l' hl' e ↦ ?_) nofun nofun hy hq
        have hd : ∀ a ∈ startStatics, a ∉ readyStatics := by decide +kernel
        exact hd l hl (by injection e with e; rw [e]; exact hl')
    · exact hJ q (.inr hw) (stillH q hq)
  obtain ⟨t', hv2, ht2⟩ := hv.dispatched hn hT (fun q ↦ stat_off_live R hv) mv hrt2 g7 hW ready2 (places1.of_mem ⟨rfl, rfl⟩ fun q ↦ (hPM q).1)
    (fun q hq ↦ (D.2.2.2.1 q ((hPM q).1 hq)).imp_left (l2 q).1) (fun q ⟨i, hi, hq⟩ ↦ rm (g3 i hi q hq)) (wordAt_zero_byte hc0)
  -- the shared memory after the job
  have statL : ∀ {q}, StatByte tb q ∨ TableMem t q → ¬ InLines sc.lines T q := fun {q} hq hx ↦ by
    rcases hq with hq | hq
    · obtain ⟨i, hi, hx⟩ := hx
      exact stat_off_live R hv (.inl hq) _ (line_live hn hi hx) hx
    · exact hv.apart q (.inl (lineM hx).1) hq
  have H2iff : ∀ q, vocabMem tb (LinesMoved M sc.lines l1 T) t' q ↔ (H1 q ∧ ¬ InLines sc.lines T q) ∨ InLines l1 T q := fun q ↦ by
    constructor
    · rintro (((⟨h1, h2⟩ | h1) | h1) | h1)
      · exact .inl ⟨(hm q).2 (.inl (.inl h1)), h2⟩
      · exact .inr h1
      · exact .inl ⟨(hm q).2 (.inl (.inr h1)), statL (.inl h1)⟩
      · exact .inl ⟨(hm q).2 (.inr ((ht2 q).1 h1)), statL (.inr ((ht2 q).1 h1))⟩
    · rintro (⟨h1, h2⟩ | h1)
      · rcases (hm q).1 h1 with (h1 | h1) | h1
        · exact .inl (.inl (.inl ⟨h1, h2⟩))
        · exact .inl (.inr h1)
        · exact .inr ((ht2 q).2 h1)
      · exact .inl (.inl (.inr h1))
  have h1off : ∀ q, H1 q → (d1.dmem.get? q).isSome ∧ ¬ r1.own q := fun q hq ↦ by
    rcases (hm q).1 hq with hq | hq
    · exact ⟨(hv.off q hq).1, (hv.off q hq).2.1⟩
    · exact ⟨(hv.tableOff q hq).1, (hv.tableOff q hq).2.1⟩
  have h1ns : ∀ q, H1 q → ¬ InLines sc.lines T q → ¬ Source r1 d1 (LineOf sc.lines T) q := fun q hq hn hx ↦ by
    rcases hx with hx | hx | ⟨b, hb, hx⟩
    · exact (h1off q hq).2 hx
    · exact isNone_absurd (h1off q hq).1 hx
    · exact hn (ofLine hb hx)
  obtain ⟨m0, dd, ⟨hs', bs, hperm, NB, hpt⟩, -, -, hJd, -, hso⟩ := X.ends
  have pos1 : ∀ b ∈ σ1.live, 0 < b.2 := fun b hb ↦ (hrt2.2.1.2.2 b hb).2.2.2.2.1
  have tokL : ∀ {b w}, w < T → b ∈ lineTok (sc.lines w) → ∀ q, InRange b.1 b.2 q → InLines sc.lines T q := fun {b w} hw hb q hq ↦ by
    unfold lineTok at hb
    split at hb
    · rw [List.mem_singleton.1 hb] at hq
      exact ⟨w, hw, hq⟩
    · exact absurd hb List.not_mem_nil
  have it1 : ∀ b ∈ σ1.live, ¬ InRange b.1 b.2 (tb + addrOf inTaskDtpoffLabel) := fun b hb hin ↦ by
    by_cases hl : b ∈ r1.live
    · exact itL b hl hin
    · exact it_ns (src (rm (g6 b hb hl _ hin)))
  have bsnew : ∀ b ∈ bs, ∀ q, InRange b.1 b.2 q → ¬ (H1 q ∧ ¬ InLines sc.lines T q) := fun b hb q hq ⟨h1, h2⟩ ↦ by
    obtain ⟨k1, -, k3⟩ := NB.live b hb
    by_cases hl : b ∈ r1.live
    · rcases k3 with k3 | ⟨w, hw, k3⟩
      · exact k3 hl
      · exact h2 (tokL hw k3 q hq)
    · exact h1ns q h1 h2 (mv.new b k1 hl q hq)
  -- the names
  have namesH : PoolNames r1 tb cell off H1 d1.dmem T p wp sc := hn.mono fun q hq ↦ (hm q).2 (.inl (.inl hq))
  have warm : ∀ {q}, PoolMem p wp T d1.dmem q ∨ LateMem r1 T sc.tbs q ∨ InRegions (sc.regions T) q → (readyVocab tb cell off σs ms).writes r1 d1.dmem H1 q := fun hq ↦
    .inl (.inr (.inr ⟨T, p, wp, sc, hT, namesH, hq⟩))
  have freesV : ∀ b, LineOf sc.lines T b → (readyVocab tb cell off σs ms).frees r1 d1.dmem H1 b := fun _ ⟨i, hi, _, e⟩ ↦
    .inr ⟨T, p, wp, sc, hT, namesH, e ▸ List.mem_map_of_mem (List.mem_range.2 hi)⟩
  have wrs : ∀ q, ¬ Source r1 d1 (LineOf sc.lines T) q → ¬ OnStk c q → ¬ e.Slots 0 e.tasks q → ¬ (readyVocab tb cell off σs ms).writes r1 d1.dmem H1 q →
      m.dmem.get? q = d1.dmem.get? q := fun q h1 h2 h3 h4 ↦ by
    by_cases eq : q = tb + addrOf inTaskDtpoffLabel
    · rw [eq, hc0, zero_byte hv.ready.inTask]
    refine mv.same q fun hx ↦ hx.elim h1 fun hx ↦ ?_
    rcases hx with hx | hx | hx | hx | hx
    · exact h2 hx
    · exact eq hx
    · exact h4 (warm (.inl ⟨hT, .inl hx⟩))
    · rcases hx with hx | ⟨i, h0, hi, hw⟩
      · exact h4 (warm (.inr (.inl hx)))
      · refine h4 (warm (.inl ⟨hT, .inr (.inl ?_)⟩))
        have hle : workerBytes * (i + 1) ≤ workerBytes * T := Nat.mul_le_mul_left _ hi
        rw [Nat.mul_succ] at hle
        have hnw : wp.toNat + workerBytes * T ≤ 2 ^ 64 := (hn.2.2.1.1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.2.1
        have := wp.isLt
        exact Next.inRange_sub hw hle (by omega)
    · exact h3 hx
  have next : ∀ q, (readyVocab tb cell off σs ms).writes σ1 m.dmem (vocabMem tb (LinesMoved M sc.lines l1 T) t') q →
      (readyVocab tb cell off σs ms).writes r1 d1.dmem H1 q ∨ Source r1 d1 (LineOf sc.lines T) q := fun q hq ↦ by
    rcases names_warm ready2 hn.2.1 hT hq with hq | hq | hq | ⟨i, hi, hq | hq⟩ | ⟨hq, hx⟩
    · rcases D.2.2.2.1 q ((hPM q).1 hq) with hq | ⟨i, h0, hi, hq⟩
      · exact .inl (warm (.inl ((l2 q).1 hq)))
      · exact .inl (warm (.inr (.inl (lateMem_iff.2 (.inl (.inl ⟨i, h0, hi, .inl hq⟩))))))
    · refine .inl (warm (.inr (.inl (lateMem_iff.2 (.inl ?_)))))
      unfold LateOwn at hq ⊢
      rwa [g7.2] at hq
    · exact .inl (warm (.inr (.inl (lateMem_iff.2 (.inr hq)))))
    · exact .inl (warm (.inr (.inr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩)))
    · exact .inr (src (rm (g3 i hi q hq)))
    · refine .inl (.inr ⟨WordAt.of_agree hq fun j hj ↦ ?_, hx⟩)
      rw [ProverAsm.Runtime.add_ofNat_add]
      have ht : TableMem t (addrOf ProverX64V3Clmul.Hints.tableLabel + BitVec.ofNat 64 (656 + j)) := .inl (inRange_add (by show 656 + j < 664; omega))
      exact (mv.same _ fun hx ↦ hx.elim (h1ns _ (stillH _ (.inr ht)) (statL (.inr ht))) (hW _ (.inr ht))).symm
  have nextF : ∀ b, (readyVocab tb cell off σs ms).frees σ1 m.dmem (vocabMem tb (LinesMoved M sc.lines l1 T) t') b →
      (readyVocab tb cell off σs ms).frees r1 d1.dmem H1 b ∨ ∀ i < b.2, Source r1 d1 (LineOf sc.lines T) (b.1 + BitVec.ofNat 64 i) := fun b hb ↦ by
    obtain ⟨i, hi, rfl⟩ := frees_warm ready2 hn.2.1 hT hb
    exact .inr fun j hj ↦ src (rm (g3 i hi _ (inRange_add hj)))
  refine ⟨vocabMem tb (LinesMoved M sc.lines l1 T) t', bs, hs', ⟨fun b hb ↦ ?_, ⟨W, mv⟩, hrt2, vocab_iff.2 ⟨_, t', hv2, fun _ ↦ Iff.rfl⟩, freesV, wrs, next, nextF, fun q hq hf ↦ ?_, fun q hq ↦ ?_, fun b hb ↦ ?_,
    NB.nodup, fun b hb ↦ ?_, hperm, fun t ht ↦ ?_, fun q h1 h2 h3 h4 h5 ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, .of_ready (fun _ ↦ hn.2.2.1) (fun _ ↦ ready2) hn.2.2.1.1.1⟩⟩
  · obtain ⟨i, hi, h0, rfl⟩ := hb
    have hx : InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 (lineBlock (sc.lines i)).1 :=
      ProverAsm.Runtime.inRange_self (Nat.mul_pos (by decide) h0)
    exact ⟨line_live hn hi hx, _, (hm _).2 (.inl (.inl (lineM ⟨i, hi, hx⟩).1)), hx⟩
  · exact (H2iff q).2 (.inl ⟨hq, fun ⟨i, hi, hx⟩ ↦ hf _ ⟨i, hi, line_ne hx, rfl⟩ hx⟩)
  · rcases (H2iff q).1 hq with hq | ⟨i, hi, hq⟩
    · exact .inl hq.1
    · exact .inr (src (rm (g3 i hi q hq)))
  · by_cases hn' : b ∉ r1.live ∨ ∃ i < T, b = lineBlock (sc.lines i)
    · rcases NB.only b hb hn' with hx | ⟨i, hi, hx⟩
      · exact .inr (.inl hx)
      · exact .inr (.inr ⟨b.1, (H2iff _).2 (.inr ⟨i, hi, hx ▸ ProverAsm.Runtime.inRange_self (pos1 b hb)⟩), ProverAsm.Runtime.inRange_self (pos1 b hb)⟩)
    · have hl : b ∈ r1.live := Classical.byContradiction fun hx ↦ hn' (.inl hx)
      by_cases hM : Meets H1 b
      · obtain ⟨q, h1, hq⟩ := hM
        refine .inr (.inr ⟨q, (H2iff q).2 (.inl ⟨h1, fun ⟨i, hi, hx⟩ ↦ hn' (.inr ⟨i, hi, ?_⟩)⟩), hq⟩)
        exact liveApart_eq R.rt.2.1 hl (line_live hn hi hx) hq hx
      · exact .inl ⟨hl, hM⟩
  · obtain ⟨k1, k2, k3⟩ := NB.live b hb
    refine ⟨k1, fun ⟨q, hq, hin⟩ ↦ ?_, k3.imp_right fun ⟨w, hw, k3⟩ ↦ ?_⟩
    · rcases (H2iff q).1 hq with hq | ⟨i, hi, hq⟩
      · exact bsnew b hb q hin hq
      · have h0 := line_ne hq
        have e := liveApart_eq g1.2.1 k1 ((g2 i hi).2.1 h0) hin hq
        exact k2 i hi (by unfold lineTok; rw [ite_eq_left h0, e]; exact List.mem_singleton_self _)
    · have hx := ProverAsm.Runtime.inRange_self (a := b.1) (pos1 b k1)
      exact ⟨b.1, (hm _).2 (.inl (.inl (lineM (tokL hw k3 _ hx)).1)), hx⟩
  · have hbs : ∀ b ∈ (hs' t).blocks, b ∈ bs := fun b hb ↦ hperm.symm.subset (List.mem_flatMap.2 ⟨t, by simpa [List.mem_range'] using ht, hb⟩)
    have hJm : ∀ q, planJ s.data.dmem e ls hp q → m.dmem.get? q = dd.get? q := fun q hq ↦
      (hc q fun e ↦ hJ q hq (e ▸ H1it)).trans (hJd q hq)
    refine Closure.PartIn.agree (hpt t ht) (fun b hb ↦ (hrt2.2.1.2.2 b (NB.live b (hbs b hb)).1).2.1) (fun q hq ↦ hJm q (.inr (hslot t ht q hq)))
      (fun q hq ↦ hJm q (.inl (.inr (.inl hq.reads)))) fun q ⟨b, hb, hq⟩ ↦ ?_
    obtain ⟨k1, -, k3⟩ := NB.live b (hbs b hb)
    refine (hc q fun e ↦ it1 b k1 (e ▸ hq)).trans (hso q fun hx ↦ ?_)
    have hx1 : PoolHeld r1 T p wp sc d1.dmem q := .inl ⟨hT, .inl hx⟩
    exact bsnew b (hbs b hb) q hq ⟨names_held hm hn hx1, fun ⟨i, hi, hy⟩ ↦ (l3.lines i hi q hy).1 ⟨hT, .inl hx⟩⟩
  · have ns : ¬ RtMem r1 T sc.lines d1.dmem q := fun hx ↦ by
      rcases hx with hx | hx | hx
      · exact h2 hx
      · exact isNone_absurd h1 hx
      · exact h3 ((hm q).2 (.inl (.inl (lineM hx).1)))
    have ne : q ≠ tb + addrOf inTaskDtpoffLabel := fun e ↦ h3 (e ▸ H1it)
    have npool : ¬ InRange p poolBytes q := fun hx ↦ h3 (names_held hm hn (.inl ⟨hT, .inl hx⟩))
    have nlate : ¬ LateFree r1 wp T sc.tbs q := fun hx ↦ h3 (lateFree_held hm hn hT hx).2
    by_cases hs : OnStk c q
    · have h6 := h5 hs
      obtain ⟨n1, n2, n3⟩ := siteF_nums he
      obtain ⟨b1, -, -⟩ := base_nums he
      have hb := (onStk_iff he).1 hs
      obtain ⟨o, ho, rfl, e1⟩ := stk_frame he hs (by omega)
      refine (hc _ ne).trans ((X.off _ npool nlate (by omega) (fun hx ↦ ns (rm hx)) h4 fun ⟨w, hw, hx⟩ ↦ ?_).trans (hS.frame o (by omega) ho))
      have hb : w.1 + w.2 ≤ 40 := (show ∀ w ∈ site.frW, w.1 + w.2 ≤ 40 by decide) w hw
      have e2 : (siteF c + BitVec.ofNat 64 w.1).toNat = (siteF c).toNat + w.1 := toNat_add_ofNat _ _ (by omega)
      rw [Sym.inRange_iff (by rw [e2]; omega), e2] at hx
      omega
    · exact (hc q ne).trans ((siteoff q hs npool nlate (fun hx ↦ ns (rm hx)) h4).trans (hS.same q hs ne))
  · have hx := h1off q (stillH q (.inl (.inl ⟨(topologyLabel, 24), by decide +kernel, hq⟩)))
    refine (mv.stay hx.1 hx.2 fun b hb hin ↦ ?_).2.2.1 (hW q (.inl (.inl ⟨(topologyLabel, 24), by decide +kernel, hq⟩)))
    exact statL (.inl (.inl ⟨(topologyLabel, 24), by decide +kernel, hq⟩)) (ofLine hb hin)
  · have hx := h1off q (stillH q (.inl (.inl ⟨(poolLabel, 16), by decide +kernel, hq⟩)))
    refine (mv.stay hx.1 hx.2 fun b hb hin ↦ ?_).2.2.1 (hW q (.inl (.inl ⟨(poolLabel, 16), by decide +kernel, hq⟩)))
    exact statL (.inl (.inl ⟨(poolLabel, 16), by decide +kernel, hq⟩)) (ofLine hb hin)

end

end

#guard_axioms site_done

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
