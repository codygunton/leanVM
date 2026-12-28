module

public import ProverX64V3Clmul.Execute.SegRun.Top.PoolHome
public import ProverAsm.Contract.Prove.ReadyShared
public import ProverAsm.Contract.Prove.ColdFirst
public import ProverAsm.Contract.Prove.ImageHere

/-!
# The pool at the entry of `segments::run`, from the caller's ready state (x86-64)

`execute_once` holds the pool as the shared state `ReadySharedAt`: not set up, or between two dispatches. `pool_start` opens it where `segments::run`
starts, `TOPOLOGY` detected with `T` threads: either the pool is at home (`PoolHome`: with one thread, or set up), or there are two threads or more and
no pool (`ColdAt`), and the segments' dispatch sets it up. `IN_TASK` is clear.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64 (Scratches PoolReady)
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce (segRunRoRegions segRunFrame)
open ProverX64V3Clmul.Trace.Append (InLive)

public section

variable [Host] {I : Image} {c : Ctx} {P : PoolPlace} {σ σs : RtState} {l : Nat → BitVec 64 × Nat} {d : DataMem} {q cell tb : BitVec 64} {off : Nat}
  {H : BitVec 64 → Prop} {ms : MachineData}

omit [Host] in
/-- **`TOPOLOGY` holds one number of threads.** -/
theorem topology_unique [Kraken.Labels] {T T' : Nat} (h : TopologyAt T d) (h' : TopologyAt T' d) : T = T' := by
  obtain ⟨a, b, h1, h2, -, h3, -⟩ := h
  obtain ⟨a', b', h1', h2', -, h3', -⟩ := h'
  rw [h3, h3', ← h1.2, ← h2.2, h1'.2, h2'.2]

/-- **The pool at home, from the image, `PoolReady` and what the ready state holds.** -/
theorem PoolHome.of_image (K : ImageHere I (c.S + segRunFrame) σ (P.tbs 0) P.off (c.virt d))
    (ready : PoolReady σ c.threads P.p P.wp P.cell ⟨P.tbs, P.off, l⟩ d) (tlt : c.threads < 2 ^ 64)
    (pool : 2 ≤ c.threads → ∀ q, PoolMem P.p P.wp c.threads d q ∨ LateOwn σ c.threads P.tbs q →
      (d.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q)
    (scr : ∀ q, ProverAsm.Statement.Commit.X64.InRegions (Scratches.regions ⟨P.tbs, P.off, l⟩ c.threads) q → ¬ scratchRet c.m0 (c.S + segRunFrame) q)
    (places : 2 ≤ c.threads → PoolPlaces σ c.threads P.p P.wp P.cell ⟨P.tbs, P.off, l⟩ d) : PoolHome c P σ l d := by
  have ec : P.cell = P.tbs 0 + addrOf workerIdDtpoffLabel := ready.1.2.2.2.2.1
  have hT0 : 0 < c.threads := by
    obtain ⟨_, _, -, -, -, -, h1⟩ := ready.1.1
    exact h1
  -- an object of the image, or a read-only byte of it
  let Obj' (q : BitVec 64) : Prop := ∃ o ∈ setupObjs, o ≠ .cell (scratchDtpoffLabel, scratchCellBytes) ∧ InRange (o.at (P.tbs 0)).1 (o.at (P.tbs 0)).2 q
  have reg : ∀ {q}, Obj' q ∨ (∃ r ∈ I.fixed, InRange r.1 r.2 q) → ∃ r ∈ imageRegions I (P.tbs 0), InRange r.1 r.2 q := by
    rintro q (⟨o, ho, -, hq⟩ | ⟨r, hr, hq⟩)
    · exact ⟨_, Obj.region (setupObj_in K.sub ho), hq⟩
    · exact ⟨r, fixed_region hr, hq⟩
  have img : ∀ {q}, PoolProg (P.tbs 0) P.cell q → Obj' q ∨ (∃ r ∈ I.fixed, InRange r.1 r.2 q) →
      (d.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q ∧
        ¬ ProverAsm.Statement.Commit.X64.InRegions (Scratches.regions ⟨P.tbs, P.off, l⟩ c.threads) q := fun {q} hp hq ↦ by
    obtain ⟨r, hr, hin⟩ := reg hq
    obtain ⟨k1, k2, k3, k4, k5⟩ := K.byte hr hin
    refine ⟨k1, k2, k3, k4, ?_⟩
    rintro ⟨r', hr', hin'⟩
    obtain ⟨i, hi, hr'⟩ := List.mem_flatMap.1 hr'
    have hi := List.mem_range.1 hi
    rcases List.mem_cons.1 hr' with rfl | hr'
    · rcases Nat.eq_zero_or_pos i with rfl | h0
      · have hs : InRange (Obj.at (P.tbs 0) (.cell (scratchDtpoffLabel, scratchCellBytes))).1 scratchCellBytes q := by
          rw [← scratchCell_obj K.loader.scratch]
          exact hin'
        rcases hq with ⟨o, ho, hne, hq⟩ | ⟨r, hr, hq⟩
        · exact obj_disjoint K.link (setupObj_in K.sub ho) (setupObj_in K.sub scratch_obj) hne hq hs
        · exact obj_fixed K.link (setupObj_in K.sub scratch_obj) hr hq hs
      · exact (places (by omega)).cells i h0 hi q hin' hp
    · rw [List.mem_singleton.1 hr'] at hin'
      exact k5 _ ((ready.1.2.2.2.1 i hi).2.1 (Pool.FinishCall.linePos hin')) hin'
  have stat : ∀ {q}, Statics q ∨ InRange P.cell 8 q → Obj' q := fun hq ↦ by
    rcases hq with hq | hq
    · obtain ⟨o, h1, h2, -, h3⟩ := ImageHere.static (tb := P.tbs 0) hq
      exact ⟨o, h1, h2, h3⟩
    · rw [ec] at hq
      obtain ⟨o, h1, h2, -, h3⟩ := ImageHere.worker hq
      exact ⟨o, h1, h2, h3⟩
  have start : ∀ {q}, StartStatic q → Obj' q := fun hq ↦ by
    obtain ⟨o, h1, h2, -, h3⟩ := ImageHere.start (tb := P.tbs 0) hq
    exact ⟨o, h1, h2, h3⟩
  have image : ∀ {q}, ImageWord (Top.site c P σ l d) q → Obj' q ∨ ∃ r ∈ I.fixed, InRange r.1 r.2 q := fun hq ↦ by
    rcases hq with hq | hq | ⟨-, hq | hq⟩
    · exact .inl (stat (.inl hq))
    · exact .inl ⟨_, inTask_obj, by decide +kernel, hq⟩
    · exact .inr (K.threadRo hq)
    · exact .inl (start hq)
  have pstat : ∀ {q}, Statics q ∨ InRange P.cell 8 q → PoolProg (P.tbs 0) P.cell q := fun hq ↦ by
    rcases hq with (hq | hq | hq) | hq
    · exact .inl (.inl hq)
    · exact .inl (.inr (.inl hq))
    · exact .inr (.inl hq)
    · exact .inl (.inr (.inr hq))
  have pimage : ∀ {q}, ImageWord (Top.site c P σ l d) q → PoolProg (P.tbs 0) P.cell q := fun hq ↦ by
    rcases hq with hq | hq | ⟨-, hq | hq⟩
    · exact pstat (.inl hq)
    · exact .inr (.inr (.inl (BarFix.one hq)))
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr hq)))
  have late : ∀ {q}, 2 ≤ c.threads → LateMem σ c.threads P.tbs q → LateOwn σ c.threads P.tbs q ∨ StartStatic q := fun _ hq ↦
    lateMem_iff.1 hq
  have pb : ∀ {q}, PoolBytes σ c.threads P.p P.wp P.cell P.tbs d q → (Statics q ∨ InRange P.cell 8 q) ∨ 2 ≤ c.threads ∧ (PoolMem P.p P.wp c.threads d q ∨ LateMem σ c.threads P.tbs q) := by
    rintro q ((hq | hq | hq | hq | hq) | ⟨i, hi, ⟨hT, h0, ho, hq⟩ | hq⟩ | ⟨hT, hq⟩)
    · exact .inr ⟨hq.1, .inl hq⟩
    · exact .inl (.inl (.inl hq))
    · exact .inl (.inl (.inr (.inl hq)))
    · exact .inl (.inr hq)
    · exact .inl (.inl (.inr (.inr hq)))
    · have e := ((ready.1.2.2.2.2.2.2.1 hT).2.2.2 i h0 hi).2.2 ho
      exact .inr ⟨hT, .inr (.inl (.inl ⟨i, h0, hi, .inl (e ▸ hq)⟩))⟩
    · rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact .inl (.inr (ec ▸ hq))
      · exact .inr ⟨by omega, .inr (.inr ⟨i, h0, hi, hq⟩)⟩
    · exact .inr ⟨hT, .inr (.inl hq)⟩
  have pm : ∀ {q}, 2 ≤ c.threads → PoolMem P.p P.wp c.threads d q ∨ LateMem σ c.threads P.tbs q →
      (d.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q := fun hT hq ↦ by
    rcases hq with hq | hq
    · exact pool hT _ (.inl hq)
    · rcases late hT hq with hq | hq
      · exact pool hT _ (.inr hq)
      · obtain ⟨k1, k2, k3, k4, -⟩ := img (.inr (.inr (.inr (.inr hq)))) (.inl (start hq))
        exact ⟨k1, k2, k3, k4⟩
  -- a scratch has no byte of the pool or of what its threads write
  have scrOff : 2 ≤ c.threads → ∀ {q}, ProverAsm.Statement.Commit.X64.InRegions (Scratches.regions ⟨P.tbs, P.off, l⟩ c.threads) q →
      ¬ PoolMem P.p P.wp c.threads d q ∧ ¬ LateMem σ c.threads P.tbs q := fun hT q hr ↦ by
    obtain ⟨hpl, hwl, htl, hrl⟩ := ready.1.2.2.2.2.2.2.1 hT
    have tls := ready.1.2.2.2.1
    have inl : ∀ {q}, PoolMem P.p P.wp c.threads d q ∨ (∃ j, 0 < j ∧ j < c.threads ∧ InRange (σ.thr j) threadBytes q) → InLive σ q := by
      rintro q (⟨-, hq | hq | ⟨j, hj, ho, hq⟩⟩ | ⟨j, j0, hj, hq⟩)
      · exact ⟨_, hpl, hq⟩
      · exact ⟨_, hwl, hq⟩
      · exact ⟨_, (htl j hj ho).1, BarFix.sub hq (show threadParker + 4 ≤ threadBytes by decide) (show threadBytes ≤ 2 ^ 32 by decide)⟩
      · exact ⟨_, (hrl j j0 hj).1, hq⟩
    obtain ⟨r, hr', hin⟩ := hr
    obtain ⟨i, hi, hr'⟩ := List.mem_flatMap.1 hr'
    have hi := List.mem_range.1 hi
    rcases List.mem_cons.1 hr' with rfl | hr'
    · have nl : ¬ InLive σ q := fun ⟨b, hb, hq⟩ ↦ (tls i hi).2.2.2.2.2.2 q (.inl hin) b hb hq
      refine ⟨fun hq ↦ nl (inl (.inl hq)), fun hq ↦ ?_⟩
      rcases late hT hq with (⟨j, j0, hj, hq | ⟨s, hs, hq⟩⟩ | ⟨j, j0, hj, hq⟩) | hq
      · exact nl (inl (.inr ⟨j, j0, hj, hq⟩))
      · exact ((tls j hj).2.2.2.2.2.1 q (.inr ⟨j0, s, hs, hq⟩)).2.2 i hi hin
      · exact ((tls j hj).2.2.2.2.2.1 q (.inl hq)).2.2 i hi hin
      · exact (img (.inr (.inr (.inr (.inr hq)))) (.inl (start hq))).2.2.2.2 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hin⟩
    · rw [List.mem_singleton.1 hr'] at hin
      have hl := (tls i hi).2.1 (Pool.FinishCall.linePos hin)
      obtain ⟨h1, h2⟩ := (places hT).lines i hi q hin
      refine ⟨h1, fun hq ↦ ?_⟩
      rcases late hT hq with (⟨j, j0, hj, hq | ⟨s, hs, hq⟩⟩ | ⟨j, j0, hj, hq⟩) | hq
      · exact h2 j j0 hj hq
      · exact (tls j hj).2.2.2.2.2.2 q (.inr (.inr ⟨j0, s, hs, hq⟩)) _ hl hin
      · exact (tls j hj).2.2.2.2.2.2 q (.inr (.inl hq)) _ hl hin
      · exact (img (.inr (.inr (.inr (.inr hq)))) (.inl (start hq))).2.2.2.2 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
          List.mem_cons_of_mem _ List.mem_cons_self⟩, hin⟩
  exact
    { ready := ready
      start := fun hT ↦ ⟨fun q hq ↦ hq.elim (fun hq ↦ (pm hT (.inr (.inl hq))).1) fun hq ↦ (img (.inr (.inr (.inr (.inl hq)))) (.inr (K.threadRo hq))).1, (places hT).start, K.threadImage⟩
      tlt := tlt
      nw := K.noWrap
      bytes := fun q hq ↦ by
        rcases hq with hq | hq
        · rcases pb hq with hq | ⟨hT, hq⟩
          · exact img (pstat hq) (.inl (stat hq))
          · obtain ⟨k1, k2, k3, k4⟩ := pm hT hq
            exact ⟨k1, k2, k3, k4, fun hr ↦ hq.elim (scrOff hT hr).1 (scrOff hT hr).2⟩
        · exact img (pimage hq) (image hq)
      scr := scr
      image := fun q hq ⟨b, hb, hin⟩ ↦ by
        obtain ⟨r, hr, hq⟩ := reg (image hq)
        exact (K.byte hr hq).2.2.2.2 b hb hin
      itOff := fun q hq hit ↦ by
        have hit : InRange (Obj.at (P.tbs 0) (.cell (inTaskDtpoffLabel, 1))).1 1 q := hit
        have ob : (∃ o ∈ setupObjs, o ≠ .cell (scratchDtpoffLabel, scratchCellBytes) ∧ o ≠ .cell (inTaskDtpoffLabel, 1) ∧
            InRange (o.at (P.tbs 0)).1 (o.at (P.tbs 0)).2 q) → False := fun ⟨o, h1, _, h2, h3⟩ ↦
          obj_disjoint K.link (setupObj_in K.sub h1) (setupObj_in K.sub inTask_obj) h2 h3 hit
        rcases hq with hq | hq | ⟨-, hq⟩
        · exact ob (ImageHere.static hq)
        · exact ob (ImageHere.worker (ec ▸ hq))
        · obtain ⟨r, hr, hin⟩ := K.threadRo hq
          exact obj_fixed K.link (setupObj_in K.sub inTask_obj) hr hin hit }

/-- **The pool where `segments::run` starts**, from the caller's ready state. The machine is the call's entry; `held`: the shared memory is off the call's
stack. -/
theorem pool_start (Sd : Nat) (h : ReadySharedAt tb cell off σs ms σ c.m0.dmem H) (rt : RtPre c.rt (c.S + segRunFrame) σ c.m0)
    (hdf : c.m0.df = false) (hal : (rspOf c.m0).toNat % 16 = 8) (held : ∀ q, H q → ¬ scratchRet c.m0 (c.S + segRunFrame) q)
    (K : ImageHere I (c.S + segRunFrame) σ tb off c.m0) (topo : TopologyAt c.threads c.m0.dmem) :
    WordAt c.m0.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧
    ((∃ P l, P.tbs 0 = tb ∧ P.off = off ∧ P.cell = cell ∧ P.Sd = Sd ∧ PoolHome c P σ l c.m0.dmem) ∨
      2 ≤ c.threads ∧ ∃ line, ColdAt I c.rt σ tb off line c.m0 ∧ SetupStack I (c.S + segRunFrame) σ tb line c.m0) := by
  obtain ⟨⟨M, hr, hH⟩, hoff, rfl, -⟩ := h
  have hMH : ∀ q, M q → H q := fun q hq ↦ (hH q).2 (.inl hq)
  have tlt : c.threads < 2 ^ 64 := by
    rcases hr.topology with h3 | ⟨T, hT, h⟩
    · obtain ⟨_, _, -, -, h0, -⟩ := topo
      exact absurd (h3.2.symm.trans h0.2) (by decide)
    · exact topology_unique topo h ▸ hT
  have own : ∀ q, scratchRet c.m0 (c.S + segRunFrame) q → ¬ σ.own q := rt.2.2.2.1
  refine ⟨hr.inTask, ?_⟩
  rcases hr.pool with hc | ⟨T, p, wp, sc, h1, h2, h3, h5, h4⟩
  · obtain ⟨line, hs, hl⟩ := hc.scratch
    have cold : ColdAt I c.rt σ tb off line c.m0 := ⟨⟨rt.2.1, rt.2.2.1, rt.2.2.2.2.1⟩, hc.once, hc.std, hc.worker, hc.threads, hs, hr.panic, hr.random,
      K.file, K.loader, K.image, K.hole⟩
    have stk : SetupStack I (c.S + segRunFrame) σ tb line c.m0 :=
      ⟨rt.1, fun q hq ↦ ⟨own q hq, K.stk q hq, fun hq' ↦ held q (hMH q (hl q hq').1) hq⟩, rt.2.2.2.2.2, hdf, hal⟩
    by_cases hT : 2 ≤ c.threads
    · exact .inr ⟨hT, line, cold, stk⟩
    · have e : c.threads = 1 := by
        obtain ⟨_, _, -, -, -, -, h1⟩ := topo
        omega
      let P : PoolPlace := ⟨0, 0, tb + addrOf workerIdDtpoffLabel, fun _ ↦ tb, off, Sd⟩
      refine .inl ⟨P, fun _ ↦ line, rfl, rfl, rfl, rfl, PoolHome.of_image (I := I) K ?_ tlt (fun h ↦ absurd h hT) (fun q hq ↦ ?_)
        fun h ↦ absurd h hT⟩
      · show PoolReady σ c.threads 0 0 _ _ _
        rw [e]
        exact cold.ready_one K.link stk K.sub (e ▸ topo) 0 0
      · obtain ⟨r, hr', hin⟩ := hq
        obtain ⟨i, -, hr'⟩ := List.mem_flatMap.1 hr'
        rcases List.mem_cons.1 hr' with rfl | hr'
        · exact held q (hMH q (hr.thread q (.inl hin)))
        · rw [List.mem_singleton.1 hr'] at hin
          exact held q (hMH q (hl q hin).1)
  · obtain rfl : c.threads = T := topology_unique topo h3.1.1
    subst h1 h2
    refine .inl ⟨⟨p, wp, _, sc.tbs, sc.off, Sd⟩, sc.lines, rfl, rfl, rfl, rfl, PoolHome.of_image (I := I) K h3 tlt (fun hT q hq ↦ ?_)
      (fun q hq ↦ held q (hMH q (h4 q (.inr (.inl hq))).1)) h5⟩
    have hq : H q := hMH q (h4 q (hq.imp_right fun hq ↦ .inr (.inr ⟨hT, hq⟩))).1
    exact ⟨(hoff q hq).1, (hoff q hq).2.1, (hoff q hq).2.2, held q hq⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.pool_start
