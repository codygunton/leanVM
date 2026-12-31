module

public import ProverX64V3Clmul.Execute.SegRun.Top.PoolHome
public import ProverAsm.Contract.Prove.ReadyShared
public import ProverAsm.Contract.Prove.ColdFirst
public import ProverAsm.Contract.Prove.ImageHere
public import ProverAsm.Contract.Runtime.PoolSetup
public import ProverX64V3Clmul.Execute.SegRun.Top.PoolStartDef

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

omit [Host] in
/-- **What a dispatch writes of a pool that is there**: `IN_TASK`, the pool's memory, with two threads or more what its threads write at any time, and the
threads' scratches. -/
@[expose] def WarmWr [Kraken.Labels] (c : Ctx) (P : PoolPlace) (σ : RtState) (l : Nat → BitVec 64 × Nat) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange (site c P σ l d).it 1 q ∨ PoolMem P.p P.wp c.threads d q ∨ (2 ≤ c.threads ∧ LateMem σ c.threads P.tbs q) ∨
    ProverAsm.Statement.Commit.X64.InRegions (Scratches.regions ⟨P.tbs, P.off, l⟩ c.threads) q

omit [Host] in
/-- **What a dispatch writes when there is no pool**: the setup's statics (`PoolWrites`), `IN_TASK`, the statics of a thread's start, and the dispatcher's
scratch with its line. The memory of the new pool is the runtime's. -/
@[expose] def ColdWr [Kraken.Labels] (tb : BitVec 64) (T off : Nat) (line : BitVec 64 × Nat) (q : BitVec 64) : Prop :=
  (PoolWrites tb T q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) ∨ StartStatic q ∨ InRange (scratchCell tb off) scratchCellBytes q ∨
    InRange (lineBlock line).1 (lineBlock line).2 q

omit [Host] in
/-- **The bytes that the pool's code uses**: its memory, the statics, the threads' words and scratches, `IN_TASK`. -/
@[expose] def PoolUse [Kraken.Labels] (c : Ctx) (P : PoolPlace) (σ : RtState) (l : Nat → BitVec 64 × Nat) (d : DataMem) (q : BitVec 64) : Prop :=
  PoolBytes σ c.threads P.p P.wp P.cell P.tbs d q ∨ ProverAsm.Statement.Commit.X64.InRegions (Scratches.regions ⟨P.tbs, P.off, l⟩ c.threads) q ∨
    InRange (P.tbs 0 + addrOf inTaskDtpoffLabel) 1 q

/-- **The pool's bytes are the shared memory's.** `hp`, `hs`: so are its memory, the threads' own words and the scratches. -/
theorem poolUse_held {M : BitVec 64 → Prop} (hr : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) off M d) (hH : ∀ q, H q ↔ M q ∨ StatByte tb q)
    (h0 : P.tbs 0 = tb) (ready : PoolReady σ c.threads P.p P.wp P.cell ⟨P.tbs, P.off, l⟩ d)
    (hp : 2 ≤ c.threads → ∀ q, PoolMem P.p P.wp c.threads d q ∨ LateOwn σ c.threads P.tbs q → H q)
    (hs : ∀ q, ProverAsm.Statement.Commit.X64.InRegions (Scratches.regions ⟨P.tbs, P.off, l⟩ c.threads) q → H q) (hq : PoolUse c P σ l d q) : H q := by
  have ec : P.cell = tb + addrOf workerIdDtpoffLabel := h0 ▸ ready.1.2.2.2.2.1
  have cell : InRange (tb + addrOf workerIdDtpoffLabel) 8 q → H q := fun hq ↦ (hH q).2 (.inl (hr.thread q (.inr (.inl hq))))
  have stat : ∀ l ∈ readyStatics, InRange (addrOf l.1) l.2 q → H q := fun l hl hq ↦ (hH q).2 (.inr (.inl ⟨l, hl, hq⟩))
  have late : 2 ≤ c.threads → LateMem σ c.threads P.tbs q → H q := fun hT hq ↦
    (lateMem_iff.1 hq).elim (fun hq ↦ hp hT q (.inr hq)) fun hq ↦ (hH q).2 (.inr (.inr (.inl hq)))
  rcases hq with ((hq | hq | hq | hq | hq) | ⟨i, hi, ⟨hT, h1, ho, hq⟩ | hq⟩ | ⟨hT, hq⟩) | hq | hq
  · exact hp hq.1 q (.inl hq)
  · exact stat (topologyLabel, 24) (by decide +kernel) (Nat.lt_of_lt_of_le hq (show topoBytes ≤ 24 by decide))
  · exact stat (poolLabel, 16) (by decide +kernel) (Nat.lt_of_lt_of_le hq (show poolStaticBytes ≤ 16 by decide))
  · exact cell (ec ▸ hq)
  · exact stat (globalPanicCountLabel, 8) (by decide +kernel) hq
  · have e := ((ready.1.2.2.2.2.2.2.1 hT).2.2.2 i h1 hi).2.2.1 ho
    exact hp hT q (.inr (.inl ⟨i, h1, hi, .inl (e ▸ hq)⟩))
  · rcases Nat.eq_zero_or_pos i with rfl | h1
    · exact cell (h0 ▸ hq)
    · exact hp (by omega) q (.inr (.inr ⟨i, h1, hi, hq⟩))
  · exact late hT (.inl hq)
  · exact hs q hq
  · exact (hH q).2 (.inl (hr.thread q (.inr (.inr (.inl (h0 ▸ hq))))))

/-- **The pool where `segments::run` starts**, from the caller's ready state. The machine is the call's entry; `held`: the shared memory is off the call's
stack. The pool's bytes, or with no pool what the dispatch writes, are of the shared memory. -/
theorem pool_start (Sd : Nat) (h : ReadySharedAt tb cell off σs ms σ c.m0.dmem H) (rt : RtPre c.rt (c.S + segRunFrame) σ c.m0)
    (hdf : c.m0.df = false) (hal : (rspOf c.m0).toNat % 16 = 8) (held : ∀ q, H q → ¬ scratchRet c.m0 (c.S + segRunFrame) q)
    (K : ImageHere I (c.S + segRunFrame) σ tb off c.m0) (topo : TopologyAt c.threads c.m0.dmem) :
    WordAt c.m0.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧ c.threads < 2 ^ 64 ∧
    ((∃ P l, P.tbs 0 = tb ∧ P.off = off ∧ P.cell = cell ∧ P.Sd = Sd ∧ PoolHome c P σ l c.m0.dmem ∧ ∀ q, PoolUse c P σ l c.m0.dmem q → H q) ∨
      2 ≤ c.threads ∧ ∃ line, ColdAt I c.rt σ tb off line c.m0 ∧ SetupStack I (c.S + segRunFrame) σ tb line c.m0 ∧
        ∀ q, ColdWr tb c.threads off line q → H q) := by
  obtain ⟨⟨M, hr, hH⟩, hoff, rfl, -⟩ := h
  have hMH : ∀ q, M q → H q := fun q hq ↦ (hH q).2 (.inl hq)
  have tlt : c.threads < 2 ^ 64 := by
    rcases hr.topology with h3 | ⟨T, hT, h⟩
    · obtain ⟨_, _, -, -, h0, -⟩ := topo
      exact absurd (h3.2.symm.trans h0.2) (by decide)
    · exact topology_unique topo h ▸ hT
  have own : ∀ q, scratchRet c.m0 (c.S + segRunFrame) q → ¬ σ.own q := rt.2.2.2.1
  refine ⟨hr.inTask, tlt, ?_⟩
  rcases hr.pool with hc | ⟨T, p, wp, sc, h1, h2, h3, h5, h4⟩
  · obtain ⟨line, hs, hl⟩ := hc.scratch
    have cold : ColdAt I c.rt σ tb off line c.m0 := ⟨⟨rt.2.1, rt.2.2.1, rt.2.2.2.2.1⟩, hc.once, hc.std, hc.worker, hc.threads, hs, hr.panic, hr.random,
      K.file, K.loader, K.image, K.hole⟩
    have stk : SetupStack I (c.S + segRunFrame) σ tb line c.m0 :=
      ⟨rt.1, fun q hq ↦ ⟨own q hq, K.stk q hq, fun hq' ↦ held q (hMH q (hl q hq').1) hq⟩, rt.2.2.2.2.2, hdf, hal⟩
    by_cases hT : 2 ≤ c.threads
    · refine .inr ⟨hT, line, cold, stk, ?_⟩
      rintro q (((hq | ⟨-, hq⟩) | hq) | hq | hq | hq)
      · exact (hH q).2 (.inr (.inl ⟨(poolLabel, 16), by decide +kernel, hq⟩))
      · exact (hH q).2 (.inr (.inr (.inr (.inr hq))))
      · exact hMH q (hr.thread q (.inr (.inr (.inl hq))))
      · exact (hH q).2 (.inr (.inr (.inl hq)))
      · exact hMH q (hr.thread q (.inl hq))
      · exact hMH q (hl q hq).1
    · have e : c.threads = 1 := by
        obtain ⟨_, _, -, -, -, -, h1⟩ := topo
        omega
      let P : PoolPlace := ⟨0, 0, tb + addrOf workerIdDtpoffLabel, fun _ ↦ tb, off, Sd⟩
      have ready : PoolReady σ c.threads P.p P.wp P.cell ⟨P.tbs, P.off, fun _ ↦ line⟩ c.m0.dmem := by
        show PoolReady σ c.threads 0 0 _ _ _
        rw [e]
        exact cold.ready_one K.link stk K.sub (e ▸ topo) 0 0
      have scr : ∀ q, ProverAsm.Statement.Commit.X64.InRegions (Scratches.regions ⟨P.tbs, P.off, fun _ ↦ line⟩ c.threads) q → H q := by
        rintro q ⟨r, hr', hin⟩
        obtain ⟨i, -, hr'⟩ := List.mem_flatMap.1 hr'
        rcases List.mem_cons.1 hr' with rfl | hr'
        · exact hMH q (hr.thread q (.inl hin))
        · rw [List.mem_singleton.1 hr'] at hin
          exact hMH q (hl q hin).1
      exact .inl ⟨P, fun _ ↦ line, rfl, rfl, rfl, rfl, PoolHome.of_image (I := I) K ready tlt (fun h ↦ absurd h hT) (fun q hq ↦ held q (scr q hq))
        fun h ↦ absurd h hT, fun q hq ↦ poolUse_held hr hH rfl ready (fun h ↦ absurd h hT) scr hq⟩
  · obtain rfl : c.threads = T := topology_unique topo h3.1.1
    subst h1 h2
    let P : PoolPlace := ⟨p, wp, sc.tbs 0 + addrOf workerIdDtpoffLabel, sc.tbs, sc.off, Sd⟩
    have hp : 2 ≤ c.threads → ∀ q, PoolMem p wp c.threads c.m0.dmem q ∨ LateOwn σ c.threads sc.tbs q → H q := fun hT q hq ↦
      hMH q (h4 q (hq.imp_right fun hq ↦ .inr (.inr ⟨hT, hq⟩))).1
    have scr : ∀ q, ProverAsm.Statement.Commit.X64.InRegions (sc.regions c.threads) q → H q := fun q hq ↦ hMH q (h4 q (.inr (.inl hq))).1
    exact .inl ⟨P, sc.lines, rfl, rfl, rfl, rfl, PoolHome.of_image (I := I) K h3 tlt (fun hT q hq ↦ ⟨(hoff q (hp hT q hq)).1, (hoff q (hp hT q hq)).2.1,
      (hoff q (hp hT q hq)).2.2, held q (hp hT q hq)⟩) (fun q hq ↦ held q (scr q hq)) h5, fun q hq ↦ poolUse_held hr hH rfl h3 hp scr hq⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.pool_start
