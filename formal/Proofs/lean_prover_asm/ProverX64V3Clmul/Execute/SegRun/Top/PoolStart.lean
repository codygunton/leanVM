module

public import ProverX64V3Clmul.Execute.SegRun.Top.PoolHome
public import ProverAsm.Contract.Prove.ReadyShared
public import ProverAsm.Contract.Prove.ColdFirst
public import ProverAsm.Contract.Prove.ImageHere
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
