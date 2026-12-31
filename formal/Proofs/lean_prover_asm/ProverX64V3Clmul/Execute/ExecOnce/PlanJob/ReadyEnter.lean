module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.EnterRun
import all ProverX64V3Clmul.Execute.ExecOnce.PlanJob.EnterRun
import ProverAsm.Contract.Prove.EntryRest
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): from 244 to the dispatch's lock or its inline path, with the pool set up

`plan_enter` takes the stops of the two setups (`SetupStops`) for each state of the process. Here the setups have run already, so the code calls none of them and the walk has no stop:

- `SetupsDone`: `TOPOLOGY` is detected, and with two threads or more `POOL` is set up;
- `setupsDone_of_start`: it holds at each point of the run if the pool was set up at the run's start `ms`, as the shared memory's state says;
- `lock_of_setups`: from `POOL`'s test (259) to the lock (262);
- **`plan_enter_ready`**: from 244 to the lock or to the inline path (371), with no stop;
- `StartStops`, **`plan_enter_start`**: `plan_enter` where the setups' stops are asked only if the pool was not set up at the run's start.
- `StartStopsAt`, **`plan_enter_start_at`**: the same, with `TOPOLOGY`'s stops asked only if it was not set in the memory `w` of the call.
- **`plan_enter_start_of`**: the same with `PoolOf W`.

A process whose pool is not set up is not covered: the first dispatch calls the setups, and these have stops that are no allocation failure.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Execute.ExecOnce.Disp (eoK eoRs lvOf)

@[expose] public section

/-- **The two setups have run** in the memory `d`: `TOPOLOGY` is detected, and with two threads or more `POOL` is set up. -/
def SetupsDone [Kraken.Labels] (d : DataMem) : Prop := ∃ T, TopologyAt T d ∧ (2 ≤ T → ¬ PoolUninit d)

/-- **The stops of a run from the start `ms`**: `Al`, and those of the setups if `ms` has no pool. -/
structure StartStops [Host] (Al Stp : MachineState → Prop) (rt : Runtime) (tb : BitVec 64) (off : Nat) (ms : MachineData) : Prop where
  alloc : ∀ st, Al st → Stp st
  setup : PoolUninit ms.dmem → SetupStops Stp rt tb off

/-- **The stops of a run from the start `ms`, for a call of `execute_once` in the memory `w`**: `Al`, those of `POOL`'s setup if `ms` has no pool, and those of `TOPOLOGY`'s setup if also `w` has it not set. -/
structure StartStopsAt [Host] (Al Stp : MachineState → Prop) (rt : Runtime) (tb : BitVec 64) (off : Nat) (ms : MachineData) (w : DataMem) : Prop where
  alloc : ∀ st, Al st → Stp st
  topo : PoolUninit ms.dmem → TopoCold w → TopoEnds Stp rt tb
  pool : PoolUninit ms.dmem → PoolEnds Stp rt tb off

end

public section

variable [Host] {rt : Runtime} {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64} {N : Nat} {tb cell : BitVec 64} {off : Nat}
  {σs : RtState} {ms : MachineData} {r : RtState} {H : BitVec 64 → Prop} {g : Nat → BitVec 64} {st : MachineState} {Al Stp : MachineState → Prop} {w : DataMem}

/-- With a pool at the start no setup's stop is asked. -/
theorem StartStops.of_ready (h : ∀ st, Al st → Stp st) (hu : ¬ PoolUninit ms.dmem) : StartStops Al Stp rt tb off ms := ⟨h, fun hx ↦ absurd hx hu⟩

/-- The stops of `plan_enter` are enough. -/
theorem StartStops.of_setups (h : ∀ st, Al st → Stp st) (hs : SetupStops Stp rt tb off) : StartStops Al Stp rt tb off ms := ⟨h, fun _ ↦ hs⟩

/-- **The stops of a run from `ms` are those for a call in each memory `w`.** -/
theorem StartStops.atMem (h : StartStops Al Stp rt tb off ms) (w : DataMem) : StartStopsAt Al Stp rt tb off ms w :=
  ⟨h.alloc, fun hu _ ↦ (h.setup hu).topoEnds, fun hu ↦ (h.setup hu).poolEnds⟩

/-- There is a memory `w` for all calls: one that has `TOPOLOGY` not set, if any has. -/
theorem StartStops.exists_at (h : StartStops Al Stp rt tb off ms) : ∃ w, StartStopsAt Al Stp rt tb off ms w ∧ ∀ d, TopoCold d → TopoCold w := by
  by_cases hc : ∃ d, TopoCold d
  · exact ⟨hc.choose, h.atMem _, fun _ _ ↦ hc.choose_spec⟩
  · exact ⟨ms.dmem, h.atMem _, fun d hd ↦ absurd ⟨d, hd⟩ hc⟩

/-- **A pool that was set up at the run's start is set up at each point of the run.** -/
theorem setupsDone_of_start {d : DataMem} (h : (readyVocab tb cell off σs ms).Sh.At r d H) (hu : ¬ PoolUninit ms.dmem) : SetupsDone d := by
  obtain ⟨M, ⟨T, p, wp, sc, -, -, hP, -⟩, -⟩ := (readyVocab_at h).2 hu
  exact ⟨T, hP.1.1, fun h2 ↦ ready_not_uninit hP h2⟩

/-- **From `POOL`'s test to the lock, with the pool set up**: the setup is not called, and the memory at the lock is the head's. -/
theorem lock_of_setups_same (hp : Placed code k) (he : Entry c) (hS : 8 ≤ c.S) {d : MachineData} (h : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H d.dmem) {T n : Nat}
    (hlt : T < 2 ^ 64) (ht : TopologyAt T d.dmem) (hu : ¬ PoolUninit d.dmem) (hP : AtPoolU eoK eoRs k (eoCtx rt c (eoX tb off T)) 259 n d st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ r1 H1 d1, Entered rt c tb off (readyVocab tb cell off σs ms) r H d r1 H1 d1 T ∧ d1 = d ∧
      ∃ p wp sc M t, AtLock k c tb cell off σs ms n T r1 H1 d1 p wp sc M t st') st := by
  obtain ⟨M, t, hv, hm⟩ := vocab_iff.1 h.sh
  have hio := it_offstk h
  have hl := h.img.link
  have hI := h.img.sub
  have h2 : 2 ≤ T := hP.T2
  obtain ⟨p, wp, sc, names⟩ := (names_real hv ht).resolve_left fun hc ↦ hu hc.once
  have hst : HeadS c tb d st.data := .of_u (X := eoX tb off T) he hS rfl hio hP.rsp hP.df hP.keep hP.regs
  have pin : Obj.static (poolLabel, 16) ∈ setupObjs := by decide +kernel
  have hpb : ∀ q, InRange (addrOf poolLabel) 16 q → ¬ OnStk c q ∧ (d.dmem.get? q).isSome ∧ st.data.dmem.get? q = d.dmem.get? q := fun q hq ↦ by
    have hr := Obj.region (tb := tb) (setupObj_in hI pin)
    have ho : ¬ OnStk c q := fun hs ↦ h.img.stk q hs ⟨_, hr, hq⟩
    refine ⟨ho, BarFix.mapped (h.img.image _ hr).1 hq, hst.same q ho fun e ↦ ?_⟩
    exact obj_disjoint hl (setupObj_in hI pin) (setupObj_in hI (o := .cell (inTaskDtpoffLabel, 1)) (by decide +kernel)) nofun hq
      (e ▸ ProverAsm.Runtime.inRange_self Nat.one_pos)
  have hnw : NoWrap (addrOf poolLabel) 12 := by
    have : (addrOf poolLabel).toNat + 16 ≤ 2 ^ 64 := hl.noWrap (Obj.region (tb := tb) (setupObj_in hI pin))
    unfold NoWrap
    omega
  have hfr := kit_frame (rt := rt) (X := eoX tb off T) he hS
  have hs : ∀ q, InRange (c.fr.base - 8#64) 2912 q → OnStk c q := fun q hq ↦ (kit_stk (rt := rt) (X := eoX tb off T) he hS).1 (hfr.frame_stk hq)
  have hon : WordAt d.dmem (addrOf poolLabel + BitVec.ofNat 64 8) 4 0 := (names.2.2.1.1.2.1 h2).pool.2.1
  refine (once_step hp (lv := lvOf (run code jt Disp.iCuts 259 (onceS 2912))) (dOnce.trans (by rw [dOnce]; rfl)) ok_dOnce
    (base := c.fr.base - 8#64) hfr.frame_nw hP.pc hP.rsp (fun i hi ↦ hst.kept _ (h.stk _ (hs _ (ProverAsm.Runtime.inRange_add hi))).1) hnw
    (fun i hi ↦ hst.kept _ (hpb _ (ProverAsm.Runtime.inRange_add (by omega))).2.1)
    (ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ (hpb _ (ProverAsm.Runtime.inRange_add (by omega))).1 (hs _ hin))
    (hon.of_agree fun i hi ↦ (hpb _ (by rw [ProverAsm.Runtime.add_ofNat_add]; exact ProverAsm.Runtime.inRange_add (by omega))).2.2)).mono fun s1 h1 ↦ ?_
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1
  exact ⟨r, H, d, .refl h hlt ht, rfl, p, wp, sc, M, t, a1, hP.n2, h2,
    { rsp := a2.trans (kit_rsp c)
      df := a5.trans hst.df
      kept := fun q hq ↦ by rw [a3]; exact hst.kept q hq
      same := fun q h1 h2 ↦ (a3 q).trans (hst.same q h1 h2)
      it := (a3 _).trans hst.it
      frame := fun o h1 h2 ↦ (a3 _).trans (hst.frame o h1 h2)
      slot := hst.slot.of_agree fun i _ ↦ a3 _
      regs := fun x hx ↦ (a4 x hx).trans (hst.regs x hx) }, hv, hm, names⟩

/-- **From `POOL`'s test to the lock, with the pool set up**: the setup is not called. -/
theorem lock_of_setups (hp : Placed code k) (he : Entry c) (hS : 8 ≤ c.S) {d : MachineData} (h : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H d.dmem) {T n : Nat}
    (hlt : T < 2 ^ 64) (ht : TopologyAt T d.dmem) (hu : ¬ PoolUninit d.dmem) (hP : AtPoolU eoK eoRs k (eoCtx rt c (eoX tb off T)) 259 n d st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ r1 H1 d1, Entered rt c tb off (readyVocab tb cell off σs ms) r H d r1 H1 d1 T ∧
      ∃ p wp sc M t, AtLock k c tb cell off σs ms n T r1 H1 d1 p wp sc M t st') st :=
  (lock_of_setups_same hp he hS h hlt ht hu hP).mono fun _ ⟨r1, H1, d1, h1, _, h2⟩ ↦ ⟨r1, H1, d1, h1, h2⟩

/-- **From 244 to the dispatch's lock or its inline path, with the setups done**: no setup is called, the walk has no stop, and the memory there is that of 244. -/
theorem plan_enter_ready_same (hp : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hS : 8 ≤ c.S) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    (h : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem) (hu : SetupsDone st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ r1 H1 d1 T, Entered rt c tb off (readyVocab tb cell off σs ms) r H st.data r1 H1 d1 T ∧ d1 = st.data ∧
      ((st'.pc = Host.addrOf (k + 371) ∧ HeadS c tb d1 st'.data) ∨
        ∃ p wp sc M t, AtLock k c tb cell off σs ms ((hs.length + 1023) / 1024) T r1 H1 d1 p wp sc M t st')) st := by
  obtain ⟨T, ht, hpu⟩ := hu
  obtain ⟨M, t, hv, -⟩ := vocab_iff.1 h.sh
  have hlt : T < 2 ^ 64 := by
    rcases hv.ready.topology with hx | ⟨T', hlt, hx⟩
    · exact absurd hx (not_topoCold ht)
    · obtain rfl := topologyAt_unique ht hx
      exact hlt
  refine (enter_det hp he he2 hS hA h ht).bind fun s1 h1 ↦ ?_
  rcases h1 with h1 | h1
  · exact .done _ ⟨r, H, st.data, T, .refl h hlt ht, rfl, .inl ⟨h1.pc, .of_u (X := eoX tb off T) he hS rfl (it_offstk h) h1.rsp h1.df h1.keep h1.regs⟩⟩
  · exact (lock_of_setups_same hp he hS h hlt ht (hpu h1.T2) h1).mono fun s2 ⟨r2, H2, d2, E, e, hy⟩ ↦ ⟨r2, H2, d2, T, E, e, .inr hy⟩

/-- **From 244 to the dispatch's lock or its inline path, with the setups done**: no setup is called, and the walk has no stop. -/
theorem plan_enter_ready (hp : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hS : 8 ≤ c.S) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    (h : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem) (hu : SetupsDone st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ r1 H1 d1 T, Entered rt c tb off (readyVocab tb cell off σs ms) r H st.data r1 H1 d1 T ∧
      ((st'.pc = Host.addrOf (k + 371) ∧ HeadS c tb d1 st'.data) ∨
        ∃ p wp sc M t, AtLock k c tb cell off σs ms ((hs.length + 1023) / 1024) T r1 H1 d1 p wp sc M t st')) st :=
  (plan_enter_ready_same hp he he2 hS hA h hu).mono fun _ ⟨r1, H1, d1, T, h1, _, h2⟩ ↦ ⟨r1, H1, d1, T, h1, h2⟩

/-- **`plan_enter_start_at` with the address of the pool** (`hW`: that of a new pool is in `W`). -/
theorem plan_enter_start_of {W : BitVec 64 → Prop} (hW : PoolUninit ms.dmem → PoolEndsOf W Stp rt tb off) (hset : StartStopsAt Al Stp rt tb off ms w) (hw : TopoCold st.data.dmem → TopoCold w) (hp : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N)
    (hvn : NoWrap (addrOf eoK.vt) (vtableCall + 8)) {St Sp : Nat} (hdk : ProverX64V3Clmul.DispKit.SetupsDf rt St Sp tb off) (hSt : rt.budget ≤ St ∧ St + 8 ≤ c.S) (hSp : rt.budget ≤ Sp ∧ Sp + 8 ≤ c.S) (htopo : TopologyInitSpec rt St tb)
    (hpool : PoolInitSpec rt Sp tb off) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) (h : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ r1 H1 d1 T, Entered rt c tb off (readyVocab tb cell off σs ms) r H st.data r1 H1 d1 T ∧ (PoolOf W st.data.dmem → PoolOf W d1.dmem) ∧
      ((st'.pc = Host.addrOf (k + 371) ∧ HeadS c tb d1 st'.data) ∨
        ∃ p wp sc M t, AtLock k c tb cell off σs ms ((hs.length + 1023) / 1024) T r1 H1 d1 p wp sc M t st')) st := by
  by_cases hu : PoolUninit ms.dmem
  · exact plan_enter_from_of (fun ht ↦ hset.topo hu (hw ht)) (hW hu) hp he he2 hvn hdk hSt hSp htopo hpool hA h
  · exact (plan_enter_ready_same hp he he2 (by omega) hA h (setupsDone_of_start h.sh hu)).mono fun _ ⟨r1, H1, d1, T, h1, e, h2⟩ ↦ .inr ⟨r1, H1, d1, T, h1, fun h ↦ e ▸ h, h2⟩

/-- **`plan_enter`, where `TOPOLOGY`'s stops are asked only if it was not set in the memory `w`** (`StartStopsAt`; `hw`: a `TOPOLOGY` that is not set now was not set there). -/
theorem plan_enter_start_at (hset : StartStopsAt Al Stp rt tb off ms w) (hw : TopoCold st.data.dmem → TopoCold w) (hp : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N)
    (hvn : NoWrap (addrOf eoK.vt) (vtableCall + 8)) {St Sp : Nat} (hdk : ProverX64V3Clmul.DispKit.SetupsDf rt St Sp tb off) (hSt : rt.budget ≤ St ∧ St + 8 ≤ c.S) (hSp : rt.budget ≤ Sp ∧ Sp + 8 ≤ c.S) (htopo : TopologyInitSpec rt St tb)
    (hpool : PoolInitSpec rt Sp tb off) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) (h : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ r1 H1 d1 T, Entered rt c tb off (readyVocab tb cell off σs ms) r H st.data r1 H1 d1 T ∧
      ((st'.pc = Host.addrOf (k + 371) ∧ HeadS c tb d1 st'.data) ∨
        ∃ p wp sc M t, AtLock k c tb cell off σs ms ((hs.length + 1023) / 1024) T r1 H1 d1 p wp sc M t st')) st :=
  (plan_enter_start_of (W := fun _ ↦ True) (fun hu ↦ ⟨fun hS hs hc ↦ ((hset.pool hu).run hS hs hc).of_true⟩) hset hw hp he he2 hvn hdk hSt hSp htopo hpool hA h).mono fun _ h ↦ h.imp_right fun ⟨r1, H1, d1, T, h1, _, h2⟩ ↦ ⟨r1, H1, d1, T, h1, h2⟩

/-- **`plan_enter`, the setups' stops asked only if the pool was not set up at the run's start `ms`.** -/
theorem plan_enter_start (hset : StartStops Al Stp rt tb off ms) (hp : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N)
    (hvn : NoWrap (addrOf eoK.vt) (vtableCall + 8)) {St Sp : Nat} (hdk : ProverX64V3Clmul.DispKit.SetupsDf rt St Sp tb off) (hSt : rt.budget ≤ St ∧ St + 8 ≤ c.S) (hSp : rt.budget ≤ Sp ∧ Sp + 8 ≤ c.S) (htopo : TopologyInitSpec rt St tb)
    (hpool : PoolInitSpec rt Sp tb off) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) (h : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ r1 H1 d1 T, Entered rt c tb off (readyVocab tb cell off σs ms) r H st.data r1 H1 d1 T ∧
      ((st'.pc = Host.addrOf (k + 371) ∧ HeadS c tb d1 st'.data) ∨
        ∃ p wp sc M t, AtLock k c tb cell off σs ms ((hs.length + 1023) / 1024) T r1 H1 d1 p wp sc M t st')) st :=
  plan_enter_start_at (hset.atMem _) id hp he he2 hvn hdk hSt hSp htopo hpool hA h

end

#guard_axioms plan_enter_start_of
#guard_axioms plan_enter_ready
#guard_axioms plan_enter_start

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
