module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceReal
public import ProverX64V3Clmul.Execute.SegRun.Top.PoolCall
public import ProverX64V3Clmul.Execute.SegRun.Top.RoOff
import ProverX64V3Clmul.Execute.SegRun.Launch.SofarT

/-!
# `PoolRest` at directive 0 of `segments::run`, from `execute_once`'s call (x86-64)

`pool_of_call`: `execute_once` reaches the call with `CallShare` and with the callee's precondition for each write set in the bytes that it may write
(`ExecOnce.seed_end`). So there is the exact write set of the dispatch, the precondition for it (`StartPre`), the pool as `PoolCall` says, and `IN_TASK`
is clear: `PoolRest` at directive 0; and the bytes that the call only reads are off the pool, its writes and the setups'
objects (`RoOff`); and no dispatch may change what the environment reads; `tb` is the
thread's block, `off` the place of `SCRATCH`. The dispatch of `Plan::new` may have set the pool up, or not: the state at the call says it.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce (CallShare SegRunPre)

public section

variable [Host] {c : Ctx} {tb cell : BitVec 64} {off Sd : Nat} {σs : RtState} {ms : MachineData} {G G' : BitVec 64 → Prop}

omit [Host] in
/-- The setups' objects are writable objects or thread-locals of their image. -/
theorem objs_rw [Kraken.Labels] {o : Obj} (ho : o ∈ setupObjs) {q : BitVec 64} (hq : InRange (o.at tb).1 (o.at tb).2 q) :
    ProverAsm.Statement.TranscriptTier.InRegions (setupImage.writable ++ setupImage.cells tb) q := by
  have hi := (show ∀ o ∈ setupObjs, o.In setupImage by decide +kernel) o ho
  cases o with
  | static l => exact ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨l, hi, rfl⟩), hq⟩
  | cell l => exact ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨l, hi, rfl⟩), hq⟩

/-- **The pool at the call of `segments::run`**, with the dispatch's own write set. `hP`: the call's precondition for each write set in `G'`; `hG`: the shared
memory is in it. -/
theorem pool_of_call (h : CallShare tb cell off σs ms G c.S c.threads c.σ0 c.tb0 c.m0 c.K.reads c.bl0)
    (hP : ∀ W : BitVec 64 → Prop, (∀ q, W q → G' q) →
      SegRunPre c.K (ExecOnce.topoEnv W) c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (hG : ∀ q, G q → G' q) (hSd : Sd + drainFrame + 232 ≤ c.S + WalkMem.walkFrame) :
    ∃ W : BitVec 64 → Prop, (∀ q, W q → G q) ∧ Leave.StartPre (c.withW W) ∧ PoolCall (c.withW W) cell off Sd ∧
      PoolRest (c.withW W) c.σ0 c.tb0 c.bl0 c.m0.dmem ∧ RoOff (c.withW W) ∧
        (∀ m q, (c.withW W).E.reads m q → ¬ EnvW (c.withW W) q) ∧ c.σ0.tls 0 = tb ∧ ScratchDtpoff off := by
  obtain ⟨H, hR, hH⟩ := h.pool
  have e : c.σ0.tls 0 = tb := by
    obtain ⟨⟨M, hr, -⟩, -⟩ := hR
    rcases hr.pool with hc | ⟨T, p, wp, sc, h1, -, h3, -⟩
    · obtain ⟨line, hs, -⟩ := hc.scratch
      exact (hs 0 Nat.one_pos).2.2.2.2.1
    · have hT : 0 < T := by
        obtain ⟨_, _, -, -, -, -, h1⟩ := h3.1.1
        exact h1
      exact (h3.1.2.2.2.1 0 hT).2.2.2.2.1.trans h1
  have htop : ∀ q, InRange (addrOf topologyLabel) topoBytes q → H q := fun q hq ↦ by
    obtain ⟨⟨M, -, hM⟩, -⟩ := id hR
    exact (hM q).2 (.inr (stat_ready (l := (topologyLabel, 24)) (by decide +kernel) (Nat.lt_of_lt_of_le hq (show topoBytes ≤ 24 by decide))))
  have hpre : ∀ W : BitVec 64 → Prop, (∀ q, W q → H q) → Leave.StartPre (c.withW W) := fun W hW ↦
    { hP W fun q hq ↦ hG q (hH q (hW q hq)).2.2.2.2 with
      tabReads := fun q hq ↦ (hH q (htop q hq)).2.2.1
      planOff := h.plan }
  obtain ⟨W, h1, h2, h3, h4⟩ := pool_exact (Sd := Sd) hR
    { stk := fun q hq ↦ (hH q hq).1
      objs := fun q hq hx ↦ (hH q hq).2.1 hx
      table := fun q hq ↦ (hH q hq).2.2.1
      ro := fun q hq ⟨r, hr, hx⟩ ↦ (hH q hq).2.2.2.1 (.inl ⟨r, List.mem_append_right _ (List.mem_append_left _ hr), hx⟩)
      tableAt := h.table
      tableLive := fun _ eq _ hb ↦ table_live (hP (fun _ ↦ False) fun _ h ↦ h.elim).table.1 eq hb
      image := fun q hq hx ↦ h.image q (e ▸ hq) hx } hpre h.here h.topo hSd
  exact ⟨W, fun q hq ↦ (hH q (h1 q hq)).2.2.2.2, h2, h3, PoolCall.rest (c := c.withW W) h3 h.here.loader.scratch h4 h.links, fun q hq ↦
    ⟨(h.ro q hq).1, fun hw ↦ (hH q (h1 q hw)).2.2.2.1 hq, fun o ho hin ↦ (h.ro q hq).2 (objs_rw ho (e ▸ hin))⟩,
    fun m _ hq ↦ h3.reads h2 m hq, e, h.here.loader.scratch⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.pool_of_call
