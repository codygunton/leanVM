module

public import ProverX64V3Clmul.Ntt.Transform.WholePre
public import ProverX64V3Clmul.Ntt.Transform.DpStart
public import ProverX64V3Clmul.Ntt.Transform.HaEnd
public import ProverX64V3Clmul.Ntt.Transform.PoTile
public import ProverAsm.Contract.Commit.TransformRoom
import ProverAsm.Heavy

/-!
# `transform`'s states at another runtime

How much room the heap has is a fact of the memory (`RoomLib.room`), so a runtime that says it differs from the one of
the claims in its invariant alone. The records of `transform`'s run name their runtime in the clause on the runtime's
invariant only. `Call.on` is the same call at another runtime. Each lemma takes a record there, from the invariant.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverAsm.Contract.Commit.Room (Weaker)

set_option Elab.async false

@[expose] public section

/-- **The call `c` at the runtime `r`**, the sink's calls with `s` bytes of stack. -/
abbrev Call.on (c : Call) (r : Runtime) (s : Nat) : Call := { c with rt := r, Ss := s }

end

public section

section
variable [Host] {c : Call} {it : BitVec 64} {r : Runtime} {s : Nat} {σ : RtState} {ls : Nat → BitVec 64 × Nat}
  {d : DataMem} {m : MachineData}

/-- The entry's facts at a stronger runtime, where no call of the sink starts. -/
theorem Pre.on (hp : Pre c) (hI : r.Inv c.σ c.m0.dmem) : Pre (c.on r (2 ^ 64)) :=
  ⟨transformPre_strong hp.pre hI, hp.stack, hp.argSrc, hp.argRes⟩

/-- The records on the caller's memory name no runtime. -/
theorem Call.PubShared.on (h : c.PubShared it) : (c.on r s).PubShared it := by
  cases h
  constructor <;> assumption

theorem Call.TpShared.on (h : c.TpShared it) : (c.on r s).TpShared it := by
  cases h
  constructor <;> assumption

theorem Call.InlShared.on (h : c.InlShared it) : (c.on r s).InlShared it := by
  cases h
  constructor <;> assumption

theorem Call.ScratchTls.on (h : c.ScratchTls it) : (c.on r s).ScratchTls it := by
  cases h
  constructor <;> assumption

theorem Call.InTaskTls.on (h : c.InTaskTls it) : (c.on r s).InTaskTls it := by
  cases h
  constructor <;> assumption

theorem Call.PassShared.on (h : c.PassShared it) : (c.on r s).PassShared it := by
  cases h
  constructor <;> assumption

theorem Call.CallerOff.on (h : c.CallerOff it) : (c.on r s).CallerOff it := by
  cases h
  constructor <;> assumption

theorem Call.CallerPool.on (h : c.CallerPool it) : (c.on r s).CallerPool it := by
  cases h
  constructor <;> assumption

theorem Call.MidRo.on (h : c.MidRo it) : (c.on r s).MidRo it := by
  cases h
  constructor <;> assumption

/-- **The entry's facts** at a stronger runtime, where no call of the sink starts. -/
theorem Call.Entry.on (E : c.Entry it) (hI : r.Inv c.σ c.m0.dmem) : (c.on r (2 ^ 64)).Entry it :=
  ⟨E.pre.on hI, E.itOk, E.arg, E.offShared, E.pub.on, E.tp.on, E.inl.on, E.tls.on, E.inTaskTls.on, E.pass.on,
    E.caller.on, E.callerPool.on, E.mid.on, E.sink, E.vt, E.clear, E.lanes, E.msgNe, E.winNe⟩

theorem Call.LateRt.on {W : BitVec 64 → Prop} (L : c.LateRt W σ ls d) (h : r.Inv σ d) : (c.on r s).LateRt W σ ls d :=
  ⟨⟨h, L.rt.2⟩, L.scratch, L.own, L.lines, L.threads, L.live, L.fresh, L.kept, L.hole, L.mem, L.woken⟩

theorem Call.LateM.on (L : c.LateM it σ ls d) (h : r.Inv σ d) : (c.on r s).LateM it σ ls d :=
  ⟨L.core.on h, L.words, L.new⟩

theorem Call.DeepEnv.on (h : c.DeepEnv d) : (c.on r s).DeepEnv d := by
  cases h
  constructor <;> assumption

theorem Call.EndWords.on {f : Bool} (h : c.EndWords f d) : (c.on r s).EndWords f d := by
  cases h
  constructor <;> assumption

theorem Call.PlanT.on {g : Nat → BitVec 64} (h : c.PlanT g) : (c.on r s).PlanT g := by
  cases h
  constructor <;> assumption

theorem Call.DeepSet.on (D : c.DeepSet it ls σ m) (h : r.Inv σ m.dmem) : (c.on r s).DeepSet it ls σ m :=
  ⟨D.rsp, D.df, D.tasks, D.flag, D.itr, D.set, D.late.on h, D.env.on, D.lt, D.rows, D.words.on, D.job⟩

theorem Call.EndAt.on {f : Bool} {bs : List Nat} (D : c.EndAt it f bs ls σ m) (h : r.Inv σ m.dmem) :
    (c.on r s).EndAt it f bs ls σ m :=
  ⟨D.rsp, D.df, D.flag, D.late.on h, D.words, D.new, D.heap, D.grown, D.order, D.sink, D.half, D.ret, D.saved, D.res,
    D.plan⟩

/-- The facts of the transpose's site at a weaker runtime. -/
theorem Call.PoolT.on {Sc : Nat} {g : Nat → BitVec 64} (h : c.PoolT Sc it g m) (hw : Weaker c.rt r) :
    (c.on r s).PoolT Sc it g m := by
  obtain ⟨⟨⟨a1, a2, a3, a4, σ', h1, h2, h3, h4, h5⟩, b, e, f⟩, hT⟩ := h
  exact ⟨⟨⟨a1, a2, a3, a4, σ', ⟨hw _ _ h1.1, h1.2⟩, h2, h3, h4, h5⟩, b.on, e, f⟩, hT⟩

/-- **The transpose's site** at a weaker runtime. -/
theorem PoolSite.on (h : PoolSite tileSite c it ls σ m) (hw : Weaker c.rt r) :
    PoolSite tileSite (c.on r s) it ls σ m :=
  ⟨h.rsp, h.df, h.tasks, h.itAt, h.regs, h.two, ⟨hw _ _ h.rt.1, h.rt.2⟩, h.live, h.ready, h.since, h.ro, h.vt, h.stk⟩

theorem PubMem.on {d0 : DataMem} (h : PubMem tileSite c it d0 d) : PubMem tileSite (c.on r s) it d0 d := by
  cases h
  constructor <;> assumption

theorem DrainEntry.on {k S : Nat} {d0 : DataMem} {o : MachineState} (E : DrainEntry tileSite c it k S ls σ d0 o m)
    (hw : Weaker c.rt r) (hb : r.budget = c.rt.budget) : DrainEntry tileSite (c.on r s) it k S ls σ d0 o m where
  pre := E.pre
  rdi := E.rdi
  rsp := E.rsp
  cellEq := E.cellEq
  rtAt := ⟨hw _ _ E.rtAt.1, E.rtAt.2⟩
  tls := E.tls
  cells := E.cells
  stk := E.stk
  there := E.there
  room := E.room
  entry0 := E.entry0
  exited0 := E.exited0
  opened slot := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := E.opened slot
    refine ⟨a1, a2, a3, a4, a5, a6, fun st hj => ?_, a8⟩
    refine (a7 st hj).imp_right fun h => h.imp_right fun h => h.imp_right ?_
    rintro ⟨S', h1, h⟩
    exact ⟨S', Nat.le_trans (Nat.le_of_eq hb) h1, h⟩
  saved := E.saved
  ret := E.ret
  pool := E.pool
  regs := E.regs
  mem := E.mem.on

end

end

#guard_axioms Call.Entry.on
#guard_axioms Call.EndAt.on
#guard_axioms DrainEntry.on

end ProverX64V3Clmul.Ntt.Transform
