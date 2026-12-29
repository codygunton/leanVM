module

public import ProverX64V3Clmul.Execute.SegRun.Top.Moves
public import ProverX64V3Clmul.Execute.SegRun.Top.Fresh

/-!
# `segments::run` (x86-64): a later context and the call's entry

`Later e c`: the call `e` came to the start of the context `c`, which is `e` itself or starts at the end of a setup of the pool (`Ctx.fresh`). `From e c`: and the pool's
threads are as at the entry of `e`, if it was set up there.

- `Later.refl`, `Later.fresh`, `From.refl`, `From.fresh`: the two cases;
- `Later.move_of`, `Later.blocks_of`, `Later.table_of`, `From.threads_of`: what `c` did so far, seen from `e`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Contract.Prove (RtMove Source)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt)

@[expose] public section

/-- **The call `c` is the call `e` at a later start**: the same code, arguments and start of the model's run, and what the caller of `e` may know of the runtime and the
memory where `c` starts. `c` is `e`, or starts at the end of a setup of the pool in it. -/
structure Later [Kraken.Labels] (e c : Ctx) : Prop where
  code : c.k = e.k
  kit : c.K = e.K
  workerKit : c.KS = e.KS
  rt : c.rt = e.rt
  stack : c.S = e.S
  plan : c.plan = e.plan
  prog : c.prog = e.prog
  num : c.threads = e.threads
  start : c.x0 = e.x0
  steps : c.es0 = e.es0
  /-- The registers are those of the entry; only memory is new. -/
  regs : c.m0 = e.virt c.m0.dmem
  /-- The return address is still in its slot. -/
  ret : wordOf c.m0.dmem (rspOf e.m0) 8 = wordOf e.m0.dmem (rspOf e.m0) 8
  /-- The runtime and memory changed only as the call may change them. -/
  move : RtMove (MoveW e) (· ∈ e.bl0) e.σ0 e.m0 c.σ0 c.m0
  /-- The calling thread is the same. -/
  main : c.σ0.tls 0 = e.σ0.tls 0
  /-- A block of the objects was theirs at the entry, or free then. -/
  blocks : ∀ b ∈ c.bl0, b ∈ e.bl0 ∨ ∀ q, InRange b.1 b.2 q → Source e.σ0 e.m0 (· ∈ e.bl0) q
  table : ∀ q, TableMem c.tb0 q → TableMem e.tb0 q ∨ Source e.σ0 e.m0 (· ∈ e.bl0) q
  /-- What a dispatch in `c` writes, one in `e` may write, or it was free at the entry. -/
  writes : ∀ q, c.E.writes c.m0 q → e.E.writes e.m0 q ∨ Source e.σ0 e.m0 (· ∈ e.bl0) q
  /-- `TABLE` where `c` starts. -/
  tableAt : DlogTableAt c.σ0 c.m0.dmem c.tb0

/-- **`Later`, and the pool's threads**: a pool that was set up at the entry of `e` has the same threads where `c` starts. -/
structure From [Kraken.Labels] (e c : Ctx) : Prop extends Later e c where
  threads : ThreadsStep e.σ0 c.σ0 e.m0 c.m0

end

public section

/-- A step whose writes are among `W`, or bytes that it may take. -/
theorem _root_.ProverAsm.Contract.Prove.RtMove.absorb {W W' : BitVec 64 → Prop} {Fd : ProverAsm.Model.End.HeapBlock → Prop} {r r' : RtState}
    {d d' : MachineData} (h : RtMove W' Fd r d r' d') (hW : ∀ q, W' q → W q ∨ Source r d Fd q) : RtMove W Fd r d r' d' :=
  { h with same := fun q hq ↦ h.same q fun hx ↦ hq (hx.elim .inl fun hx ↦ (hW q hx).symm) }

variable [Kraken.Labels] {e c : Ctx} {σ σ1 : RtState} {lv : List Region} {tb : Option GPowHdr} {d d1 : DataMem} {q : BitVec 64} {W W' : BitVec 64 → Prop}

/-- **The entry.** -/
theorem Later.refl (hT : DlogTableAt e.σ0 e.m0.dmem e.tb0) : Later e e where
  code := rfl
  kit := rfl
  workerKit := rfl
  rt := rfl
  stack := rfl
  plan := rfl
  prog := rfl
  num := rfl
  start := rfl
  steps := rfl
  regs := rfl
  ret := rfl
  move := .refl
  main := rfl
  blocks _ hb := .inl hb
  table _ hq := .inl hq
  writes _ h := .inl h
  tableAt := hT

theorem From.refl (hT : DlogTableAt e.σ0 e.m0.dmem e.tb0) : From e e := { Later.refl hT with threads := .refl }

namespace Later


/-- What the later context may take, the call may. -/
theorem source (h : Later e c) (hq : Source c.σ0 c.m0 (· ∈ c.bl0) q) : Source e.σ0 e.m0 (· ∈ e.bl0) q := h.move.source h.blocks hq

/-- What the later context writes, the call may write or take. -/
theorem moveW (h : Later e c) (hq : MoveW c q) : MoveW e q ∨ Source e.σ0 e.m0 (· ∈ e.bl0) q := by
  have hr : ∀ r, reg c.m0 r = reg e.m0 r := fun r ↦ by rw [h.regs]; rfl
  have hs : rspOf c.m0 = rspOf e.m0 := by rw [h.regs]; rfl
  rcases hq with hq | ⟨r, hr', hin⟩ | hq | hq
  · refine .inl (.inl ?_)
    unfold scratch at hq ⊢
    rwa [hs, h.stack] at hq
  · rcases List.mem_append.1 hr' with hr' | hr'
    · rw [hr, hr, hr, hr] at hr'
      exact .inl (.inr (.inl ⟨r, List.mem_append_left _ hr', hin⟩))
    · exact (h.blocks r hr').imp (fun hb ↦ .inr (.inl ⟨r, List.mem_append_right _ hb, hin⟩)) fun hs ↦ hs q hin
  · exact (h.writes q hq).imp_left fun h ↦ .inr (.inr (.inl h))
  · exact (h.table q hq).imp_left fun h ↦ .inr (.inr (.inr h))

theorem virt (h : Later e c) (d : DataMem) : c.virt d = e.virt d := by
  unfold Ctx.virt
  rw [h.regs]
  rfl

/-- **What `c` did so far, from the call's entry.** -/
theorem move_of (h : Later e c) (hla : LiveApart e.σ0 e.m0.dmem) (hbl : ∀ b ∈ e.bl0, b ∈ e.σ0.live) (so : Sofar c σ lv tb d) :
    RtMove (MoveW e) (· ∈ e.bl0) e.σ0 e.m0 σ (e.virt d) := by
  rw [← h.virt]
  exact (h.move.trans (so.move h.tableAt) h.blocks hla hbl).absorb fun q hq ↦ hq.elim .inl h.moveW

theorem blocks_of (h : Later e c) (so : Sofar c σ lv tb d) {b : Region} (hb : b ∈ lv) :
    b ∈ e.bl0 ∨ ∀ q, InRange b.1 b.2 q → Source e.σ0 e.m0 (· ∈ e.bl0) q := by
  by_cases hb0 : b ∈ c.bl0
  · exact h.blocks b hb0
  · exact .inr fun q hq ↦ h.source ((so.move h.tableAt).new b (so.swap.named b (List.mem_append_left _ hb)) ((so.fresh b hb).1 hb0) q hq)

theorem table_of (h : Later e c) (so : Sofar c σ lv tb d) (hq : TableMem tb q) : TableMem e.tb0 q ∨ Source e.σ0 e.m0 (· ∈ e.bl0) q :=
  (so.tableMem h.tableAt hq).elim (h.table q) fun hq ↦ .inr (h.source hq)

/-- **A setup of the pool, and a context that starts at its end.** `hW`: the setup's statics are among what a dispatch in `c` writes; `hW'`: so are the pool's
own bytes, or they were free before the setup; `hT`: `TABLE` after it (`Sofar.setup`); `ht`: the dispatcher stays;
`hret`: the return address stays. -/
theorem fresh (h : Later e c) (hla : LiveApart e.σ0 e.m0.dmem) (hbl : ∀ b ∈ e.bl0, b ∈ e.σ0.live) (so : Sofar c σ lv tb d) (H : SetupStep c W σ d σ1 d1)
    (hW : ∀ q, W q → c.E.writes c.m0 q) (hW' : ∀ q, W' q → c.E.writes c.m0 q ∨ σ.own q ∨ (d.get? q).isNone) (hT : DlogTableAt σ1 d1 tb) (ht : σ1.tls 0 = σ.tls 0)
    (hret : wordOf d1 (rspOf c.m0) 8 = wordOf c.m0.dmem (rspOf c.m0) 8) : Later e (c.fresh σ1 lv tb d1 W') := by
  have M := h.move_of hla hbl so
  have N : RtMove (fun q ↦ scratch c.m0 (c.S + segRunFrame) q ∨ W q) (fun _ ↦ False) σ (e.virt d) σ1 (e.virt d1) := by
    rw [← h.virt, ← h.virt]
    exact H.move
  have hs : rspOf c.m0 = rspOf e.m0 := by rw [h.regs]; rfl
  have none : ∀ {q}, σ.own q ∨ (d.get? q).isNone → Source e.σ0 e.m0 (· ∈ e.bl0) q := fun hq ↦
    M.source (Fd' := fun _ ↦ False) (fun _ hx ↦ hx.elim) (hq.imp_right .inl)
  exact {
    code := h.code
    kit := h.kit
    workerKit := h.workerKit
    rt := h.rt
    stack := h.stack
    plan := h.plan
    prog := h.prog
    num := h.num
    start := h.start
    steps := h.steps
    regs := h.virt d1
    ret := by
      rw [hs] at hret
      exact hret.trans h.ret
    move := by
      show RtMove (MoveW e) (· ∈ e.bl0) e.σ0 e.m0 σ1 (c.virt d1)
      rw [h.virt]
      refine (M.trans N (fun _ hx ↦ hx.elim) hla hbl).absorb fun q hq ↦ ?_
      rcases hq with hq | hq | hq
      · exact .inl hq
      · refine .inl (.inl ?_)
        unfold scratch at hq ⊢
        rwa [hs, h.stack] at hq
      · exact (h.writes q (hW q hq)).imp_left fun h ↦ .inr (.inr (.inl h))
    blocks := fun b hb ↦ h.blocks_of so hb
    table := fun q hq ↦ h.table_of so hq
    main := ht.trans ((congrFun so.threads.1 0).trans h.main)
    writes := fun q hq ↦ (hW' q hq).elim (h.writes q) fun hq ↦ .inr (none hq)
    tableAt := hT }

end Later

namespace From

/-- `hU`: a pool that is set up stays so. -/
theorem threads_of (h : From e c) (so : Sofar c σ lv tb d) (hU : ¬ PoolUninit c.m0.dmem → ¬ PoolUninit d) : ThreadsStep e.σ0 σ e.m0 (e.virt d) :=
  h.threads.trans ⟨congrFun so.threads.1 0, fun hu ↦ ⟨so.threads, hU hu⟩⟩

/-- **`Later.fresh`** where there was no pool (`hU`): so no thread of one. -/
theorem fresh (h : From e c) (hla : LiveApart e.σ0 e.m0.dmem) (hbl : ∀ b ∈ e.bl0, b ∈ e.σ0.live) (so : Sofar c σ lv tb d) (H : SetupStep c W σ d σ1 d1)
    (hW : ∀ q, W q → c.E.writes c.m0 q) (hW' : ∀ q, W' q → c.E.writes c.m0 q ∨ σ.own q ∨ (d.get? q).isNone) (hT : DlogTableAt σ1 d1 tb) (ht : σ1.tls 0 = σ.tls 0)
    (hU : PoolUninit c.m0.dmem) (hret : wordOf d1 (rspOf c.m0) 8 = wordOf c.m0.dmem (rspOf c.m0) 8) : From e (c.fresh σ1 lv tb d1 W') :=
  { h.toLater.fresh hla hbl so H hW hW' hT ht hret with
    threads := ⟨ht.trans ((congrFun so.threads.1 0).trans h.threads.1), fun hu ↦ absurd hU (h.threads.2 hu).2⟩ }

end From

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Later.fresh
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.From.fresh
