module

public import ProverX64V3Clmul.Execute.ExecOnce.SegRunPost
public import ProverX64V3Clmul.Execute.SegRun.Top.From
public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts
public import ProverX64V3Clmul.Execute.SegRun.Top.CutsTail
public import ProverX64V3Clmul.Execute.SegRun.Top.SiteMove

/-!
# `segments::run`'s return (x86-64) with the caller's shared memory

`Ret.shared`: at the return of the context `c`, which came from the call's entry `e` (`From`), `SegRunPostShared`: what `execute_once` takes, its shared memory
`H` at the entry and `H'` at the return. The caller of the lemma gives the state at the return and where `H'` comes from.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region Disjoint)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Hints (GPowHdr TableMem)

public section

/-- **What the shared memory holds after a step** was held before it, or the step could take it. `hH`: so do its bytes. -/
theorem held_grow {W : BitVec 64 → Prop} {bl : List Region} {r r' : RtState} {d d' : MachineData} {H H' : BitVec 64 → Prop}
    (hla : LiveApart r d.dmem) (hbl : ∀ b ∈ bl, b ∈ r.live) (M : RtMove W (· ∈ bl) r d r' d') (hH : ∀ q, H' q → HeldMem r H q ∨ Source r d (· ∈ bl) q)
    {b : Region} (hb : b ∈ r'.live) (hm : Meets H' b) : (b ∈ r.live ∧ (b ∈ bl ∨ Meets H b)) ∨ ∀ q, InRange b.1 b.2 q → Source r d (· ∈ bl) q := by
  by_cases hl : b ∈ r.live
  · refine .inl ⟨hl, ?_⟩
    by_cases hx : b ∈ bl
    · exact .inl hx
    obtain ⟨q, hq, hin⟩ := hm
    rcases hH q hq with (hq | ⟨b', hb', hm', hin'⟩) | hq
    · exact .inr ⟨q, hq, hin⟩
    · obtain rfl := liveApart_eq hla hl hb' hin hin'
      exact .inr hm'
    · exact absurd hq (source_not_live hla hl hbl hx hin)
  · exact .inr (M.new b hb hl)

variable [Host] {V : ExecVocab} {e c : Ctx} {σ : RtState} {bl eb : List Region} {tb : Option GPowHdr} {st : MachineState} {H H' : BitVec 64 → Prop}
  {m : MachineData}

/-- **The return, for the caller's shared memory.** `hd`, `hdf`, `hsv`: the epilogue; `hs`: the shared state at the return; `hW`, `hT`: what a dispatch writes and
`TABLE` are of the caller's shared memory; `hH`: where the shared memory at the return comes from; `hoff`: no returned block holds a byte of it;
`hU`: a pool that is set up stays so. -/
theorem Ret.shared (h : Ret c σ bl eb tb st) (F : From e c) (hla : LiveApart e.σ0 e.m0.dmem) (hbl : ∀ b ∈ e.bl0, b ∈ e.σ0.live)
    (hd : m.dmem = st.data.dmem) (hdf : m.df = false) (hsv : ∀ r, calleeSaved r = true → m.regs.get64 r = c.m0.regs.get64 r)
    (hs : V.Sh.At σ st.data.dmem H') (hW : ∀ q, e.E.writes e.m0 q → HeldMem e.σ0 H q) (hT : ∀ q, TableMem e.tb0 q → HeldMem e.σ0 H q)
    (hH : ∀ q, H' q → HeldMem e.σ0 H q ∨ Source e.σ0 e.m0 (· ∈ e.bl0) q) (hoff : ∀ b ∈ bl ++ eb, ¬ Meets H' b)
    (hU : ¬ PoolUninit c.m0.dmem → ¬ PoolUninit st.data.dmem) :
    SegRunPostShared e.K V.whole e.rt e.S e.σ0 H e.plan e.prog e.threads e.x0 e.es0 e.bl0 e.m0 m := by
  have so := h.base.sofar
  have M := F.move_of hla hbl so
  have hr : ∀ r, reg c.m0 r = reg e.m0 r := fun r ↦ by rw [F.regs]; rfl
  have grow := fun {b : Region} ↦ held_grow (b := b) hla hbl M hH
  have more : ∀ {q}, Source e.σ0 e.m0 (· ∈ e.bl0) q → Source e.σ0 e.m0 (segRunFrees V.whole e.σ0 H e.bl0 e.m0) q := fun hq ↦ hq.more fun _ ↦ .inl
  have held : ∀ q, HeldMem σ H' q → HeldMem e.σ0 H q ∨ Source e.σ0 e.m0 (segRunFrees V.whole e.σ0 H e.bl0 e.m0) q := fun q hq ↦ by
    rcases hq with hq | ⟨b, hb, hm, hin⟩
    · exact (hH q hq).imp_right more
    · rcases grow hb hm with ⟨h1, h2 | h2⟩ | h1
      · exact .inr (.inr (.inr ⟨b, .inl h2, hin⟩))
      · exact .inl (.inr ⟨b, h1, h2, hin⟩)
      · exact .inr (more (h1 q hin))
  have out : ∀ {b}, b ∈ bl ++ eb → ∀ q, InRange b.1 b.2 q → Source e.σ0 e.m0 (· ∈ e.bl0) q := fun {b} hb q hq ↦
    (F.blocks_of so hb).elim (fun h ↦ .inr (.inr ⟨b, h, hq⟩)) fun h ↦ h q hq
  have pos : ∀ {b}, b ∈ bl ++ eb → 0 < b.2 := fun {b} hb ↦ (so.apart.2.2 b (so.live_of_lv hb)).2.2.2.2.1
  have thr := F.threads_of so hU
  obtain ⟨r, hrun, hr'⟩ := h.run
  refine ⟨σ, H', bl, eb, ⟨?_, ⟨thr.1, fun hu ↦ ⟨(thr.2 hu).1, by rw [hd]; exact (thr.2 hu).2⟩⟩, ?_, ⟨?_, fun b hb ↦ ⟨pos hb, so.live_of_lv hb, hoff b hb, fun i hi ↦
    more (out hb _ (ProverX64V3Clmul.Hints.inRange_off0 hi))⟩⟩, h.apart, fun b hb i hi hsc ↦ ?_⟩, r, ?_, ?_⟩
  · exact {
      post := by
        refine ⟨⟨fun r hr ↦ (hsv r hr).trans (by rw [F.regs]; rfl), fun q hq hm ↦ ?_⟩, ?_, ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, ?_⟩
        · rw [hd]
          exact M.kept q (fun hx ↦ hq (hx.elim .inl fun hx ↦ hx.elim (fun hx ↦ (not_none hm hx).elim) fun ⟨b, hb, hin⟩ ↦ .inr ⟨b, .inl hb, hin⟩)) hm
        · rw [hd, ← F.rt]; exact so.inv
        · rw [hd]; exact so.apart
        · rw [hd]
          refine M.same q fun hx ↦ hq ?_
          rcases hx with (hx | hx | ⟨b, hb, hin⟩) | hx | hx | hx | hx
          · exact .inl hx
          · exact .inr (.inr (.inr hx))
          · exact .inr (.inr (.inl (.inr (.inr ⟨b, .inl hb, hin⟩))))
          · exact .inr (.inl hx)
          · exact .inr (.inr (.inl (.inl hx)))
          · exact .inr (.inr (.inl (.inr (.inl (hW q hx)))))
          · exact .inr (.inr (.inl (.inr (.inl (hT q hx)))))
        · rcases M.own q hq with hx | hx | ⟨b, hb, hin⟩
          · exact .inl hx
          · exact .inr (.inl hx)
          · exact .inr (.inr (.inr (.inr ⟨b, .inl hb, hin⟩)))
        · rw [hd]; exact so.got
      own := fun q hq ↦ more (M.own q hq)
      live := fun b hb ↦ by
        by_cases hl : b ∈ e.σ0.live
        · exact .inl hl
        · exact .inr fun i hi ↦ more (M.new b hb hl _ (ProverX64V3Clmul.Hints.inRange_off0 hi))
      keeps := fun b hb hn ↦ M.live b hb fun hx ↦ hn (.inl hx)
      df := hdf
      hole := fun q hq hn ↦ by
        rw [hd]
        exact M.hole q hq hn
      state := by rw [hd]; exact hs
      grow := held
      next := held
      nextFrees := fun b ⟨hb, hm⟩ ↦ (grow hb hm).imp (fun ⟨h1, h2⟩ ↦ h2.imp_right fun h2 ↦ ⟨h1, h2⟩) fun h1 i hi ↦
        more (h1 _ (ProverX64V3Clmul.Hints.inRange_off0 hi)) }
  · rw [hd, ← F.num]
    exact c.E.topo _ (c.virt st.data.dmem) _ so.pool
  · refine h.apart.2.imp_of_mem fun {a b} ha hb hab hx ↦ ?_
    subst hx
    exact not_inRange_both hab (h.apart.1 a ha) (h.apart.1 a ha) (ProverX64V3Clmul.Pool.FinishCall.inRange_first (pos ha))
      (ProverX64V3Clmul.Pool.FinishCall.inRange_first (pos ha))
  · have hl := so.live_of_lv hb
    refine ProverAsm.Commit.X64.not_inRange_of_apart' (so.stackLive b hl) (so.apart.2.2 b hl).2.1 so.stack_noWrap (ProverX64V3Clmul.Hints.inRange_off0 hi) ?_
    unfold scratchRet at hsc
    rw [show rspOf c.m0 = rspOf e.m0 by rw [F.regs]; rfl, F.stack]
    exact hsc
  · unfold Ctx.Run' at hrun
    rwa [F.plan, F.num, F.start] at hrun
  · unfold Ctx.ma Ctx.ra Ctx.la Ctx.res at hr'
    simp only [hr, F.plan, F.prog, F.num, F.start, F.steps, F.kit] at hr'
    rw [hd]
    exact hr'

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Ret.shared
