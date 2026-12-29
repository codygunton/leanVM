module

public import ProverX64V3Clmul.Execute.SegRun.Top.Rebase
public import ProverX64V3Clmul.Execute.ExecOnce.PoolEnv

/-!
# `segments::run` (x86-64): a context that starts where the pool was set up

`Ctx.rebase` keeps the memory of the call's entry, so what its environment may write holds the statics of the setup, and its facts do not say that a later
dispatch leaves them alone. `Ctx.fresh` starts at the end of the setup, memory included, and its environment writes the pool's own bytes `W'` only. From there
on a call with a cold pool is one with a warm pool.

- `Sofar.toFresh`: nothing was done yet in the new context (from `Sofar.setup`'s conclusion, for `c` the rebased call);
- `Saved.toFresh`: the frame's words.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Execute.ExecOnce (topoEnv segRunFrame)
open ProverX64V3Clmul.Hints (GPowHdr tableNew DlogTableAt)

@[expose] public section

/-- **The same call from the runtime at `σ1` in memory `d`**, its blocks `lv`, `TABLE` at `tb`; its dispatches write `W'`. -/
def Ctx.fresh [Kraken.Labels] (c : Ctx) (σ1 : RtState) (lv : List Region) (tb : Option GPowHdr) (d : DataMem) (W' : BitVec 64 → Prop) : Ctx :=
  { c with σ0 := σ1, m0 := c.virt d, bl0 := lv, tb0 := tb, E := topoEnv W' }

end

public section

variable [Host] {c : Ctx} {W W' : BitVec 64 → Prop} {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem}

/-- **The new context at its start.** `hW'`: no dispatch writes the read-only regions. -/
theorem Sofar.toFresh (so : Sofar c σ lv tb d) (hE : c.E = topoEnv W) (hT : DlogTableAt c.σ0 c.m0.dmem c.tb0)
    (hW' : ∀ q, InRegions statRegions q → ¬ W' q) : Sofar (c.fresh σ lv tb d W') σ lv tb d := by
  have hn : tableNew tb tb = [] := by cases tb <;> rfl
  have rd : ∀ m q, c.E.reads m q = (topoEnv W').reads m q := fun _ _ ↦ by rw [hE]; rfl
  exact
    { inv := so.inv
      apart := so.apart
      same := fun _ _ ↦ rfl
      kept := fun _ _ h ↦ h
      threads := ⟨rfl, rfl⟩
      own := fun _ h ↦ .inl h
      got := so.got
      swap := ⟨fun _ h _ ↦ h, fun b hb ↦ so.live_of_lv ((List.mem_append.1 hb).resolve_right fun h ↦ by
        have h : b ∈ tableNew tb tb := h
        rw [hn] at h
        cases h), fun _ h ↦ .inl h⟩
      handed := fun _ hb ↦ .inl hb
      table := fun t h ↦ by
        obtain ⟨h1, -, h3⟩ := so.table _ hT
        obtain rfl := table_unique h1 h
        exact ⟨h1, fun _ ↦ rfl, h3⟩
      hole := HoleKept.refl _
      pool := by
        have h := so.pool
        rw [hE] at h
        exact h
      stackLive := so.stackLive
      rtPre := so.rtPre
      fresh := fun b hb ↦ ⟨fun h ↦ absurd hb h, id, (so.fresh b hb).2.2.1, fun q hq ↦ (so.fresh b hb).2.2.2 q (cast (rd _ _).symm hq)⟩
      objsOff := so.objsOff
      objsLive := so.objsLive
      reads := fun q hq ↦ so.reads q (cast (rd _ _).symm hq)
      wOk := fun q hq ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := so.wOk q hq
        exact ⟨h1, h2, fun h ↦ h3 (cast (rd _ _).symm h), h4⟩
      tabReads := fun q hq ↦ so.tabReads q (cast (rd _ _).symm hq)
      tabSrc := fun b hb ↦ by
        have h : b ∈ tableNew tb tb := hb
        rw [hn] at h
        cases h
      image := fun q hq ↦ by
        obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := so.image q hq
        have nb : ¬ InRegions c.bl0 q := fun ⟨b, hb, hin⟩ ↦ h4 ⟨b, List.mem_append_right _ hb, hin⟩
        have nf : ¬ (c.σ0.own q ∨ (c.m0.dmem.get? q).isNone ∨ InRegions c.bl0 q) := fun h ↦ h.elim h1 fun h ↦ h.elim (fun h ↦ by
          rw [Option.isNone_iff_eq_none.1 h] at h2
          cases h2) nb
        refine ⟨⟨fun h ↦ nf (so.own q h), by show (d.get? q).isSome; rw [h6]; exact h2, h3, fun ⟨b, hb, hin⟩ ↦ ?_⟩, h5, rfl⟩
        rcases List.mem_append.1 hb with hb | hb
        · exact h4 ⟨b, List.mem_append_left _ hb, hin⟩
        · rcases so.handed b hb with h | ⟨-, -, h⟩
          · exact nb ⟨b, h, hin⟩
          · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
            exact nf (h i hi).1
      dispOff := ⟨hW', fun q hq hr ↦ so.dispOff.2 q hq (cast (rd _ _).symm hr)⟩ }

/-- **The frame's words**, of the new context. -/
theorem Saved.toFresh (h : Saved c d) : Saved (c.fresh σ lv tb d W') d :=
  ⟨h.1, h.2.1, congrArg (wordOf d · 8) (BitVec.sub_add_cancel (rspOf c.m0) 2440#64)⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Sofar.toFresh
