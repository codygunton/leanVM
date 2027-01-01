module

public import ProverX64V3Clmul.Execute.SegRun.Top.ReadyCtx
public import ProverX64V3Clmul.Execute.SegRun.Top.AtRet
public import ProverAsm.Contract.Prove.PoolOf
import ProverAsm.Heavy

/-!
# The pool through the passes of `segments::run` (x86-64)

A call `c` of the passes starts with a pool that is set up, or with none and two threads or more (`ReadyCtx.mode`). With a pool, no dispatch of `c` writes `POOL`. With none, `c` has none at each of its points: the walk after a setup is that of the next call, `coldCtx`.

- **`ReadyCtx.poolOf`**: `PoolOf W` goes from the start of `c` to each point of `c` with no job, thus through each pass, and `AtRet.poolOf` to the epilogue (4843);
- **`ColdStart.poolOf`**: it goes over the setup, if the address of the setup's pool is in `W`: so it holds where `coldCtx` starts (2028).

So `PoolOf W` at the start of the call is one more fact of the family `G` of `passes_full_in` (its premise `hcold` by these two), and it holds at 4843.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Hints (GPowHdr)

public section

variable [Host] {I : Image} {cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {e c : Ctx} {P : PoolPlace} {H M W : BitVec 64 → Prop} {σ σ1 : RtState} {lv : List Region} {t : Option GPowHdr}
  {d d1 : DataMem} {line : BitVec 64 × Nat} {st : MachineState}

/-- **The pool stays the same one in the call `c`.** -/
theorem ReadyCtx.poolOf (K : ReadyCtx cell off σs ms e c H M) (so : Sofar c σ lv t d) (hr : ReadsOff c) (A : PoolAt c σ t lv d) (h : PoolOf W c.m0.dmem) : PoolOf W d := by
  rcases K.mode with ⟨hm, -⟩ | ⟨hc, hT⟩
  · exact h.step fun q hq ↦ K.ready.same so (.inr (stat_ready (l := (poolLabel, 16)) (by decide +kernel) hq)) (hm q (.inr (.inl ⟨(poolLabel, 16), by decide +kernel, hq⟩)))
  · rcases A.pool hr with ⟨P0, l, hP, -, -⟩ | ⟨I, off', line, C, -⟩
    · have h1 := (hP.ready.2.2.2.1 hT).2.1 1 Nat.one_pos hT
      rw [so.threads.1] at h1
      exact absurd (hc.threads 1 Nat.one_pos) h1
    · exact .of_uninit C.cold.once

/-- **At the epilogue** (4843). -/
theorem AtRet.poolOf (K : ReadyCtx cell off σs ms e c H M) (hr : ReadsOff c) (h : AtRet c st) (hp : PoolOf W c.m0.dmem) : PoolOf W st.data.dmem :=
  let ⟨_, _, _, _, h1, h2⟩ := h
  K.poolOf h1.base.sofar hr h2 hp

/-- **After the setup** the pool is the one that it gave. -/
theorem ColdStart.poolOf (S : ColdStart I c P σ σ1 off line lv t d d1) (hW : W P.p) : PoolOf W d1 := fun a h1 _ ↦ by
  have hp := (S.pool.ready.1.2.1 S.cold.two).pool.1
  exact (BitVec.eq_of_toNat_eq (h1.2.symm.trans hp.2) : a = P.p) ▸ hW

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtRet.poolOf
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.ColdStart.poolOf
