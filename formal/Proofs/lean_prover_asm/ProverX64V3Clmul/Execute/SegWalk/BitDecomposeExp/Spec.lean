module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Obs.Tail
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `BitDecomposeExp` handler (x86-64): its contract

`spec`: from the handler's entry (directive 1039) under `HandlerPre`, the hint's fields (`HintAt`)
and the loop's locals (`HintLocals2`), `Spec` (`PutEach.HSpec` of `bitDecomposeExpM`), given its
callees' contracts and the loop's bound `nbits < 81`:

- the value's cell past `MAX_CELLS`: the error exit 9593 (`Obs.entry_run`);
- else the observe (`Obs.obs_done`), then `NotInK` (10190), `bounded_dlog` and `NotAGPower`
  (10233), the bits' base (9580 on its fault), the loop to the next hint (`Obs.obs_run`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Obs
open ProverX64V3Clmul.Execute.SegWalk.ObsKit (bitsTag bitsOff)
open LeanVM.Prover (Exec.BitsDest)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {value nbits : Nat} {bits : Exec.BitsDest}

/-- **`ObsKit`'s precondition** from the handler's, the loop's locals and the hint's fields. -/
theorem opre (H : HandlerPre c) (hl2 : HintLocals2 c.m0.dmem c.R c.prog c.pc)
    (hh : HintAt c.m0.dmem c.q value bits nbits) : ObsKit.OPre c 24 (fs value bits nbits) where
  toHandlerPre := H
  locals2 := hl2
  fields f hf := by
    obtain ⟨hv, hb, hn⟩ := hh
    have ht : WordAt c.m0.dmem (c.q + 12#64) 4 (bitsTag bits) := by cases bits <;> exact hb.1
    have ho : WordAt c.m0.dmem (c.q + 16#64) 4 (bitsOff bits) := by
      have e : c.q + 16#64 = c.q + 12#64 + 4#64 := by rw [BitVec.add_assoc]; rfl
      rw [e]
      cases bits <;> exact hb.2
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨hv, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨hn, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨ht, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨ho, by dsimp only; omega, by dsimp only; omega⟩
  nLe := by decide

/-- **`BitDecomposeExp`'s contract**, its code placed at `k`: from its entry (directive 1039),
`PutEach.HSpec` of `bitDecomposeExpM`. -/
theorem spec (hp : On ρ k c) (hroom : Room ρ c.s 3 1) (hE : ExecErrorNewE ρ c.rt c.S) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S)
    (hSp : SpreadE ρ c.rt c.S) (hHB : HeapBaseE ρ c.rt c.S) (hcs : CacheSound c.s) (hD : BoundedDlogE ρ c.rt c.S) (H : HandlerPre c) (hl2 : HintLocals2 c.m0.dmem c.R c.prog c.pc)
    (hh : HintAt c.m0.dmem c.q value bits nbits) (hnb : nbits < 81) :
    Spec ρ k c value bits nbits := by
  have HO := opre H hl2 hh
  refine ObsKit.hspec_of ((entry_run hp hE HO).bindR fun st h ↦ ?_)
  rcases h with ⟨hge, hpc, hEo, hR⟩ | ⟨ht, g, hA⟩ | hst
  · exact .done _ (.inr (.inl ⟨9593, by decide, hpc, _, _, c.s, bde_cell_err hge, rfl, hEo,
      fun _ ↦ hR⟩))
  · have T : TCtx ρ k c value bits nbits := ⟨hp, hE, hO, hG, hSp, hHB, hcs, hD, HO, ht, hnb, hroom⟩
    exact (obs_done hp hO hG (lpre HO ht) hA).bindR fun st' h' ↦
      h'.elim (fun ⟨_, hB⟩ ↦ obs_run T hB) fun h ↦ .done _ (.inr (.inr h))
  · exact .done _ (.inr (.inr hst))

end

#guard_axioms spec

end ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp
