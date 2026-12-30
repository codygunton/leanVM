module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Obs.Tail
public import ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Put.Run
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `FieldLimbs` handler (x86-64): its contract

`spec`: from the handler's entry (directive 843) under `HandlerPre`, the hint's fields (`HintAt`)
and the loop's locals (`HintLocals2`), `Spec` (`PutEach.HSpec` of `fieldLimbsM`), given its
callees' contracts:

- the value's cell past `MAX_CELLS`: the error exit 9593 (`Obs.entry_run`);
- else the observe (`Obs.obs_done`), the hint again and the run of `len` cells past `MAX_CELLS`:
  the error exit 9593 (`Obs.obs_tail`);
- else the puts of the word's limbs to the next hint (`limbs_run`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FieldLimbs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Obs (fs entry_run obs_done lpre TCtx obs_tail)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {value base len : Nat}

/-- **`ObsKit`'s precondition** from the handler's, the loop's locals and the hint's fields. -/
theorem opre (H : HandlerPre c) (hl2 : HintLocals2 c.m0.dmem c.R c.prog c.pc)
    (hh : HintAt c.m0.dmem c.q value base len) : ObsKit.OPre c 16 (fs value base len) where
  toHandlerPre := H
  locals2 := hl2
  fields f hf := by
    obtain ⟨hv, hb, hn⟩ := hh
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨hv, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨hb, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨hn, by dsimp only; omega, by dsimp only; omega⟩
  nLe := by decide

/-- **`FieldLimbs`'s contract**, its code placed at `k`: from its entry (directive 843),
`PutEach.HSpec` of `fieldLimbsM`. -/
theorem spec (hp : On ρ k c) (hroom : Room ρ c.s 2 1) (hE : ExecErrorNewE ρ c.rt c.S) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S)
    (hSp : SpreadE ρ c.rt c.S) (H : HandlerPre c) (hl2 : HintLocals2 c.m0.dmem c.R c.prog c.pc)
    (hh : HintAt c.m0.dmem c.q value base len) (hlen : 1 ≤ len ∧ len ≤ 3) : Spec ρ k c value base len := by
  have HO := opre H hl2 hh
  refine ObsKit.hspec_of ((entry_run hp hE HO hlen).bindR fun st h ↦ ?_)
  rcases h with ⟨hge, hpc, hEo, hR⟩ | ⟨ht, g, hA⟩ | hst
  · exact .done _ (.inr (.inl ⟨9593, by decide, hpc, _, _, c.s, fl_cell_err hge, rfl, hEo,
      fun _ ↦ hR⟩))
  · have T : TCtx ρ k c value base len := ⟨hp, hE, HO, ht⟩
    have hl : len < 2 ^ 32 := lt_of_lt_of_eq (FrameAddress.wordAt_lt T.w12) (by decide)
    refine (obs_done hp hO hG (lpre HO ht) hA).bindR fun st' h' ↦ ?_
    rcases h' with ⟨_, hB⟩ | h'
    · refine (obs_tail T hB).bindR fun st2 h2 ↦ ?_
      rcases h2 with hD | ⟨hbl, hL⟩
      · exact .done _ hD
      · refine (limbs_run hp hO hG hSp T.H.toHFrame T.H.sites (ProverAsm.Model.Segments.SegMem.observe_ranges _ _)
          (hroom.uses (n := 1) (r := 1) (j := 0) (.observe _ _)) hbl hl hlen.2 hL).monoR fun st3 h3 ↦ ?_
        rcases h3 with ⟨hpc, hN⟩ | h3
        · exact .inl ⟨hpc, _, fl_ok T.ht hbl, hN⟩
        · exact .inr (.inr h3)
    · exact .done _ (.inr (.inr h'))
  · exact .done _ (.inr (.inr hst))

end

#guard_axioms spec

end ProverX64V3Clmul.Execute.SegWalk.FieldLimbs
