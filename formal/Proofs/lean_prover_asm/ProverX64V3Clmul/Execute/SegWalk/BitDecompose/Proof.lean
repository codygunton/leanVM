module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Obs.Own
public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Obs.Base
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64): the contract proved

`spec`: from the entry (`Obs.entry_run`: the value's cell below `MAX_CELLS` or
the error exit 9593), the own test and the observe (`Obs.obs_done`), then from the
observe done the hint read again, the bits' base and the loop (`Obs.obs_run`). The callees'
contracts are hypotheses: `ExecError::new`, `Segment::over`, `grow_one<Event>`, `spread` and
`heap_base::<Segment>`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open LeanVM.Prover (Exec.BitsDest)

public section

/-- **`BitDecompose`'s contract** (`Spec`), its code placed at `k`. -/
theorem spec [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {value : Nat} {bits : Exec.BitsDest} {nbits : Nat}
    (hp : On ρ k c) (hroom : Room ρ c.s 3 1) (hE : ExecErrorNewE ρ c.rt c.S) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S)
    (hSp : SpreadE ρ c.rt c.S) (hHB : HeapBaseE ρ c.rt c.S) (hcs : CacheSound c.s) (H : HandlerPre c)
    (hl2 : HintLocals2 c.m0.dmem c.R c.prog c.pc) (hh : HintAt c.m0.dmem c.q value bits nbits)
    (hnb : nbits ≤ 192) : Spec ρ k c value bits nbits := by
  refine ObsKit.hspec_of ?_
  have HO := Obs.opre H hl2 hh
  refine (Obs.entry_run hp hE HO hnb).bindR fun st h ↦ ?_
  rcases h with ⟨ht, _, hA⟩ | h
  · have B : Obs.BCtx ρ k c value bits nbits := ⟨hp, hE, hO, hG, hSp, hHB, hcs, HO, ht, hnb, hroom⟩
    refine (Obs.obs_done hp hO hG (Obs.lpre HO ht) hA).bindR fun st2 h2 ↦ ?_
    rcases h2 with ⟨_, h2⟩ | h2
    · exact Obs.obs_run B h2
    · exact .done _ (.inr (.inr h2))
  · exact .done _ h

end

#guard_axioms spec

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose
