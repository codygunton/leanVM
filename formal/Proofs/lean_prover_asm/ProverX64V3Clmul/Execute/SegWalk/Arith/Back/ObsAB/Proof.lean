module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.B6
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: `ObsABSpec` proved

`obs_ab_spec`: `written(a)` from its entry (`written_a`) to `J`, then `written(b)` from `J`
(`from_J`) through its cells' cuts to `get(k)`'s entry or `reads`'. `Segment::over`'s contract
and `grow_one<Event>`'s are hypotheses.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Segments (SegMem inRange)

public section

variable [Host] {ρ : RunCfg} {k : Nat}

/-- **`written(a)`, `written(b)`'s contract** (`ObsABSpec`), the code placed at `k`. -/
theorem obs_ab_spec (hR : ρ.Ok) (hFu : ρ.Full) {c : OpCtx} (hIn : HIn ρ c.toHCtx) (hp : Placed code k) (hO : OverE ρ c.rt c.S) {align : Nat}
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32
      align c.rt c.S) : ObsABSpec ρ k c := by
  intro aa ab ac s m e H hF hsr hroom hpre he
  let r : PC := ⟨c, aa, ab, ac, s, m⟩
  have P : r.Pre := ⟨H, hF, hpre⟩
  have Y : r.Run ρ := ⟨hR, hFu, hIn, hsr, hroom⟩
  have hB : ∃ B, B.i = e ∧ (B = E1 ∧ inRange r.s.seg.own.1 r.aa = true ∨
      B = E2 ∧ inRange r.s.seg.own.1 r.aa = false) := by
    rcases he with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact ⟨E1, rfl, .inl ⟨rfl, h⟩⟩
    · exact ⟨E2, rfl, .inr ⟨rfl, by simpa using h⟩⟩
  obtain ⟨B, hBi, hB⟩ := hB
  have hCB : ∀ {g' st'}, AtP k r CB (QCB r) g' st' → Eventually ρ.tr (TX ρ k r) st' :=
    fun hA ↦ from_CB Y hp hG P hA fun hev hA' ↦ from_GB0 Y hp P hev hA'
  have hA := written_a (k := k) Y hp hO hG P hB
  rw [hBi] at hA
  exact hA.bindR fun st h ↦ h.elim
    (fun ⟨g, hJ⟩ ↦ from_J Y hp hO P hJ (fun h1 ↦ from_PB1 Y hp P h1 fun h2 ↦ from_CB1 Y hp P h2)
      (fun h1 ↦ from_PB2 Y hp P h1 hCB) fun h1 ↦ from_OB Y hp P h1 hCB)
    fun h ↦ .done _ (.inr (.inr h))

end

#guard_axioms obs_ab_spec

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
