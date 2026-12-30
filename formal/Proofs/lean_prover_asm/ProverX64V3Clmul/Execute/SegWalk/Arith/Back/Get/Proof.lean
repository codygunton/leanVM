module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.C3
import ProverAsm.Heavy

/-!
# `MUL`'s `get(k)`, the zero test, `get(c)` (x86-64): `GetSpec` proved

`get_spec`: from 7713 under `KPre`, `get(k)` (`from_KE` through its cells' cuts, `K1` to `K3`),
the zero test (the zero's path at 10497), then `get(c)` (`from_CE` through its cells' cuts, `C1`
to `C3`) to the quotient's entry (8641). `Segment::over`'s contract and `grow_one<Event>`'s are
hypotheses.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ObsAB (PC AtP)

public section

variable [Host] {ρ : RunCfg} {k : Nat}

/-- **`get(k)`, the zero test, `get(c)`'s contract** (`GetSpec`), the code placed at `k`. -/
theorem get_spec (hR : ρ.Ok) (hFu : ρ.Full) {c : OpCtx} (hIn : HIn ρ c.toHCtx) (hp : Placed code k) (hO : OverE ρ c.rt c.S) {align : Nat}
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32
      align c.rt c.S) : GetSpec ρ k c := by
  intro aa ab ac s ha m H hF hsr hroom hK
  let r : PC := ⟨c, aa, ab, ac, s, m⟩
  have P : r.Pre := ⟨H, hF, ⟨hK.toMulMid, hK.r10⟩⟩
  have Y : r.Run ρ := ⟨hR, hFu, hIn, hsr, hroom⟩
  have hCV : ∀ {g st}, AtP k r CV (QCV r ha) g st → Eventually ρ.tr (TG ρ k r ha) st :=
    fun hA ↦ from_CV Y hp hG P hA fun hev h ↦ from_CG0 Y hp P h fun h' ↦ from_CGS Y hp P hev h'
  have hCE : ∀ {g st}, AtP k r CE (QCE r ha) g st → Eventually ρ.tr (TG ρ k r ha) st :=
    fun hA ↦ from_CE Y hp P hA (fun h ↦ from_CO Y hp P h fun h' ↦ from_CC Y hp P h')
      fun h ↦ from_CT Y hp hO P h (fun h' ↦ from_CS Y hp P h' hCV) fun h' ↦ from_CR Y hp P h' hCV
  have hKZ : ∀ {g st}, AtP k r KZ (QKZ r ha) g st → Eventually ρ.tr (TG ρ k r ha) st :=
    fun hA ↦ from_KZ Y hp P hA hCE
  have hKV : ∀ {g st}, AtP k r KV (QKV r ha) g st → Eventually ρ.tr (TG ρ k r ha) st :=
    fun hA ↦ from_KV Y hp hG P hA hKZ hCE fun hev h ↦ from_KG0 Y hp P h fun h' ↦
      from_KGS Y hp P hev h' hKZ
  exact from_KE Y hp P (entry_KE (k := k) P hK) (fun h ↦ from_KO Y hp P h fun h' ↦ from_KC Y hp P h' hKZ hCE)
    fun h ↦ from_KA Y hp hO P h (fun h' ↦ from_KS Y hp P h' hKV) fun h' ↦ from_KR Y hp P h' hKV

end

#guard_axioms get_spec

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get
