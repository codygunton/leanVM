module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceReal
import ProverAsm.Heavy

/-!
# The shared memory at a call of `segments::run` with few shared reads (x86-64)

`CallShare.sub`: what the call says of the pool and of the image holds for fewer shared reads.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

public section

/-- **The shared memory at the call, for fewer shared reads.** -/
theorem CallShare.sub [Host] {tb cell : BitVec 64} {off S T : Nat} {σs r : RtState} {ms d : MachineData} {G R R' : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr}
    {bl : List Region} (h : CallShare tb cell off σs ms G S T r t d R bl) (hs : ∀ q, R' q → R q) : CallShare tb cell off σs ms G S T r t d R' bl :=
  have ro : ∀ q, CallRo R' d q → CallRo R d q := fun q hq ↦ hq.imp_right (·.imp_left (hs q))
  { h with
    pool :=
      have ⟨H, h1, h2⟩ := h.pool
      ⟨H, h1, fun q hq ↦
        have ⟨a, b, c, e, f⟩ := h2 q hq
        ⟨a, b, c, fun hx ↦ e (ro q hx), f⟩⟩
    ro := fun q hq ↦ h.ro q (ro q hq) }

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.CallShare.sub
