module

public import ProverX64V3Clmul.Execute.ExecOnce.ImageCall
public import ProverX64V3Clmul.Execute.ExecOnce.OnceAll
public import ProverX64V3Clmul.Execute.ExecOnce.EnvLookup
import ProverAsm.Heavy

/-!
# `OnceImage` from the loaded image (x86-64)

`once_in` takes `OnceImage`; `ExecLoaded` gives it (`ExecLoaded.image`), and `KeyConst` (`ExecLoaded.key`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage

public section

/-- **What `execute_once` takes of the image**, from the image as it is loaded. -/
theorem ExecLoaded.image [CallShape] [Host] {Z : BitVec 64 → Prop} {σ0 : RtState} {m0 : MachineData} {tb : BitVec 64} {off : Nat} (h : ExecLoaded Z σ0 m0 tb off) :
    OnceImage Z σ0 m0 tb off where
  once := h.once
  loop := h.loop
  seg := h.seg
  labs := h.labs
  fixed := fun q ⟨r, hr, hq⟩ ↦ h.off q ⟨r, (Image.sub_add_left proveImage execOnly).fixed hr, hq⟩
  errno := h.errno
  site _ _ _ _ _ _ _ _ _ _ hp hI := h.site hp hI

/-- **The key of the profile's lookup**, `DBG_PROF`. -/
theorem ExecLoaded.key [Host] {Z : BitVec 64 → Prop} {σ0 : RtState} {m0 : MachineData} {tb : BitVec 64} {off : Nat} (h : ExecLoaded Z σ0 m0 tb off) :
    KeyConst Z σ0 m0 where
  bytes := h.bytes (by decide +kernel)
  noWrap := (cov_label (n := 8) (by decide +kernel)).noWrap h.link
  off := (h.place (cov_label (n := 8) (by decide +kernel))).2

end

#guard_axioms ExecLoaded.image
#guard_axioms ExecLoaded.key

end ProverX64V3Clmul.Execute.ExecOnce
