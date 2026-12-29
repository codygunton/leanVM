module

public import ProverX64V3Clmul.Execute.ExecOnce.ImageCall
public import ProverX64V3Clmul.Execute.ExecOnce.OnceAll

/-!
# `OnceImage` from the loaded image (x86-64)

`once_in` takes `OnceImage`; `ExecLoaded` gives it (`ExecLoaded.image`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage

public section

/-- **What `execute_once` takes of the image**, from the image as it is loaded. -/
theorem ExecLoaded.image [Host] {Z : BitVec 64 → Prop} {σ0 : RtState} {m0 : MachineData} {tb : BitVec 64} {off : Nat} (h : ExecLoaded Z σ0 m0 tb off) :
    OnceImage Z σ0 m0 tb off where
  once := h.once
  loop := h.loop
  seg := h.seg
  labs := h.labs
  fixed := fun q ⟨r, hr, hq⟩ ↦ h.off q ⟨r, (Image.sub_add_left proveImage execOnly).fixed hr, hq⟩
  errno := h.errno
  site _ _ _ _ _ _ _ _ _ _ hp hI := h.site hp hI

end

#guard_axioms ExecLoaded.image

end ProverX64V3Clmul.Execute.ExecOnce
