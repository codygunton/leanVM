import ProverAsm.Runtime.X64.Spawn.TlsLdImage
import ProverAsm.Heavy

/-!
# C12.06: the thread-local storage of a worker, as the loaded image gives it

`tlsLdRuntimeImageAt` is the corrected text; `tlsLdRuntimeImage_of_facts` proves it.
-/

namespace Deployment.C12.Target

section

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage

/-- **C12.06: the image of the thread-local storage that a call of `__tls_get_addr` reads**, for one worker: from the loader's words (`LoaderAt`) and from what the loaded instance supplies (`TlsLdFacts`), each `tls_index` holds the number `moduleId` and the offset
`0`, the worker has a block, the slots of the runtime's functions and of `__errno_location` are there, the worker's scratch cell has its lines, and the reserved hole is unmapped.

A corrected text. Approved on 31 December 2026 by the project's coordinator, on delegation from Cody Gunton.

**Reason.** The first text has the loader's words as its only premise. They record the offset `0` alone and say nothing of the module's number, so the text is false (`tlsLdRuntimeImageAt_not_provable`).

**Weaker**: each part of the conclusion but the offsets is taken from the loaded instance, by name. So the theorem joins these facts and proves none of them; the contract P.03 has to supply them.

**Stronger**: nothing. In particular `moduleId` need not be a number that a loader gave: where the linker removed a `tls_index`, that word is another word of the file. -/
def tlsLdRuntimeImageAt [Host] (I : Image) (σ : RtState) (worker off moduleId S : Nat) (m : MachineData) : Prop :=
  LoaderAt I off m → TlsLdFacts I σ worker off moduleId S m →
  0 < moduleId ∧ σ.tls worker ≠ 0 ∧
  (∀ l ∈ I.tls, WordAt m.dmem (addrOf l) 8 moduleId ∧ WordAt m.dmem (addrOf l + 8#64) 8 0) ∧
  GotSlots σ m.dmem ∧ PltJmp "__tls_get_addr" ∧ OnceErrnoSlot S m ∧
  (∃ line, ScratchAt m.dmem (scratchCell (σ.tls worker) off) line ∧
    (0 < line.2 → lineBlock line ∈ σ.live) ∧
    ∀ q, InScratch (scratchCell (σ.tls worker) off) line q → ¬ σ.own q) ∧ HoleUnmapped m.dmem

theorem tlsLdRuntimeImageAt_holds [Host] (I : Image) (σ : RtState) (worker off moduleId S : Nat) (m : MachineData) :
    Deployment.C12.Target.tlsLdRuntimeImageAt I σ worker off moduleId S m := tlsLdRuntimeImage_of_facts

end

#guard_axioms tlsLdRuntimeImageAt_holds

end Deployment.C12.Target
