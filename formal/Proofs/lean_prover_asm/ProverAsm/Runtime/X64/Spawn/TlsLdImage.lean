module

public import ProverAsm.Contract.Prove.LoadedImage
import ProverAsm.Heavy

/-!
# C12.06: the TLSLD call route, from the facts that the loaded instance supplies

The first fixed text `tlsLdRuntimeImageAt` took the TLS module number, the worker's block, the GOT and PLT slots, the errno slot
and the scratch line as bare parameters, and `LoaderAt` gives none of them (`TlsLdCounter`). `TlsLdFacts` names exactly what
the loaded instance (P.03) must supply for one worker; `tlsLdRuntimeImage_of_facts` derives the old conclusion from
`LoaderAt` and them. Nothing here proves the facts.

**`moduleId` need not be the loader's module number.** The structure asks only for a positive number that is the first word at
each label of `I.tls`. Where the linker relaxed the route and removed the `tls_index`, that word is another word of the file, and
the structure can still hold. So it is no fact on the loader's numbering of modules.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- **What the loaded instance supplies for the TLSLD route of worker `worker`**, with the image `I`, the runtime at `σ`, the
`@DTPOFF` of `SCRATCH` `off`, the stack budget `S` of the errno call, the memory of `m`. -/
structure TlsLdFacts [Host] (I : Image) (σ : RtState) (worker off moduleId S : Nat) (m : MachineData) : Prop where
  /-- The first word of each consumed `tls_index`: the prover module's number, unless the linker relaxed the route (see above). -/
  module : 0 < moduleId
  moduleWord : ∀ l ∈ I.tls, WordAt m.dmem (addrOf l) 8 moduleId
  /-- The worker's block of thread-local storage is named by the runtime. -/
  block : σ.tls worker ≠ 0
  /-- The GOT slots of the runtime's functions, off the runtime's memory, and the live blocks apart from them. -/
  got : GotSlots σ m.dmem
  /-- The procedure linkage table's entry of `__tls_get_addr` jumps to its slot's function. -/
  plt : PltJmp "__tls_get_addr"
  /-- The slot of `__errno_location`, mapped and off the call's stack. -/
  errno : OnceErrnoSlot S m
  /-- The worker's scratch cell, with its lines: live if any, and not the runtime's. -/
  scratch : ∃ line, ScratchAt m.dmem (scratchCell (σ.tls worker) off) line ∧
    (0 < line.2 → lineBlock line ∈ σ.live) ∧
    ∀ q, InScratch (scratchCell (σ.tls worker) off) line q → ¬ σ.own q
  /-- The reserved hole is unmapped. -/
  hole : HoleUnmapped m.dmem

/-- **The TLSLD route's image**, the old conclusion: with the loader's words, the module number at each consumed `tls_index`
and its offset word `0`, and the rest of `TlsLdFacts`. -/
def TlsLdImage [Host] (I : Image) (σ : RtState) (worker off moduleId S : Nat) (m : MachineData) : Prop :=
  0 < moduleId ∧ σ.tls worker ≠ 0 ∧
  (∀ l ∈ I.tls, WordAt m.dmem (addrOf l) 8 moduleId ∧ WordAt m.dmem (addrOf l + 8#64) 8 0) ∧
  GotSlots σ m.dmem ∧ PltJmp "__tls_get_addr" ∧ OnceErrnoSlot S m ∧
  (∃ line, ScratchAt m.dmem (scratchCell (σ.tls worker) off) line ∧
    (0 < line.2 → lineBlock line ∈ σ.live) ∧
    ∀ q, InScratch (scratchCell (σ.tls worker) off) line q → ¬ σ.own q) ∧ HoleUnmapped m.dmem

/-- **The old conclusion from the loader's words and the loaded instance's facts.** -/
theorem tlsLdRuntimeImage_of_facts [Host] {I : Image} {σ : RtState} {worker off moduleId S : Nat} {m : MachineData}
    (hL : LoaderAt I off m) (F : TlsLdFacts I σ worker off moduleId S m) :
    TlsLdImage I σ worker off moduleId S m :=
  ⟨F.module, F.block, fun l hl ↦ ⟨F.moduleWord l hl, hL.tls l hl⟩, F.got, F.plt, F.errno, F.scratch, F.hole⟩

end

#guard_axioms tlsLdRuntimeImage_of_facts

end ProverAsm.Runtime
