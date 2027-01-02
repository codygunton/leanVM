module

public import ProverAsm.Contract.Prove.LoadedImage
import ProverAsm.Heavy

/-!
# C12.06 `tlsLdRuntimeImageAt` is the caller's obligation, not a theorem

The text takes its TLS module number, the worker's block, the GOT, the PLT, the errno slot and the scratch line as free
parameters; `LoaderAt` supplies none of them (its `tls` field says the offset words are `0`, nothing of a module number).
So the text is false for `moduleId = 0`: `tlsHost` is a host that meets `LoaderAt`'s two label facts, and there `LoaderAt`
holds of the empty image while the conclusion's `0 < moduleId` fails.
-/

namespace Deployment.Runtime.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage

def tprog : Program :=
  [Kraken.Directive.label "__cxa_thread_atexit_impl", Kraken.Directive.label scratchDtpoffLabel]

@[instance_reducible] def tlay : Kraken.Layout tprog :=
  { start := 16, instrSize := fun _ ↦ 1, instrSize_pos := fun _ ↦ by decide, alignSize := fun _ ↦ 0 }

theorem tsize (n : Nat) : (Kraken.Layout.apply tprog tlay).sizeBefore n = 0 := by
  rcases n with _ | _ | n <;>
    simp [Kraken.Executable.sizeBefore, Kraken.Layout.apply, Kraken.Layout.size, tprog,
      List.take_of_length_le, List.mapIdx_cons]

/-- A host with two labels, at address `16`. -/
@[reducible] def tlsHost : Host where
  prog := tprog
  tp := 0
  layout := tlay
  library := .none _ _
  refuses := True
  secs := []
  secs_law := by simp
  addr_determines_offset := fun j k _ ↦ by rw [tsize, tsize]

/-- A worker's thread-local image from the loader's words alone. -/
def TlsLdRuntimeImageAt [Host] (I : Image) (σ : RtState) (worker off moduleId S : Nat)
    (m : MachineData) : Prop :=
  LoaderAt I off m →
  0 < moduleId ∧ σ.tls worker ≠ 0 ∧
  (∀ l ∈ I.tls, WordAt m.dmem (addrOf l) 8 moduleId ∧
    WordAt m.dmem (addrOf l + 8#64) 8 0) ∧
  GotSlots σ m.dmem ∧ PltJmp "__tls_get_addr" ∧ OnceErrnoSlot S m ∧
  (∃ line, ScratchAt m.dmem (scratchCell (σ.tls worker) off) line ∧
    (0 < line.2 → lineBlock line ∈ σ.live) ∧
    ∀ q, InScratch (scratchCell (σ.tls worker) off) line q → ¬ σ.own q) ∧ HoleUnmapped m.dmem

theorem tlabel (l : Label) (hl : l = "__cxa_thread_atexit_impl" ∨ l = scratchDtpoffLabel) :
    (letI := tlsHost; Kraken.label! l) = 16 := by
  letI := tlsHost
  have he : @Host.exe tlsHost = ⟨16, [⟨Kraken.Directive.label "__cxa_thread_atexit_impl", 0⟩,
      ⟨Kraken.Directive.label scratchDtpoffLabel, 0⟩]⟩ := rfl
  have h1 : (Kraken.Executable.labels (@Host.exe tlsHost)).label? l = some 16 := by
    rw [he]
    show (Kraken.Executable.withAddresses _).findSome? _ = some 16
    rcases hl with rfl | rfl <;>
    simp [Kraken.Executable.withAddresses, Kraken.Directive.isLabel, scratchDtpoffLabel]
  have : Kraken.Labels.label? l = some 16 := h1
  simp [Kraken.Labels.label!, this]

/-- No theorem proves `TlsLdRuntimeImageAt` for every parameter. -/
theorem tlsLdRuntimeImageAt_not_provable : ¬ ∀ (h : Host) (I : Image) (σ : RtState) (worker off moduleId S : Nat) (m : MachineData),
    @TlsLdRuntimeImageAt h I σ worker off moduleId S m := by
  intro H
  letI := tlsHost
  let σ0 : RtState := { own := fun _ ↦ False, live := [], tls := fun _ ↦ 0, thr := fun _ ↦ 0, arg := fun _ ↦ 0 }
  have hl : LoaderAt ({} : Image) 16 {fsBase := 0} :=
    { got := fun _ hl ↦ absurd hl List.not_mem_nil
      weak := fun _ hl ↦ absurd hl List.not_mem_nil
      tls := fun _ hl ↦ absurd hl List.not_mem_nil
      scratch := by
        unfold ScratchDtpoff addrOf
        rw [tlabel _ (Or.inr rfl)]
        rfl
      cxa := by
        unfold CxaThreadAtexitLinked
        rw [tlabel _ (Or.inl rfl)]
        decide }
  exact absurd (H tlsHost {} σ0 0 16 0 0 {fsBase := 0} hl).1 (by decide)

#guard_axioms tlsLdRuntimeImageAt_not_provable

end Deployment.Runtime.Target
