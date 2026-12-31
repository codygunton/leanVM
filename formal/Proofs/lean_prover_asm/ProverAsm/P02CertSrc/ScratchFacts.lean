module

public import ProverAsm.P02CertSrc.TlsFacts
public import ProverAsm.P02CertSrc.FrozenP02
import ProverAsm.Heavy

/-!
# `h_scratch` of the frozen `P02`, from the certificate

**`frozen_scratch_of_facts`** is the hypothesis `h_scratch` of `Frozen.p02_of_facts`: `SCRATCH`'s offset from the thread pointer, of the file
(`OldElf.linkedScratchOff`) and of the old host (`Frozen.hostScratchOff` at `OldElf.mkX64HostExt pinnedSpec (layOld fs ts Xs order) X hX`).
It is `scratch_of_facts` (`TlsFacts.lean`, in main's host) moved to the old host: `SCRATCH`'s `@DTPOFF` label is one of the old layout's
thread-local windows (`dtpoffAddrs`), so both hosts put it at the certificate's address (`Frozen.addr_of_facts`).

It takes the same fact as `scratch_of_facts`: the label has an address in the layout (`Cert.tls_labels`).
-/

namespace ProverAsm.P02CertSrc.Frozen

open NativeRustc.ElfWitness NativeRustcX64 ProverAsm.Runtime

public section

variable {bs : ByteArray} {fs : List FnAt} {ts : List TabAt} {Xs X : List (FlatSec Instr ConstExpr)} {k top : Nat} {order : List Label}

/-- `SCRATCH` is one of the old specification's thread-locals. -/
theorem scratch_tlsSym : scratchLabel ∈ pinnedSpec.tlsSyms := by decide +kernel

/-- Its `@DTPOFF` label is the runtime's. -/
theorem scratch_dtpoff : OldElf.x64DtpoffLabel scratchLabel = scratchDtpoffLabel := by decide +kernel

/-- **`SCRATCH`'s `@DTPOFF` label is in the old label table**, at the certificate's address. -/
theorem scratch_labelTable : (scratchDtpoffLabel, certAddr fs ts Xs scratchDtpoffLabel) ∈ (layOld fs ts Xs order).labelTable pinnedSpec := by
  unfold OldElf.X64ElfLayout.labelTable
  refine List.mem_append_right _ ?_
  show _ ∈ OldElf.proverX64ElfSpec.tlsSyms.map fun s ↦ (OldElf.x64DtpoffLabel s, certAddr fs ts Xs (OldElf.x64DtpoffLabel s))
  rw [← scratch_dtpoff]
  exact List.mem_map.mpr ⟨_, scratch_tlsSym, rfl⟩

/-- **`h_scratch`** of the frozen `P02`: `SCRATCH`'s offset from the thread pointer, of the file and of the old host. `hl`: the label has an
address in the layout (`Cert.tls_labels`). -/
theorem frozen_scratch_of_facts (F : LinkedFileFacts bs fs ts Xs k top) (hX : (layOld fs ts Xs order).structuralOkExt pinnedSpec X = true)
    (hl : (layoutAddr (specOf fs ts) (layOf fs ts) Xs scratchDtpoffLabel).isSome = true) :
    letI : _root_.Host := OldElf.mkX64HostExt pinnedSpec (layOld fs ts Xs order) X hX
    OldElf.linkedScratchOff bs = some hostScratchOff := by
  have hm := scratch_of_facts F F.layout.1 hl
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hl
  have e := addr_of_facts F hX (mem_secLabels_of_layoutAddr ha) scratch_labelTable
  unfold hostScratchOff at hm ⊢
  rw [e]
  exact hm

end

#guard_axioms frozen_scratch_of_facts

end ProverAsm.P02CertSrc.Frozen
