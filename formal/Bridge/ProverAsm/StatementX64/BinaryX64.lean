module

public import Bridge.ProverAsm.StatementX64.Prove
public import Bridge.ProverAsm.StatementX64.Rodata
public import Bridge.Elf.X64.BinaryBridge

/-!
# Linked-ELF statement for the x86-64 prover pin

`proverX64ElfSpec`: the pinned prover's ingested functions (`proverFunctions`), the read-only tables
the contracts state (`proverRodata`), the relocated read-only tables, the contracts' vtables and the
ingested functions' jump tables among them (`proverRelro`), the writable statics the ingested code
names (`proverData`), no GOT slot checked against a symbol (the runtime's slots are `RuntimeOk`'s
hypotheses), the labels the ingested code, the relocated tables and the statics name outside them
unresolved (`proverExtern`).

`LinkedElfTheorems`: for every raw ELF64 file that `verifyX64Elf` accepts against it and every runtime `X`
beside its checked sections, the `Host` that `mkX64HostExt` builds puts each table's label at its address in
the layout, the stop entries are told apart and the environmental sites are the code's actual calls, and the
end statements hold there with their placement hypothesis discharged. `LinkedRuntimeInstance`: what makes an
`X` an instance of the actual linked process, against the same ELF and layout (CHECKED versus EXTENSION
labels, each external label's binding, no spurious stop). Whether the end statements are non-vacuous on the
linked host is NOT ESTABLISHED.
-/

@[expose] public section

namespace ProverAsm.Statement.X64

open NativeRustc NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Statement

/-- Binary ELF64 specification of the x86-64 prover pin. -/
def proverX64ElfSpec : X64ElfSpec where
  codeFns := proverFunctions
  rodataSecs := proverRodata
  gotSyms := []
  hiddenSyms := []
  allowExt := fun l ↦ proverExtern.contains l
  relroSecs := proverRelro
  dataSecs := proverData

/-- **The end statements on a linked ELF, for every runtime placed beside it.** For any ELF64 byte array
`elfBytes` and layout `lay` that `verifyX64Elf` accepts against `proverX64ElfSpec`, and any further
sections `X` (the runtime's code and data: the C library, the loader's `__tls_get_addr`, std's
functions the ingested code calls) that fit beside the checked sections without redefining a checked
byte or label (`structuralOkExt`), the `Host` that `mkX64HostExt` builds puts each table of
`proverRodata` and of `proverRelro`, and each static of `proverData`, at its address in `lay`, and
`leanvm_prover_prove` and `leanvm_prover_execute` meet `ProveCorrect`'s and `ExecuteCorrect`'s
conclusions there.

`X` is quantified universally, once, for both entries. This does NOT verify the actual runtime of the
linked process: quantifying over `X`, or exhibiting some witness `X`, says nothing of the real C library,
loader or kernel. The real process is an instance only through `LinkedRuntimeInstance` (each external
label bound against the same ELF and layout by lane A's executable checks) and the runtime's contracts as
the trusted assumption about that runtime (`TCB-runtime.md`). With `X = []` the runtime's labels are
unresolved; that the premises can be met on the linked host is NOT ESTABLISHED (F1 may refute them).

(S) `raw_vec::handle_error`'s address is no other stop entry's, so `AtAllocFailure`'s RDI guard tells its
`AllocError` arm from every other listed stop; (S*) no ingested function's entry other than a stop entry is
at a stop entry's address, so no checked call target is a spurious stop; (R) each environmental site is the
call directive of the placed code that pushes `label! ret − back`, one step from it reaching the site's
entry (decision 14 (c)).

Its proof uses only the structural part of acceptance (`verifyX64Elf_layout`), as
`VmAsm.Statement.BinaryX64.LinkedElfVerifyConfined`'s does: that the bytes of `elfBytes` decode to
these programs at these addresses, and the checks of the tables' bytes, are executable checks of
`verifyX64ElfBytes` (`check-linked-elf-prover-x64`) that no theorem uses. -/
def LinkedElfTheorems (S Sw frames : Nat) : Prop :=
  ∀ (elfBytes : ByteArray) (lay : X64ElfLayout)
    (_hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ())
    (X : List (FlatSec Instr ConstExpr)) (hX : lay.structuralOkExt proverX64ElfSpec X = true),
    letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
    (∀ j (hj : j < proverRodata.length),
      Kraken.label! proverRodata[j].1 = Int64.ofNat (lay.rodataAddrs.getD j 0)) ∧
    (∀ j (hj : j < proverRelro.length),
      Kraken.label! proverRelro[j].1 = Int64.ofNat (lay.relroAddrs.getD j 0)) ∧
    (∀ j (hj : j < proverData.length),
      Kraken.label! proverData[j].1 = Int64.ofNat (lay.dataAddrs.getD j 0)) ∧
    (∀ l ∈ envStopEntries.tail, Kraken.label! handleErrorLabel ≠ Kraken.label! l) ∧
    (∀ s ∈ ProverAsm.Runtime.stopEntries ++ envStopEntries, ∀ f ∈ proverFunctions,
      f.1 ∉ ProverAsm.Runtime.stopEntries ++ envStopEntries → Kraken.label! f.1 ≠ Kraken.label! s) ∧
    (∀ s ∈ envSites, ∃ k,
      Host.prog[k]? = some (.instr (.regular .W64 .W64
        (.call (.rel (.sub (.label s.entry) .after_current_instruction))))) ∧
      Host.addrOf (k + 1) = Kraken.label! s.ret - Int64.ofNat s.back ∧
      ∀ st : MachineState, st.pc = Host.addrOf k →
        8 ≤ (rspOf st.data).toNat → Mapped st.data.dmem (rspOf st.data - 8#64) 8 →
        step1 Host.exe st (fun st' ↦ AtEnvSite st' s)) ∧
    ProveCorrectOn S Sw (S + frames) ∧ ExecuteCorrectOn S Sw (S + frames)

/-- The labels a linked prover's host must resolve outside the checked sections: those the ingested
code and the relocated tables name outside them (`proverExtern`), the runtime's functions the contracts
name (`runtimeSyms`), and the stop entries, including labels that appear only in premises
(`stopEntries`, `envStopEntries`). The `tls_index` and `@DTPOFF` labels are not among them: on the linked
ELF the accesses are relaxed, and their phantom windows (`lay`, decision 20 piece 5) are model-only, not
targets of the process. -/
def proverLinkedExtLabels : List Label :=
  proverExtern ++ ProverAsm.Runtime.runtimeSyms ++ ProverAsm.Runtime.stopEntries ++ envStopEntries

/-- The stop entries: the panic and abort entries and the environmental stops. -/
def proverStops : List Label := ProverAsm.Runtime.stopEntries ++ envStopEntries

/-- The CHECKED labels: those the checked sections define (the ingested code, the tables, the GOT slots of
`lay`, the statics), at the addresses the accepted ELF gives. -/
def proverCheckedLabels (lay : X64ElfLayout) : List Label := progLabels (lay.flatProg proverX64ElfSpec)

/-- The EXTENSION labels: those the further sections `X` define. -/
def extensionLabels (X : List (FlatSec Instr ConstExpr)) : List Label := progLabels (X.flatMap (·.prog))

/-- The MODEL-ONLY labels of a runtime: the unrelaxed thread-local access's `__tls_get_addr`, its
procedure linkage table stub and its GOT slot. The linked process runs the relaxed form (`mov %fs:0,%rax`)
and never reaches them; their agreement with it is trusted evidence (the `LoaderTls` row), not a binding. -/
def proverModelOnlyLabels : List Label :=
  ["__tls_get_addr", "__tls_get_addr@PLT", gotLabel "__tls_get_addr"]

/-- The stop entries the linked ELF imports (undefined in its `.symtab`): the loader binds them. -/
def proverImportedStops : List Label := ["abort", "_Unwind_Resume"]

/-- **The concrete instantiation obligation**: `X` is an instance of the actual linked process of `elfBytes`
at the accepted layout `lay`, judged against that same ELF and layout. Each of `proverLinkedExtLabels`
(every external reference, the stop entries and the labels that appear only in premises included) is
either CHECKED (defined by `lay`'s sections, at the ELF's address) or an EXTENSION label of `X`, bound by
its class:
- the ELF defines it (`x64ExtTargets`, lane A: its one `.symtab` address, link-time coordinates, so the one
  load bias of the PIE moves it with the checked sections): `X` puts it exactly there, below `2^63` (no
  truncation by `Int64.ofNat`), and the checked edges to it are verified (`x64ExtEdgesOk`: call, jump and
  conditional-jump targets; RIP-relative data operands remain an unverified class);
- the ELF does not define it: a runtime symbol, a stop entry the ELF imports, or a model-only label. This arm
  only CLASSIFIES: it does NOT bind such a label to its ACTUAL runtime address in the loaded process
  (`x64GotEvidenceOk` checks that the GOT slot's relocation names the symbol, in RELRO, under BIND_NOW, and
  `GotSlots` states that the slot holds the model's `label! l`; neither ties `label! l` to the address the
  loader resolves). That external correspondence is a NAMED MISSING OBLIGATION (ledger: "F2 external
  correspondence of loader-bound labels"), and the claim here is narrowed to it.
No label of `X` other than a stop entry is at a stop entry's address, and the only instruction at a stop
entry's address is the first one after that entry's own label, with only assembler-local labels (`.L…`)
between (so no checked or extension non-stop instruction is a spurious stop, a trailing zero-byte stop label
at the next section's start included). The statement does not take it as a premise: it is what a
non-vacuity witness and the correspondence claim must meet. MISSING: its proof of consumption (that an `X`
meeting it with the joint witness's state satisfies `LinkedElfTheorems`' premises at the ELF's real
targets), and the coverage lemma that every label the ingested code references is checked or in
`proverExtern` (from `x64ExtEdgesOk` and the decoder's `allowExt` rule). The three functions are lane A's
(`prover-fv/a-decoderext3-held`, DecoderExt3), not in this base. -/
def LinkedRuntimeInstance (elfBytes : ByteArray) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr))
    (hX : lay.structuralOkExt proverX64ElfSpec X = true) : Prop :=
  letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
  x64ExtEdgesOk proverX64ElfSpec elfBytes lay = true ∧
  x64GotEvidenceOk proverX64ElfSpec elfBytes lay = true ∧
  (∀ l ∈ proverLinkedExtLabels, l ∈ proverCheckedLabels lay ∨ l ∈ extensionLabels X) ∧
  (∀ l ∈ proverLinkedExtLabels, l ∈ extensionLabels X → ∀ a,
    x64ExtTargets proverX64ElfSpec elfBytes lay l = some a →
      a < 2 ^ 63 ∧ Kraken.Labels.label? l = some (Int64.ofNat a)) ∧
  (∀ l ∈ proverLinkedExtLabels, l ∈ extensionLabels X →
    x64ExtTargets proverX64ElfSpec elfBytes lay l = none →
      l ∈ ProverAsm.Runtime.runtimeSyms ∨ l ∈ proverImportedStops ∨ l ∈ proverModelOnlyLabels) ∧
  (∀ l ∈ extensionLabels X, ∀ s ∈ proverStops, l ∉ proverStops → Kraken.label! l ≠ Kraken.label! s) ∧
  ∀ s ∈ proverStops, ∀ k (i : Instr), Host.prog[k]? = some (.instr i) → Host.addrOf k = Kraken.label! s →
    ∃ j < k, Host.prog[j]? = some (.label s) ∧
      ∀ i', j < i' → i' < k → ∃ l', Host.prog[i']? = some (.label l') ∧ l'.startsWith ".L"

end ProverAsm.Statement.X64

end
