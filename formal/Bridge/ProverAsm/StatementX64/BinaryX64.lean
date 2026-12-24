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
unresolved
(`proverExtern`). `LinkedElfTheorems`: for every raw ELF64 file that `verifyX64Elf` accepts against
it, the `Host` that `mkX64Host` builds puts each table's label at its address in the layout, and the
end statements hold there with their placement hypothesis discharged.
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
loader or kernel. The real process is an instance only through `LinkedRuntimeBound` (each external label
at the ELF's actual target, the targets from lane A's executable checks) and the runtime's contracts as
the trusted assumption about that runtime (`TCB-runtime.md`). With `X = []` the runtime's labels are
unresolved, and `RuntimeOk` can be neither witnessed nor refuted there.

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
    ProveCorrectOn S Sw (S + frames) ∧ ExecuteCorrectOn S Sw (S + frames)

/-- The labels a linked prover's host must resolve outside the checked sections: those the ingested
code and the relocated tables name outside them (`proverExtern`), the runtime's functions the contracts
name (`runtimeSyms`), and the stop entries, including labels that appear only in premises
(`stopEntries`, `envStopEntries`). The `tls_index` and `@DTPOFF` labels are not among them: on the linked
ELF the accesses are relaxed, and their phantom windows (`lay`, decision 20 piece 5) are model-only, not
targets of the process. -/
def proverLinkedExtLabels : List Label :=
  proverExtern ++ ProverAsm.Runtime.runtimeSyms ++ ProverAsm.Runtime.stopEntries ++ envStopEntries

/-- **The concrete instantiation obligation** for a runtime `X` beside an accepted layout `lay`, against
the targets `tgt` of the linked process: every external label (`proverLinkedExtLabels`, the stop entries
and the premises' labels included) is defined in `X` at its actual target in the linked ELF (`tgt l`, its
`.symtab` address, or the value the eager-binding loader writes in its GOT slot for the runtime's
functions; `tgt` is to be the value lane A's executable checks compute: the external-target check and
`extGotSyms`), and no external label other than a stop entry is at a stop entry's address (no spurious
stop: a runtime whose code put `AtStop` at a non-stop function would make a stop vacuous). It is a
requirement on the witness and on the correspondence claim, not a premise of `LinkedElfTheorems`; model-
only sections of `X` (the unrelaxed `__tls_get_addr` stub and its slot that the relaxed process does not
run) are not bound by it, and their agreement with the relaxed instructions stays trusted evidence. -/
def LinkedRuntimeBound (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr))
    (hX : lay.structuralOkExt proverX64ElfSpec X = true) (tgt : Label → Option Nat) : Prop :=
  letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
  (∀ l ∈ proverLinkedExtLabels, ∃ a, tgt l = some a ∧ Kraken.Labels.label? l = some (Int64.ofNat a)) ∧
  ∀ l ∈ proverLinkedExtLabels, ∀ s ∈ ProverAsm.Runtime.stopEntries ++ envStopEntries,
    l ∉ ProverAsm.Runtime.stopEntries ++ envStopEntries → Kraken.label! l ≠ Kraken.label! s

end ProverAsm.Statement.X64

end
