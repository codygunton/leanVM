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

/-- **The end statements on a linked ELF.** For any ELF64 byte array `elfBytes` and layout `lay` that
`verifyX64Elf` accepts against `proverX64ElfSpec`, the `Host` that `mkX64Host` builds from the
ingested functions and `lay` puts each table of `proverRodata` and of `proverRelro`, and each static
of `proverData`, at its address in `lay`, and `leanvm_prover_prove` and `leanvm_prover_execute` meet `ProveCorrect`'s and
`ExecuteCorrect`'s conclusions there.

Its proof uses only the structural part of acceptance (`verifyX64Elf_layout`), as
`VmAsm.Statement.BinaryX64.LinkedElfVerifyConfined`'s does: that the bytes of `elfBytes` decode to
these programs at these addresses, and the checks of the tables' bytes, are executable checks of
`verifyX64ElfBytes` (`check-linked-elf-prover-x64`) that no theorem uses. -/
def LinkedElfTheorems (S Sw frames : Nat) : Prop :=
  ∀ (elfBytes : ByteArray) (lay : X64ElfLayout)
    (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ()),
    letI : Host := mkX64Host proverX64ElfSpec lay (verifyX64Elf_structuralOk hok)
    (∀ j (hj : j < proverRodata.length),
      Kraken.label! proverRodata[j].1 = Int64.ofNat (lay.rodataAddrs.getD j 0)) ∧
    (∀ j (hj : j < proverRelro.length),
      Kraken.label! proverRelro[j].1 = Int64.ofNat (lay.relroAddrs.getD j 0)) ∧
    (∀ j (hj : j < proverData.length),
      Kraken.label! proverData[j].1 = Int64.ofNat (lay.dataAddrs.getD j 0)) ∧
    ProveCorrectOn S Sw (S + frames) ∧ ExecuteCorrectOn S Sw (S + frames)

/-- **The pinned prover's functions are apart on a linked ELF**: two ingested functions (`proverFunctions`)
that begin with labels `l ≠ l'` and each hold an instruction are at different addresses on the `Host`
that `mkX64Host` builds from any layout `verifyX64Elf` accepts (`verifyX64Elf_codeHeads_ne`). Decision
14 (c)'s stop entries are such functions (`process::abort` and `panic_fmt` ingested for their labels),
so a linked ELF tells `raw_vec::handle_error` from every other stop entry. -/
theorem distinctEntries_of_verify {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ()) {i j : Nat}
    (hi : i < proverFunctions.length) (hj : j < proverFunctions.length) {l l' : Label}
    {rest rest' : Program} (hp : proverFunctions[i].2 = .label l :: rest)
    (hp' : proverFunctions[j].2 = .label l' :: rest') {x x' : Instr}
    (hx : (Kraken.Directive.instr x : Kraken.Directive Instr ConstExpr) ∈ proverFunctions[i].2)
    (hx' : (Kraken.Directive.instr x' : Kraken.Directive Instr ConstExpr) ∈ proverFunctions[j].2)
    (hne : l ≠ l') :
    letI : Host := mkX64Host proverX64ElfSpec lay (verifyX64Elf_structuralOk hok)
    Kraken.label! l ≠ Kraken.label! l' :=
  verifyX64Elf_codeHeads_ne proverX64ElfSpec elfBytes lay hok hi hj hp hp' hx hx' hne

end ProverAsm.Statement.X64

end
