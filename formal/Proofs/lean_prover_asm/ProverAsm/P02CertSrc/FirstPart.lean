module

public import ProverAsm.Runtime.X64.FirstFast
public import ProverAsm.P02CertSrc.NamesFast
import ProverAsm.Heavy

/-!
# `proverFirstOk` from tests on the numbers

`first_of_parts` is the join of `firstOk_of_fast`, `placesOk_of_fast` and `indexOk_of_fast` (main's `FirstFast`) for `proverFirstOk`: the file's first values (`FirstState`), the 16 bytes of each `tls_index`, and the places below
`top`. The rows of the read-only objects are a premise: the certificate gives them as literals.

The test `indexK` holds only because the linker removed the `tls_index` objects: the model's labels `…@TLSLD` are at the address `0`, where the ELF header is mapped with a second word `0`.
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce (execOnly)

@[expose] public section

theorem first_of_parts {f : File} {C : ProverAsm.Runtime.X64.Ctx} {N : ProverAsm.Runtime.X64.Names} {ph : List Phdr} {lk : Nat → Option Nat} {spec : X64ElfSpec} {lay : X64ElfLayout}
    {P : List (FlatSec Instr ConstExpr)} {bs : ByteArray} {k size top : Nat} {rows : List (Nat × Nat × Nat)}
    (h : NameTab f C N) (hf : NativeRustc.Binary.Elf64.parse bs = .ok f) (hp : f.phdrs = ph) (hk : layoutAddr spec lay P = adrOf lk)
    (hm : ∀ r ∈ roRg proveImageAll ++ roRg execOnly, r ∈ rows.map fun r ↦ (strK r.1, r.2))
    (h1 : rows.all (topK lk top) = true) (h2 : placesK lk k size top proveImageAll = true)
    (h3 : valuesK (staticWordK C ph lk proveImageAll) (cellWordK C ph lk k proveImageAll) proveImageAll = true)
    (h4 : proveImageAll.statics.all (staticK C ph lk) = true)
    (h5 : (proveImageAll.locals.all fun s ↦ (cellWordK C ph lk k proveImageAll s.1 0 s.2).isSome) = true)
    (h6 : indexK C lk proveImageAll = true) : proverFirstOk spec lay P bs k size top = true := by
  unfold proverFirstOk
  rw [hk, placesOk_of_fast hm h1 h2, hf]
  dsimp only
  rw [firstOk_of_fast h.toFileTab hp h3 h4 h5, indexOk_of_fast h.toFileTab h6]
  simp

end

end ProverAsm.P02CertSrc
