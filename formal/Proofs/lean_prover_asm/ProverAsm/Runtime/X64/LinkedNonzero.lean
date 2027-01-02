module

public import ProverAsm.Runtime.X64.LinkedAddrs
public import Bridge.ProverAsm.Statement.Build.X64
import ProverAsm.Heavy

/-!
# `TABLES` is not at the address `0`, from a checked layout

On the host of a layout, `mkX64HostExt spec lay X hX`:

- `gPowTables_ne_zero`: `addrOf gPowTablesLabel ≠ 0`, where the layout's address of the label, `headAddr`, is not `0`.
  This is a condition on the layout's numbers, which can be evaluated;
- `ne_zero_of_header`: no label of a section with a byte is at `0`, where another section has the byte at `0`. The ELF
  header is there in an image whose first segment is loaded at `0`, so one section of `X` for the header gives it for
  each label;
- `gPowTables_ne_zero_of_header`: this for `TABLES`.

`TABLES` is a writable static. `X64ElfSpec` has no field for statics, so the label is in a section of `X`. No check of
the file reads `X`, so `verifyX64Elf` gives neither hypothesis.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)

public section

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

/-- **`TABLES` is not at `0`**: `ha` and `h0` are the address of its section in the layout. -/
theorem gPowTables_ne_zero {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {a : Nat}
    (ha : headAddr (lay.rawSectionsExt spec X) gPowTablesLabel = some a) (h0 : 0 < a) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    addrOf gPowTablesLabel ≠ 0 := by
  have e := headAddr_addr (Lb := Lb) (Rf := Rf) (tp := tp) hX ha
  intro h
  rw [h] at e
  exact absurd e (Nat.ne_of_lt h0)

/-- **No label is at `0` where the section `s` has the byte at `0`**: `l` begins another section, with at least a byte.
`hs`: `s` does not begin with `l`. -/
theorem ne_zero_of_header {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {s : FlatSec Instr ConstExpr}
    (hm : s ∈ lay.rawSectionsExt spec X) (h0 : s.vaddr = 0) (hb : 0 < s.byteLen) {l : Label}
    (hs : ∀ rest, s.prog ≠ .label l :: rest) (h : Span spec lay X l 1) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    addrOf l ≠ 0 := by
  obtain ⟨t, ht, ⟨rest, hp⟩, hn⟩ := h
  have hne : s ≠ t := fun e ↦ hs rest (e ▸ hp)
  have hap : s.vaddr + s.byteLen ≤ t.vaddr ∨ t.vaddr + t.byteLen ≤ s.vaddr := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
    have hpw := List.pairwise_iff_getElem.mp (X64ElfLayout.structuralOkExt_pairwise hX)
    rcases Nat.lt_trichotomy i j with hij | rfl | hij
    · exact hpw i j hi hj hij
    · exact absurd rfl hne
    · exact (hpw j i hj hi hij).symm
  have e := section_addr (Lb := Lb) (Rf := Rf) (tp := tp) hX ht hp
  intro h
  rw [h] at e
  have e : 0 = t.vaddr := e
  omega

/-- **`TABLES` is not at `0` where `X` has a section at `0`**, such as the ELF header's: `s` with at least a byte. `h`:
`TABLES` begins a section of `X`. -/
theorem gPowTables_ne_zero_of_header {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {s : FlatSec Instr ConstExpr} (hm : s ∈ X)
    (h0 : s.vaddr = 0) (hb : 0 < s.byteLen) (hs : ∀ rest, s.prog ≠ .label gPowTablesLabel :: rest)
    (h : Span spec lay X gPowTablesLabel 1) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    addrOf gPowTablesLabel ≠ 0 := ne_zero_of_header hX (List.mem_append_right _ hm) h0 hb hs h

end

#guard_axioms gPowTables_ne_zero
#guard_axioms ne_zero_of_header
#guard_axioms gPowTables_ne_zero_of_header

end ProverAsm.Runtime.X64
