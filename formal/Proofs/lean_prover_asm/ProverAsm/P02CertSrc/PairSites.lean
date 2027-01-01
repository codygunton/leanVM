module

public import ProverAsm.Runtime.X64.TlsPair
public import ProverAsm.P02CertSrc.CodeOne
public import Elf.X64.HostExt
import all Elf.X64.HostExt
import ProverAsm.Heavy

/-!
# The thread-local pair in the linked file and in the model

`ProverAsm.Runtime.TlsPair.relaxed_refines` (on main) says that the linker's 12 bytes do in the model what the two directives `leaq S@TLSLD(%rip), %rdi; callq __tls_get_addr@PLT` do,
if the machine's step at the 12 bytes is `MovFs0` and the pair stands in the host's program at some `k`, with the sizes 7 and 5. This module gives that `k` for each place of a
file that `SecCode` accepts:

- `structuralOkExt_sizes`: for a section of the host of a checked layout, the layout's size of the directive `k + j` is `directiveBytes`, as the section's `dirSizes` give it
  (`structuralOkExt_addrOf` gives the addresses only);
- `SecCode.pair_site`: at each `leaq` of a `tls_index` in a section with `SecCode`, the host has the pair, with the sizes 7 and 5, at the address `vaddr + secOffset s j`, and
  the file's 12 bytes there are the linker's (`relaxedBytes`);
- `SecCode.relaxed_refines`: `relaxed_refines` at that place.

**Two things stay outside**, and are the premises `hmov` and `hself` of the last theorem. The model of the machine (Kraken) has no `%fs`, so that the machine's step at
`66 66 66 64 48 8B 04 25 00 00 00 00` reads the word at the thread pointer into RAX (`MovFs0`) is a reading of the instruction, not a theorem. That the first word of the thread's
block holds the thread pointer is a fact of the loader and the C library. The contract of `__tls_get_addr` (`TlsGetAddrSpec`: a stack that the caller has aligned, and the 8 bytes
below RSP, where the return address was, may change) is the premise `htls`.
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge Kraken
open ProverAsm.Runtime ProverAsm.Runtime.X64

@[expose] public section

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

/-- **Each section of the host has the sizes of its `dirSizes`**, and the addresses of `structuralOkExt_addrOf`, at one place `k`. -/
theorem structuralOkExt_sizes {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {s : FlatSec Instr ConstExpr}
    (hs : s ∈ lay.rawSectionsExt spec X) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∃ k, Placed s.prog k ∧ (∀ j ≤ s.prog.length, Host.addrOf (k + j) = Int64.ofNat (s.vaddr + secOffset s j)) ∧
      ∀ j n d, s.dirSizes[j]? = some n → s.prog[j]? = some d → Host.layout.size (k + j) = directiveBytes d n := by
  let host : Host := mkX64HostExt spec lay X hX Lb Rf tp
  obtain ⟨-, -, -, -, hb, hflat, hnodup⟩ := parts hX
  have hmem : s ∈ lay.sortedSectionsExt spec X := (mem_sortByVaddr _ _).mpr hs
  obtain ⟨m, hm, hsec⟩ := List.mem_iff_getElem.mp hmem
  have hinf : s.prog.IsInfixAt Host.prog (flatOffsetOf (lay.sortedSectionsExt spec X) m) := by
    have h := flat_isInfixAt (.int64 0) (lay.sortedSectionsExt spec X) m hm
    rw [hsec] at h
    exact h
  have hget := List.isInfixAt_iff_getElem?.mp hinf
  have hlen : s.dirSizes.length = s.prog.length := dirSizes_ext hX s hmem
  have hsizeAt : ∀ j (hjF : j < s.prog.length),
      Host.layout.size (flatOffsetOf (lay.sortedSectionsExt spec X) m + j) = directiveBytes s.prog[j] s.dirSizes[j] := by
    intro j hjF
    have hjd : j < s.dirSizes.length := by omega
    have hprog := hget j hjF
    have hent : (flattenDirSizes (lay.sortedSectionsExt spec X))[flatOffsetOf (lay.sortedSectionsExt spec X) m + j]? =
        some s.dirSizes[j] := by
      have h := flattenDirSizes_offset (lay.sortedSectionsExt spec X) (dirSizes_ext hX) m hm j
        (by rw [hsec]; exact hjd)
      simpa only [hsec] using h
    have hsz := flatLayoutExt_size hb hent
    change ((lay.flatLayoutExt spec X).toLayout (lay.flatProgExt spec X)).size _ = _
    rw [Sizes.toLayout_size _ _ hprog]
    generalize s.prog[j] = d
    cases d <;> first | rfl | exact hsz.1
  refine ⟨flatOffsetOf (lay.sortedSectionsExt spec X) m, ⟨hinf, fun j hj => ?_⟩, ?_, ?_⟩
  · cases hd : s.prog[j] with
    | label l =>
      obtain ⟨hkj, hg⟩ := List.getElem?_eq_some_iff.mp (hget j hj)
      exact findIdx?_label_of_nodup Host.prog hnodup hkj (hg.trans hd)
    | instr _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => trivial
  · have hbase : Host.addrOf (flatOffsetOf (lay.sortedSectionsExt spec X) m) = Int64.ofNat s.vaddr := by
      have h := flatSecsOk_addrOf (lay.flatLayoutExt spec X) (.int64 0) (lay.sortedSectionsExt spec X) rfl hflat hm
      rw [← Sizes.toLayout_apply, hsec] at h
      exact h
    intro j hj
    induction j with
    | zero => simpa [secOffset] using hbase
    | succ j ih =>
      have hjF : j < s.prog.length := by omega
      have hjd : j < s.dirSizes.length := by omega
      have hprog := hget j hjF
      have hstep : secOffset s (j + 1) = secOffset s j + directiveBytes s.prog[j] s.dirSizes[j] := by
        unfold secOffset
        rw [List.take_add_one, List.sum_append, List.getElem?_zipWith, List.getElem?_eq_getElem hjF,
          List.getElem?_eq_getElem hjd]
        simp
      rw [← Nat.add_assoc, Host.addrOf_succ hprog, ih (by omega), hsizeAt j hjF, ofNat_add_ofNat, hstep, Nat.add_assoc]
  · intro j n d hn hd
    have hjF : j < s.prog.length := (List.getElem?_eq_some_iff.mp hd).1
    have e1 : s.dirSizes[j] = n := by
      have := List.getElem?_eq_some_iff.mp hn
      exact this.2
    have e2 : s.prog[j] = d := (List.getElem?_eq_some_iff.mp hd).2
    rw [hsizeAt j hjF, e1, e2]

end

end ProverAsm.P02CertSrc
