import ProverAsm.Wave0.Cert.FinBytes
import ProverAsm.Wave0.Cert.CheckOf

/-!
# The trusted checks of the image: `verifyX64Elf` and `p02Check`

`verify0 : verifyX64Elf pinnedSpec wave0 lay0 = .ok ()` and `p02Check0 : p02Check wave0 lay0 calls0 = true`, with no
hypothesis. `wave0` and `lay0` are literals; that they are the file's bytes and the layout that the checker found is a
comparison by execution (`x/Cert/Compare.lean`).
-/

namespace Wave0.Cert

noncomputable section

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host W0P02

-- Closed for the elaborator, which shall not evaluate the image or the literals. The kernel is not affected.
attribute [local irreducible] imgTree wave0 r0 st0 dy0 sy0 dy0K rl0 rt0 labels0 ext0 lay0 plt0

/-- The two calls of `wave0_call_entry`. -/
def calls0 : Entry → CallSite
  | .prove => ⟨"wave0_call_entry", 0x18908⟩
  | .execute => ⟨"wave0_call_entry", 0x188fb⟩

#kernel_true en_prove : lkT labels0 Entry.prove.label == some 0x1c110 && (plt0.find? fun p => p.1 == Entry.prove.label).isNone
#kernel_true en_execute : lkT labels0 Entry.execute.label == some 0x1b9c0 &&
  (plt0.find? fun p => p.1 == Entry.execute.label).isNone
#kernel_true en_sym1 : symOk sy0[1674]? "wave0_call_entry" 0x18908
#kernel_true en_sym2 : symOk sy0[1674]? "wave0_call_entry" 0x188fb
#kernel_true en_seg1 : rxK (Nat.beq 0x18908) elf0.phdrs imgSize 0x18908 5
#kernel_true en_seg2 : rxK (Nat.beq 0x188fb) elf0.phdrs imgSize 0x188fb 5
#kernel_true en_free1 : freeOf elf0.relas B0 0x18908 5
#kernel_true en_free2 : freeOf elf0.relas B0 0x188fb 5
#kernel_true en_call1 : callT imgTree 0x18908 0x1c110
#kernel_true en_call2 : callT imgTree 0x188fb 0x1b9c0
#kernel_true en_table : staticOk pinnedSpec lay0 ExecuteTableLabel 664 8

theorem symtab0 : elf0.symtab = st0 := rfl

theorem names0 : ∀ s ∈ elf0.symtab, NameOk s := by
  rw [symtab0]
  exact syms_name _ 0 [] st0 (fun _ h => absurd h List.not_mem_nil) syms0

theorem lookup1 : (fun l => ((lay0.labelTable pinnedSpec ++ plt0).find? (fun p => p.1 == l)).map (·.2)) = lkT labels0 :=
  lookup0

theorem image0 : imageCheck pinnedSpec elf0 lay0 = true := by
  obtain ⟨d, -, h⟩ := blk0
  exact image_of img0 pInt lens_code.1 lens_code.2 (fun x hx => ⟨(h.all x hx).noAlias, (h.all x hx).walked⟩)
    (fun x hx => (ro_facts hx).2.2.2) (fun x hx => (rel_facts hx).2.2.1)

theorem call_prove : entryCallOk pinnedSpec elf0 lay0 Entry.prove.label "wave0_call_entry" 0x18908 = true :=
  entry_of (i := 1674) img0 lookup1 sym0_key names0 en_prove en_sym1 en_seg1 en_free1 en_call1

theorem call_execute : entryCallOk pinnedSpec elf0 lay0 Entry.execute.label "wave0_call_entry" 0x188fb = true :=
  entry_of (i := 1674) img0 lookup1 sym0_key names0 en_execute en_sym2 en_seg2 en_free2 en_call2

/-- **P.02's own check passes on the image.** -/
theorem p02Check0 : p02Check wave0 lay0 calls0 = true :=
  check_of parse0 image0 call_prove call_execute (by decide) en_table

#print axioms verify0
#print axioms p02Check0

end

end Wave0.Cert
