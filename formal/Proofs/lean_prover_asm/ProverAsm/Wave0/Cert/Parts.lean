import ProverAsm.Wave0.Cert.TabsRel

/-!
# The checks of the image that read a few numbers each

The header, the first byte, the thread-locals, the loader's slots, the statics' alignment and external words. The first
two and the segment of the thread-locals use the image alone; the others also the pinned lists.
-/

namespace Wave0.Cert

noncomputable section

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host

#kernel_true hd_machine : elf0.ehdr.eMachine == EM_X86_64
#kernel_true hd_disjoint : disjointK elf0.phdrs imgSize
#kernel_true hd_stack : elf0.hasNonExecStack
#kernel_true hd_zero : x64HeaderAtZero elf0
#kernel_eq hd_hidden : pinnedSpec.hiddenSyms = []

theorem header0 : x64HeaderCheck pinnedSpec elf0 = .ok () := header_of img0 hd_machine hd_disjoint hd_stack hd_hidden

theorem base0 : x64ImageBaseCheck pinnedSpec wave0 = .ok () := base_of parse0 hd_zero

#kernel_eq tls_seg : tlsSegK (win imgTree 0 imgSize) elf0 = [(0x19d760, 160, 8)]
#kernel_true tls_ok : tlsOkK elf0 es0 0x19d760 160 8
#kernel_eq tls_ne : pinnedSpec.tlsSyms.isEmpty = false
#kernel_true tls_win : match windowsK sy0 160 8 pinnedSpec.tlsSyms with
  | some ws => pairsEq (ws.map byKey) dtLit
  | none => false
#kernel_true dt_keys : pairsEq (dtpoff0.map byKey) dtLit

theorem byKey_inj {a b : List (Label × Nat)} (h : a.map byKey = b.map byKey) : a = b :=
  List.map_injective_iff.mpr (fun x y e => by
    simp only [byKey, Prod.mk.injEq] at e
    exact Prod.ext (labelKey_inj e.1) e.2) h

theorem tls0 : x64TlsLayoutCheck pinnedSpec wave0 lay0 = .ok () := by
  have h := tls_win
  split at h
  · rename_i ws hw
    have e : lay0.dtpoffAddrs = ws := byKey_inj ((pairsEq_eq dt_keys).trans (pairsEq_eq h).symm)
    exact tls_of rfl parse0 img0 sym0_key entries0 tls_ne tls_seg tls_ok hw (by rw [e]; exact beq_self_eq_true ws)
  · cases h

#kernel_true got_names : lay0.gotAddrs.all fun p => pinnedSpec.gotSyms.contains p.1 || pinnedSpec.extGotSyms.contains p.1
#kernel_true got_slots : pinnedSpec.extGotSyms.all fun l => match lay0.lookupGot l with
  | some s => loaderOk elf0 dy0K (labelKey l) s
  | none => false
#kernel_eq got_none : pinnedSpec.gotSyms = []

theorem got0Ok : x64GotEvidenceCheck pinnedSpec elf0 lay0 = .ok () := got_of img0 dyn0_key got_names got_slots

#kernel_true da_align : (pinnedSpec.dataSecs.zip lay0.dataAddrs).all fun x => Nat.blt 0 x.2 &&
  alignedK (pinnedSpec.dataAlign x.1.1) x.2

theorem dataAlign0 : x64DataAlignCheck pinnedSpec lay0 = .ok () := dataAlign_of da_align

#kernel_true words0 : pinnedSpec.staticExtWords.all (wordOkK pinnedSpec elf0 lay0 sy0 imgSize (lkT labels0))

theorem rodata0Ok : x64RodataCheck pinnedSpec wave0 lay0 = .ok () :=
  rodata_of parse0 img0 (by decide) rfl fun _ hx => ⟨(ro_facts hx).1, (ro_facts hx).2.1, (ro_facts hx).2.2.1⟩

theorem relroPlace0 : x64RelroPlaceCheck pinnedSpec lay0 = .ok () :=
  relroPlace_of fun _ hx => ⟨(rel_facts hx).2.2.2.1, (rel_facts hx).2.1, (rel_facts hx).2.2.2.2⟩

#print axioms header0
#print axioms base0
#print axioms tls0
#print axioms got0Ok
#print axioms dataAlign0
#print axioms rodata0Ok
#print axioms relroPlace0

end

end Wave0.Cert
