import ProverAsm.Wave0.Cert.FinStruct

/-!
# `verifyX64Elf` accepts the image and its layout (depends on the pinned lists)
-/

namespace Wave0.Cert

noncomputable section

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host W0P02

-- Closed for the elaborator, which shall not evaluate the image or the literals. The kernel is not affected.
attribute [local irreducible] imgTree wave0 r0 st0 dy0 sy0 dy0K rl0 rt0 labels0 ext0 roLit gotLit relLit daLit dtLit pltLit
  codeLit runLit code0 sizes0 rodata0 got0 relro0 data0 dtpoff0 P.scanRipJmpsAux P.decodeX64Instr

/-! ## The bytes -/

theorem code0Ok : x64CodeSecsCheck pinnedSpec elf0 lay0 (lkT labels0) = .ok () := by
  obtain ⟨d, -, h⟩ := blk0
  exact codeSecs_of fun x hx => (h.all x hx).code

theorem ext0Ok : x64ExtEdgesCheck pinnedSpec elf0 lay0 = .ok () := by
  obtain ⟨d, -, h⟩ := blk0
  refine ext_of plt0Ok fun x hx => ?_
  obtain ⟨s, hs, he⟩ := (h.all x hx).ext
  refine ⟨s, hs, ?_⟩
  rw [show (fun l => ((lay0.labelTable pinnedSpec ++ plt0).find? (fun p => p.1 == l)).map (·.2)) = lkT labels0 from lookup0]
  exact he

#kernel_eq ext_on : pinnedSpec.checkExtTargets = true

theorem bytes0 : verifyX64ElfBytes pinnedSpec wave0 lay0 = .ok () :=
  verifyBytes_of (xt := xt0) parse0 img0 header0 plt0Ok lookup0 rfl code0Ok ext_on ext0Ok (fun _ hx => (ro_facts hx).1)
    (fun _ hx => (rel_facts hx).1) (fun _ hx => da_facts hx) got_none got0Ok

theorem static0 : x64StaticExtCheck pinnedSpec wave0 lay0 = .ok () := by
  refine static_of parse0 img0 sym0_key (fun l hl => ?_) words0
  have h := congrFun lookup0 l
  rw [hl] at h
  have h := Option.map_eq_none_iff.mp h
  unfold table0 at h
  rw [List.find?_append, Option.or_eq_none_iff] at h
  rw [List.any_eq_false]
  exact List.find?_eq_none.mp h.1

theorem low31_0 : x64Low31Check pinnedSpec lay0 = .ok () := by
  obtain ⟨d, -, h⟩ := blk0
  have hB : B0 < 2 ^ 31 := by decide
  refine low31_of lens_code.1 lens_code.2 (fun x hx => Nat.lt_of_le_of_lt (h.all x hx).low hB) (fun x hx => ?_)
    fun x hx => (rel_facts hx).2.2.2.2
  exact Nat.lt_of_le_of_lt (roPart_facts img0 (ro_facts hx).1).2.2.2.1 hB

/-- **The trusted checker accepts the image and its layout.** -/
theorem verify0 : verifyX64Elf pinnedSpec wave0 lay0 = .ok () :=
  verify_of_parts structural0 tls0 rodata0Ok relroPlace0 base0 dataAlign0 static0 low31_0 bytes0

#print axioms bytes0
#print axioms verify0

end

end Wave0.Cert
