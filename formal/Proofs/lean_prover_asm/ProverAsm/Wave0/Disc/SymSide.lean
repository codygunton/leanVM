import ProverAsm.Wave0.Disc.SymLit
import ProverAsm.Wave0.Disc.SymFind

/-!
# Each function of the pinned list in the image's `.symtab` (depends on the pinned list of functions)
-/

namespace Wave0.Disc

noncomputable section

open Lean Meta Elab Command NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open Wave0.Cert Wave0.Host ProverAsm.Statement ProverAsm.Statement.X64

noncomputable def hitP (p : Nat × Nat) (i : Nat) : Bool :=
  match hitLit[i]? with
  | some k => Nat.beq k p.1
  | none => false

#kernel_eq fn_names : fnTab.map (·.1) = csLit.map String.ofList
#kernel_true fn_chars : all2 charsP csLit fnLit
#kernel_true fn_addrs : all2 addrP fnTab fnLit
#kernel_true fn_treeK : tableK fnTree 0 fnLit
#kernel_true fn_syms : sy0.all (symOne fnTree (labelKey preS))
#kernel_true fn_hits : natsEq (hits fnTree sy0) hitLit
#kernel_true fn_pos : all2 hitP fnLit hitPos

-- Closed for the elaborator, which shall not evaluate the literals. The kernel is not affected.
attribute [local irreducible] proverX64ElfSpec csLit fnTree fnLit hitLit hitPos sy0 lay0 imgTree st0 wave0 r0

theorem fn_keys : fnTab.map byKey = fnLit := keys_of fn_names fn_chars fn_addrs

theorem fn_tree : tableOk fnTree 0 fnTab = true := by rw [tableK_eq, fn_keys]; exact fn_treeK

theorem syms_ok0 : ∀ x ∈ pinnedSpec.codeFns.zip lay0.codeAddrs,
    ∃ s, (elf0.findSym ("__leanvm_proved_" ++ x.1.1) <|> elf0.findSym x.1.1) = some s ∧ s.value = x.2 := by
  intro x hx
  refine syms_of sym0_key fn_tree fn_syms (natsEq_eq fn_hits) (fun p hp => ?_) (x.1.1, x.2) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have hq : byKey p ∈ fnLit := by
    rw [← fn_keys]
    exact List.mem_map_of_mem hp
  obtain ⟨i, hi⟩ := all2_mem fn_pos _ hq
  unfold hitP at hi
  split at hi
  · rename_i k hk
    rw [show labelKey p.1 = (byKey p).1 from rfl, ← Nat.eq_of_beq_eq_true hi]
    exact List.mem_of_getElem? hk
  · cases hi

theorem names_ok0 (hl : lay0.codeAddrs.length = pinnedSpec.codeFns.length) : (pinnedSpec.codeFns.map (·.1)).Nodup := by
  have h := names_nodup fn_tree
  unfold fnTab at h
  rw [List.map_map] at h
  have e : (pinnedSpec.codeFns.zip lay0.codeAddrs).map ((·.1) ∘ fun x => (x.1.1, x.2)) = pinnedSpec.codeFns.map (·.1) := by
    rw [show ((·.1) ∘ fun x : (String × Program) × Nat => (x.1.1, x.2)) = (·.1) ∘ Prod.fst from rfl, ← List.map_map,
      List.map_fst_zip (Nat.le_of_eq hl.symm)]
  rwa [e] at h

#print axioms syms_ok0

end

end Wave0.Disc
