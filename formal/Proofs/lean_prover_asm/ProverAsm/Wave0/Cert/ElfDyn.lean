import ProverAsm.Wave0.Cert.ElfHdr

/-!
# The dynamic section of the image (the image alone)
-/

namespace Wave0.Cert

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness

/-- The dynamic section's symbols by key, and the relocations. -/
def dynOk (x : Except String (List ESym × List Rela)) (ks : List SymK) (rl : List Rela) : Bool :=
  match x with
  | .ok p => all2 relaEq p.2 rl && all2 (fun s k => (symK s).beq k) p.1 ks
  | .error _ => false
#kernel_true pDy : dynOk (dynW r0 relT eh0 ph0 sh0) dy0K rl0
/-- What `dynOk` gives. -/
theorem dyn_split {x : Except String (List ESym × List Rela)} {ks : List SymK} {rl : List Rela} (h : dynOk x ks rl = true) :
    x = .ok ((val x ([], [])).1, rl) ∧ (val x ([], [])).1.map symK = ks := by
  cases x with
  | error _ => cases h
  | ok p =>
    simp only [dynOk, Bool.and_eq_true] at h
    refine ⟨congrArg _ (Prod.ext rfl ?_), all2_eq (f := symK) (fun _ _ => SymK.beq_eq) h.2⟩
    have := all2_eq (f := id) (fun _ _ => relaEq_eq) h.1
    simpa using this

#kernel_true pW : rl0.all fun x => relaWidth eh0.eMachine dy0.1 x == some 8 && Nat.ble B0 x.offset


theorem dyn_ok : dynW r0 relT eh0 ph0 sh0 = .ok (dy0.1, rl0) := (dyn_split pDy).1

theorem dyn_keys : dy0.1.map symK = dy0K := (dyn_split pDy).2

end Wave0.Cert
