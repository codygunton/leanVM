import ProverAsm.Wave0.Disc.Root

/-!
# Negative control: one changed address

`layBad` is `lay0` with the first function's address one higher. The kernel's check of the addresses fails on it, the search's
certificate does not exist for it, and the trusted checker does not return it.
-/

namespace Wave0.Disc

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open Wave0.Cert Wave0.Host ProverAsm.Statement ProverAsm.Statement.X64

/-- The first number one higher. -/
def bump : List Nat → List Nat
  | [] => []
  | a :: l => (a + 1) :: l

/-- The first entry's address one higher. -/
def bumpP : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | p :: l => (p.1, p.2 + 1) :: l

theorem bump_ne : ∀ {l : List Nat}, l.length ≠ 0 → bump l ≠ l
  | [], h => absurd rfl h
  | a :: l, _ => fun h => by
    rw [bump, List.cons.injEq] at h
    omega

noncomputable def layBad : X64ElfLayout := { lay0 with codeAddrs := bump lay0.codeAddrs }

#kernel_true ct_table : !tableK fnTree 0 (bumpP fnLit)
#kernel_true ct_len : !Nat.beq lay0.codeAddrs.length 0

attribute [local irreducible] proverX64ElfSpec imgTree wave0 r0 st0 sy0 labels0 lay0 klAll plt0 fnTree fnLit

theorem bad_code : layBad.codeAddrs ≠ lay0.codeAddrs := by
  refine bump_ne fun h => ?_
  have h1 := ct_len
  rw [h] at h1
  cases h1

/-- **The certificate of the search does not exist for the changed layout.** -/
theorem bad_not_found {G R : Fns → List (Label × Nat)} : ¬ Found pinnedSpec wave0 elf0 layBad G R := by
  intro h
  obtain ⟨d, h1, h2⟩ := search h
  obtain ⟨e, h3, h4⟩ := search0
  rw [h1] at h3
  cases h3
  have h5 := congrArg X64ElfLayout.codeAddrs h2
  have h6 := congrArg X64ElfLayout.codeAddrs h4
  exact bad_code (h5.trans h6.symm)

/-- **The trusted checker does not return the changed layout.** -/
theorem bad_not_checked : checkLinkedElfX64 pinnedSpec wave0 [] (foldRodata := true) ≠ .ok layBad := by
  intro h
  rw [checkLinked0] at h
  exact bad_code (congrArg X64ElfLayout.codeAddrs (Except.ok.inj h)).symm

#print axioms ct_table
#print axioms bad_not_found
#print axioms bad_not_checked

end Wave0.Disc
