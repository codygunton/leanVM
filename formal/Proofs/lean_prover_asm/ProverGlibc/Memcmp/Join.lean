module

public import ProverGlibc.Memcmp.Whole
public import ProverGlibc.Fixed
import ProverAsm.Heavy

/-!
# glibc's `memcmp` and the prover's contract for `bcmp`

`bcmp_avx2`: the text placed anywhere, with its name at its entry, and `endbr64` after it or not, meets `BcmpSpec` for each stack budget at the calls where `PageLoad` holds too. This is not `BcmpSpec`:
its premise says only that the strings are mapped. The direction flag is as at the call.
-/

namespace ProverGlibc.Memcmp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime ProverGlibc.Text.Memcmp

public section

variable [Host] {k : Nat}

omit [Host] in
/-- The strings are the same exactly when their bytes are. -/
theorem same_bytes {m : MachineData} (hF : (F m).Ok) :
    (∀ j : Int, 0 ≤ j → j < (F m).n → (F m).same j) ↔ NativeRustcX64.bytesOf m.dmem (reg m .rdi) (reg m .rdx).toNat = NativeRustcX64.bytesOf m.dmem (reg m .rsi) (reg m .rdx).toNat := by
  have h := bytes_eq hF (o := 0) (w := (F m).n) (Int.le_refl 0) (by omega)
  rw [show (F m).D + BitVec.ofInt 64 0 = reg m .rdi from BitVec.add_zero _, show (F m).S + BitVec.ofInt 64 0 = reg m .rsi from BitVec.add_zero _] at h
  refine Iff.trans ⟨fun h i hi ↦ h _ (by omega) (by omega), fun h j j0 j1 ↦ ?_⟩ h.symm
  have := h j.toNat (by omega)
  rwa [show (0 : Int) + (j.toNat : Int) = j by omega] at this

/-- **glibc's `memcmp` meets `bcmp`'s contract where 32 bytes are mapped**, for each stack budget. -/
theorem bcmp_avx2 {pre : List Directive} (hpre : IsEntry ["bcmp"] pre) (hp : Placed (pre ++ code) k) (S : Nat) :
    Spec (Kraken.label! "bcmp") (fun m ↦ (BcmpPre S m ∧ CallRule m) ∧ PageLoad m) (fun m m' ↦ BcmpPost S m m' ∧ m'.df = m.df) := by
  obtain ⟨hp, hl, hrun⟩ := enter hpre hp
  rintro m ⟨⟨⟨h1, a1, a2, a3, a4⟩, -⟩, h2⟩
  have he : Entry m := { stk := stackOk_zero h1, ok := ⟨a1, a2, a3, a4⟩, page := h2 }
  rw [hl "bcmp" (by simp)]
  exact Eventually.mono (hrun (memcmp_run hp he)) fun st p ↦ ⟨p.1, p.2.1, ⟨p.2.2.1.trans (same_bytes he.ok), fun _ _ ↦ by rw [p.2.2.2.1], p.2.2.2.2.1⟩, p.2.2.2.2.2⟩

end

end ProverGlibc.Memcmp
