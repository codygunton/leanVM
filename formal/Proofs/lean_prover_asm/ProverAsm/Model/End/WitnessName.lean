module

public import ProverAsm.Model.End.ProgramLaws
public import ProverAsm.Model.End.Repr
public import ProverAsm.Model.Shim.Basic
import ProverAsm.Heavy

/-!
# The name of a witness stream in memory

`NameLaw PR`: a witness element that `PR` lays out at `e` is 48 bytes of data memory, with its name's `&str` at `8`: the
address, the length and the bytes. `ProgramLaws.elem` says more, but only for blocks that do not wrap around, and the
callers know that of the blocks they name only. `shimRepr_name`: the pinned build's representation meets it.
-/

namespace ProverAsm.Model.End

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **A witness element's 48 bytes and its name.** -/
def NameLaw (PR : ProgramRepr) : Prop :=
  ∀ {d : DataMem} {e : BitVec 64} {x : String × List (List LeanVM.Parameters.E)}, PR.witnessElem d e x → Mapped d e 48 ∧
    ∃ p : BitVec 64, WordAt d (e + 8#64) 8 p.toNat ∧ WordAt d (e + 8#64 + 8#64) 8 x.1.utf8ByteSize ∧
      BytesAt d p x.1.toUTF8.toList

end

public section

open ProverAsm.Model.End.Repr in
theorem shimRepr_name : NameLaw shimRepr := by
  intro d e x h
  have h : ElemAt (restrict d ((e, 48) :: elemBlocks d e)) e x := h
  obtain ⟨hm, ⟨-, hl, -, -, -, -, hb⟩, -⟩ := h
  set r := restrict d ((e, 48) :: elemBlocks d e)
  have hw : ∀ o, o + 8 ≤ 48 → WordAt d (e + BitVec.ofNat 64 o) 8 (wordOf r (e + BitVec.ofNat 64 o) 8) := fun o ho ↦ by
    have hr : ∀ i < 8, r.get? (e + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
        d.get? (e + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦
      restrict_eq (by rw [addr_add]; exact hm _ (by omega))
    exact ⟨fun i hi ↦ by rw [← hr i hi, addr_add]; exact hm _ (by omega), wordOf_agree fun i hi ↦ (hr i hi).symm⟩
  refine ⟨fun i hi ↦ by rw [← restrict_eq (hm i hi)]; exact hm i hi, BitVec.ofNat 64 (wordOf r (e + 8#64) 8), ?_, ?_, ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using wordOf_lt_pow r (e + 8#64) 8)]
    exact hw 8 (by decide)
  · have h16 := hw 16 (by decide)
    have hl : wordOf r (e + BitVec.ofNat 64 16) 8 = x.1.utf8ByteSize := by
      rw [ProverAsm.Model.Shim.length_toUTF8_toList] at hl
      exact hl
    rw [hl] at h16
    rwa [show e + 8#64 + 8#64 = e + BitVec.ofNat 64 16 by rw [BitVec.add_assoc]; rfl]
  · intro i hi
    obtain ⟨h1, h2⟩ := hb i hi
    have e1 : elemAddr (ProverX64V3Clmul.Shim.DecodeOp.u64At r e (0 + 8)) 1 i =
        BitVec.ofNat 64 (wordOf r (e + 8#64) 8) + BitVec.ofNat 64 i := by
      simp only [elemAddr, Nat.one_mul]
      rfl
    rw [e1] at h2
    rw [← restrict_eq (by rw [h2]; rfl)]
    exact h2

end

#guard_axioms shimRepr_name

end ProverAsm.Model.End
