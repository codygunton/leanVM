module

public import ProverX64V3Clmul.Shim.StartK.FGPushE

/-!
# `start`'s phase G: memory restricted to blocks, a `Vec` from its fields

- `restrict_of_mem'`: memory restricted to blocks, read in one of them;
- `vecIn_of`: a `Vec` at `a + o` from its three fields;
- `witnessElem_eq`: `shimRepr`'s witness element, unfolded.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Model.Shim ProverAsm.Model.Execute
open ProverX64V3Clmul.Shim (RtNow TodoOk)
open ProverAsm.Statement.TranscriptTier (Disjoint stackRegion NotOwned InRegions)
open ProverX64V3Clmul.Shim.DecodeOp (u64At)
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)
open LeanVM.Parameters (E)

@[expose] public section

/-- `restrict_of_mem` for any offset in the block. -/
theorem restrict_of_mem' {d : DataMem} {bl : List HeapBlock} {b : HeapBlock} (hb : b ∈ bl) {i : Nat}
    (hi : i < b.2) :
    (restrict d bl).get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i) := by
  have e : BitVec.ofNat 64 i = BitVec.ofNat 64 (i % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e]
  exact restrict_of_mem hb (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi) (Nat.mod_lt _ (by decide))

/-- An element's word `k`, as `u64At` at `8 k`. -/
theorem u64At_eight (d : DataMem) (a : BitVec 64) (k : Nat) : u64At d a (8 * k) = fieldOf d a k := rfl

/-- **A `Vec` at `a + o`** from its fields: its 24 bytes data memory, its length, its body. -/
theorem vecIn_of {α : Type} {d : DataMem} {a : BitVec 64} {o size align : Nat}
    {elem : BitVec 64 → α → Prop} {xs : List α} (hm : Mapped d (a + BitVec.ofNat 64 o) 24)
    (hl : fieldOf d (a + BitVec.ofNat 64 o) 2 = xs.length)
    (hb : VecBody d size align elem (fieldOf d (a + BitVec.ofNat 64 o) 0)
      (fieldOf d (a + BitVec.ofNat 64 o) 1) xs) :
    VecIn d a o size align elem xs := by
  have f : ∀ k, u64At d a (o + 8 * k) = fieldOf d (a + BitVec.ofNat 64 o) k := fun k ↦ by
    unfold u64At fieldOf
    rw [addr2]
  refine ⟨hm, ?_, ?_⟩
  · have := f 2
    rw [show o + 8 * 2 = o + 16 from rfl] at this
    rw [this, hl]
  · have f0 := f 0
    have f1 := f 1
    rw [Nat.mul_zero, Nat.add_zero] at f0
    rw [show o + 8 * 1 = o + 8 from rfl] at f1
    rw [f0, f1]
    exact hb

/-- `shimRepr`'s witness element: `ElemAt` in memory restricted to its bytes and blocks. -/
theorem witnessElem_eq (d : DataMem) (e : BitVec 64) (x : String × List (List E)) :
    shimRepr.witnessElem d e x = ElemAt (restrict d ((e, 48) :: elemBlocks d e)) e x := rfl

end

end ProverX64V3Clmul.Shim.StartK
