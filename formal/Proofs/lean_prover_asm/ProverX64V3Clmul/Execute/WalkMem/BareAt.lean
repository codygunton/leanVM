module

public import ProverX64V3Clmul.Execute.SegWalk.Sites
import ProverAsm.Runtime.Bytes
import ProverAsm.Heavy

/-!
# A program without functions and lines (x86-64)

`ExecError::new` prints the name of the function that has the faulting `pc`, and its source line. `BareAt d p`: the program at `p` has none.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime

/-- **The program at `p` has no function ranges and no source lines** (their lengths, at `40` and `64`). -/
@[expose] public def BareAt (d : DataMem) (p : BitVec 64) : Prop := WordAt d (p + 40#64) 8 0 ∧ WordAt d (p + 64#64) 8 0

/-- **In a memory that agrees on the program's sites.** -/
public theorem BareAt.of_foot {d d' : DataMem} {p : BitVec 64} (h : BareAt d p) (hag : ∀ q, SegWalk.sitesFoot d p q → d'.get? q = d.get? q) : BareAt d' p := by
  have k (o i : Nat) (ho : 32 ≤ o) (hi : o + i < 72) : d'.get? (p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    hag _ (.inl ⟨o + i - 32, by omega, by
      rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 32 + (o + i - 32) = o + i by omega]⟩)
  exact ⟨h.1.of_agree fun i hi ↦ k 40 i (by omega) (by omega), h.2.of_agree fun i hi ↦ k 64 i (by omega) (by omega)⟩

end ProverX64V3Clmul.Execute.WalkMem

#guard_axioms ProverX64V3Clmul.Execute.WalkMem.BareAt.of_foot
