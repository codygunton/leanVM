module

public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.Fragment
public import ProverAsm.Runtime.Ranges

/-!
# A slot of `prove_execution`'s frame

`inFrag_slot`: the bytes of a slot of the frame are in the frame.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

public section

variable {m : MachineData}

/-- A slot of the frame is in the frame. -/
theorem inFrag_slot {o n i : Nat} (h : o + n ≤ 2888) (hi : i < n) :
    Fragment.InFrag m 2888 (frameAt m o + BitVec.ofNat 64 i) := by
  have h1 := ProverAsm.Runtime.inRange_add (a := Fragment.fragBase m) (show o + i + 8 < 2888 + 8 by omega)
  rw [Fragment.fragBase_add m (by omega), Nat.add_sub_cancel] at h1
  show InRange _ _ (rspOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
  rw [ProverAsm.Runtime.add_ofNat_add]
  exact h1

end

end ProverAsm.Contract.Prove.EntryImage
