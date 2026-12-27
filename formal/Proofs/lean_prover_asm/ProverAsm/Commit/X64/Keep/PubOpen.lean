module

public import ProverAsm.Commit.X64.Keep.PubApart
public import ProverAsm.Commit.X64.Keep.PubAssemble
import ProverAsm.Heavy

/-!
# The writes of a call after its first two boundaries

`laterWr_sub`: from boundary `2` on, `laterWr` has only bytes of the call's stack and of the nodes' buffer.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

section
variable [Host] {Ss : Nat} {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {w : Nat}

/-- **The writes from boundary `2` on are of the call's stack and the nodes' buffer.** -/
theorem laterWr_sub (c : Claim) (i : Nat) (σ : RtState) (m : MachineData) (b : Nat) (s : DataMem × (Claim → MLoc))
    (q : BitVec 64) (hb : 2 ≤ b) (hq : laterWr Ss m0 msg pin cx w c i σ m b s q) : arriveWr Ss m0 pin m q := by
  rcases two_or_three hb with rfl | ⟨k, rfl⟩
  · have hq : arriveWrN Ss m (blockClimb cx m0 pin (callRow cx m0 msg pin w i)) q := hq
    rcases hq with hq | hn
    · exact Or.inl hq
    · exact Or.inr (climbSet_buf rfl hn)
  · have hq : placeWr Ss m0 pin m (s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) q := hq
    rcases hq with hq | ⟨_, _, _, _, _, hn⟩
    · exact Or.inl hq
    · exact Or.inr (climbSet_buf rfl hn)

end

end

#guard_axioms laterWr_sub

end ProverAsm.Commit.X64.Keep
