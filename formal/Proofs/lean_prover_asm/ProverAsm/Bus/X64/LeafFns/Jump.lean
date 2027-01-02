module

public import ProverX64V3Clmul.Shim.DecodeHint.Tail

/-!
# A jump through a relative jump table whose index is known

`jump_to`: the target of a jump on the entry `j` of the table `jt`, read from a memory that holds the table.
-/

namespace ProverAsm.Bus.X64.LeafFns

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Shim (RelJtAt)

public section

/-- **The jump's target** is the label of the entry `j`. -/
theorem jump_to [Kraken.Labels] {env : Env} {r j o : Nat} {jt : Label} {ts : List Label} (hjt : RelJtAt env.mem0 jt ts) (hj : j < ts.length)
    (hj32 : j < 2 ^ 32) (ho : o = 4 * j) (hb : env.base r = addrOf jt) :
    Int64.ofBitVec ((Sym.bin .add .W64 (.label jt) (.un (.sext .W32) .W64 (.load r o 4))).eval env) = Kraken.label! (ts.getD j "") := by
  have h := ProverX64V3Clmul.Shim.DecodeHint.relJt_jump (r := r) (x := .lit j) hjt hj hj32 hb (fun _ _ ↦ rfl) (by
    show (BitVec.ofNat 64 j).toNat = j
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  rw [← h]
  have e : (Sym.bin .mul .W64 (.lit j) (.lit 4)).eval env = BitVec.ofNat 64 (4 * j) := by
    show BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 4) = _
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
  have e2 : (Sym.loadx r 0 (.bin .mul .W64 (.lit j) (.lit 4)) 4).eval env = (Sym.load r o 4).eval env := by
    show env.load r (0 + ((Sym.bin .mul .W64 (.lit j) (.lit 4)).eval env).toNat) 4 = env.load r o 4
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.zero_add, ho]
  show _ = Int64.ofBitVec (BinOp.apply .add .W64 _ (UnOp.apply (.sext .W32) .W64 ((Sym.loadx r 0 (.bin .mul .W64 (.lit j) (.lit 4)) 4).eval env)))
  rw [e2]
  rfl

end

#guard_axioms jump_to

end ProverAsm.Bus.X64.LeafFns
