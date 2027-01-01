module

public import ProverAsm.Commit.X64.Absorb.Bits
public import ProverAsm.Commit.X64.Absorb.Div
public import ProverAsm.Contract.Commit.Merkle

/-!
# The checks of `MerkleBuilder::absorb` on a block

`absorb` checks its block before it claims it, and each failed check is a panic. `Whole` says that the block passes
them. So the steps up to the claim stop only for a block that is not `Whole`.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- **A block that passes the checks of `absorb`**: the rows `xs` are `2 ^ b` whole rows, their first row is a multiple
of that number, the block is in the tree, a cut tree's groups are inside it, and the flags `fp`, if there are any, are
one for each block of this size. -/
def Whole (st : Builder) (first : Nat) (xs : List K) (fp : Option (BitVec 64 × Nat)) : Prop :=
  ∃ b, 8 * xs.length = 2 ^ b * st.leaves.rowBytes ∧ 2 ^ b ∣ first ∧ first + 2 ^ b ≤ st.numLeaves ∧ st.cut ≤ b ∧
    ∀ f, fp = some f → f.2 = st.numLeaves / 2 ^ b

/-- **A block that was absorbed before**: its flag is set. `absorb` checks it after the swap of the flag, and panics. -/
def Claimed (st : Builder) (first : Nat) (xs : List K) (done : Nat → Bool) : Prop :=
  ∃ b, 8 * xs.length = 2 ^ b * st.leaves.rowBytes ∧ done (first >>> b) = true

/-- **`absorb`'s contract with its stops**: it returns with its postcondition, or it stops. It stops only in `Stp`, or
on a block that it does not take: one that is not `Whole`, or one that was absorbed before. -/
def AbsorbSpecTo [Host] (rt : ProverAsm.Runtime.Runtime) (S lanes : Nat) (Stp : MachineState → Prop) : Prop :=
  ∀ σ st np up ups fp done first xs m, AbsorbPre rt S lanes σ st np up ups fp done first xs m →
    Eventually (step1 Host.exe)
      (fun s ↦ ProverAsm.Runtime.RetOf (AbsorbPost rt S lanes σ st np up ups fp done first xs) m s ∨
        (ProverAsm.Runtime.AtStop s ∧ (Stp s ∨ ¬ Whole st first xs fp ∨ Claimed st first xs done)))
      ⟨m, Kraken.label! absorbLabel⟩

/-- The contract with any stop. -/
theorem AbsorbSpecTo.spec [Host] {rt : ProverAsm.Runtime.Runtime} {S lanes : Nat} {Stp : MachineState → Prop}
    (h : AbsorbSpecTo rt S lanes Stp) : AbsorbSpec rt S lanes :=
  fun σ st np up ups fp done first xs m hm ↦
    (h σ st np up ups fp done first xs m hm).mono fun _ h ↦ h.imp_right And.left

/-- **A block that `absorb` takes**: its run stops only in `Stp`. -/
theorem AbsorbSpecTo.takes [Host] {rt : ProverAsm.Runtime.Runtime} {S lanes : Nat} {Stp : MachineState → Prop}
    (h : AbsorbSpecTo rt S lanes Stp) {σ : ProverAsm.Runtime.RtState} {st : Builder} {np up : BitVec 64}
    {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
    {m : MachineData} (hm : AbsorbPre rt S lanes σ st np up ups fp done first xs m) (hw : Whole st first xs fp)
    (hc : ¬ Claimed st first xs done) :
    Eventually (step1 Host.exe)
      (fun s ↦ ProverAsm.Runtime.RetOf (AbsorbPost rt S lanes σ st np up ups fp done first xs) m s ∨ Stp s)
      ⟨m, Kraken.label! absorbLabel⟩ :=
  (h σ st np up ups fp done first xs m hm).mono fun _ h ↦
    h.imp_right fun h ↦ h.2.elim id fun h ↦ (h.elim (· hw) hc).elim

/-- The rows' count of a block that passes the checks. -/
theorem Whole.count {st : Builder} {first : Nat} {xs : List K} {fp : Option (BitVec 64 × Nat)}
    (h : Whole st first xs fp) (h0 : 0 < st.leaves.rowBytes) {n : Nat} (hn : n = 8 * xs.length / st.leaves.rowBytes) :
    ∃ b, n = 2 ^ b ∧ n * st.leaves.rowBytes = 8 * xs.length ∧ 2 ^ b ∣ first ∧ first + 2 ^ b ≤ st.numLeaves ∧
      st.cut ≤ b ∧ ∀ f, fp = some f → f.2 = st.numLeaves / 2 ^ b := by
  obtain ⟨b, h1, h2⟩ := h
  have e : n = 2 ^ b := by rw [hn, h1, Nat.mul_div_cancel _ h0]
  exact ⟨b, e, by rw [e, h1], h2⟩

/-- A failed `x ≤ y`, as the code tests it. -/
theorem above {x y : BitVec 64} (h : (!CmpOp.apply .ult .W64 x y && !CmpOp.apply .eq .W64 x y) = true) :
    y.toNat < x.toNat := by
  rw [eq_apply] at h
  simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  omega

/-- A power of two has one bit. -/
theorem popcnt_two_pow : ∀ b < 64, CmpOp.apply .eq .W32
    (UnOp.apply .popcnt .W64 (BitVec.ofNat 64 (2 ^ b))) (BitVec.ofNat 64 1) = true := by
  decide +kernel

/-- The test of an aligned block: `(n - 1) & f` is zero. -/
theorem aligned_zero {n f : BitVec 64} {b : Nat} (hn : n.toNat = 2 ^ b) (h : 2 ^ b ∣ f.toNat) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 n (BitVec.ofNat 64 18446744073709551615)) f)
      (BitVec.ofNat 64 0) = true := by
  have hp := Nat.two_pow_pos b
  have hlt := n.isLt
  have e : (n + BitVec.ofNat 64 18446744073709551615).toNat = 2 ^ b - 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hn]
    omega
  rw [eq_apply, decide_eq_true_eq]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_and, e, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_zero_of_dvd h]
  rfl

/-- A block of a power of two rows is whole chunks. -/
theorem chunk_rem {n b : Nat} (hn : n = 2 ^ b) : n % min n 256 = 0 := by
  rcases Nat.le_total n 256 with h | h
  · rw [Nat.min_eq_left h, Nat.mod_self]
  · rw [Nat.min_eq_right h]
    have hb : 8 ≤ b := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by rw [← hn]; exact h)
    exact Nat.mod_eq_zero_of_dvd (hn ▸ Nat.pow_dvd_pow 2 hb)

/-- The index of a block in the tree is below the blocks' count. -/
theorem index_lt {f N c : Nat} (h : f + 2 ^ c ≤ N) : f >>> c < N >>> c := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have h1 := Nat.div_le_div_right (c := 2 ^ c) h
  rw [Nat.add_div_right _ (Nat.two_pow_pos c)] at h1
  exact h1

end

end ProverAsm.Commit.X64.Absorb
