module

public import ProverX64V3Clmul.Execute.SegWalk.Agree
public import ProverX64V3Clmul.KeccakGkr.Blocks

/-!
# Part of `HeldAgree` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegWalk.HeldAgree`:
`not_both_off`, `inRange_of_off`, `inRange_toNat`, `get`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open LeanVM LeanVM.Parameters
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints

@[expose] public section

section ranges

variable {d d' : DataMem}

theorem inRange_toNat {a p : BitVec 64} {n : Nat} (hnw : NoWrap a n) :
    InRange a n p ↔ a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + n :=
  ProverX64V3Clmul.Runtime.inRange_iff hnw

/-- A byte of the range at offset `o` of `n` bytes from `a`, inside them, is one of them. -/
theorem inRange_of_off {a p : BitVec 64} {n o k : Nat} (hnw : NoWrap a n) (hk : o + k ≤ n)
    (hp : InRange (a + BitVec.ofNat 64 o) k p) : InRange a n p := by
  unfold InRange at hp ⊢
  have h1 : p - a = (p - (a + BitVec.ofNat 64 o)) + BitVec.ofNat 64 o := by ring
  rw [h1, BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold NoWrap at hnw
  have : o < 2 ^ 64 := by have := a.isLt; omega
  rw [Nat.mod_eq_of_lt this]
  exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

/-- Two ranges at offsets of a region that does not wrap, apart as offsets, share no byte. -/
theorem not_both_off {a p : BitVec 64} {n o k o' k' : Nat} (hnw : NoWrap a n) (hk : o + k ≤ n)
    (hk' : o' + k' ≤ n) (hsep : o + k ≤ o' ∨ o' + k' ≤ o)
    (hp : InRange (a + BitVec.ofNat 64 o) k p) : ¬ InRange (a + BitVec.ofNat 64 o') k' p := by
  intro hp'
  have h0 : ∀ {x q : BitVec 64}, ¬ InRange x 0 q := fun h ↦ by unfold InRange at h; omega
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun e ↦ h0 (e ▸ hp)
  have hk0' : 0 < k' := Nat.pos_of_ne_zero fun e ↦ h0 (e ▸ hp')
  unfold NoWrap at hnw
  have hlt : ∀ q, q < n → (a + BitVec.ofNat 64 q).toNat = a.toNat + q := fun q hq ↦
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by have := a.isLt; omega)
  rw [inRange_toNat (by unfold NoWrap; rw [hlt o (by omega)]; omega), hlt o (by omega)] at hp
  rw [inRange_toNat (by unfold NoWrap; rw [hlt o' (by omega)]; omega), hlt o' (by omega)] at hp'
  omega

/-- A byte of a range where memory agrees. -/
theorem AgreeAt.get {b p : BitVec 64} {n : Nat} (h : AgreeAt d d' b n) (hp : InRange b n p) :
    d'.get? p = d.get? p := by
  have := h _ hp
  rwa [show b + BitVec.ofNat 64 (p - b).toNat = p by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]] at this

end ranges

end

end ProverX64V3Clmul.Execute.SegWalk
