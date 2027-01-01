module

public import ProverX64V3Clmul.Whir.InducePacked.Contract
public import ProverX64V3Clmul.Whir.ChunkWalk.Example

/-!
# `induce_basis`' packed weights: a state with the precondition

One query, `log_msg_cols = 1`, `lo = 0`: two chunks of one pack. The premise of the contract's claims (`ClaimPre`) holds of the state `exM words …`, for any
address of the product's table above `2^20`, aligned to `16`.
-/

namespace ProverX64V3Clmul.Whir.InducePacked

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk

@[expose] public section

/-- The state's words: the chain (bytes `0` to `48`), the closure and its captures (`48` to `96`), `high`'s vector, `log_msg_cols` and `lo` (`96` to `136`),
the weight and `high` (`136` to `176`), the buffer (`176` to `560`), the worker's number, and the stack. -/
def exWords : List Nat :=
  [exB + 8, exB + 48, exB + 24, exB + 176, 1, 2, exB + 56, exB + 136, 1, exB + 96, exB + 120, exB + 128, 2, exB + 160, 2, 1, 0, 1, 0, 0, 1, 1] ++ List.replicate 68 0

def exAt : InducePackedAt where
  data := exP 0
  e := exP 8
  cl := exP 48
  v := exP 24
  base := exP 176
  u := exP 56
  wp := exP 136
  hv := exP 96
  mp := exP 120
  lp := exP 128
  hp := exP 160

end

public section

/-- **The precondition holds in a state.** -/
theorem inducePacked_example [Kraken.Labels] (h20 : 2 ^ 20 ≤ (addrOf ".LCPI686_0").toNat) (h16 : (addrOf ".LCPI686_0").toNat % 16 = 0) (vt : BitVec 64)
    (entry : Int64) : ClaimOf 1 ((inducePackedJob exAt [1] #[1, 1] 1 0).job vt entry).tasks ⟨0, 1, 0⟩ ∧
      ClaimPre 120 ((inducePackedJob exAt [1] #[1, 1] 1 0).job vt entry) (exP 560) (inducePackedJob exAt [1] #[1, 1] 1 0).ChunkInv
        (inducePackedJob exAt [1] #[1, 1] 1 0).Bytes (fun _ _ ↦ True) ⟨0, 1, 0⟩ (exM exWords (addrOf ".LCPI686_0") shuffle 712 0 1) := by
  have hw : exB + 8 * exWords.length ≤ 2 ^ 20 := by decide
  have hl : shuffle.length = 16 := rfl
  have hb : (addrOf ".LCPI686_0").toNat + shuffle.length ≤ 2 ^ 64 := by have := (addrOf ".LCPI686_0").isLt; omega
  have W : ∀ s, s < exWords.length ∧ exWords.getD s 0 < 2 ^ 64 →
      WordAt (exMem exWords (addrOf ".LCPI686_0") shuffle) (exP (8 * s)) 8 (exWords.getD s 0) := fun s h ↦ ex_word hw h20 hb h.1 rfl h.2
  have R : ∀ {o n : Nat}, exB + o + n ≤ 2 ^ 64 ∧ 0 < n → ∀ {p : BitVec 64}, InRange (exP o) n p → exB + o ≤ p.toNat ∧ p.toNat < exB + o + n :=
    fun h _ hp ↦ (in_ex h.1 h.2).mp hp
  have hB : exB = 65536 := rfl
  have hT : ∀ {p : BitVec 64}, InRange (addrOf ".LCPI686_0") 16 p → 2 ^ 20 ≤ p.toNat := fun hp ↦ by
    have := (inRange_iff (by omega)).mp hp; omega
  -- what the claim reads is below the buffer, or the table
  have hR : ∀ p, (inducePackedJob exAt [1] #[1, 1] 1 0).Reads p → p.toNat < exB + 176 ∨ 2 ^ 20 ≤ p.toNat := fun p hp ↦ by
    rcases hp with (hp | hp | hp) | hp | hp | hp | hp | hp | hp | hp | hp
    · have := R (o := 0) (n := 8) (by decide) hp; omega
    · have := R (o := 8) (n := 16) (by decide) hp; omega
    · have := R (o := 24) (n := 24) (by decide) hp; omega
    · have := R (o := 48) (n := 8) (by decide) hp; omega
    · have := R (o := 56) (n := 40) (by decide) hp; omega
    · have := R (o := 96) (n := 24) (by decide) hp; omega
    · have := R (o := 120) (n := 8) (by decide) hp; omega
    · have := R (o := 128) (n := 8) (by decide) hp; omega
    · have := R (o := 136) (n := 24) (by decide) hp; omega
    · have := R (o := 160) (n := 16) (by decide) hp; omega
    · exact .inr (hT hp)
  have hO : ∀ p, (inducePackedJob exAt [1] #[1, 1] 1 0).Out p → exB + 176 ≤ p.toNat ∧ p.toNat < exB + 560 := fun p hp ↦ by
    have := R (o := 176) (n := 384) (by decide) hp; omega
  have N : ∀ {o n : Nat}, exB + o + n ≤ 2 ^ 20 → NoWrap (exP o) n := fun {o n} h ↦ by
    unfold NoWrap; rw [BitVec.toNat_ofNat]; omega
  refine ⟨⟨show 0 < 1 by decide, show 1 ≤ ((1 + 7) / 8 * 2 ^ (1 - 0) + (1 + 7) / 8 - 1) / ((1 + 7) / 8) by decide, show 0 < 1 by decide⟩, rfl, rfl, rfl,
    ⟨show 120 ≤ (exP 712).toNat by decide, show (exP 712).toNat + 8 ≤ 2 ^ 64 by decide, ?_⟩, show (exP 712).toNat % 16 = 8 by decide, fun p hp hJ ↦ ?_,
    W 70 (by decide), ?_, trivial, rfl⟩
  · show Mapped (exMem exWords (addrOf ".LCPI686_0") shuffle) (exP 712 - 120#64) 128
    rw [show exP 712 - 120#64 = exP 592 by decide]
    exact ex_mapped hw h20 hb (by decide)
  · have hp : InRange (exP 712 - 120#64) 128 p := hp
    rw [show exP 712 - 120#64 = exP 592 by decide] at hp
    have h1 := R (o := 592) (n := 128) (by decide) hp
    rcases hJ with hJ | hJ
    · have := hR p hJ; omega
    · have := hO p hJ; omega
  · refine ⟨W 0 (by decide), W 1 (by decide), W 2 (by decide), W 3 (by decide), W 4 (by decide), W 5 (by decide), show 0 < 1 by decide,
      ⟨N (o := 0) (by decide), N (o := 8) (by decide), N (o := 24) (by decide)⟩, ex_mapped (o := 176) (n := 384) hw h20 hb (by decide),
      show (exP 176).toNat + 192 * 2 < 2 ^ 64 by decide, fun p ho hr ↦ ?_,
      ⟨W 6 (by decide), W 7 (by decide), W 8 (by decide), W 9 (by decide), W 10 (by decide), W 11 (by decide), ⟨2, W 12 (by decide)⟩, W 13 (by decide),
        W 14 (by decide), W 15 (by decide), W 16 (by decide), ⟨N (o := 136) (n := 24) (by decide), ex_bytes hw h20 hb (by decide +kernel)⟩,
        ⟨N (o := 160) (n := 16) (by decide), ex_bytes hw h20 hb (by decide +kernel)⟩, ex_label hb, h16⟩,
      ⟨N (o := 48) (by decide), N (o := 56) (by decide), N (o := 96) (by decide), N (o := 120) (by decide), N (o := 128) (by decide)⟩,
      show 0 < 1 by decide, show 2 = 1 * 2 ^ 1 by decide, show 0 ≤ 1 by decide, show 1 < 64 by decide, show (exP 176).toNat % 16 = 0 by decide⟩
    have h1 := hO p ho
    have h2 := hR p hr
    omega

#guard_axioms inducePacked_example

end

end ProverX64V3Clmul.Whir.InducePacked
