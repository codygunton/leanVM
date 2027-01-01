module

public import ProverX64V3Clmul.Whir.InduceBasis.Contract
public import ProverX64V3Clmul.Whir.ChunkWalk.Example

/-!
# `induce_basis`' outputs: a state with the precondition

One group, `log_msg_cols = 1`, `lo = 0`: two chunks of one output. The premise of the contract's claims (`ClaimPre`) holds of the state `exM words …`, for any
address of the product's table above `2^20`, aligned to `16`.
-/

namespace ProverX64V3Clmul.Whir.InduceBasis

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Model.Whir.Induce (Weights8)

@[expose] public section

/-- The state's words: the chain (bytes `0` to `48`), the closure and its captures (`48` to `88`), `low`'s vector, the padded number, `packed`'s vector and the
number of groups (`88` to `152`), `low` and `packed` (`152` to `600`), the buffer (`600` to `648`), the worker's number, and the stack. -/
def exWords : List Nat :=
  [exB + 8, exB + 48, exB + 24, exB + 600, 1, 2, exB + 56, exB + 88, exB + 112, exB + 120, exB + 144, 8, exB + 152, 8, 8, 2, exB + 216, 2, 1] ++
    List.replicate 8 1 ++ (List.replicate 2 ((List.replicate 8 [1, 0]).flatten ++ List.replicate 8 0)).flatten ++ List.replicate 17 0

def exAt : InduceBasisAt where
  data := exP 0
  e := exP 8
  cl := exP 48
  v := exP 24
  base := exP 600
  u := exP 56
  lv := exP 88
  pp := exP 112
  qv := exP 120
  gp := exP 144
  lp := exP 152
  qp := exP 216

def exPacked : Array Weights8 := #[Vector.replicate 8 1, Vector.replicate 8 1]
def exLow : Array K := Array.replicate 8 1

end

public section

/-- **The precondition holds in a state.** -/
theorem induceBasis_example [Kraken.Labels] (h20 : 2 ^ 20 ≤ (addrOf ".LCPI687_0").toNat) (h16 : (addrOf ".LCPI687_0").toNat % 16 = 0) (vt : BitVec 64)
    (entry : Int64) : ClaimOf 1 ((induceBasisJob exAt exPacked exLow 1 1 0).job vt entry).tasks ⟨0, 1, 0⟩ ∧
      ClaimPre 72 ((induceBasisJob exAt exPacked exLow 1 1 0).job vt entry) (exP 648) (induceBasisJob exAt exPacked exLow 1 1 0).ChunkInv
        (induceBasisJob exAt exPacked exLow 1 1 0).Bytes (fun _ _ ↦ True) ⟨0, 1, 0⟩ (exM exWords (addrOf ".LCPI687_0") shuffle 728 0 1) := by
  have hw : exB + 8 * exWords.length ≤ 2 ^ 20 := by decide
  have hl : shuffle.length = 16 := rfl
  have hb : (addrOf ".LCPI687_0").toNat + shuffle.length ≤ 2 ^ 64 := by have := (addrOf ".LCPI687_0").isLt; omega
  have W : ∀ s, s < exWords.length ∧ exWords.getD s 0 < 2 ^ 64 →
      WordAt (exMem exWords (addrOf ".LCPI687_0") shuffle) (exP (8 * s)) 8 (exWords.getD s 0) := fun s h ↦ ex_word hw h20 hb h.1 rfl h.2
  have R : ∀ {o n : Nat}, exB + o + n ≤ 2 ^ 64 ∧ 0 < n → ∀ {p : BitVec 64}, InRange (exP o) n p → exB + o ≤ p.toNat ∧ p.toNat < exB + o + n :=
    fun h _ hp ↦ (in_ex h.1 h.2).mp hp
  have hB : exB = 65536 := rfl
  have hT : ∀ {p : BitVec 64}, InRange (addrOf ".LCPI687_0") 16 p → 2 ^ 20 ≤ p.toNat := fun hp ↦ by
    have := (inRange_iff (by omega)).mp hp; omega
  -- what the claim reads is below the buffer, or the table
  have hR : ∀ p, (induceBasisJob exAt exPacked exLow 1 1 0).Reads p → p.toNat < exB + 600 ∨ 2 ^ 20 ≤ p.toNat := fun p hp ↦ by
    rcases hp with (hp | hp | hp) | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · have := R (o := 0) (n := 8) (by decide) hp; omega
    · have := R (o := 8) (n := 16) (by decide) hp; omega
    · have := R (o := 24) (n := 24) (by decide) hp; omega
    · have := R (o := 48) (n := 8) (by decide) hp; omega
    · have := R (o := 56) (n := 32) (by decide) hp; omega
    · have := R (o := 88) (n := 24) (by decide) hp; omega
    · have := R (o := 112) (n := 8) (by decide) hp; omega
    · have := R (o := 120) (n := 24) (by decide) hp; omega
    · have := R (o := 144) (n := 8) (by decide) hp; omega
    · have := R (o := 152) (n := 64) (by decide) hp; omega
    · have := R (o := 216) (n := 384) (by decide) hp; omega
    · exact .inr (hT hp)
  have hO : ∀ p, (induceBasisJob exAt exPacked exLow 1 1 0).Out p → exB + 600 ≤ p.toNat ∧ p.toNat < exB + 648 := fun p hp ↦ by
    have := R (o := 600) (n := 48) (by decide) hp; omega
  have N : ∀ {o n : Nat}, exB + o + n ≤ 2 ^ 20 → NoWrap (exP o) n := fun {o n} h ↦ by
    unfold NoWrap; rw [BitVec.toNat_ofNat]; omega
  refine ⟨⟨show 0 < 1 by decide, show 1 ≤ (2 ^ 1 + 2 ^ 0 - 1) / 2 ^ 0 by decide, show 0 < 1 by decide⟩, rfl, rfl, rfl,
    ⟨show 72 ≤ (exP 728).toNat by decide, show (exP 728).toNat + 8 ≤ 2 ^ 64 by decide, ?_⟩, show (exP 728).toNat % 16 = 8 by decide, fun p hp hJ ↦ ?_,
    W 81 (by decide), ?_, trivial, rfl⟩
  · show Mapped (exMem exWords (addrOf ".LCPI687_0") shuffle) (exP 728 - 72#64) 80
    rw [show exP 728 - 72#64 = exP 656 by decide]
    exact ex_mapped hw h20 hb (by decide)
  · have hp : InRange (exP 728 - 72#64) 80 p := hp
    rw [show exP 728 - 72#64 = exP 656 by decide] at hp
    have h1 := R (o := 656) (n := 80) (by decide) hp
    rcases hJ with hJ | hJ
    · have := hR p hJ; omega
    · have := hO p hJ; omega
  · refine ⟨W 0 (by decide), W 1 (by decide), W 2 (by decide), W 3 (by decide), W 4 (by decide), W 5 (by decide), show 0 < 2 ^ 0 by decide,
      ⟨N (o := 0) (by decide), N (o := 8) (by decide), N (o := 24) (by decide)⟩, ex_mapped (o := 600) (n := 48) hw h20 hb (by decide),
      show (exP 600).toNat + 24 * 2 < 2 ^ 64 by decide, fun p ho hr ↦ ?_,
      ⟨W 6 (by decide), W 7 (by decide), W 8 (by decide), W 9 (by decide), W 10 (by decide), ⟨8, W 11 (by decide)⟩, W 12 (by decide), W 13 (by decide),
        W 14 (by decide), ⟨2, W 15 (by decide)⟩, W 16 (by decide), W 17 (by decide), W 18 (by decide),
        ⟨N (o := 152) (n := 64) (by decide), ex_bytes hw h20 hb (by decide +kernel)⟩,
        ⟨N (o := 216) (n := 384) (by decide), ex_bytes hw h20 hb (by decide +kernel)⟩, ex_label hb, h16⟩,
      ⟨N (o := 48) (by decide), N (o := 56) (by decide), N (o := 88) (by decide), N (o := 112) (by decide), N (o := 120) (by decide), N (o := 144) (by decide)⟩,
      show 0 < 1 by decide, show 8 = 8 * 1 * 2 ^ 0 by decide, show 2 = 1 * 2 ^ (1 - 0) by decide, show 0 ≤ 1 by decide⟩
    have h1 := hO p ho
    have h2 := hR p hr
    omega

#guard_axioms induceBasis_example

end

end ProverX64V3Clmul.Whir.InduceBasis
