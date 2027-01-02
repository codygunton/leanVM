module

public import ProverX64V3Clmul.Whir.LiftPatterns.Contract
public import ProverX64V3Clmul.Whir.ChunkWalk.Example

/-!
# `Terms::lift`'s pattern weights: a state with the precondition

One block, one pattern with one claim: one chunk of one element. The premise of the contract's claims (`ClaimPre`) holds of the state `exM words …`, for any
address of the product's table above `2^20`, aligned to `16`.
-/

namespace ProverX64V3Clmul.Whir.LiftPatterns

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk

@[expose] public section

/-- The state's words: the chain (bytes `0` to `48`), the closure and its captures (`48` to `80`), the `Terms` (`80` to `216`), `gamma` and `a` (`216` to `264`), the
pattern (`264` to `384`), its claim (`384`), the buffer (`392` to `416`), the worker's number, and the stack. -/
def exWords : List Nat :=
  [exB + 8, exB + 48, exB + 24, exB + 392, 1, 1, exB + 56, exB + 80, exB + 240, 1,
    1, exB + 216, 1, 0, 0, 0, 1, exB + 264, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 1, 0, 0,
    0, 0, 0, 1, exB + 384, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0] ++ List.replicate 19 0

def exAt : LiftPatternsAt where
  data := exP 0
  e := exP 8
  cl := exP 48
  v := exP 24
  base := exP 392
  u := exP 56
  tp := exP 80
  ap := exP 240
  gp := exP 216
  pp := exP 264
  cps _ := exP 384

/-- The terms: one claim, `0`, with the weight `1` in the only block. -/
def exT : Tms where
  laneVars := 0
  lowVars := 0
  gamma := #[1]
  ranges := [(0, 1)]
  patterns := [⟨[], [0], #[1], #[true]⟩]
  rings := []
  repeats := #[]

end

public section

/-- **The precondition holds in a state**, for a claim of a pool of two threads. -/
theorem liftPatterns_example [Kraken.Labels] (h20 : 2 ^ 20 ≤ (addrOf ".LCPI667_0").toNat) (h16 : (addrOf ".LCPI667_0").toNat % 16 = 0) (vt : BitVec 64)
    (entry : Int64) : ClaimOf 2 ((liftPatternsJob exAt exT [1]).job vt entry).tasks ⟨0, 1, 0⟩ ∧
      ClaimPre 104 ((liftPatternsJob exAt exT [1]).job vt entry) (exP 416) (liftPatternsJob exAt exT [1]).ChunkInv
        (liftPatternsJob exAt exT [1]).Bytes (fun _ _ ↦ True) ⟨0, 1, 0⟩ (exM exWords (addrOf ".LCPI667_0") shuffle 536 0 1) := by
  have hw : exB + 8 * exWords.length ≤ 2 ^ 20 := by decide
  have hl : shuffle.length = 16 := rfl
  have hb : (addrOf ".LCPI667_0").toNat + shuffle.length ≤ 2 ^ 64 := by have := (addrOf ".LCPI667_0").isLt; omega
  have W : ∀ s, s < exWords.length ∧ exWords.getD s 0 < 2 ^ 64 →
      WordAt (exMem exWords (addrOf ".LCPI667_0") shuffle) (exP (8 * s)) 8 (exWords.getD s 0) := fun s h ↦ ex_word hw h20 hb h.1 rfl h.2
  have R : ∀ {o n : Nat}, exB + o + n ≤ 2 ^ 64 ∧ 0 < n → ∀ {p : BitVec 64}, InRange (exP o) n p → exB + o ≤ p.toNat ∧ p.toNat < exB + o + n :=
    fun h _ hp ↦ (in_ex h.1 h.2).mp hp
  have hB : exB = 65536 := rfl
  have hT : ∀ {p : BitVec 64}, InRange (addrOf ".LCPI667_0") 16 p → 2 ^ 20 ≤ p.toNat := fun hp ↦ by
    have := (inRange_iff (by omega)).mp hp; omega
  -- what the claim reads is below the buffer, or the table
  have hR : ∀ p, (liftPatternsJob exAt exT [1]).Reads p → p.toNat < exB + 392 ∨ 2 ^ 20 ≤ p.toNat := fun p hp ↦ by
    rcases hp with (hp | hp | hp) | hp | hp | hp | hp | hp | ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩ | hp
    · have := R (o := 0) (n := 8) (by decide) hp; omega
    · have := R (o := 8) (n := 16) (by decide) hp; omega
    · have := R (o := 24) (n := 24) (by decide) hp; omega
    · have := R (o := 48) (n := 8) (by decide) hp; omega
    · have := R (o := 56) (n := 24) (by decide) hp; omega
    · have := R (o := 80) (n := 136) (by decide) hp; omega
    · have := R (o := 216) (n := 24) (by decide) hp; omega
    · have := R (o := 240) (n := 24) (by decide) hp; omega
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      have := R (o := 296) (n := 16) (by decide) hp; omega
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      have := R (o := 384) (n := 8) (by decide) hp; omega
    · exact .inr (hT hp)
  have hO : ∀ p, (liftPatternsJob exAt exT [1]).Out p → exB + 392 ≤ p.toNat ∧ p.toNat < exB + 416 := fun p hp ↦ by
    have := R (o := 392) (n := 24) (by decide) hp; omega
  have N : ∀ {o n : Nat}, exB + o + n ≤ 2 ^ 20 → NoWrap (exP o) n := fun {o n} h ↦ by
    unfold NoWrap; rw [BitVec.toNat_ofNat]; omega
  refine ⟨⟨show 0 < 1 by decide, show 1 ≤ (2 ^ (0 - 0) * 1 + max 1 1 - 1) / max 1 1 by decide, show 0 < 2 by decide⟩, rfl, rfl, rfl,
    ⟨show 104 ≤ (exP 536).toNat by decide, show (exP 536).toNat + 8 ≤ 2 ^ 64 by decide, ?_⟩, show (exP 536).toNat % 16 = 8 by decide, fun p hp hJ ↦ ?_,
    W 52 (by decide), ?_, trivial, rfl⟩
  · show Mapped (exMem exWords (addrOf ".LCPI667_0") shuffle) (exP 536 - 104#64) 112
    rw [show exP 536 - 104#64 = exP 432 by decide]
    exact ex_mapped hw h20 hb (by decide)
  · have hp : InRange (exP 536 - 104#64) 112 p := hp
    rw [show exP 536 - 104#64 = exP 432 by decide] at hp
    have h1 := R (o := 432) (n := 112) (by decide) hp
    rcases hJ with hJ | hJ
    · have := hR p hJ; omega
    · have := hO p hJ; omega
  · refine ⟨W 0 (by decide), W 1 (by decide), W 2 (by decide), W 3 (by decide), W 4 (by decide), W 5 (by decide), show 0 < 1 by decide,
      ⟨N (o := 0) (by decide), N (o := 8) (by decide), N (o := 24) (by decide)⟩, ex_mapped (o := 392) (n := 24) hw h20 hb (by decide),
      show (exP 392).toNat + 24 * 1 < 2 ^ 64 by decide, fun p ho hr ↦ ?_,
      ⟨W 6 (by decide), W 7 (by decide), W 8 (by decide), W 9 (by decide), W 11 (by decide), W 12 (by decide), W 17 (by decide), W 18 (by decide),
        W 25 (by decide), W 26 (by decide), ex_mapped (o := 80) (n := 136) hw h20 hb (by decide),
        ⟨N (o := 216) (n := 24) (by decide), ex_bytes hw h20 hb (by decide +kernel)⟩, ⟨N (o := 240) (n := 24) (by decide), ex_bytes hw h20 hb (by decide +kernel)⟩,
        ex_label hb, h16⟩, fun i hi ↦ ?_, ⟨N (o := 48) (by decide), N (o := 56) (by decide), N (o := 80) (by decide), N (o := 264) (by decide)⟩, ?_⟩
    · have h1 := hO p ho
      have h2 := hR p hr
      omega
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      refine ⟨W 37 (by decide), W 38 (by decide), N (o := 384) (by decide), fun q hq ↦ ?_⟩
      obtain rfl : q = 0 := Nat.lt_one_iff.mp hq
      exact W 48 (by decide)
    · refine ⟨Nat.le_refl _, show 0 < 64 by decide, fun i hi c hc ↦ ?_⟩
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      obtain rfl : c = 0 := List.mem_singleton.mp hc
      exact ⟨show 0 < 1 by decide, show (0 + 1) * 1 ≤ 1 by decide⟩

#guard_axioms liftPatterns_example

end

end ProverX64V3Clmul.Whir.LiftPatterns
