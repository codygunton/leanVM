module

public import ProverX64V3Clmul.Whir.FoldLanes.Contract
public import ProverX64V3Clmul.Whir.ChunkWalk.Example

/-!
# `fold_lanes`: a state with the precondition

One lane of eight words: one chunk of eight elements, with `32768` bytes of stack. The premise of the contract's claims (`ClaimPre`) holds of the state
`exM words …`, for any address of the product's table above `2^20`, aligned to `32`, with `memset`'s GOT slot just after the table.
-/

namespace ProverX64V3Clmul.Whir.FoldLanes

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk

@[expose] public section

/-- The state's words: the chain (bytes `0` to `48`), the closure, its capture and the lanes' vector (`48` to `88`), the lane's entry (`88` to `128`), its words
(`128` to `192`), the buffer (`192` to `384`), the worker's number, and the stack. -/
def exWords : List Nat :=
  [exB + 8, exB + 48, exB + 24, exB + 192, 512, 8, exB + 56, exB + 64, 1, exB + 88, 1, 1, 0, 0, exB + 128, 1, 1, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 4124 0

def exAt : FoldLanesAt where
  data := exP 0
  e := exP 8
  cl := exP 48
  v := exP 24
  base := exP 192
  u := exP 56
  lv := exP 64
  lp := exP 88
  sp _ := exP 128

/-- The lane: the weight `1`, the words `1, 0, …`. -/
def exLanes : List (E × List K) := [(1, [1, 0, 0, 0, 0, 0, 0, 0])]

/-- The table, then the GOT slot. -/
def exTab [Kraken.Labels] : List UInt8 := (shuffle ++ shuffle) ++ (List.range 8).map (byteOf (Kraken.label! "memset").toBitVec)

end

public section

/-- **The precondition holds in a state**, for a claim of a pool of two threads. -/
theorem foldLanes_example [Kraken.Labels] (h20 : 2 ^ 20 ≤ (addrOf ".LCPI669_0").toNat) (h32 : (addrOf ".LCPI669_0").toNat % 32 = 0)
    (h64 : (addrOf ".LCPI669_0").toNat + 40 ≤ 2 ^ 64) (hg : gotAddr "memset" = addrOf ".LCPI669_0" + BitVec.ofNat 64 32) (vt : BitVec 64) (entry : Int64) :
    ClaimOf 2 ((foldLanesJob exAt exLanes 8).job vt entry).tasks ⟨0, 1, 0⟩ ∧
      ClaimPre 32768 ((foldLanesJob exAt exLanes 8).job vt entry) (exP 384) (foldLanesJob exAt exLanes 8).ChunkInv
        (foldLanesJob exAt exLanes 8).Bytes (fun _ _ ↦ True) ⟨0, 1, 0⟩ (exM exWords (addrOf ".LCPI669_0") exTab 33176 0 1) := by
  have len : exWords.length = 4148 := by decide +kernel
  have hw : exB + 8 * exWords.length ≤ 2 ^ 20 := by rw [len]; decide
  have hl : exTab.length = 40 := rfl
  have hb : (addrOf ".LCPI669_0").toNat + exTab.length ≤ 2 ^ 64 := by omega
  have W : ∀ s, s < exWords.length ∧ exWords.getD s 0 < 2 ^ 64 →
      WordAt (exMem exWords (addrOf ".LCPI669_0") exTab) (exP (8 * s)) 8 (exWords.getD s 0) := fun s h ↦ ex_word hw h20 hb h.1 rfl h.2
  have R : ∀ {o n : Nat}, exB + o + n ≤ 2 ^ 64 ∧ 0 < n → ∀ {p : BitVec 64}, InRange (exP o) n p → exB + o ≤ p.toNat ∧ p.toNat < exB + o + n :=
    fun h _ hp ↦ (in_ex h.1 h.2).mp hp
  have hB : exB = 65536 := rfl
  have tb : BytesAt (exMem exWords (addrOf ".LCPI669_0") exTab) (addrOf ".LCPI669_0") exTab := ex_label hb
  have eg : (gotAddr "memset").toNat = (addrOf ".LCPI669_0").toNat + 32 := by rw [hg, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hT : ∀ {p : BitVec 64}, InRange (addrOf ".LCPI669_0") 32 p ∨ InRange (gotAddr "memset") 8 p → 2 ^ 20 ≤ p.toNat := fun hp ↦ by
    rcases hp with hp | hp <;> have := (inRange_iff (by omega)).mp hp <;> omega
  -- what the claim reads is below the buffer, or at the labels
  have hR : ∀ p, (foldLanesJob exAt exLanes 8).Reads p → p.toNat < exB + 192 ∨ 2 ^ 20 ≤ p.toNat := fun p hp ↦ by
    rcases hp with (hp | hp | hp) | hp | hp | hp | hp | ⟨i, hi, hp⟩ | hp
    · have := R (o := 0) (n := 8) (by decide) hp; omega
    · have := R (o := 8) (n := 16) (by decide) hp; omega
    · have := R (o := 24) (n := 24) (by decide) hp; omega
    · have := R (o := 48) (n := 8) (by decide) hp; omega
    · have := R (o := 56) (n := 8) (by decide) hp; omega
    · have := R (o := 72) (n := 16) (by decide) hp; omega
    · have := R (o := 88) (n := 40) (by decide) hp; omega
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      have := R (o := 128) (n := 64) (by decide) hp; omega
    · exact .inr (hT hp)
  have hO : ∀ p, (foldLanesJob exAt exLanes 8).Out p → exB + 192 ≤ p.toNat ∧ p.toNat < exB + 384 := fun p hp ↦ by
    have := R (o := 192) (n := 192) (by decide) hp; omega
  have N : ∀ {o n : Nat}, exB + o + n ≤ 2 ^ 20 → NoWrap (exP o) n := fun {o n} h ↦ by
    unfold NoWrap; rw [BitVec.toNat_ofNat]; omega
  refine ⟨⟨show 0 < 1 by decide, show 1 ≤ (8 + 512 - 1) / 512 by decide, show 0 < 2 by decide⟩, rfl, rfl, rfl,
    ⟨show 32768 ≤ (exP 33176).toNat by decide, show (exP 33176).toNat + 8 ≤ 2 ^ 64 by decide, ?_⟩, show (exP 33176).toNat % 16 = 8 by decide, fun p hp hJ ↦ ?_,
    W 48 (by decide +kernel), ?_, trivial, rfl⟩
  · show Mapped (exMem exWords (addrOf ".LCPI669_0") exTab) (exP 33176 - 32768#64) 32776
    rw [show exP 33176 - 32768#64 = exP 408 by decide]
    exact ex_mapped hw h20 hb (by rw [len])
  · have hp : InRange (exP 33176 - 32768#64) 32776 p := hp
    rw [show exP 33176 - 32768#64 = exP 408 by decide] at hp
    have h1 := R (o := 408) (n := 32776) (by decide) hp
    rcases hJ with hJ | hJ
    · have := hR p hJ; omega
    · have := hO p hJ; omega
  · refine ⟨W 0 (by decide +kernel), W 1 (by decide +kernel), W 2 (by decide +kernel), W 3 (by decide +kernel), W 4 (by decide +kernel), W 5 (by decide +kernel),
      show 0 < 512 by decide, ⟨N (o := 0) (by decide), N (o := 8) (by decide), N (o := 24) (by decide)⟩,
      ex_mapped (o := 192) (n := 192) hw h20 hb (by rw [len]; decide), show (exP 192).toNat + 24 * 8 < 2 ^ 64 by decide, fun p ho hr ↦ ?_,
      ⟨W 6 (by decide +kernel), W 7 (by decide +kernel), W 9 (by decide +kernel), W 10 (by decide +kernel), ⟨fun i hi ↦ ?_, h32⟩, ?_⟩, fun i hi ↦ ?_,
      ⟨N (o := 48) (by decide), N (o := 56) (by decide), N (o := 72) (by decide), N (o := 88) (by decide), by unfold NoWrap; omega⟩, ⟨1, rfl⟩, fun i hi ↦ ?_⟩
    · have h1 := hO p ho
      have h2 := hR p hr
      omega
    · have hi : i < 32 := hi
      refine (tb i (by omega)).trans ?_
      exact congrArg some (List.getElem_append_left (show i < (shuffle ++ shuffle).length from hi))
    · refine wordAt_of_bytes fun i hi ↦ ?_
      rw [hg, add_ofNat_add]
      refine (tb (32 + i) (by omega)).trans ?_
      refine congrArg some ((List.getElem_append_right (show (shuffle ++ shuffle).length ≤ 32 + i from Nat.le_add_right 32 i)).trans ?_)
      rw [List.getElem_map, List.getElem_range]
      congr 1; show 32 + i - 32 = i; omega
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      exact ⟨ex_bytes (o := 88) hw h20 hb (by decide +kernel), W 14 (by decide +kernel), W 15 (by decide +kernel), N (o := 128) (n := 64) (by decide),
        ex_bytes (o := 128) hw h20 hb (by decide +kernel)⟩
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      exact ⟨⟨1, rfl⟩, Nat.le_refl 8⟩

#guard_axioms foldLanes_example

end

end ProverX64V3Clmul.Whir.FoldLanes
