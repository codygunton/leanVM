module

public import ProverX64V3Clmul.Whir.EqualBlocks.Contract
public import ProverX64V3Clmul.Whir.ChunkWalk.Example

/-!
# `equal_blocks`: a state with the precondition

Two blocks of zeros, and a claim of both tasks. The premise of the contract (`ClaimPre`) holds of the state `exM words …`, for any address of `bcmp`'s GOT slot
above `2^20`.
-/

namespace ProverX64V3Clmul.Whir.EqualBlocks

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk

@[expose] public section

/-- The state's words: the chain (bytes `0` to `48`), the output (`48`), the blocks (`56` to `16440`), the worker's number, and the stack. -/
def exWords : List Nat := [exB + 8, exB + 24, exB + 32, exB + 48, exB + 56, 2] ++ List.replicate 2097 0

def exAt : EqualBlocksAt where
  data := exP 0
  e := exP 8
  bp := exP 24
  sl := exP 32
  out := exP 48
  blk := exP 56

/-- The stack: two blocks of zeros. -/
def exStack : Array K := Array.replicate 2048 0

/-- The GOT slot. -/
def exGot [Kraken.Labels] : List UInt8 := (List.range 8).map (byteOf (Kraken.label! "bcmp").toBitVec)

end

public section

theorem exStack_size : exStack.size = 2048 := Array.size_replicate

theorem exBlocks : blocks exStack = 2 := by rw [blocks, exStack_size]

theorem zeros_bytes (n : Nat) : (List.replicate n (0 : K)).flatMap K.toBytes = List.replicate (n * 8) 0 := by
  rw [List.flatMap_replicate, show K.toBytes 0 = List.replicate 8 0 by decide, List.flatten_replicate_replicate]

theorem exBytes : exStack.toList.flatMap K.toBytes = List.replicate 16384 0 := by
  rw [exStack, Array.toList_replicate]; exact zeros_bytes 2048

theorem zeros_getD (n j : Nat) : (List.replicate n 0).getD j 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem exWords_tail {j : Nat} (hj : 6 ≤ j) : exWords.getD j 0 = 0 := by
  rw [exWords, List.getD_append_right _ _ _ _ hj]
  exact zeros_getD _ _

/-- **The precondition holds in a state**, for a claim of a pool of two threads. -/
theorem equalBlocks_example [Kraken.Labels] (h20 : 2 ^ 20 ≤ (gotAddr "bcmp").toNat) (h64 : (gotAddr "bcmp").toNat + 8 ≤ 2 ^ 64) (vt : BitVec 64) (entry : Int64) :
    ClaimOf 2 (exAt.job exStack vt entry).tasks ⟨0, 2, 0⟩ ∧
      ClaimPre 192 (exAt.job exStack vt entry) (exP 16440) (exAt.Inv exStack) (exAt.Bytes exStack) (fun _ _ ↦ True) ⟨0, 2, 0⟩
        (exM exWords (gotAddr "bcmp") exGot 16664 0 2) := by
  have len : exWords.length = 2103 := by decide +kernel
  have hw : exB + 8 * exWords.length ≤ 2 ^ 20 := by rw [len]; decide
  have hl : exGot.length = 8 := rfl
  have hb : (gotAddr "bcmp").toNat + exGot.length ≤ 2 ^ 64 := by omega
  have W : ∀ s, s < exWords.length ∧ exWords.getD s 0 < 2 ^ 64 →
      WordAt (exMem exWords (gotAddr "bcmp") exGot) (exP (8 * s)) 8 (exWords.getD s 0) := fun s h ↦ ex_word hw h20 hb h.1 rfl h.2
  have R : ∀ {o n : Nat}, exB + o + n ≤ 2 ^ 64 ∧ 0 < n → ∀ {p : BitVec 64}, InRange (exP o) n p → exB + o ≤ p.toNat ∧ p.toNat < exB + o + n :=
    fun h _ hp ↦ (in_ex h.1 h.2).mp hp
  have wn : WordAt (exMem exWords (gotAddr "bcmp") exGot) (exP 16440) 8 0 := by
    have := W 2055 (by decide +kernel)
    rwa [show exWords.getD 2055 0 = 0 by decide +kernel] at this
  have hB : exB = 65536 := rfl
  have hs := exStack_size
  have hn := exBlocks
  -- what the claim reads is not the output, and is below the worker's number, or the GOT slot
  have hR : ∀ p, exAt.Reads exStack p → p.toNat < exB + 48 ∨ (exB + 56 ≤ p.toNat ∧ p.toNat < exB + 16440) ∨ 2 ^ 20 ≤ p.toNat := fun p hp ↦ by
    rcases hp with hp | hp | hp | hp | hp | hp
    · have := R (o := 0) (n := 8) (by decide) hp; omega
    · have := R (o := 8) (n := 16) (by decide) hp; omega
    · have := R (o := 24) (n := 8) (by decide) hp; omega
    · have := R (o := 32) (n := 16) (by decide) hp; omega
    · rw [hs] at hp; have := R (o := 56) (n := 8 * 2048) (by decide) hp; omega
    · have := (inRange_iff (by omega)).mp hp; omega
  have hO : ∀ p, exAt.Out exStack p → exB + 48 ≤ p.toNat ∧ p.toNat < exB + 50 := fun p hp ↦ by
    unfold EqualBlocksAt.Out at hp
    rw [hn] at hp
    have := R (o := 48) (n := 2) (by decide) hp; omega
  have N : ∀ {o n : Nat}, exB + o + n ≤ 2 ^ 20 → NoWrap (exP o) n := fun {o n} h ↦ by
    unfold NoWrap; rw [BitVec.toNat_ofNat]; omega
  refine ⟨⟨show 0 < 2 by decide, show 2 ≤ blocks exStack by rw [hn], show 0 < 2 by decide⟩, rfl, rfl, rfl,
    ⟨show 192 ≤ (exP 16664).toNat by decide, show (exP 16664).toNat + 8 ≤ 2 ^ 64 by decide, ?_⟩, show (exP 16664).toNat % 16 = 8 by decide, fun p hp hJ ↦ ?_,
    wn, ?_, trivial, rfl⟩
  · show Mapped (exMem exWords (gotAddr "bcmp") exGot) (exP 16664 - 192#64) 200
    rw [show exP 16664 - 192#64 = exP 16472 by decide]
    exact ex_mapped hw h20 hb (by rw [len]; decide)
  · have hp : InRange (exP 16664 - 192#64) 200 p := hp
    rw [show exP 16664 - 192#64 = exP 16472 by decide] at hp
    have h1 := R (o := 16472) (n := 200) (by decide) hp
    rcases hJ with hJ | hJ
    · have := hR p hJ; omega
    · have := hO p hJ; omega
  · refine { data := W 0 (by decide +kernel), bp := W 1 (by decide +kernel), sl := W 2 (by decide +kernel), out := W 3 (by decide +kernel), blk := W 4 (by decide +kernel)
             len := by rw [hn]; exact W 5 (by decide +kernel)
             ks := ⟨by rw [Array.length_toList, hs]; exact N (o := 56) (by decide), ?_⟩
             got := wordAt_of_bytes fun i hi ↦ ?_
             noWrap := ⟨N (o := 0) (by decide), N (o := 8) (by decide), N (o := 24) (by decide), N (o := 32) (by decide), by unfold NoWrap; omega⟩
             mapped := by rw [hn]; exact ex_mapped (o := 48) (n := 2) hw h20 hb (by rw [len]; decide)
             fits := by rw [hn]; decide
             apart := fun p ho hr ↦ by have h1 := hO p ho; have h2 := hR p hr; omega }
    · rw [exBytes]
      intro i hi
      rw [List.length_replicate] at hi
      rw [show exAt.blk + BitVec.ofNat 64 i = exP (56 + i) by show exP 56 + _ = _; rw [← BitVec.ofNat_add, Nat.add_assoc],
        show (exM exWords (gotAddr "bcmp") exGot 16664 0 2).dmem = exMem exWords (gotAddr "bcmp") exGot from rfl,
        ex_get hw h20 hb (i := 56 + i) (by omega), List.getElem_replicate, exByte, exWords_tail (by omega)]
      refine congrArg some ?_
      simp
    · refine (ex_label hb i (by omega)).trans (congrArg some ?_)
      unfold exGot
      rw [List.getElem_map, List.getElem_range]

#guard_axioms equalBlocks_example

end

end ProverX64V3Clmul.Whir.EqualBlocks
