module

public import ProverX64V3Clmul.Whir.ChunkWalk.Bounds
public import Bridge.ProverX64V3Clmul.Code.Whir.EqualBlocksClosure0Closure0
public import Bridge.ProverAsm.Statement.Commit.Layout
public import ProverAsm.Model.Whir.StackOpen.ProjectEq
public import ProverAsm.Runtime.LibcWitness.Bcmp
public import Common.KBits
import ProverAsm.Heavy

/-!
# `equal_blocks`: the job

`equal_blocks` (`crates/prover/pcs/src/stack_open/basis.rs`) is `map_collect(blocks.len(), |b| b > 0 && blocks[b] == blocks[b - 1])` over the stack's blocks of
`1024` words: task `b` writes one byte, whether block `b` equals the one before. The trampoline compares two blocks by `bcmp`, which it calls through its GOT slot.

- `EqualBlocksAt`: where the closure finds its data. `Reads`, `Inv`, `eff`: what a claim reads, the job's invariant, a claim's effect.
- `EqualBlocksRun`: what is to prove. No claim stops: the bounds check of `blocks[b - 1]` cannot fail for a task below the blocks' number.
- `inv_mapped`, `Inv.of_agree`, `confined`, `apart`: what the theorem on a dispatch asks of the job.
- `bit_eq`: a task's byte from the blocks' bytes.
-/

namespace ProverX64V3Clmul.Whir.EqualBlocks

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Statement.Commit (KsAt)
open ProverAsm.Model.Whir.StackOpen (equalBlocks lowVarsMax)

@[expose] public section

/-- **The chain of pointers**: the environment `data` holds `e`; `e` holds the address `bp` of the output's address `out`, and that of the blocks' slice `sl`:
the address `blk` of the first block and the blocks' number. -/
structure EqualBlocksAt where
  data : BitVec 64
  e : BitVec 64
  bp : BitVec 64
  sl : BitVec 64
  out : BitVec 64
  blk : BitVec 64

/-- The number of blocks. -/
def blocks (stack : Array K) : Nat := stack.size / 1024

/-- Task `b`'s byte. -/
def bit (stack : Array K) (b : Nat) : UInt8 := if (equalBlocks stack).getD b false then 1 else 0

namespace EqualBlocksAt

variable (A : EqualBlocksAt) (stack : Array K)

/-- All that a claim reads. -/
def Reads [Kraken.Labels] (p : BitVec 64) : Prop :=
  InRange A.data 8 p ∨ InRange A.e 16 p ∨ InRange A.bp 8 p ∨ InRange A.sl 16 p ∨ InRange A.blk (8 * stack.size) p ∨ InRange (gotAddr "bcmp") 8 p

/-- The output's bytes. -/
def Out (p : BitVec 64) : Prop := InRange A.out (blocks stack) p

/-- The bytes of claim `c`'s tasks. -/
def W (c : Claim) (p : BitVec 64) : Prop := c.start ≤ (p - A.out).toNat ∧ (p - A.out).toNat < min (blocks stack) c.stop

/-- **A claim's effect**: the byte of each of its tasks. -/
def eff (c : Claim) (d : DataMem) : DataMem :=
  writeBytes d (A.out + BitVec.ofNat 64 c.start) (fun i ↦ bit stack (c.start + i)) (min (blocks stack) c.stop - c.start)

/-- **The job's invariant**: the chain and the stack's words; `bcmp`'s GOT slot; the output mapped, and apart from all that a claim reads. -/
structure Inv [Kraken.Labels] (d : DataMem) : Prop where
  data : WordAt d A.data 8 A.e.toNat
  bp : WordAt d A.e 8 A.bp.toNat
  sl : WordAt d (A.e + 8#64) 8 A.sl.toNat
  out : WordAt d A.bp 8 A.out.toNat
  blk : WordAt d A.sl 8 A.blk.toNat
  len : WordAt d (A.sl + 8#64) 8 (blocks stack)
  ks : KsAt d A.blk stack.toList
  got : WordAt d (gotAddr "bcmp") 8 (Kraken.label! "bcmp").toBitVec.toNat
  noWrap : NoWrap A.data 8 ∧ NoWrap A.e 16 ∧ NoWrap A.bp 8 ∧ NoWrap A.sl 16 ∧ NoWrap (gotAddr "bcmp") 8
  mapped : Mapped d A.out (blocks stack)
  fits : A.out.toNat + blocks stack < 2 ^ 64
  apart : ∀ p, A.Out stack p → ¬ A.Reads stack p

/-- The job's bytes. -/
def Bytes [Kraken.Labels] (p : BitVec 64) : Prop := A.Reads stack p ∨ A.Out stack p

/-- The job as the dispatch publishes it: a task for each block. -/
def job (vt : BitVec 64) (entry : Int64) : Job := ⟨A.data, vt, blocks stack, entry⟩

end EqualBlocksAt

/-- The trampoline. -/
def equalBlocksLabel : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_11map_collectbNCNvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul10stack_open5basis12equal_blocks0E0E0B14_"

/-- The trampoline's own stack: seven pushes and the return address of its call. -/
def frame : Nat := 64

/-- **To prove: the trampoline meets the contract** on `frame` bytes of stack besides the runtime's, and no claim stops. -/
def EqualBlocksRun [Host] : Prop :=
  ∀ k, Placed EqualBlocksClosure0Closure0.code k → ∀ rt S T vt cell (A : EqualBlocksAt) stack Stp, frame + rt.budget ≤ S →
    ClaimRunIn rt S T (A.job stack vt (Kraken.label! equalBlocksLabel)) cell (A.Inv stack) (A.Bytes stack) (A.eff stack) (A.W stack) (fun _ ↦ A.Reads stack) Stp

end

public section

variable {A : EqualBlocksAt} {stack : Array K} {d d' : DataMem}

theorem EqualBlocksAt.W.out {c : Claim} {p : BitVec 64} (h : A.W stack c p) : A.Out stack p := Nat.lt_of_lt_of_le h.2 (Nat.min_le_left _ _)

/-- A byte of the memory after a claim. -/
theorem get?_eff (hf : A.out.toNat + blocks stack < 2 ^ 64) (c : Claim) (d : DataMem) (p : BitVec 64) :
    (A.W stack c p → (A.eff stack c d).get? p = some (bit stack (p - A.out).toNat)) ∧ (¬ A.W stack c p → (A.eff stack c d).get? p = d.get? p) := by
  have hlt := (p - A.out).isLt
  have hm := Nat.min_le_left (blocks stack) c.stop
  unfold EqualBlocksAt.W
  rw [EqualBlocksAt.eff, get?_writeBytes _ _ _ _ _ (by omega)]
  by_cases hs : c.start < min (blocks stack) c.stop
  · have hx : (BitVec.ofNat 64 c.start).toNat = c.start := Nat.mod_eq_of_lt (by omega)
    have e : (p - (A.out + BitVec.ofNat 64 c.start)).toNat = (2 ^ 64 - c.start + (p - A.out).toNat) % 2 ^ 64 := by
      rw [show p - (A.out + BitVec.ofNat 64 c.start) = (p - A.out) - BitVec.ofNat 64 c.start by bv_omega, BitVec.toNat_sub, hx]
    rw [e]
    refine ⟨fun h ↦ ?_, fun h ↦ ite_eq_right (by omega)⟩
    rw [ite_eq_left (by omega)]
    congr 2; omega
  · exact ⟨fun h ↦ by omega, fun _ ↦ ite_eq_right (by omega)⟩

variable [Kraken.Labels]

/-- **What a claim reads is mapped.** -/
theorem inv_mapped (h : A.Inv stack d) {q : BitVec 64} (hq : A.Reads stack q) : (d.get? q).isSome := by
  rcases hq with hq | hq | hq | hq | hq | hq
  · exact mapped_word h.data hq
  · exact mapped_words (n := 1) h.bp ⟨⟨_, h.sl⟩, trivial⟩ hq
  · exact mapped_word h.out hq
  · exact mapped_words (n := 1) h.blk ⟨⟨_, h.len⟩, trivial⟩ hq
  · exact mapped_bytes h.ks.2 (by rw [ks_length]; exact hq)
  · exact mapped_word h.got hq

/-- The invariant holds of each memory that agrees on what a claim reads, with the output mapped. -/
theorem Inv.of_agree (h : A.Inv stack d) (hr : ∀ q, A.Reads stack q → d'.get? q = d.get? q) (hm : ∀ q, A.Out stack q → (d'.get? q).isSome) : A.Inv stack d' := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := h.noWrap
  have R1 := fun p (hp : InRange A.data 8 p) ↦ hr p (.inl hp)
  have R2 := fun p (hp : InRange A.e 16 p) ↦ hr p (.inr (.inl hp))
  have R3 := fun p (hp : InRange A.bp 8 p) ↦ hr p (.inr (.inr (.inl hp)))
  have R4 := fun p (hp : InRange A.sl 16 p) ↦ hr p (.inr (.inr (.inr (.inl hp))))
  have R6 := fun p (hp : InRange (gotAddr "bcmp") 8 p) ↦ hr p (.inr (.inr (.inr (.inr (.inr hp)))))
  exact { data := word_agree0 R1 n1 (by decide) h.data, bp := word_agree0 R2 n2 (by decide) h.bp, sl := word_agree R2 n2 8 (by decide) h.sl
          out := word_agree0 R3 n3 (by decide) h.out, blk := word_agree0 R4 n4 (by decide) h.blk, len := word_agree R4 n4 8 (by decide) h.len
          ks := ks_agree (fun p hp ↦ hr p (.inr (.inr (.inr (.inr (.inl (by simpa using hp))))))) h.ks
          got := word_agree0 R6 n5 (by decide) h.got, noWrap := h.noWrap
          mapped := fun i hi ↦ hm _ (by rw [EqualBlocksAt.Out, InRange, toNat_add_ofNat_sub _ (by have := h.fits; omega)]; exact hi)
          fits := h.fits, apart := h.apart }

/-- **Concurrent claims do not meet**: their tasks are apart, and no claim writes what another reads. -/
theorem apart (h : A.Inv stack d) {c c' : Claim} (ha : RangesApart c c') {p : BitVec 64} (hw : A.W stack c p) : ¬ A.W stack c' p ∧ ¬ A.Reads stack p := by
  refine ⟨fun hw' ↦ ?_, h.apart p hw.out⟩
  unfold EqualBlocksAt.W at hw hw'
  rcases ha with ha | ha <;> omega

/-- **The claims are confined to their tasks' bytes**, where the dispatcher's number at `cell` is none of the job's. -/
theorem confined (hf : A.out.toNat + blocks stack < 2 ^ 64) {cell : BitVec 64} (hcell : ∀ i < 8, ¬ A.Bytes stack (cell + BitVec.ofNat 64 i)) :
    Confined (A.eff stack) (A.W stack) (fun _ ↦ A.Reads stack) cell :=
  ⟨fun c d p hp ↦ (get?_eff hf c d p).2 hp, fun c d d' _ p hp ↦ ((get?_eff hf c d p).1 hp).trans ((get?_eff hf c d' p).1 hp).symm,
    fun _ i hi ↦ ⟨fun hw ↦ hcell i hi (.inr hw.out), fun hr ↦ hcell i hi (.inl hr)⟩⟩

/-! ## A task's byte -/

omit [Kraken.Labels] in
theorem bit_zero (stack : Array K) : bit stack 0 = 0 := by
  unfold bit
  rw [ite_eq_right]
  intro h
  exact absurd (ProverAsm.Model.Whir.StackOpen.equalBlocks_true stack 0 h).1 (Nat.lt_irrefl _)

omit [Kraken.Labels] in
/-- **Task `b`'s byte** tells whether the bytes of the blocks `b - 1` and `b` are equal. -/
theorem bit_eq (h : KsAt d A.blk stack.toList) {b : Nat} (h0 : 0 < b) (hb : b < blocks stack) : bit stack b =
    if NativeRustcX64.bytesOf d (A.blk + BitVec.ofNat 64 (8192 * b)) 8192 = NativeRustcX64.bytesOf d (A.blk + BitVec.ofNat 64 (8192 * (b - 1))) 8192 then 1 else 0 := by
  have hs : 1024 * b + 1024 ≤ stack.size := by unfold blocks at hb; omega
  have word : ∀ c ≤ b, ∀ x < 1024, ∀ i < 8, d.get? (A.blk + BitVec.ofNat 64 (8192 * c) + BitVec.ofNat 64 (8 * x + i)) =
      some (Sym.byteOf (stack.getD (1024 * c + x) 0).lane.toBitVec i) := fun c hc x hx i hi ↦ by
    have hl : 1024 * c + x < stack.toList.length := by simp; omega
    have := byte_of_word (ks_word h hl) rfl hi
    rw [show stack.toList.getD (1024 * c + x) 0 = stack.getD (1024 * c + x) 0 by simp [List.getD_eq_getElem?_getD]] at this
    rw [← this, add_ofNat_add, add_ofNat_add]
    congr 3; omega
  have key : (equalBlocks stack).getD b false = true ↔ ∀ x < 1024, stack.getD (1024 * b + x) 0 = stack.getD (1024 * (b - 1) + x) 0 := by
    have hb' : b < stack.size / 2 ^ lowVarsMax := hb
    rw [equalBlocks, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hb', Option.getD_some]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq, h0, true_and, show 2 ^ lowVarsMax = 1024 from rfl, Nat.mul_comm _ 1024]
  have e : ∀ {p q : Prop} [Decidable p] [Decidable q], (p ↔ q) → (if p then (1 : UInt8) else 0) = if q then 1 else 0 := fun h ↦ by simp only [h]
  unfold bit
  refine e (key.trans ?_)
  rw [LibcWitness.bytesOf_eq_iff]
  refine ⟨fun hk t ht ↦ ?_, fun hk x hx ↦ ?_⟩
  · have ht' : 8 * (t / 8) + t % 8 = t := Nat.div_add_mod t 8
    rw [← ht', word b (Nat.le_refl _) _ (by omega) _ (by omega), word (b - 1) (by omega) _ (by omega) _ (by omega), hk _ (by omega)]
  · have h1 : WordAt d (A.blk + BitVec.ofNat 64 (8192 * b) + BitVec.ofNat 64 (8 * x)) 8 (stack.getD (1024 * b + x) 0).lane.toBitVec.toNat :=
      wordAt_of_bytes fun i hi ↦ by rw [add_ofNat_add]; exact word b (Nat.le_refl _) x hx i hi
    have h2 : WordAt d (A.blk + BitVec.ofNat 64 (8192 * b) + BitVec.ofNat 64 (8 * x)) 8 (stack.getD (1024 * (b - 1) + x) 0).lane.toBitVec.toNat :=
      wordAt_of_bytes fun i hi ↦ by
        have := hk (8 * x + i) (by omega)
        rw [word b (Nat.le_refl _) x hx i hi, word (b - 1) (by omega) x hx i hi] at this
        rw [add_ofNat_add, word b (Nat.le_refl _) x hx i hi]
        exact congrArg some this
    exact K.lane_injective (UInt64.toNat_inj.mp (h1.2.symm.trans h2.2))

end

#guard_axioms inv_mapped
#guard_axioms Inv.of_agree
#guard_axioms apart

end ProverX64V3Clmul.Whir.EqualBlocks
