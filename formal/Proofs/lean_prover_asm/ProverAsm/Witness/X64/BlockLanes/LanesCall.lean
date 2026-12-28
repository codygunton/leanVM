module

public import ProverAsm.Witness.X64.BlockLanes.LanesWalks
public import ProverAsm.Witness.X64.Lanes.Prologue
import Mathlib.Data.BitVec
import Mathlib.Tactic.Ring

/-!
# `block_lanes_into`'s `lanes` closure: its contract, its frame and its loop invariants

The contract (`BlLanesSpec`): with RDI the lanes' buffer `dst`, RSI its length `len` in words, RDX
the segment `mm` and RCX the state `st`, the closure writes, for each lane `l < 25` and word `w < 8`,
the bit transpose of the 64 state rows `st[64·l + c][w]` (`c < 64`) into the 64 words
`dst[(25·mm + l)·512 + 64·w ..]` (`blDst`): bit `c` of word `z` is bit `z` of the state's word
`8·(64·l + c) + w`. Memory changes only in those runs (`BlDsts`) and on the scratch stack. The
buffer holds the segments up to `mm` (`512·25·(mm + 1) ≤ len`), so the slice's bounds checks pass.

A call (`Call`): its entry state, scratch budget and arguments.

- `Call.F`: the frame, RSP after the six pushes, `andq $-32` and `subq $672`: 32-aligned, `728` to
  `744` bytes below the entry's RSP (`Call.Ok.F_facts`);
- `Call.Ok`: `BlLanesPre`'s facts by name, and a budget of at least `744` bytes;
- `Call.Base`: what holds at the loop heads and the latch: RSP the frame, the pushes, `25·mm` at
  frame offset `24`, the frame pointers, the arguments, memory the entry's outside `Changes`;
- `Call.LaneInv l`, `Call.WordInv l w`, `Call.Latch l w`: the lane loop's head, the word loop's
  head and its latch, with the runs written so far (`Call.RunOk`).
-/

namespace ProverAsm.Witness.X64.BlockLanes

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Witness.X64.Lanes (Table TablesIn InTables tableAddr M32 sub_add_ofNat)

@[expose] public section

/-- `block_lanes_into`'s `lanes` closure. -/
def blLanesLabel : Label :=
  "_RNCINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witness5blockNCNCNvB4_16block_lanes_into00Es_0B6_"

/-- Word `(25·mm + l)·512 + 64·w + z` of the lanes' buffer at `dst`. -/
def blDst (dst : BitVec 64) (mm l w z : Nat) : BitVec 64 :=
  dst + BitVec.ofNat 64 (8 * ((25 * mm + l) * 512 + 64 * w + z))

/-- The bytes of the lanes' buffer through segment `mm`. -/
def dstBytes (mm : Nat) : Nat := 8 * (512 * (25 * (mm + 1)))

/-- The 200 destination runs of 64 words, one per lane `l < 25` and word `w < 8`. -/
def BlDsts (dst : BitVec 64) (mm : Nat) (p : BitVec 64) : Prop :=
  ∃ l < 25, ∃ w < 8, InRange (blDst dst mm l w 0) 512 p

section
variable [Kraken.Labels]

/-- **The closure's precondition**: the arguments; the buffer holds the segments up to `mm`; the
state and those segments mapped, not wrapping; the constants; the destination runs apart from the
state, the constants and the stack, which is apart from the state and the constants; RSP `8`
modulo `16`; the direction flag clear. -/
def BlLanesPre (S : Nat) (dst st : BitVec 64) (len mm : Nat) (m : MachineData) : Prop :=
  reg m .rdi = dst ∧ (reg m .rsi).toNat = len ∧ (reg m .rdx).toNat = mm ∧ reg m .rcx = st ∧
    512 * (25 * (mm + 1)) ≤ len ∧ Mapped m.dmem st 102400 ∧ NoWrap st 102400 ∧
    Mapped m.dmem dst (dstBytes mm) ∧ NoWrap dst (dstBytes mm) ∧ TablesIn m.dmem blTables ∧
    (∀ p, BlDsts dst mm p → ¬ InRange st 102400 p ∧ ¬ InTables blTables p ∧ ¬ scratchRet m S p) ∧
    (∀ p, scratchRet m S p → ¬ InRange st 102400 p ∧ ¬ InTables blTables p) ∧
    StackOk m S ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false

/-- **The closure's postcondition**: bit `c` of destination word `z` of lane `l` and word `w` is
bit `z` of the state's word `8·(64·l + c) + w`; memory changes only in the destination runs and on
the scratch stack; the callee-saved registers and the mapped memory are kept; the direction flag
clear. -/
def BlLanesPost (S : Nat) (dst st : BitVec 64) (mm : Nat) (m m' : MachineData) : Prop :=
  (∀ l < 25, ∀ w < 8, ∀ z < 64, ∃ v : BitVec 64, WordAt m'.dmem (blDst dst mm l w z) 8 v.toNat ∧
    ∀ c < 64, v.getLsbD c = (BitVec.ofNat 64
      (wordOf m.dmem (st + BitVec.ofNat 64 (8 * (8 * (64 * l + c) + w))) 8)).getLsbD z) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ BlDsts dst mm p ∨ scratch m S p) ∧ Saved m m' ∧
    m'.df = false

end

/-- **The closure's contract**, with `S` bytes of scratch stack. -/
def BlLanesSpec [Host] (S : Nat) : Prop :=
  ∀ dst st len mm, Spec (Kraken.label! blLanesLabel) (BlLanesPre S dst st len mm)
    (BlLanesPost S dst st mm)

/-- **A call of the closure**: the entry state, the scratch budget and the arguments. -/
structure Call where
  m0 : MachineData
  S : Nat
  dst : BitVec 64
  st : BitVec 64
  len : Nat
  mm : Nat

namespace Call

variable (c : Call)

/-- RSP at the entry. -/
def rsp0 : BitVec 64 := rspOf c.m0

/-- **The frame**: RSP after the pushes, `andq $-32` and `subq $672`. -/
def F : BitVec 64 := ((c.rsp0 - 48#64) &&& BitVec.ofNat 64 M32) - 672#64

/-- The rows of lane `l` and word `w`: `state[64·l + z][w]` for `z < 64`, `64` bytes apart. -/
def rows (l w : Nat) : BitVec 64 := c.st + BitVec.ofNat 64 (4096 * l + 8 * w)

/-- The destination run of lane `l` and word `w`. -/
def D (l w : Nat) : BitVec 64 := blDst c.dst c.mm l w 0

section
variable [Kraken.Labels]

/-- What the closure may change: the destination runs and the scratch stack. -/
def Changes (p : BitVec 64) : Prop := BlDsts c.dst c.mm p ∨ scratch c.m0 c.S p

/-- **A run written**: the run of lane `l` and word `w` in `d` holds the transpose of the rows. -/
def RunOk (d : DataMem) (l w : Nat) : Prop :=
  ∀ z < 64, ∃ v : BitVec 64, WordAt d (blDst c.dst c.mm l w z) 8 v.toNat ∧
    ∀ b < 64, v.getLsbD b = (BitVec.ofNat 64
      (wordOf c.m0.dmem (c.st + BitVec.ofNat 64 (8 * (8 * (64 * l + b) + w))) 8)).getLsbD z

/-- **`BlLanesPre`'s facts**, by name, and the budget. -/
structure Ok : Prop where
  rdi : c.m0.regs.get64 .rdi = c.dst
  rsi : (c.m0.regs.get64 .rsi).toNat = c.len
  rdx : (c.m0.regs.get64 .rdx).toNat = c.mm
  rcx : c.m0.regs.get64 .rcx = c.st
  len : 512 * (25 * (c.mm + 1)) ≤ c.len
  stM : Mapped c.m0.dmem c.st 102400
  stNW : NoWrap c.st 102400
  dstM : Mapped c.m0.dmem c.dst (dstBytes c.mm)
  dstNW : NoWrap c.dst (dstBytes c.mm)
  tables : TablesIn c.m0.dmem blTables
  dsts : ∀ p, BlDsts c.dst c.mm p → ¬ InRange c.st 102400 p ∧ ¬ InTables blTables p ∧
    ¬ scratchRet c.m0 c.S p
  stack : ∀ p, scratchRet c.m0 c.S p → ¬ InRange c.st 102400 p ∧ ¬ InTables blTables p
  stackOk : StackOk c.m0 c.S
  align : c.rsp0.toNat % 16 = 8
  df : c.m0.df = false
  budget : 744 ≤ c.S

/-- **What holds at the loop heads and the latch**: RSP the frame, RBP the pushed RBP's address,
the pushed registers, `25·mm` at frame offset `24`, the frame pointers, the arguments, memory the
entry's outside `Changes` and still mapped, the direction flag clear. -/
structure Base (d : MachineData) : Prop where
  rsp : rspOf d = c.F
  rbp : d.regs.get64 .rbp = c.rsp0 - 8#64
  pRbx : WordAt d.dmem (c.rsp0 - 48#64) 8 (c.m0.regs.get64 .rbx).toNat
  pR12 : WordAt d.dmem (c.rsp0 - 40#64) 8 (c.m0.regs.get64 .r12).toNat
  pR13 : WordAt d.dmem (c.rsp0 - 32#64) 8 (c.m0.regs.get64 .r13).toNat
  pR14 : WordAt d.dmem (c.rsp0 - 24#64) 8 (c.m0.regs.get64 .r14).toNat
  pR15 : WordAt d.dmem (c.rsp0 - 16#64) 8 (c.m0.regs.get64 .r15).toNat
  pRbp : WordAt d.dmem (c.rsp0 - 8#64) 8 (c.m0.regs.get64 .rbp).toNat
  f24 : WordAt d.dmem (c.F + 24#64) 8 (BitVec.ofNat 64 (25 * c.mm)).toNat
  ptrs : ∀ p ∈ ptrRegs, d.regs.get64 p.1 = Transpose.symVal c.F p.2
  rdi : d.regs.get64 .rdi = c.dst
  rsi : d.regs.get64 .rsi = BitVec.ofNat 64 c.len
  rcx : d.regs.get64 .rcx = c.st
  same : SameOutside c.m0.dmem d.dmem c.Changes
  kept : Kept c.m0.dmem d.dmem
  df : d.df = false

/-- **At the lane loop's head** (`laneAt`) for lane `l`: R15 `l`, the runs of the lanes before
written. -/
structure LaneInv (l : Nat) (d : MachineData) : Prop where
  base : c.Base d
  hl : l < 25
  r15 : d.regs.get64 .r15 = BitVec.ofNat 64 l
  runs : ∀ l' < l, ∀ w' < 8, c.RunOk d.dmem l' w'

/-- The registers of lane `l`'s words: R13 the rows' offset `4096·l`, R15 the next lane, R12 the
destination's offset `(25·mm + l)·512`. -/
structure LaneRegs (l : Nat) (d : MachineData) : Prop where
  r13 : d.regs.get64 .r13 = BitVec.ofNat 64 (4096 * l)
  r15 : d.regs.get64 .r15 = BitVec.ofNat 64 (l + 1)
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 ((25 * c.mm + l) * 512)

/-- **At the word loop's head** (`wordAt`) for lane `l` and word `w`: RAX `w`, the runs before
written. -/
structure WordInv (l w : Nat) (d : MachineData) : Prop where
  base : c.Base d
  lane : c.LaneRegs l d
  hl : l < 25
  hw : w < 8
  rax : d.regs.get64 .rax = BitVec.ofNat 64 w
  runs : ∀ l' < 25, ∀ w' < 8, (l' < l ∨ (l' = l ∧ w' < w)) → c.RunOk d.dmem l' w'

/-- **At the word loop's latch** (`latchAt`) after lane `l`'s word `w`: R9 `w + 1`, the runs through
it written. -/
structure Latch (l w : Nat) (d : MachineData) : Prop where
  base : c.Base d
  lane : c.LaneRegs l d
  hl : l < 25
  hw : w < 8
  r9 : d.regs.get64 .r9 = BitVec.ofNat 64 (w + 1)
  runs : ∀ l' < 25, ∀ w' < 8, (l' < l ∨ (l' = l ∧ w' ≤ w)) → c.RunOk d.dmem l' w'

end

/-- The closure's postcondition at a machine state. -/
def Post [Host] (st : MachineState) : Prop :=
  st.pc = retOf c.m0 ∧ rspOf st.data = c.rsp0 + 8#64 ∧ BlLanesPost c.S c.dst c.st c.mm c.m0 st.data

end Call

end

public section

namespace Call

variable {c : Call}

theorem scratchRet_of_scratch {m : MachineData} {S : Nat} {p : BitVec 64} (hp : scratch m S p) :
    scratchRet m S p := by
  unfold scratch at hp
  unfold scratchRet InRange
  unfold InRange at hp
  omega

theorem ok_of_pre [Kraken.Labels] (h : BlLanesPre c.S c.dst c.st c.len c.mm c.m0) (hS : 744 ≤ c.S) :
    c.Ok := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hS⟩

theorem RunOk.of_agree [Kraken.Labels] {d d' : DataMem} {l w : Nat} (hr : c.RunOk d l w)
    (he : ∀ z < 64, ∀ i < 8, d'.get? (blDst c.dst c.mm l w z + BitVec.ofNat 64 i) =
      d.get? (blDst c.dst c.mm l w z + BitVec.ofNat 64 i)) : c.RunOk d' l w := by
  intro z hz
  obtain ⟨v, hv, hb⟩ := hr z hz
  exact ⟨v, hv.of_agree (he z hz), hb⟩

namespace Ok

variable [Kraken.Labels] (h : c.Ok)
include h

theorem rsp0_ge : c.S ≤ c.rsp0.toNat := h.stackOk.1

theorem rsp0_top : c.rsp0.toNat + 8 ≤ 2 ^ 64 := h.stackOk.2.1

theorem len_lt : c.len < 2 ^ 64 := by rw [← h.rsi]; exact BitVec.isLt _

/-- **The frame**: 32-aligned, `728` to `744` bytes below the entry's RSP. -/
theorem F_facts : c.F.toNat % 32 = 0 ∧ c.F.toNat + 728 ≤ c.rsp0.toNat ∧
    c.rsp0.toNat ≤ c.F.toNat + 744 := by
  have h1 := h.rsp0_ge
  have h2 := h.align
  have h3 := h.budget
  have e48 : (c.rsp0 - 48#64).toNat = c.rsp0.toNat - 48 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := c.rsp0.isLt; omega
  have eA := Lanes.Call.and_m32_64 (c.rsp0 - 48#64)
  rw [e48] at eA
  have eF : c.F.toNat = (c.rsp0.toNat - 48) / 32 * 32 - 672 := by
    show (((c.rsp0 - 48#64) &&& BitVec.ofNat 64 M32) - 672#64).toNat = _
    rw [BitVec.toNat_sub, eA]
    simp only [BitVec.toNat_ofNat]
    omega
  omega

/-- The frame and the pushes lie in the call's own stack. -/
theorem F_ge : c.rsp0.toNat - c.S ≤ c.F.toNat := by
  have := h.F_facts; have := h.budget; omega

/-- The stack below the entry's RSP. -/
theorem toNat_stack : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = c.rsp0.toNat - c.S := by
  show (c.rsp0 - BitVec.ofNat 64 c.S).toNat = _
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := h.rsp0_ge; have := c.rsp0.isLt; have : c.S < 2 ^ 64 := by omega
  omega

/-- An address of the stack below the entry's RSP is scratch. -/
theorem scratch_of {p : BitVec 64} (h1 : c.rsp0.toNat - c.S ≤ p.toNat) (h2 : p.toNat < c.rsp0.toNat) :
    scratch c.m0 c.S p := by
  show InRange (rspOf c.m0 - BitVec.ofNat 64 c.S) c.S p
  have := h.rsp0_ge; have := h.rsp0_top
  rw [inRange_iff (by rw [h.toNat_stack]; omega), h.toNat_stack]
  omega

/-- An address of the stack below the entry's RSP, or of the return address, is the call's own. -/
theorem scratchRet_of {p : BitVec 64} (h1 : c.rsp0.toNat - c.S ≤ p.toNat)
    (h2 : p.toNat < c.rsp0.toNat + 8) : scratchRet c.m0 c.S p := by
  show InRange (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) p
  have := h.rsp0_ge; have := h.rsp0_top
  rw [inRange_iff (by rw [h.toNat_stack]; omega), h.toNat_stack]
  omega

/-- The stack and the return address are mapped at the entry. -/
theorem mapped_stack {a : BitVec 64} {k : Nat} (h1 : c.rsp0.toNat - c.S ≤ a.toNat)
    (h2 : a.toNat + k ≤ c.rsp0.toNat + 8) : Mapped c.m0.dmem a k := fun i hi ↦ by
  have := h.rsp0_ge; have := h.rsp0_top
  have e : a + BitVec.ofNat 64 i = (rspOf c.m0 - BitVec.ofNat 64 c.S) +
      BitVec.ofNat 64 (a.toNat - (c.rsp0.toNat - c.S) + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, h.toNat_stack, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [e]
  exact h.stackOk.2.2 _ (by omega)

theorem toNat_F_add {o : Nat} (ho : o ≤ 728) : (c.F + BitVec.ofNat 64 o).toNat = c.F.toNat + o := by
  have := h.F_facts; have := h.rsp0_top
  rw [toNat_add_ofNat _ _ (by omega)]

theorem toNat_rsp0_sub {o : Nat} (ho : o ≤ 48) :
    (c.rsp0 - BitVec.ofNat 64 o).toNat = c.rsp0.toNat - o := by
  have := h.rsp0_ge; have := h.budget
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := c.rsp0.isLt; omega

/-- **A range of the call's own stack is apart from a constant.** -/
theorem apart_table {a : BitVec 64} {n : Nat} (h1 : c.rsp0.toNat - c.S ≤ a.toNat)
    (h2 : a.toNat + n ≤ c.rsp0.toNat + 8) (hn : 0 < n) {t : Table} (ht : t ∈ blTables) :
    Apart a n (tableAddr t) t.2.1.length := by
  have hnw := (h.tables t ht).2.1
  have hlen : 0 < t.2.1.length := by
    simp only [blTables, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [Lanes.qwordBytes]
  have := h.rsp0_top
  refine Lanes.Call.apart_of_pointwise (by unfold NoWrap; omega) hnw hn hlen fun p hp hq ↦ ?_
  rw [inRange_iff (by omega)] at hp
  exact (h.stack p (h.scratchRet_of (by omega) (by omega))).2 ⟨t, ht, hq⟩

/-- An address of the stack below the entry's RSP may change. -/
theorem changes_of {p : BitVec 64} (h1 : c.rsp0.toNat - c.S ≤ p.toNat) (h2 : p.toNat < c.rsp0.toNat) :
    c.Changes p :=
  .inr (h.scratch_of h1 h2)

/-- A destination word: lane `l`, word `w`, word `z` of the run. -/
theorem toNat_dst {l w z : Nat} (hl : l < 25) (hw : w < 8) (hz : z < 64) :
    (blDst c.dst c.mm l w z).toNat = c.dst.toNat + 8 * ((25 * c.mm + l) * 512 + 64 * w + z) ∧
      8 * ((25 * c.mm + l) * 512 + 64 * w + z) + 8 ≤ dstBytes c.mm := by
  have hnw := h.dstNW
  unfold NoWrap dstBytes at hnw
  have hle : 8 * ((25 * c.mm + l) * 512 + 64 * w + z) + 8 ≤ dstBytes c.mm := by
    unfold dstBytes
    have : (25 * c.mm + l) * 512 + 512 ≤ 512 * (25 * (c.mm + 1)) := by
      have : (25 * c.mm + l) * 512 + 512 = (25 * c.mm + l + 1) * 512 := by ring
      rw [this, Nat.mul_comm 512]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨?_, hle⟩
  unfold blDst
  unfold dstBytes at hle
  rw [toNat_add_ofNat _ _ (by omega)]

/-- **The runs are apart**: two runs of distinct lanes or words share no byte. -/
theorem runs_apart {l w l' w' : Nat} (hl : l < 25) (hw : w < 8) (hl' : l' < 25) (hw' : w' < 8)
    (hne : (l, w) ≠ (l', w')) : Apart (c.D l w) 512 (c.D l' w') 512 := by
  obtain ⟨e1, -⟩ := h.toNat_dst hl hw (show 0 < 64 by decide)
  obtain ⟨e2, -⟩ := h.toNat_dst hl' hw' (show 0 < 64 by decide)
  unfold D Apart
  rw [e1, e2]
  rcases Nat.lt_trichotomy l l' with hll | rfl | hll
  · have : (25 * c.mm + l) * 512 + 512 ≤ (25 * c.mm + l') * 512 := by
      have : (25 * c.mm + l) * 512 + 512 = (25 * c.mm + l + 1) * 512 := by ring
      rw [this]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  · have : w ≠ w' := fun h' ↦ hne (by rw [h'])
    omega
  · have : (25 * c.mm + l') * 512 + 512 ≤ (25 * c.mm + l) * 512 := by
      have : (25 * c.mm + l') * 512 + 512 = (25 * c.mm + l' + 1) * 512 := by ring
      rw [this]; exact Nat.mul_le_mul_right _ (by omega)
    omega

/-- A byte of a destination word is in its run. -/
theorem dst_word {l w z i : Nat} (hl : l < 25) (hw : w < 8) (hz : z < 64) (hi : i < 8) :
    BlDsts c.dst c.mm (blDst c.dst c.mm l w z + BitVec.ofNat 64 i) := by
  obtain ⟨e, hle⟩ := h.toNat_dst hl hw hz
  obtain ⟨e0, -⟩ := h.toNat_dst hl hw (show 0 < 64 by decide)
  obtain ⟨-, h63⟩ := h.toNat_dst hl hw (show 63 < 64 by decide)
  have hnw := h.dstNW
  unfold NoWrap dstBytes at hnw
  unfold dstBytes at hle h63
  refine ⟨l, hl, w, hw, ?_⟩
  generalize hX : (blDst c.dst c.mm l w z).toNat = X at e
  generalize hX0 : (blDst c.dst c.mm l w 0).toNat = X0 at e0
  have key : X + i < 2 ^ 64 ∧ X0 + 512 ≤ 2 ^ 64 ∧ X0 ≤ X + i ∧ X + i < X0 + 512 := by
    clear hX hX0
    generalize c.dst.toNat = D at *
    omega
  obtain ⟨n1, n2, n3⟩ := key
  have hi' : (blDst c.dst c.mm l w z + BitVec.ofNat 64 i).toNat = X + i := by
    rw [← hX]; exact toNat_add_ofNat _ _ (by rw [hX]; exact n1)
  rw [inRange_iff (by rw [hX0]; exact n2), hi', hX0]
  omega

/-- A destination is apart from the stack and the return address. -/
theorem dst_not_stack {p : BitVec 64} (hp : BlDsts c.dst c.mm p) :
    p.toNat < c.rsp0.toNat - c.S ∨ c.rsp0.toNat + 8 ≤ p.toNat := by
  by_contra hc
  exact (h.dsts p hp).2.2 (h.scratchRet_of (by omega) (by omega))

/-- **Runs stay** when memory changes only on the stack. -/
theorem runs_of_stack {d d' : DataMem} {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → c.rsp0.toNat - c.S ≤ p.toNat ∧ p.toNat < c.rsp0.toNat + 8) {l w : Nat}
    (hl : l < 25) (hw : w < 8) (hr : c.RunOk d l w) : c.RunOk d' l w :=
  hr.of_agree fun z hz i hi ↦ hs _ fun hp ↦ by
    have := hW _ hp
    have := h.dst_not_stack (h.dst_word hl hw hz hi)
    omega

/-- **The constants stay** while memory changes only in `Changes`. -/
theorem tables_at {d : DataMem} (hs : SameOutside c.m0.dmem d c.Changes) : TablesIn d blTables :=
  fun t ht ↦ by
    obtain ⟨hb, hnw, hal⟩ := h.tables t ht
    refine ⟨fun i hi ↦ ?_, hnw, hal⟩
    have hin : InTables blTables (tableAddr t + BitVec.ofNat 64 i) := ⟨t, ht, by
      show ((tableAddr t + BitVec.ofNat 64 i) - tableAddr t).toNat < t.2.1.length
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      have : i < 2 ^ 64 := by unfold NoWrap at hnw; omega
      rwa [Nat.mod_eq_of_lt this]⟩
    rw [hs _ ?_, hb i hi]
    rintro (hc | hc)
    · exact (h.dsts _ hc).2.1 hin
    · exact (h.stack _ (scratchRet_of_scratch hc)).2 hin

/-- **The frame and the constants** at a loop head. -/
theorem frameOk {d : MachineData} (hb : c.Base d) : Transpose.FrameOk blT d := by
  have hF := h.F_facts; have hS := h.F_ge; have := h.rsp0_top
  refine ⟨by rw [hb.rsp]; exact hF.1, fun i hi ↦ ?_, ?_, ⟨h.tables_at hb.same, fun t ht ↦ ?_⟩⟩
  · rw [hb.rsp]
    exact hb.kept _ (h.mapped_stack (a := c.F) (k := 672) hS (by omega) i hi)
  · rw [hb.rsp]; show c.F.toNat + 672 ≤ 2 ^ 64; omega
  · rw [hb.rsp]
    exact h.apart_table hS (show c.F.toNat + 672 ≤ c.rsp0.toNat + 8 by omega) (by decide) ht

/-- Memory changed only in the frame changed only on the scratch stack. -/
theorem frame_scratch {p : BitVec 64} (hp : Transpose.FrameRange c.F 0 672 p) : scratch c.m0 c.S p := by
  have := h.F_facts; have := h.F_ge
  obtain ⟨h1, h2⟩ := hp
  exact h.scratch_of (by omega) (by omega)

/-- **A word of the pushes stays** under writes to the frame. -/
theorem push_keep {d d' : DataMem} (hs : SameOutside d d' (Transpose.FrameRange c.F 0 672))
    {o v : Nat} (h8 : 8 ≤ o) (h48 : o ≤ 48) (hw : WordAt d (c.rsp0 - BitVec.ofNat 64 o) 8 v) :
    WordAt d' (c.rsp0 - BitVec.ofNat 64 o) 8 v := by
  have := h.F_facts; have := h.rsp0_top
  refine Lanes.Call.wordAt_keep hs (by rw [h.toNat_rsp0_sub h48]; omega) (fun p hp ↦ ?_) hw
  obtain ⟨-, h2⟩ := hp
  rw [h.toNat_rsp0_sub h48]
  omega

end Ok

end Call

end

end ProverAsm.Witness.X64.BlockLanes
