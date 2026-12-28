module

public import ProverAsm.Witness.X64.FcLanes.Walks
public import ProverAsm.Witness.X64.Lanes.Prologue
import Mathlib.Data.BitVec
import Mathlib.Tactic.Ring

/-!
# `from_committed`'s `lanes` closure's call: its frame and its loop invariants

A call of the closure (`FcLanesPre`), its entry state, scratch budget and state's address bundled
(`Call`):

- `Call.F`: the frame, RSP after the two pushes, `andq $-32` and `subq $640`: 32-aligned, `664` or
  `680` bytes below the entry's RSP (`Call.Ok.F_facts`);
- `Call.Ok`: `FcLanesPre`'s facts by name, and a budget of at least `680` bytes (`Call.ok_of_pre`);
- `Call.Base`: what holds at the word loop's head and latch: RSP the frame, the pushes, RDI the
  state, the frame pointers, R12 to R15 the entry's, memory the entry's outside the scratch stack;
- `Call.WordInv l w`: at the word loop's head for lane `l` and word `w`; `Call.Latch l w`: at its
  latch after them;
- `Steps d d'`: a run of the transpose's stages from `d` to `d'`, in the frame.
-/

namespace ProverAsm.Witness.X64.FcLanes

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Witness.X64.Lanes (Table TablesIn InTables tableAddr fcLanesTables FcLanesPre
  FcLanesPost M32 sub_add_ofNat)

@[expose] public section

/-- **A call of the closure**: the entry state, the scratch budget and the state's address. -/
structure Call where
  m0 : MachineData
  S : Nat
  st : BitVec 64

namespace Call

variable (c : Call)

/-- RSP at the entry. -/
def rsp0 : BitVec 64 := rspOf c.m0

/-- **The frame**: RSP after the pushes, `andq $-32` and `subq $640`. -/
def F : BitVec 64 := ((c.rsp0 - 16#64) &&& BitVec.ofNat 64 M32) - 640#64

/-- The rows of lane `l` and word `w`: `state[64·l + z][w]` for `z < 64`, `64` bytes apart. -/
def rows (l w : Nat) : BitVec 64 := c.st + BitVec.ofNat 64 (4096 * l + 8 * w)

section
variable [Kraken.Labels]

/-- **`FcLanesPre`'s facts**, by name, and the budget. -/
structure Ok : Prop where
  rdi : c.m0.regs.get64 .rdi = c.st
  stM : Mapped c.m0.dmem c.st 102400
  stNW : NoWrap c.st 102400
  tables : TablesIn c.m0.dmem fcLanesTables
  stack : ∀ p, scratchRet c.m0 c.S p → ¬ InRange c.st 102400 p ∧ ¬ InTables fcLanesTables p
  stackOk : StackOk c.m0 c.S
  align : c.rsp0.toNat % 16 = 8
  df : c.m0.df = false
  budget : 680 ≤ c.S

/-- **What holds at the word loop's head and latch**: RSP the frame, RBP the pushed RBP's address,
the pushed registers, RDI the state, the frame pointers, R12 to R15 the entry's, memory the entry's
outside the scratch stack and still mapped, the direction flag clear. -/
structure Base (d : MachineData) : Prop where
  rsp : rspOf d = c.F
  rbp : d.regs.get64 .rbp = c.rsp0 - 8#64
  pRbx : WordAt d.dmem (c.rsp0 - 16#64) 8 (c.m0.regs.get64 .rbx).toNat
  pRbp : WordAt d.dmem (c.rsp0 - 8#64) 8 (c.m0.regs.get64 .rbp).toNat
  rdi : d.regs.get64 .rdi = c.st
  ptrs : ∀ p ∈ ptrRegs, d.regs.get64 p.1 = Transpose.symVal c.F p.2
  saved : ∀ r ∈ [Reg64.r12, .r13, .r14, .r15], d.regs.get64 r = c.m0.regs.get64 r
  same : SameOutside c.m0.dmem d.dmem (scratch c.m0 c.S)
  kept : Kept c.m0.dmem d.dmem
  df : d.df = false

/-- **At the word loop's head** (`wordAt`) for lane `l` and word `w`: R9 `l + 1`, R10 the lane's
rows' offset `4096·l`, R11 `w`. -/
structure WordInv (l w : Nat) (d : MachineData) : Prop where
  base : c.Base d
  hl : l < 25
  hw : w < 8
  r9 : d.regs.get64 .r9 = BitVec.ofNat 64 (l + 1)
  r10 : d.regs.get64 .r10 = BitVec.ofNat 64 (4096 * l)
  r11 : d.regs.get64 .r11 = BitVec.ofNat 64 w

/-- **At the word loop's latch** (`nextAt`) after lane `l`'s word `w`: R11 `w + 1`. -/
structure Latch (l w : Nat) (d : MachineData) : Prop where
  base : c.Base d
  hl : l < 25
  hw : w < 8
  r9 : d.regs.get64 .r9 = BitVec.ofNat 64 (l + 1)
  r10 : d.regs.get64 .r10 = BitVec.ofNat 64 (4096 * l)
  r11 : d.regs.get64 .r11 = BitVec.ofNat 64 (w + 1)

end

/-- What the closure reads and writes (`FcLanesSpec`). -/
abbrev Rd [Kraken.Labels] : BitVec 64 → Prop := Lanes.FcLanesRd c.S c.st c.m0
abbrev Wr : BitVec 64 → Prop := scratchRet c.m0 c.S

/-- The closure's postcondition at a machine state. -/
def Post [Host] (st : MachineState) : Prop :=
  st.pc = retOf c.m0 ∧ rspOf st.data = c.rsp0 + 8#64 ∧ FcLanesPost c.S c.m0 st.data

end Call

/-- **A run of the transpose's stages** from `d` to `d'`: the next stage's start, RSP and `fcKeep`
kept, memory `d`'s outside the frame and still mapped, the direction flag `d`'s. -/
structure Steps [Kraken.Labels] (d d' : MachineData) : Prop where
  stage : Transpose.StageOk fcT d' ptrRegs []
  rsp : rspOf d' = rspOf d
  regs : ∀ r ∈ fcKeep, d'.regs.get64 r = d.regs.get64 r
  same : SameOutside d.dmem d'.dmem (Transpose.FrameRange (rspOf d) 0 640)
  kept : Kept d.dmem d'.dmem
  df : d'.df = d.df

end

public section

theorem Steps.trans [Kraken.Labels] {d1 d2 d3 : MachineData} (h1 : Steps d1 d2) (h2 : Steps d2 d3) :
    Steps d1 d3 where
  stage := h2.stage
  rsp := h2.rsp.trans h1.rsp
  regs r hr := (h2.regs r hr).trans (h1.regs r hr)
  same := (h1.same.trans h2.same).mono fun p hp ↦ hp.elim id fun hp ↦ by rwa [h1.rsp] at hp
  kept := h1.kept.trans h2.kept
  df := h2.df.trans h1.df

/-- `ofNat`s below `2 ^ 64` are equal as their values. -/
theorem ofNat_beq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  by_cases hab : a = b
  · subst hab; simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun he ↦ hab (by
      have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)
    simp [this, hab]

namespace Call

variable {c : Call}

theorem scratchRet_of_scratch {m : MachineData} {S : Nat} {p : BitVec 64} (hp : scratch m S p) :
    scratchRet m S p := by
  unfold scratch at hp
  unfold scratchRet InRange
  unfold InRange at hp
  omega

theorem ok_of_pre [Kraken.Labels] (h : FcLanesPre c.S c.st c.m0) (hS : 680 ≤ c.S) : c.Ok := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hS⟩

namespace Ok

variable [Kraken.Labels] (h : c.Ok)
include h

theorem rsp0_ge : c.S ≤ c.rsp0.toNat := h.stackOk.1

theorem rsp0_top : c.rsp0.toNat + 8 ≤ 2 ^ 64 := h.stackOk.2.1

/-- **The frame**: 32-aligned, `664` or `680` bytes below the entry's RSP. -/
theorem F_facts : c.F.toNat % 32 = 0 ∧ c.F.toNat + 664 ≤ c.rsp0.toNat ∧
    c.rsp0.toNat ≤ c.F.toNat + 680 := by
  have h1 := h.rsp0_ge
  have h2 := h.align
  have h3 := h.budget
  have e16 : (c.rsp0 - 16#64).toNat = c.rsp0.toNat - 16 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := c.rsp0.isLt; omega
  have eA := Lanes.Call.and_m32_64 (c.rsp0 - 16#64)
  rw [e16] at eA
  have eF : c.F.toNat = (c.rsp0.toNat - 16) / 32 * 32 - 640 := by
    show (((c.rsp0 - 16#64) &&& BitVec.ofNat 64 M32) - 640#64).toNat = _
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

/-- A range of the stack and the return address: the closure reads and writes it. -/
theorem stack_in {a : BitVec 64} {n : Nat} (h1 : c.rsp0.toNat - c.S ≤ a.toNat) (h2 : a.toNat + n ≤ c.rsp0.toNat + 8) :
    ∀ i < n, c.Rd (a + BitVec.ofNat 64 i) ∧ c.Wr (a + BitVec.ofNat 64 i) := fun i hi ↦ by
  have := h.rsp0_top
  have hs := h.scratchRet_of (p := a + BitVec.ofNat 64 i) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
    (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  exact ⟨.inr (.inr hs), hs⟩

/-- The transpose's accesses, its frame the closure's. -/
theorem fcT_in {d : MachineData} (hr : rspOf d = c.F) : fcT.In c.Rd c.Wr (rspOf d) where
  frame := by
    have := h.F_facts
    rw [hr]; exact h.stack_in (a := c.F) (n := 640) h.F_ge (by omega)
  consts _ hq := .inr (.inl hq)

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

theorem toNat_F_add {o : Nat} (ho : o ≤ 664) : (c.F + BitVec.ofNat 64 o).toNat = c.F.toNat + o := by
  have := h.F_facts; have := h.rsp0_top
  rw [toNat_add_ofNat _ _ (by omega)]

theorem toNat_rsp0_sub {o : Nat} (ho : o ≤ 16) :
    (c.rsp0 - BitVec.ofNat 64 o).toNat = c.rsp0.toNat - o := by
  have := h.rsp0_ge; have := h.budget
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := c.rsp0.isLt; omega

/-- **A range of the call's own stack is apart from a constant.** -/
theorem apart_table {a : BitVec 64} {n : Nat} (h1 : c.rsp0.toNat - c.S ≤ a.toNat)
    (h2 : a.toNat + n ≤ c.rsp0.toNat + 8) (hn : 0 < n) {t : Table} (ht : t ∈ fcLanesTables) :
    Apart a n (tableAddr t) t.2.1.length := by
  have hnw := (h.tables t ht).2.1
  have hlen : 0 < t.2.1.length := by
    simp only [fcLanesTables, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp [Lanes.qwordBytes]
  have := h.rsp0_top
  refine Lanes.Call.apart_of_pointwise (by unfold NoWrap; omega) hnw hn hlen fun p hp hq ↦ ?_
  rw [inRange_iff (by omega)] at hp
  exact (h.stack p (h.scratchRet_of (by omega) (by omega))).2 ⟨t, ht, hq⟩

/-- **The constants stay** while memory changes only on the scratch stack. -/
theorem tables_at {d : DataMem} (hs : SameOutside c.m0.dmem d (scratch c.m0 c.S)) :
    TablesIn d fcLanesTables := fun t ht ↦ by
  obtain ⟨hb, hnw, hal⟩ := h.tables t ht
  refine ⟨fun i hi ↦ ?_, hnw, hal⟩
  rw [hs _ fun hp ↦ (h.stack _ (scratchRet_of_scratch hp)).2 ⟨t, ht, ?_⟩, hb i hi]
  show ((tableAddr t + BitVec.ofNat 64 i) - tableAddr t).toNat < t.2.1.length
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  have : i < 2 ^ 64 := by unfold NoWrap at hnw; omega
  rwa [Nat.mod_eq_of_lt this]

/-- **The frame and the constants** at a loop head. -/
theorem frameOk {d : MachineData} (hb : c.Base d) : Transpose.FrameOk fcT d := by
  have hF := h.F_facts; have hS := h.F_ge; have := h.rsp0_top
  refine ⟨by rw [hb.rsp]; exact hF.1, fun i hi ↦ ?_, ?_, ⟨h.tables_at hb.same, fun t ht ↦ ?_⟩⟩
  · rw [hb.rsp]
    exact hb.kept _ (h.mapped_stack (a := c.F) (k := 640) hS (by omega) i hi)
  · rw [hb.rsp]; show c.F.toNat + 640 ≤ 2 ^ 64; omega
  · rw [hb.rsp]
    exact h.apart_table hS (show c.F.toNat + 640 ≤ c.rsp0.toNat + 8 by omega) (by decide) ht

/-- **A loop head is a stage's start.** -/
theorem stageOk {d : MachineData} (hb : c.Base d) : Transpose.StageOk fcT d ptrRegs [] :=
  { h.frameOk hb with
    regs := fun p hp ↦ by rw [hb.rsp]; exact hb.ptrs p hp
    vregs := fun _ hp ↦ by cases hp }

omit h in
/-- The frame pointers of a stage's start. -/
theorem ptrs_of_stage {d : MachineData} (hs : Transpose.StageOk fcT d ptrRegs [])
    (hr : rspOf d = c.F) : ∀ p ∈ ptrRegs, d.regs.get64 p.1 = Transpose.symVal c.F p.2 :=
  fun p hp ↦ hr ▸ hs.regs p hp

/-- **A word of the pushes stays** under writes to the frame. -/
theorem push_keep {d d' : DataMem} (hs : SameOutside d d' (Transpose.FrameRange c.F 0 640))
    {o v : Nat} (h8 : 8 ≤ o) (h16 : o ≤ 16) (hw : WordAt d (c.rsp0 - BitVec.ofNat 64 o) 8 v) :
    WordAt d' (c.rsp0 - BitVec.ofNat 64 o) 8 v := by
  have := h.F_facts; have := h.rsp0_top
  refine Lanes.Call.wordAt_keep hs (by rw [h.toNat_rsp0_sub h16]; omega) (fun p hp ↦ ?_) hw
  obtain ⟨-, h2⟩ := hp
  rw [h.toNat_rsp0_sub h16]
  omega

/-- Memory changed only in the frame changed only on the scratch stack. -/
theorem frame_scratch {p : BitVec 64} (hp : Transpose.FrameRange c.F 0 640 p) : scratch c.m0 c.S p := by
  have := h.F_facts; have := h.F_ge
  obtain ⟨h1, h2⟩ := hp
  exact h.scratch_of (by omega) (by omega)

end Ok

end Call

end

end ProverAsm.Witness.X64.FcLanes
