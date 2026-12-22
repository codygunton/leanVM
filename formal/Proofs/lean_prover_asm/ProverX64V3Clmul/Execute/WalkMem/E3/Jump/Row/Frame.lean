module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.NewChunkCall

/-!
# `walk::<Mem>`'s `Jump` handler (x86-64): the `Jrow` table in the frame

The `Jrow` table is table `4` of the `RowSet`, its 32 bytes at `1616(%rsp)` (`tbl4`). Between a
call into the runtime and the end of the push into a new chunk the walks hold the frame
(`E4.Deref.Tail.FrameAt`), kept above `R` off the table (`FrameKeptJ`), as `Deref`'s `Drow` table's
(`E4.Deref.Tail.MatchAt`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Jump

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem ProverX64V3Clmul.Execute.WalkMem.E3
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (FrameAt)

@[expose] public section

variable [Host] {c : Ctx} {s : LS} {L : Nat} {m x y : MachineData}

/-- The `Jrow` table's 32 bytes in the `RowSet` (`1616(%rsp)`). -/
abbrev tbl4 (c : Ctx) : BitVec 64 := c.slot 1616

/-- **The frame above `R` kept** from `x` to `y`, off the `Jrow` table's 32 bytes. -/
def FrameKeptJ (c : Ctx) (x y : MachineData) : Prop :=
  ∀ p, InRange c.R walkFrame p → ¬ InRange (tbl4 c) 32 p → y.dmem.get? p = x.dmem.get? p

omit [Host] in
theorem FrameKeptJ.refl (c : Ctx) (x : MachineData) : FrameKeptJ c x x := fun _ _ _ ↦ rfl

omit [Host] in
theorem FrameKeptJ.trans {z : MachineData} (h1 : FrameKeptJ c x y) (h2 : FrameKeptJ c y z) :
    FrameKeptJ c x z := fun p hp ht ↦ (h2 p hp ht).trans (h1 p hp ht)

omit [Host] in
/-- The `Jrow` table's bytes are the `RowSet`'s. -/
theorem tbl4_rows {p : BitVec 64} (hp : InRange (tbl4 c) 32 p) : InRange c.rows 192 p := by
  have e : tbl4 c = c.rows + BitVec.ofNat 64 128 := by
    simp only [tbl4, Ctx.rows, Ctx.slot, BitVec.add_assoc]; rfl
  rw [e] at hp
  exact Hints.inRange_sub (o := 128) (by decide) hp

/-- **The frame carried**: from the loop's state at `m`, a machine at RSP `R` that kept the mapped
bytes and the frame above `R` off the `Jrow` table. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.FrameAt.of_keptJ (h : On c s L m) (hrsp : rspOf y = c.R) (hk : Kept m.dmem y.dmem)
    (hf : FrameKeptJ c m y) : FrameAt c s L y := by
  have hnw := h.frame_noWrap
  refine ⟨hrsp, fun r hr i hi ↦ hk _ (h.held.mapped r hr i hi), fun w hw ↦ ?_⟩
  refine (h.slot hw).of_agree fun i hi ↦ ?_
  have hs : slotBytes c (c.slot w.1 + BitVec.ofNat 64 i) :=
    .inl ⟨_, slotWords_offs w hw, Hints.inRange_off0 hi⟩
  exact hf _ (local_above (hl := false) hnw (.inl hs))
    fun ht ↦ (h.held.rowW_off (.inl (tbl4_rows ht))).2.2.2.2.2.2.2.1 hs

omit [Host] in
/-- The `Jrow` table, table `4`. -/
theorem tableAddr_four : tableAddr c 4 = tbl4 c := by
  simp only [tableAddr, tbl4, Ctx.rows, Ctx.slot, BitVec.add_assoc]; rfl

omit [Host] in
/-- A word of the `Jrow` table as region `0`'s. -/
theorem tbl4_off (o : Nat) : tbl4 c + BitVec.ofNat 64 o = c.R - 8#64 + BitVec.ofNat 64 (1624 + o) :=
  c.slot_add 1616 o

omit [Host] in
/-- **A byte of the `Jrow` table's `[o, o + n)`**, as region `0`'s bytes `[1624 + o, 1624 + o + n)`. -/
theorem tbl4_range (hnw : NoWrap (c.R - 8#64) frameBytes) {o n : Nat} (h : 1624 + o + n ≤ frameBytes)
    (hn : 0 < n) {p : BitVec 64} :
    InRange (tbl4 c + BitVec.ofNat 64 o) n p ↔
      (c.R - 8#64).toNat + (1624 + o) ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + (1624 + o) + n := by
  rw [tbl4_off]; exact inRange_off_iff hnw h hn

omit [Host] in
/-- A slot's bytes, off the `Jrow` table. -/
theorem slot_not_tbl4 (hnw : NoWrap (c.R - 8#64) frameBytes) {o n : Nat} (hle : o + 8 + n ≤ frameBytes)
    (hn : 0 < n) (hout : o + n ≤ 1616 ∨ 1648 ≤ o) {p : BitVec 64} (hp : InRange (c.slot o) n p) :
    ¬ InRange (tbl4 c) 32 p := fun ht ↦ by
  have h1 := slot_range hnw hle hn hp
  have h2 := slot_range hnw (o := 1616) (n := 32) (by decide) (by decide) ht
  omega

omit [Host] in
/-- The `Jrow` table's chunk's bytes: `Drow` (24 bytes) times `CHUNK`, the code's
`movl $393216, %edi`. -/
theorem jump_chunkBytes : rowBytes.getD 4 0 * chunkRows = 393216 := rfl

omit [Host] in
/-- **A frame word off the `Jrow` table, carried** by `FrameKeptJ`. -/
theorem FrameKeptJ.slotWord (hnw : NoWrap (c.R - 8#64) frameBytes) {x y : MachineData}
    (hf : FrameKeptJ c x y) {o n v : Nat} (hle : o + 8 + n ≤ frameBytes) (hn : 0 < n)
    (hout : o + n ≤ 1616 ∨ 1648 ≤ o) (hw : WordAt x.dmem (c.slot o) n v) :
    WordAt y.dmem (c.slot o) n v :=
  wordAt_keep hw fun p hp ↦ hf p (slot_above hnw hle hn hp) (slot_not_tbl4 hnw hle hn hout hp)

section
variable [Kraken.Labels] {env : Env}

omit [Host] in
/-- **`malloc`'s null test**: RAX `0`. -/
theorem null_evalJ (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval env =
    false) : env.regs .rax ≠ 0 := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
    beq_eq_false_iff_ne] at h
  exact h

omit [Host] in
/-- **The chunks' `Vec`'s test** (`cmp 1616(%rsp), %rbx`): its length `l` against its capacity
`cp`, both words. -/
theorem full_evalJ {l cp : Nat} (hl : env.load 0 1640 8 = BitVec.ofNat 64 l)
    (hc : env.load 0 1624 8 = BitVec.ofNat 64 cp) (hl64 : l < 2 ^ 64) (hc64 : cp < 2 ^ 64) :
    (SBool.not (.cmp .eq .W64 (.load 0 1640 8) (.load 0 1624 8))).eval env = !decide (l = cp) := by
  show (!CmpOp.apply .eq .W64 (env.load 0 1640 8) (env.load 0 1624 8)) = _
  rw [hl, hc]
  simp only [CmpOp.apply, low_W64]
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro he
    have := congrArg BitVec.toNat he
    rwa [E1.toNat_ofNat_lt hl64, E1.toNat_ofNat_lt hc64] at this
  · rintro rfl; rfl

end

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Jump
