module

public import ProverX64V3Clmul.Ntt.GatheredRun.LayersWide
public import ProverX64V3Clmul.Ntt.GatheredRun.SrcPlain
import ProverAsm.Commit.X64.Twiddle
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure, for copies of a block: the rows of a task and their values

A task `t` reads the rows of a block at its residue into the stage: the window's first block, or the row-major message.
It writes a group of `2 ^ g` rows of each block. The window's first block is the last one written, so each task reads
the window as it was.

- `RowIx`: row `i` of the task `t` in the block `bl`. `GJob.wrow` is its number in the window.
- `Past t u`: the rows of the tasks before `t`, and the task's rows in the blocks from `u` on.
- `WinAt P`: in the claim's bytes, the rows of `P` have the effect's values, and the others are as before.
- `GJob.srcW`: where that block starts.
- `SrcStageAt`: the task's rows of that block are in the stage. `GroupOut`: a block's rows are computed.
- `layersW_eq`: `run_layers` on the stage's rows gives the pass's rows.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Ntt ProverX64V3Clmul.Runtime
open ProverAsm.Contract.Commit.TransformJobs (winBuf winAddr gatheredG)

set_option Elab.async false

@[expose] public section

/-- **The sources that are not staged lanes**: the window, or a row-major message. -/
class SrcKind.Win (κ : SrcKind) : Prop where
  ne : κ ≠ .lanes

instance {e : Bool} : SrcKind.Win (.copy e) := ⟨fun h => by cases h⟩

instance : SrcKind.Win .replicas := ⟨fun h => by cases h⟩

/-- The block that a block's rows come from: the window's first one, or the block. -/
def GJob.srcBlk {κ : SrcKind} (y : GJob κ) (bl : Nat) : Nat :=
  match κ with
  | .copy _ => y.gp.firstBlock
  | _ => bl

/-- Where the source's words start: the message's, or the window's. -/
def GJob.srcW {κ : SrcKind} (y : GJob κ) : BitVec 64 :=
  match κ with
  | .rows => y.msgPtr
  | _ => y.w

/-- The address of row `r` of the source. -/
def GJob.srcAt {κ : SrcKind} (y : GJob κ) (r : Nat) : BitVec 64 := y.srcW + BitVec.ofNat 64 (8 * (r * y.gp.numNtts))

/-- **Row `i` of the task `t` in the block `bl`** of the window. -/
structure RowIx {κ : SrcKind} (y : GJob κ) (bl t i : Nat) : Prop where
  lo : y.gp.firstBlock ≤ bl
  hi : bl < y.gp.firstBlock + y.gp.held / y.gp.B
  task : t < y.gp.step
  row : i < 2 ^ y.gp.g

/-- The window's row of row `i` of the task `t` in the block `bl`. -/
def GJob.wrow {κ : SrcKind} (y : GJob κ) (bl t i : Nat) : Nat := t + y.gp.B * bl - y.gp.firstRow + i * y.gp.step

/-- The address of the window's row `r`. -/
def GJob.rowAt {κ : SrcKind} (y : GJob κ) (r : Nat) : BitVec 64 := y.w + BitVec.ofNat 64 (8 * (r * y.gp.numNtts))

/-- The rows of the tasks before `t`, and the rows of the task `t` in the blocks from `u` on. -/
def Past {κ : SrcKind} (y : GJob κ) (t u r : Nat) : Prop := r % y.gp.step < t ∨ (r % y.gp.step = t ∧ u ≤ r / y.gp.B)

/-- **The claim's bytes of the window**, at the memory `d`: the rows of `P` have the values that the claim leaves from
the memory `d0`, and the others are as in `d0`. -/
structure WinAt {κ : SrcKind} (y : GJob κ) (c : Claim) (d0 d : DataMem) (P : Nat → Prop) : Prop where
  done : ∀ b < y.winLen, c.start ≤ y.task b → y.task b < c.stop → P (y.row b) →
    d.get? (y.w + BitVec.ofNat 64 b) = (y.eff c d0).get? (y.w + BitVec.ofNat 64 b)
  rest : ∀ b < y.winLen, c.start ≤ y.task b → y.task b < c.stop → ¬ P (y.row b) →
    d.get? (y.w + BitVec.ofNat 64 b) = d0.get? (y.w + BitVec.ofNat 64 b)

/-- **The task's rows of the source's block `b` are at `s`**, one after the other. -/
def SrcStageAt {κ : SrcKind} (y : GJob κ) (d0 d : DataMem) (s : BitVec 64) (b t : Nat) : Prop :=
  ∀ i < 2 ^ y.gp.g, ∀ j < 8 * y.gp.numNtts, d.get? (s + BitVec.ofNat 64 (i * (8 * y.gp.numNtts) + j)) =
    d0.get? (y.srcAt (y.wrow b t i) + BitVec.ofNat 64 j)

/-- The word `l` of the pass's row that row `i` of the task `t` in the block `bl` goes to. -/
def GJob.outV {κ : SrcKind} (y : GJob κ) (d0 : DataMem) (bl t i l : Nat) : K :=
  gatheredG y.gp (y.src.model y.msg) (winBuf d0 y.w y.gp.numNtts y.gp.firstRow) (y.gp.firstRow + y.wrow bl t i) l

/-- **The task's rows of the block `bl` are computed**, at `s`, one after the other. -/
def GroupOut {κ : SrcKind} (y : GJob κ) (d0 d : DataMem) (s : BitVec 64) (bl t : Nat) : Prop :=
  ∀ i < 2 ^ y.gp.g, ∀ j < 8 * y.gp.numNtts, d.get? (s + BitVec.ofNat 64 (i * (8 * y.gp.numNtts) + j)) =
    some ((y.outV d0 bl t i (j / 8)).toBytes.getD (j % 8) 0)

/-- The words of the task's rows of the block `b`, one after the other. -/
def GJob.srcWords {κ : SrcKind} (y : GJob κ) (d0 : DataMem) (b t : Nat) : List K :=
  List.ofFn (n := 2 ^ y.gp.g * y.gp.numNtts) fun i => winBuf d0 y.srcW y.gp.numNtts y.gp.firstRow
    (y.gp.firstRow + y.wrow b t (i.val / y.gp.numNtts)) (i.val % y.gp.numNtts)

end

public section

variable {κ : SrcKind} {y : GJob κ} {bl t i : Nat} {c : Claim} {d0 d d' : DataMem}

/-! ## The kinds -/

/-- The owner of a byte is its row's residue. -/
theorem GJob.task_win [h : κ.Win] (y : GJob κ) (b : Nat) : y.task b = y.row b % y.gp.step := by
  cases κ with
  | lanes => exact absurd rfl h.ne
  | copy _ => exact Nat.div_one _
  | replicas => exact Nat.div_one _

/-- **The effect on a claim's bytes**, for a source in the window. -/
theorem GJob.eff_win [h : κ.Win] (hok : y.gp.Ok) (hn : y.winLen ≤ 2 ^ 64) {b : Nat} (hb : b < y.winLen)
    (h1 : c.start ≤ y.task b) (h2 : y.task b < c.stop) : (y.eff c d0).get? (y.w + BitVec.ofNat 64 b) =
      some ((gatheredG y.gp (y.src.model y.msg) (winBuf d0 y.w y.gp.numNtts y.gp.firstRow)
        (y.gp.firstRow + b / 8 / y.gp.numNtts) (b / 8 % y.gp.numNtts)).toBytes.getD (b % 8) 0) := by
  rcases κ with _ | (_ | _) | _
  · exact absurd rfl h.ne
  · exact gatheredEff_in (src := .inPlace) (batch := 1) hok (.inr (.inl rfl)) hn d0 hb h1 h2
  · exact gatheredEff_in (batch := 1) hok (.inr (.inr ⟨_, rfl⟩)) hn d0 hb h1 h2
  · exact gatheredEff_in (src := .replicas) (batch := 1) hok (.inl rfl) hn d0 hb h1 h2

/-! ## The places -/

/-- **A task's row in the window.** -/
theorem RowIx.at' (hok : y.gp.Ok) (h : RowIx y bl t i) : y.gp.firstRow ≤ t + y.gp.B * bl ∧
    y.gp.firstRow + y.wrow bl t i = bl * y.gp.B + t + i * y.gp.step ∧ y.wrow bl t i < y.gp.held := by
  obtain ⟨u, hu⟩ := hok.first
  obtain ⟨v, hv⟩ := hok.held
  have hB := block_pos (gp := y.gp)
  have e1 : y.gp.firstBlock = u := by
    unfold Gathered.firstBlock
    rw [hu, Nat.mul_div_cancel_left _ hB]
  have e2 : y.gp.held / y.gp.B = v := by rw [hv, Nat.mul_div_cancel_left _ hB]
  have h1 := h.lo
  have h2 := h.hi
  rw [e1] at h1 h2
  rw [e2] at h2
  have h3 : y.gp.B * u ≤ y.gp.B * bl := Nat.mul_le_mul_left _ h1
  have h4 : y.gp.B * (bl + 1) ≤ y.gp.B * (u + v) := Nat.mul_le_mul_left _ h2
  rw [Nat.mul_succ, Nat.mul_add] at h4
  have h5 : (i + 1) * y.gp.step ≤ 2 ^ y.gp.g * y.gp.step := Nat.mul_le_mul_right _ h.row
  rw [← Gathered.B_eq y.gp hok.layer_g, Nat.succ_mul] at h5
  have h6 := h.task
  have e3 : bl * y.gp.B = y.gp.B * bl := Nat.mul_comm _ _
  unfold GJob.wrow
  refine ⟨by omega, by omega, by omega⟩

/-- The task, the block and the row, from the window's row. -/
theorem RowIx.parts (hok : y.gp.Ok) (h : RowIx y bl t i) : (y.gp.firstRow + y.wrow bl t i) / y.gp.B = bl ∧
    (y.gp.firstRow + y.wrow bl t i) % y.gp.step = t ∧
    (y.gp.firstRow + y.wrow bl t i) % y.gp.B = t + i * y.gp.step := by
  obtain ⟨h1, h2, h3, -⟩ := Gathered.group_row y.gp hok.layer_g bl t i h.task h.row
  rw [(h.at' hok).2.1]
  exact ⟨h1, h2, h3⟩

/-- A byte of a row: the row, the word in it, and the byte of the word. -/
theorem byte_split {r n j : Nat} (hj : j < 8 * n) : (8 * (r * n) + j) / 8 / n = r ∧ (8 * (r * n) + j) / 8 % n = j / 8 ∧
    (8 * (r * n) + j) % 8 = j % 8 := by
  have hn : 0 < n := by omega
  have hl : j / 8 < n := by omega
  have e : (8 * (r * n) + j) / 8 = r * n + j / 8 := by omega
  rw [e, Nat.mul_comm r n, Nat.mul_add_div hn, Nat.div_eq_of_lt hl, Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
  exact ⟨Nat.add_zero r, rfl, by omega⟩

/-- A byte of a row of the window is in the window. -/
theorem row_byte_lt {r j : Nat} (hr : r < y.gp.held) (hj : j < 8 * y.gp.numNtts) :
    8 * (r * y.gp.numNtts) + j < y.winLen := by
  have h : (r + 1) * y.gp.numNtts ≤ y.gp.held * y.gp.numNtts := Nat.mul_le_mul_right _ hr
  rw [Nat.succ_mul] at h
  unfold GJob.winLen
  omega

/-- A byte of the window's row `r`, from the window's address. -/
theorem rowAt_add (r j : Nat) : y.rowAt r + BitVec.ofNat 64 j =
    y.w + BitVec.ofNat 64 (8 * (r * y.gp.numNtts) + j) := by
  unfold GJob.rowAt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A byte of the source's row `r`, from the source's address. -/
theorem srcAt_add (r j : Nat) : y.srcAt r + BitVec.ofNat 64 j =
    y.srcW + BitVec.ofNat 64 (8 * (r * y.gp.numNtts) + j) := by
  unfold GJob.srcAt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A byte in a row, by its number in the row. -/
theorem rowAt_in {r : Nat} {q : BitVec 64} (h : InRange (y.rowAt r) (8 * y.gp.numNtts) q) :
    ∃ j < 8 * y.gp.numNtts, q = y.w + BitVec.ofNat 64 (8 * (r * y.gp.numNtts) + j) :=
  ⟨(q - y.rowAt r).toNat, h, by rw [← rowAt_add, BarFix.at_off]⟩

/-- **Two rows share no byte.** -/
theorem rowAt_sep (hn : y.winLen ≤ 2 ^ 64) {r r' : Nat} (hr : r < y.gp.held) (hr' : r' < y.gp.held) {q : BitVec 64}
    (h : InRange (y.rowAt r) (8 * y.gp.numNtts) q) (h' : InRange (y.rowAt r') (8 * y.gp.numNtts) q) : r = r' := by
  obtain ⟨j, hj, e⟩ := rowAt_in h
  obtain ⟨j', hj', e'⟩ := rowAt_in h'
  have hb : 8 * (r * y.gp.numNtts) + j = 8 * (r' * y.gp.numNtts) + j' := by
    rw [← win_offset (a := y.w) (row_byte_lt hr hj) hn, ← win_offset (a := y.w) (row_byte_lt hr' hj') hn, ← e, ← e']
  rw [← (byte_split (r := r) hj).1, hb, (byte_split hj').1]

/-- Where the code puts row `i` of a block's group. -/
theorem outRow_eq (y : GJob κ) (bl t i : Nat) :
    outRow (y.w + BitVec.ofNat 64 (8 * ((t + y.gp.B * bl - y.gp.firstRow) * y.gp.numNtts)))
      (y.gp.step * y.gp.numNtts) i = y.rowAt (y.wrow bl t i) := by
  unfold outRow GJob.rowAt GJob.wrow
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add, Nat.add_mul _ (i * y.gp.step), Nat.mul_assoc i]

/-- The task and the row of a byte of a task's row. -/
theorem RowIx.byte [κ.Win] (hok : y.gp.Ok) (h : RowIx y bl t i) {j : Nat} (hj : j < 8 * y.gp.numNtts) :
    y.row (8 * (y.wrow bl t i * y.gp.numNtts) + j) = y.gp.firstRow + y.wrow bl t i ∧
      y.task (8 * (y.wrow bl t i * y.gp.numNtts) + j) = t := by
  have e : y.row (8 * (y.wrow bl t i * y.gp.numNtts) + j) = y.gp.firstRow + y.wrow bl t i := by
    unfold GJob.row
    rw [(byte_split hj).1]
  refine ⟨e, ?_⟩
  rw [y.task_win, e, (h.parts hok).2.1]

/-- **A task's row is the claim's**, for a task of the claim. -/
theorem RowIx.claim [κ.Win] (hok : y.gp.Ok) (h : RowIx y bl t i) (h1 : c.start ≤ t) (h2 : t < c.stop) {q : BitVec 64}
    (hq : InRange (y.rowAt (y.wrow bl t i)) (8 * y.gp.numNtts) q) : y.W c q := by
  obtain ⟨j, hj, rfl⟩ := rowAt_in hq
  have e := (h.byte hok hj).2
  exact ⟨_, row_byte_lt (h.at' hok).2.2 hj, rfl, by rw [e]; exact h1, by rw [e]; exact h2⟩

/-- **A byte of the window is in a task's row**: the task, the block and the row from the window's row. -/
theorem byte_ix [κ.Win] (hok : y.gp.Ok) {b : Nat} (hb : b < y.winLen) : RowIx y (y.row b / y.gp.B) (y.task b)
    (y.row b % y.gp.B / y.gp.step) ∧ y.gp.firstRow + y.wrow (y.row b / y.gp.B) (y.task b)
      (y.row b % y.gp.B / y.gp.step) = y.row b ∧
    InRange (y.rowAt (y.wrow (y.row b / y.gp.B) (y.task b) (y.row b % y.gp.B / y.gp.step))) (8 * y.gp.numNtts)
      (y.w + BitVec.ofNat 64 b) := by
  have hB := block_pos (gp := y.gp)
  have h1 : y.gp.firstRow ≤ y.row b := Nat.le_add_right _ _
  have h2 := GJob.row_lt hb
  obtain ⟨m1, m2⟩ := (Gathered.mem_blocks y.gp _).mp (Gathered.mem_blocks_of y.gp hok _ h1 h2)
  have et : y.task b = y.row b % y.gp.step := y.task_win b
  obtain ⟨e1, e2⟩ := Gathered.row_decomp y.gp hok.layer_g (y.row b)
  have hx : RowIx y (y.row b / y.gp.B) (y.task b) (y.row b % y.gp.B / y.gp.step) :=
    ⟨m1, m2, by rw [et]; exact Nat.mod_lt _ y.gp.step_pos, e2⟩
  have e3 : y.gp.firstRow + y.wrow (y.row b / y.gp.B) (y.task b) (y.row b % y.gp.B / y.gp.step) = y.row b := by
    rw [(hx.at' hok).2.1, et]
    exact e1.symm
  refine ⟨hx, e3, ?_⟩
  have e4 : y.wrow (y.row b / y.gp.B) (y.task b) (y.row b % y.gp.B / y.gp.step) = b / 8 / y.gp.numNtts := by
    have e5 : y.row b = y.gp.firstRow + b / 8 / y.gp.numNtts := rfl
    omega
  have hn : 0 < y.gp.numNtts := Nat.pos_of_ne_zero fun h0 => by
    unfold GJob.winLen at hb
    rw [h0, Nat.mul_zero] at hb
    exact Nat.not_lt_zero _ hb
  have h3 := Nat.div_add_mod (b / 8) y.gp.numNtts
  have h4 := Nat.mod_lt (b / 8) hn
  rw [Nat.mul_comm y.gp.numNtts] at h3
  rw [e4]
  have e6 : b = 8 * (b / 8 / y.gp.numNtts * y.gp.numNtts) + (8 * (b / 8 % y.gp.numNtts) + b % 8) := by omega
  have e7 : y.w + BitVec.ofNat 64 b = y.rowAt (b / 8 / y.gp.numNtts) +
      BitVec.ofNat 64 (8 * (b / 8 % y.gp.numNtts) + b % 8) := by
    rw [rowAt_add, ← e6]
  rw [e7]
  exact ProverAsm.Runtime.inRange_ofLt (by omega)

/-! ## The claim's bytes -/

/-- The claim's bytes at the start: no row is done. -/
theorem WinAt.start [κ.Win] (h : ∀ q, y.W c q → d.get? q = d0.get? q) (u : Nat)
    (hu : y.gp.firstBlock + y.gp.held / y.gp.B ≤ u) (hok : y.gp.Ok) : WinAt y c d0 d (Past y c.start u) := by
  refine ⟨fun b hb h1 h2 hp => ?_, fun b hb h1 h2 _ => h _ ⟨b, hb, rfl, h1, h2⟩⟩
  exfalso
  have hx := (byte_ix hok hb).1
  have et : y.task b = y.row b % y.gp.step := y.task_win b
  have := hx.hi
  rcases hp with hp | ⟨-, hp⟩ <;> omega

/-- The claim's bytes carry over to a memory with the same bytes there. -/
theorem WinAt.move {P : Nat → Prop} (h : WinAt y c d0 d P) (hs : ∀ q, y.W c q → d'.get? q = d.get? q) :
    WinAt y c d0 d' P :=
  ⟨fun b hb h1 h2 hp => (hs _ ⟨b, hb, rfl, h1, h2⟩).trans (h.done b hb h1 h2 hp),
    fun b hb h1 h2 hp => (hs _ ⟨b, hb, rfl, h1, h2⟩).trans (h.rest b hb h1 h2 hp)⟩

/-- **A task done**: after the window's first block, the next task starts at the last block. -/
theorem WinAt.task [κ.Win] (h : WinAt y c d0 d (Past y t y.gp.firstBlock)) (hok : y.gp.Ok) :
    WinAt y c d0 d (Past y (t + 1) (y.gp.firstBlock + y.gp.held / y.gp.B)) := by
  have key : ∀ b < y.winLen, (Past y t y.gp.firstBlock (y.row b) ↔
      Past y (t + 1) (y.gp.firstBlock + y.gp.held / y.gp.B) (y.row b)) := fun b hb => by
    have hx := (byte_ix hok hb).1
    have h1 := hx.lo
    have h2 := hx.hi
    unfold Past
    omega
  exact ⟨fun b hb h1 h2 hp => h.done b hb h1 h2 ((key b hb).mpr hp),
    fun b hb h1 h2 hp => h.rest b hb h1 h2 fun hp' => hp ((key b hb).mp hp')⟩

/-- **A block done**: its rows have the effect's values, and nothing else in the claim's bytes changed. -/
theorem WinAt.block [κ.Win] (h : WinAt y c d0 d (Past y t (bl + 1))) (hok : y.gp.Ok)
    (hr : ∀ i < 2 ^ y.gp.g, ∀ j < 8 * y.gp.numNtts, d'.get? (y.rowAt (y.wrow bl t i) + BitVec.ofNat 64 j) =
      (y.eff c d0).get? (y.rowAt (y.wrow bl t i) + BitVec.ofNat 64 j))
    (hs : ∀ q, y.W c q → (∀ i < 2 ^ y.gp.g, ¬ InRange (y.rowAt (y.wrow bl t i)) (8 * y.gp.numNtts) q) →
      d'.get? q = d.get? q) (hn : y.winLen ≤ 2 ^ 64) (hlo : y.gp.firstBlock ≤ bl)
    (hhi : bl < y.gp.firstBlock + y.gp.held / y.gp.B) (ht : t < y.gp.step) : WinAt y c d0 d' (Past y t bl) := by
  -- a byte of a row of this block, or not
  have key : ∀ b < y.winLen, (y.task b = t ∧ y.row b / y.gp.B = bl) ∨
      ∀ i < 2 ^ y.gp.g, ¬ InRange (y.rowAt (y.wrow bl t i)) (8 * y.gp.numNtts) (y.w + BitVec.ofNat 64 b) :=
    fun b hb => by
      by_cases e : y.task b = t ∧ y.row b / y.gp.B = bl
      · exact .inl e
      · refine .inr fun i hi hin => e ?_
        obtain ⟨hx, e3, hin'⟩ := byte_ix hok hb
        have hx' : RowIx y bl t i := ⟨hlo, hhi, ht, hi⟩
        have e4 := rowAt_sep hn (hx.at' hok).2.2 (hx'.at' hok).2.2 hin' hin
        obtain ⟨p1, p2, -⟩ := hx'.parts hok
        rw [← e4, e3] at p1 p2
        exact ⟨(y.task_win b).trans p2, p1⟩
  have et : ∀ b, y.task b = y.row b % y.gp.step := y.task_win
  refine ⟨fun b hb h1 h2 hp => ?_, fun b hb h1 h2 hp => ?_⟩
  · by_cases e : y.task b = t ∧ y.row b / y.gp.B = bl
    · obtain ⟨hx, -, hin⟩ := byte_ix hok hb
      rw [e.1, e.2] at hx hin
      have h3 := hr _ hx.row _ hin
      rwa [BarFix.at_off] at h3
    · refine (hs _ ⟨b, hb, rfl, h1, h2⟩ ((key b hb).resolve_left e)).trans (h.done b hb h1 h2 ?_)
      have := et b
      unfold Past at hp ⊢
      omega
  · have e : ¬ (y.task b = t ∧ y.row b / y.gp.B = bl) := fun e =>
      hp (.inr ⟨(et b).symm.trans e.1, Nat.le_of_eq e.2.symm⟩)
    refine (hs _ ⟨b, hb, rfl, h1, h2⟩ ((key b hb).resolve_left e)).trans (h.rest b hb h1 h2 fun hp' => hp ?_)
    unfold Past at hp' ⊢
    omega

/-- **All the claim's tasks done**: the claim's bytes have the effect's values. -/
theorem WinAt.all [κ.Win] {u : Nat} (h : WinAt y c d0 d (Past y c.stop u)) {q : BitVec 64} (hq : y.W c q) :
    d.get? q = (y.eff c d0).get? q := by
  obtain ⟨b, hb, rfl, h1, h2⟩ := hq
  have et : y.task b = y.row b % y.gp.step := y.task_win b
  exact h.done b hb h1 h2 (.inl (by omega))

/-- **The rows that a task reads are as before**, until it writes their block. -/
theorem WinAt.source [κ.Win] {u : Nat} (h : WinAt y c d0 d (Past y t u)) (hu : bl < u) (hok : y.gp.Ok)
    (hx : RowIx y bl t i) (h1 : c.start ≤ t) (h2 : t < c.stop) {j : Nat} (hj : j < 8 * y.gp.numNtts) :
    d.get? (y.rowAt (y.wrow bl t i) + BitVec.ofNat 64 j) = d0.get? (y.rowAt (y.wrow bl t i) + BitVec.ofNat 64 j) := by
  obtain ⟨e1, e2⟩ := hx.byte hok hj
  obtain ⟨p1, p2, -⟩ := hx.parts hok
  rw [rowAt_add]
  refine h.rest _ (row_byte_lt (hx.at' hok).2.2 hj) (by rw [e2]; exact h1) (by rw [e2]; exact h2) ?_
  rw [e1]
  rintro (hp | ⟨-, hp⟩)
  · rw [p2] at hp
    exact Nat.lt_irrefl _ hp
  · rw [p1] at hp
    omega

/-! ## The values -/

/-- **The effect in a task's row.** -/
theorem eff_row [κ.Win] (hok : y.gp.Ok) (hn : y.winLen ≤ 2 ^ 64) (hx : RowIx y bl t i) (h1 : c.start ≤ t)
    (h2 : t < c.stop) {j : Nat} (hj : j < 8 * y.gp.numNtts) :
    (y.eff c d0).get? (y.rowAt (y.wrow bl t i) + BitVec.ofNat 64 j) =
      some ((y.outV d0 bl t i (j / 8)).toBytes.getD (j % 8) 0) := by
  obtain ⟨-, e2⟩ := hx.byte hok hj
  obtain ⟨s1, s2, s3⟩ := byte_split (r := y.wrow bl t i) hj
  have b1 : c.start ≤ y.task (8 * (y.wrow bl t i * y.gp.numNtts) + j) := by
    rw [e2]
    exact h1
  have b2 : y.task (8 * (y.wrow bl t i * y.gp.numNtts) + j) < c.stop := by
    rw [e2]
    exact h2
  rw [rowAt_add]
  refine (GJob.eff_win hok hn (row_byte_lt (hx.at' hok).2.2 hj) b1 b2).trans ?_
  rw [s1, s2, s3]
  rfl

/-- The row in the first block that a task's row comes from. -/
theorem RowIx.first (hok : y.gp.Ok) (hx : RowIx y bl t i) : y.wrow y.gp.firstBlock t i = t + i * y.gp.step ∧
    t + i * y.gp.step < y.gp.B := by
  have hx0 : RowIx y y.gp.firstBlock t i := ⟨Nat.le_refl _, Nat.lt_of_le_of_lt hx.lo hx.hi, hx.task, hx.row⟩
  have e0 := (hx0.at' hok).2.1
  have ef : y.gp.firstBlock * y.gp.B = y.gp.firstRow := Nat.div_mul_cancel hok.first
  refine ⟨by omega, ?_⟩
  rw [← (hx0.parts hok).2.2]
  exact Nat.mod_lt _ (block_pos (gp := y.gp))

/-- A word of a list in memory, as the model reads it. -/
theorem ksAt_lane {d : DataMem} {a : BitVec 64} {zs : List K} (h : KsAt d a zs) {n : Nat} (hn : n < zs.length) :
    K.ofLane (UInt64.ofNat (wordOf d (off a (8 * n)) 8)) = zs.getD n 0 := by
  have h1 : UsizeAt d (off a (8 * n)) (zs.getD n 0).lane.toNat := by
    refine ⟨(zs.getD n 0).lane.toNat_lt, ?_⟩
    rw [show (zs.getD n 0).lane.toNat.toUInt64 = (zs.getD n 0).lane from UInt64.ofNat_toNat]
    exact ProverAsm.Commit.X64.Twiddle.KsAt.word h hn
  rw [(ProverAsm.Bus.X64.wordAt_of_usizeAt h1).2, UInt64.ofNat_toNat]

/-- **The source's row** for a row of a block is the row of the block that its rows come from. -/
theorem src_row [Kraken.Labels] [h : κ.Win] (hok : y.gp.Ok) (hS : y.SrcInv d0) (hx : RowIx y bl t i) {j : Nat}
    (hj : j < y.gp.numNtts) :
    (y.src.model y.msg).buf y.gp.B y.gp.firstRow y.gp.numNtts (winBuf d0 y.w y.gp.numNtts y.gp.firstRow)
      (bl * y.gp.B + t + i * y.gp.step) j =
      winBuf d0 y.srcW y.gp.numNtts y.gp.firstRow (y.gp.firstRow + y.wrow (y.srcBlk bl) t i) j := by
  obtain ⟨-, -, p3⟩ := hx.parts hok
  rw [(hx.at' hok).2.1] at p3
  obtain ⟨e0, hlt⟩ := hx.first hok
  rcases κ with _ | (_ | _) | _
  · exact absurd rfl h.ne
  · show winBuf d0 y.w y.gp.numNtts y.gp.firstRow (y.gp.firstRow + (bl * y.gp.B + t + i * y.gp.step) % y.gp.B) j =
      winBuf d0 y.w y.gp.numNtts y.gp.firstRow (y.gp.firstRow + y.wrow y.gp.firstBlock t i) j
    rw [p3, e0]
  · obtain ⟨-, hK, hs, hl⟩ := hS
    show y.msg.getD ((bl * y.gp.B + t + i * y.gp.step) % y.gp.B * y.gp.numNtts + j) 0 =
      winBuf d0 y.msgPtr y.gp.numNtts y.gp.firstRow (y.gp.firstRow + y.wrow y.gp.firstBlock t i) j
    rw [p3, e0]
    unfold winBuf winAddr
    rw [Nat.add_sub_cancel_left]
    have hle : (t + i * y.gp.step + 1) * y.gp.numNtts ≤ y.gp.B * y.gp.numNtts := Nat.mul_le_mul_right _ hlt
    rw [Nat.succ_mul, ← hl, ← hs] at hle
    rw [ksAt_lane hK (by rw [Array.length_toList]; omega)]
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  · show winBuf d0 y.w y.gp.numNtts y.gp.firstRow (bl * y.gp.B + t + i * y.gp.step) j =
      winBuf d0 y.w y.gp.numNtts y.gp.firstRow (y.gp.firstRow + y.wrow bl t i) j
    rw [(hx.at' hok).2.1]

/-- **`run_layers` on the task's rows of the source's block gives the pass's rows.** -/
theorem layersW_eq [Kraken.Labels] [κ.Win] (hok : y.gp.Ok) (hS : y.SrcInv d0) (hx : RowIx y bl t i) {buf : Buf} {src : Option Buf}
    (hin : ∀ i < 2 ^ y.gp.g, ∀ l, src.getD buf i l = if l < y.gp.numNtts then
      winBuf d0 y.srcW y.gp.numNtts y.gp.firstRow (y.gp.firstRow + y.wrow (y.srcBlk bl) t i) l else 0) {l : Nat}
    (hl : l < y.gp.numNtts) :
    runLayersSub (AdditiveNtt.standard y.gp.D) buf src (y.gp.layer + y.gp.g) y.gp.layer y.gp.layer bl none i l =
      y.outV d0 bl t i l := by
  let f : Buf := winBuf d0 y.w y.gp.numNtts y.gp.firstRow
  -- the replicas, 0 past the lanes
  let G : Buf := (y.src.model y.msg).buf y.gp.B y.gp.firstRow y.gp.numNtts f
  let G' : Buf := fun p l => if l < y.gp.numNtts then G p l else 0
  let σ : Nat → Nat := fun j => if j < y.gp.numNtts then j else y.gp.numNtts
  have e := Gathered.runGroup_eq y.gp hok.layer_g buf src bl (fun _ => t) σ (fun _ => hx.task) G' (fun i hi j => ?_)
    i hx.row l
  · refine Eq.trans e ?_
    have es : σ l = l := ite_eq_left hl
    rw [es, layers_lane _ _ _ _ G' G (fun p => ite_eq_left hl)]
    show _ = layers (AdditiveNtt.standard y.gp.D).twiddle y.gp.D y.gp.layer y.gp.g G
      (y.gp.firstRow + y.wrow bl t i) l
    rw [(hx.at' hok).2.1]
  · rw [hin i hi j]
    show _ = if σ j < y.gp.numNtts then G (bl * y.gp.B + t + i * y.gp.step) (σ j) else 0
    by_cases h : j < y.gp.numNtts
    · have es : σ j = j := ite_eq_left h
      rw [es, ite_eq_left h, ite_eq_left h]
      exact (src_row hok hS ⟨hx.lo, hx.hi, hx.task, hi⟩ h).symm
    · have es : σ j = y.gp.numNtts := ite_eq_right h
      rw [es, ite_eq_right h, ite_eq_right (Nat.lt_irrefl _)]

/-- The stage's words are the words of the task's rows. -/
theorem SrcStageAt.words {s : BitVec 64} {b : Nat} (h : SrcStageAt y d0 d s b t)
    (hm : ∀ i < 2 ^ y.gp.g, Mapped d0 (y.srcAt (y.wrow b t i)) (8 * y.gp.numNtts)) (hnw : NoWrap s (8 * (2 ^ y.gp.g * y.gp.numNtts))) :
    KsAt d s (y.srcWords d0 b t) := by
  refine ProverAsm.Commit.X64.Keep.ksAt_ofFn (f := fun r l => winBuf d0 y.srcW y.gp.numNtts y.gp.firstRow
    (y.gp.firstRow + y.wrow b t r) l) hnw fun r hr l hl m hm' => ?_
  have hm8 : m < 8 := by rwa [ProverAsm.Commit.X64.Keep.length_toBytes] at hm'
  have hj : 8 * l + m < 8 * y.gp.numNtts := by omega
  have ea : winAddr y.srcW y.gp.numNtts y.gp.firstRow (y.gp.firstRow + y.wrow b t r) l =
      y.srcW + BitVec.ofNat 64 (8 * (y.wrow b t r * y.gp.numNtts) + 8 * l) := by
    unfold winAddr off
    rw [Nat.add_sub_cancel_left, Nat.mul_add]
  have hw8 : Mapped d0 (winAddr y.srcW y.gp.numNtts y.gp.firstRow (y.gp.firstRow + y.wrow b t r) l) 8 :=
    fun k hk => by
      rw [ea, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc, ← srcAt_add]
      exact hm r hr _ (by omega)
  have e := h r hr _ hj
  rw [srcAt_add, ← Nat.add_assoc (8 * (y.wrow b t r * y.gp.numNtts)) (8 * l) m,
    BitVec.ofNat_add (8 * (y.wrow b t r * y.gp.numNtts) + 8 * l) m, ← BitVec.add_assoc, ← ea,
    lane_byte hw8 hm8] at e
  rw [← getD_at _ 0 hm']
  refine Eq.trans ?_ e
  show d.get? (s + BitVec.ofNat 64 (8 * (r * y.gp.numNtts + l)) + BitVec.ofNat 64 m) = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add,
    show 8 * (r * y.gp.numNtts + l) + m = r * (8 * y.gp.numNtts) + (8 * l + m) by
      rw [Nat.mul_add, Nat.mul_left_comm, Nat.add_assoc]]

/-- The words of the task's rows as a buffer. -/
theorem srcWords_lanes {b l : Nat} (hi : i < 2 ^ y.gp.g) : lanesOf y.gp.numNtts (y.srcWords d0 b t) i l =
    if l < y.gp.numNtts then
      winBuf d0 y.srcW y.gp.numNtts y.gp.firstRow (y.gp.firstRow + y.wrow b t i) l else 0 := by
  by_cases h : l < y.gp.numNtts
  · rw [ite_eq_left h]
    exact lanes_ofFn (R := 2 ^ y.gp.g) (fun r l => winBuf d0 y.srcW y.gp.numNtts y.gp.firstRow
      (y.gp.firstRow + y.wrow b t r) l) hi h
  · rw [ite_eq_right h]
    exact ite_eq_right h

/-- **A block's rows are computed**, from the rows' words. -/
theorem GroupOut.of_bytes {s : BitVec 64} (h : ∀ r < 2 ^ y.gp.g, ∀ l < y.gp.numNtts,
    BytesAt d (off s (8 * (r * y.gp.numNtts + l))) (y.outV d0 bl t r l).toBytes) : GroupOut y d0 d s bl t :=
  fun i hi j hj => by
    have hm : j % 8 < (y.outV d0 bl t i (j / 8)).toBytes.length := by
      rw [ProverAsm.Commit.X64.Keep.length_toBytes]
      omega
    have e := h i hi (j / 8) (by omega) (j % 8) hm
    rw [getD_at _ _ hm]
    refine Eq.trans ?_ e
    show _ = d.get? (s + BitVec.ofNat 64 (8 * (i * y.gp.numNtts + j / 8)) + BitVec.ofNat 64 (j % 8))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      show 8 * (i * y.gp.numNtts + j / 8) + j % 8 = i * (8 * y.gp.numNtts) + j by
        rw [Nat.mul_add, Nat.mul_left_comm, Nat.add_assoc, Nat.div_add_mod]]

end

#guard_axioms WinAt.block
#guard_axioms eff_row
#guard_axioms layersW_eq
#guard_axioms SrcStageAt.words

end ProverX64V3Clmul.Ntt.GatheredRun
