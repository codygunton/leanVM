module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.RowW
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Iface
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Observe

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the prior words: the loop's model and words

- `getRun_snoc`, `getRun_keeps`, `getRun_take_length`: the prior words' reads one cell at a time;
- `limbsAt_snoc`: the prior words' block one slot longer;
- `Words`: the frame's and the temporary blocks' words the loop keeps (`AtCells`'), and
  `Words.of_agree` across memory that agrees on them (`Zone`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk (LimbsAt)

/-! ## The model -/

public section

/-- **The reads one cell longer.** -/
theorem getRun_snoc (l : List Nat) (a : Nat) (s : SegMem GPow) :
    getRun (l ++ [a]) s = ((getRun l s).1 ++ [((getRun l s).2.observe a).1.word],
      ((getRun l s).2.observe a).2) := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih => simp only [List.cons_append, getRun, ih, List.cons_append]

/-- **The reads keep the steps' fields** (`Arith.Back.Keeps`). -/
theorem getRun_keeps (l : List Nat) (s : SegMem GPow) : Arith.Back.Keeps s (getRun l s).2 := by
  induction l generalizing s with
  | nil => exact Arith.Back.Keeps.refl s
  | cons a l ih => exact (Arith.Back.keeps_observe s a).trans (ih _)

/-- **The reads keep the counts.** -/
theorem segCnt_getRun (l : List Nat) (s : SegMem GPow) :
    ProverAsm.Model.Segments.segCnt (getRun l s).2 = ProverAsm.Model.Segments.segCnt s :=
  funext (getRun_keeps l s).count

/-- The prior words: one more slot. -/
theorem priorOf_snoc (ws : List E) (w : E) : priorOf (ws ++ [w]) = priorOf ws ++ [(w.c0, w.c1)] := by
  simp [priorOf]

theorem priorOf_length (ws : List E) : (priorOf ws).length = ws.length := by simp [priorOf]

/-- **The prior words' block one slot longer.** -/
theorem limbsAt_snoc {d : DataMem} {a : BitVec 64} {L : List (K × K)} {x : K × K}
    (h : LimbsAt d a L) (h0 : WordAt d (a + BitVec.ofNat 64 (16 * L.length)) 8 x.1.lane.toNat)
    (h1 : WordAt d (a + BitVec.ofNat 64 (16 * L.length + 8)) 8 x.2.lane.toNat) :
    LimbsAt d a (L ++ [x]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hl : i < L.length
  · rw [List.getElem_append_left hl]
    exact h i hl
  · have e : i = L.length := by omega
    subst e
    rw [List.getElem_append_right (Nat.le_refl _)]
    simpa using ⟨h0, h1⟩

/-- The empty block. -/
theorem limbsAt_nil {d : DataMem} {a : BitVec 64} : LimbsAt d a [] := fun _ h ↦ absurd h (by simp)

/-- The cells are `n = placedCells cc`, `2` or `3`. -/
theorem outs_length (cc : Fin 8) (base : Nat) : (outs cc base).length = placedCells cc := by
  simp [outs]

theorem outs_get (cc : Fin 8) (base : Nat) {j : Nat} (hj : j < (outs cc base).length) :
    (outs cc base)[j] = base + j := by
  simp [outs]

end

/-! ## The words the loop keeps -/

@[expose] public section

/-- **The words the loop keeps**: the frame's words the frees read (`Hdrs`), the cells, the
output's lanes at `848`, `2c` at `1320`, the prior words `ws`' limbs so far, the row's words `wr`. -/
structure Words (c : OpCtx) (lanes : KeccakState) (cc : Fin 8) (base : Nat) (wr : List Nat × UInt64)
    (cp pp : BitVec 64) (ws : List E) (d : DataMem) : Prop where
  hdrs : Hdrs c cc cp pp d
  cells : CellsW cc base cp d
  lanesW : LanesW c d (keccakF1600 lanes)
  w1320 : WordAt d (c.R + 1320#64) 8 (2 * cc.val)
  prior : LimbsAt d pp (priorOf ws)
  rowW : RowW c d wr

/-- **Where the words lie**: the frame from `R + 64` to `R + 2800`, the cells' 16 bytes, the
prior words' first `k` bytes. -/
def Zone (c : OpCtx) (cp pp : BitVec 64) (k : Nat) (p : BitVec 64) : Prop :=
  (∃ i, 64 ≤ i ∧ i < 2800 ∧ p = c.R + BitVec.ofNat 64 i) ∨ (∃ i < 16, p = cp + BitVec.ofNat 64 i) ∨
    ∃ i < k, p = pp + BitVec.ofNat 64 i

end

public section

variable {c : OpCtx} {lanes : KeccakState} {cc : Fin 8} {base : Nat} {cp pp : BitVec 64}
  {ws : List E} {wr : List Nat × UInt64} {d d' : DataMem}

theorem add_ofNat (a : BitVec 64) (o i : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A frame word from `R + 64` is in the zone. -/
theorem frame_word {k o n v : Nat} (h64 : 64 ≤ o) (hon : o + n ≤ 2800)
    (hag : ∀ p, Zone c cp pp k p → d'.get? p = d.get? p)
    (hw : WordAt d (c.R + BitVec.ofNat 64 o) n v) : WordAt d' (c.R + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ hag _ (.inl ⟨o + i, by omega, by omega, add_ofNat _ _ _⟩)

/-- **The words across memory that agrees on their zone.** -/
theorem Words.of_agree (W : Words c lanes cc base wr cp pp ws d)
    (hag : ∀ p, Zone c cp pp (16 * ws.length) p → d'.get? p = d.get? p) :
    Words c lanes cc base wr cp pp ws d' := by
  have hn := (placedCells_le cc).2
  obtain ⟨⟨h96, h112, h144, h472⟩, hcl, hln, h1320, hpr, hrw⟩ := W
  refine ⟨⟨frame_word (o := 96) (by decide) (by decide) hag h96,
    frame_word (o := 112) (by decide) (by decide) hag h112,
    frame_word (o := 144) (by decide) (by decide) hag h144,
    frame_word (o := 472) (by decide) (by decide) hag h472⟩, fun j hj ↦ ?_,
    fun i hi ↦ frame_word (o := 848 + 8 * i) (by omega) (by omega) hag (hln i hi),
    frame_word (o := 1320) (by decide) (by decide) hag h1320, fun i hi ↦ ?_,
    hrw.keep (fun o v h1 h2 ↦ frame_word (by omega) (by omega) hag)
      fun v ↦ frame_word (o := 1792) (by decide) (by decide) hag⟩
  · exact (hcl j hj).of_agree fun i hi ↦ hag _ (.inr (.inl ⟨4 * j + i, by omega, add_ofNat _ _ _⟩))
  · have hi' : i < ws.length := by rwa [priorOf_length] at hi
    obtain ⟨h0, h1⟩ := hpr i hi
    exact ⟨h0.of_agree fun t ht ↦ hag _ (.inr (.inr ⟨16 * i + t, by omega, add_ofNat _ _ _⟩)),
      h1.of_agree fun t ht ↦ hag _ (.inr (.inr ⟨16 * i + 8 + t, by omega, add_ofNat _ _ _⟩))⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior
