module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Kit
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Vals

/-!
# `rows_and_sums`' claim closures: the state of a claim between two rows

- `RowsTo x d N`: the claim's rows below `N` are written; `RowsTo.keep`, `RowsTo.ext`: writes elsewhere keep them, a row's words add to them;
- `accAt x t`, `pairAt x t p`: the sums after the claim's chunks below `t`, and after `p` pairs of chunk `t` more;
- `Holds`, `AccR`, `AccF`, `AccS`: a cut's ghosts that name objects, and the sums' words;
- `Tag`: the slot's first word is what the claim leaves; `claim_end`: with every row, the tag and the sums, the claim's own bytes hold its effect.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE

@[expose] public section

variable [Kraken.Labels]

/-- The claim's rows below row `N` hold their values. -/
def RowsTo (x : Cx) (d : DataMem) (N : Nat) : Prop := ∀ p, RowsB x.E x.n p → 96 * (rowChunk * x.c.start) ≤ (p - x.E.rowsP).toNat →
  (p - x.E.rowsP).toNat < 96 * N → d.get? p = some (rowsVal x.E x.src.row p)

/-- The sums after the claim's chunks below `t`. -/
noncomputable def accAt (x : Cx) (t : Nat) : Sums :=
  (List.range' x.c.start (t - x.c.start)).foldl (chunkStep x.src.row x.n) (slotAcc x.m0.dmem x.sl)

/-- The sums after `p` pairs of chunk `t` more. -/
noncomputable def pairAt (x : Cx) (t p : Nat) : Sums :=
  (List.range p).foldl (fun acc p ↦ pairStep acc (x.src.row (rowChunk * t + 2 * p)) (x.src.row (rowChunk * t + 2 * p + 1))) (accAt x t)

/-- `v` is the slot's first word after the claim. -/
def Tag (x : Cx) (v : BitVec 64) : Prop := ∀ i < 8, ∀ acc, (writeSlot x.m0.dmem x.sl acc).get? (x.sl + BitVec.ofNat 64 i) = some (Sym.byteOf v i)

/-- The ghosts `l` have these values. -/
def Holds (g : Nat → BitVec 64) (l : List (Nat × BitVec 64)) : Prop := ∀ p ∈ l, g p.1 = p.2

/-- The sums in the registers and the frame, and in the slot. -/
def AccR (g : Nat → BitVec 64) (acc : Sums) : Prop := ∀ i < 12, g (160 + i) = accW acc i
/-- But the first word. -/
def AccF (g : Nat → BitVec 64) (acc : Sums) : Prop := ∀ i < 12, 0 < i → g (160 + i) = accW acc i
def AccS (g : Nat → BitVec 64) (acc : Sums) : Prop := ∀ i < 12, g (180 + i) = accW acc i

/-- The slot holds the first word `v` and the sums `acc`. -/
def SlotIs (x : Cx) (d : DataMem) (v : BitVec 64) (acc : Sums) : Prop :=
  (∀ i < 8, d.get? (x.sl + BitVec.ofNat 64 i) = some (Sym.byteOf v i)) ∧
    ∀ j < 12, ∀ i < 8, d.get? (x.sl + BitVec.ofNat 64 (8 + 8 * j + i)) = some (Sym.byteOf (accW acc j) i)

end

public section

variable {x : Cx} {d d' : DataMem} {N : Nat}

/-- The ghosts of an edge that does not name them. -/
theorem Holds.keep {g g' : Nat → BitVec 64} {l : List (Nat × BitVec 64)} (h : Holds g l) (e : ∀ p ∈ l, g' p.1 = g p.1) : Holds g' l := fun p hp ↦ (e p hp).trans (h p hp)

theorem RowsTo.zero (h : N ≤ rowChunk * x.c.start) : RowsTo x d N := fun p _ h1 h2 ↦ by omega

/-- Writes that miss the rows below `N` keep them. -/
theorem RowsTo.keep (hR : RowsTo x d N) {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → RowsB x.E x.n p → 96 * N ≤ (p - x.E.rowsP).toNat) : RowsTo x d' N := fun p hp h1 h2 ↦
  (hs p fun hw ↦ by have := hW p hw hp; omega).trans (hR p hp h1 h2)

/-- **More rows**: `m` of them, by their words. -/
theorem RowsTo.ext (hR : RowsTo x d N) {m : Nat}
    (hw : ∀ j < 12 * m, ∀ i < 8, d.get? (x.E.rowsP + BitVec.ofNat 64 (96 * N + (8 * j + i))) = some (Sym.byteOf (rowW (x.src.row (N + j / 12)) (j % 12)) i)) :
    RowsTo x d (N + m) := fun p hp h1 h2 ↦ by
  by_cases h : (p - x.E.rowsP).toNat < 96 * N
  · exact hR p hp h1 h
  · have hp' : (p - x.E.rowsP).toNat < 96 * x.n := hp
    generalize hq : (p - x.E.rowsP).toNat = q at *
    have hj := hw ((q - 96 * N) / 8) (by omega) ((q - 96 * N) % 8) (by omega)
    rw [Nat.div_add_mod, show 96 * N + (q - 96 * N) = q by omega, ← hq, BarFix.at_off] at hj
    rw [hj, rowsVal, hq, rowByte_eq]
    have e1 : N + (q - 96 * N) / 8 / 12 = q / 96 := by omega
    have e2 : (q - 96 * N) / 8 % 12 = q % 96 / 8 := by omega
    have e3 : (q - 96 * N) % 8 = q % 96 % 8 := by omega
    rw [e1, e2, e3]

theorem in_of {a : BitVec 64} {m i : Nat} (h : NoWrap a m) (hi : i < m) : InRange a m (a + BitVec.ofNat 64 i) :=
  inRange_ofNat hi (by unfold NoWrap at h; omega)

/-- An object that the closure reads. -/
theorem obj_of [Kraken.Labels] {a : BitVec 64} {m : Nat} (h : NoWrap a m) (h0 : 0 < m) (hR : ∀ q, InRange a m q → x.R q) : Obj x a m :=
  ⟨h, h0, fun _ hi ↦ .inl (hR _ (in_of h hi))⟩

/-- An object's part. -/
theorem noWrap_sub {a : BitVec 64} {m o m' : Nat} (h : NoWrap a m) (hs : o + m' ≤ m) (h0 : 0 < m') : NoWrap (a + BitVec.ofNat 64 o) m' ∧
    (a + BitVec.ofNat 64 o).toNat = a.toNat + o := by
  have e := StepSums.toNat_off h (i := o) (by omega)
  unfold NoWrap at *
  exact ⟨by omega, e⟩

/-- The slot is the claim's own. -/
theorem Good.slotW [Kraken.Labels] (h : Good x) : WObj x x.sl 104 := by
  have hn := h.geo.slotsN
  have hw := h.w
  have h1 : 128 * x.c.worker + 104 ≤ 128 * x.T := by omega
  have hN := (noWrap_sub (o := 128 * x.c.worker) (m' := 104) hn h1 (by decide)).1
  exact ⟨hN, by decide, fun i hi ↦ .inl ⟨hw, in_of hN hi⟩⟩

theorem chunkLen_pos {n t : Nat} (h : t < tasks n) : rowChunk * t < n ∧ 0 < chunkLen n t ∧ chunkLen n t ≤ rowChunk ∧ rowChunk * t + chunkLen n t ≤ n := by
  unfold tasks chunkLen rowChunk at *
  omega

theorem accAt_start : accAt x x.c.start = slotAcc x.m0.dmem x.sl := by
  unfold accAt
  rw [Nat.sub_self]
  rfl

theorem pairAt_zero (t : Nat) : pairAt x t 0 = accAt x t := rfl

theorem pairAt_succ (t p : Nat) : pairAt x t (p + 1) =
    pairStep (pairAt x t p) (x.src.row (rowChunk * t + 2 * p)) (x.src.row (rowChunk * t + 2 * p + 1)) := by
  unfold pairAt
  rw [List.range_succ, List.foldl_append]
  rfl

theorem accAt_succ {t : Nat} (h : x.c.start ≤ t) : accAt x (t + 1) = pairAt x t (chunkLen x.n t / 2) := by
  unfold accAt
  rw [show t + 1 - x.c.start = (t - x.c.start) + 1 by omega, List.range'_1_concat, List.foldl_append, show x.c.start + (t - x.c.start) = t by omega]
  rfl

/-- **The claim's end.** -/
theorem claim_end [Kraken.Labels] (h : Good x) (hR : RowsTo x d (min (rowChunk * x.c.stop) x.n)) {v : BitVec 64} (ht : Tag x v)
    (hS : SlotIs x d v (accAt x x.c.stop)) {q : BitVec 64} (hq : x.Own q) : d.get? q = (rsEff x.E x.T x.src.row x.n x.c x.m0.dmem).get? q := by
  classical
  have hrow := h.geo.rowsN
  unfold rsEff
  dsimp only
  rw [ite_eq_left h.w]
  have hch : ∀ q, ¬ RowsB x.E x.n q → ((chunksOf x.c).foldl (writeChunk x.E x.src.row x.n) x.m0.dmem).get? q = x.m0.dmem.get? q := fun q hq ↦ by
    rw [get?_chunks hrow, ite_eq_right fun ⟨t, _, ht⟩ ↦ hq (ht.rows hrow)]
  rcases hq with hq | hq
  · -- the slot
    have hsl := slotV_slots hq
    have hnr : ∀ q, slotV x.E x.T x.c.worker q → ¬ RowsB x.E x.n q := fun q hq hr ↦ (h.geo.rowsApart q hr).2 (slotV_slots hq)
    have hin : ∀ q, InRange x.sl 104 q → slotV x.E x.T x.c.worker q := fun q hq ↦ ⟨h.w, hq⟩
    have hq2 : (q - x.sl).toNat < 104 := hq.2
    have hfull : slotFull ((chunksOf x.c).foldl (writeChunk x.E x.src.row x.n) x.m0.dmem) x.sl ↔ slotFull x.m0.dmem x.sl :=
      slotFull_congr fun q hq ↦ hch q (hnr q (hin q hq))
    show _ = (writeSlot _ x.sl (accAt x x.c.stop)).get? q
    by_cases h8 : (q - x.sl).toNat < 8
    · have e1 := hS.1 _ h8
      have e2 := ht _ h8 (accAt x x.c.stop)
      rw [BarFix.at_off] at e1 e2
      rw [e1, ← e2, get?_writeSlot, get?_writeSlot]
      simp only [hfull, hch q (hnr q hq)]
    · have e := hS.2 (((q - x.sl).toNat - 8) / 8) (by omega) (((q - x.sl).toNat - 8) % 8) (by omega)
      rw [show 8 + 8 * (((q - x.sl).toNat - 8) / 8) + ((q - x.sl).toNat - 8) % 8 = (q - x.sl).toNat by omega, BarFix.at_off] at e
      have e8 : (q - (x.sl + 8#64)).toNat = (q - x.sl).toNat - 8 := by bv_omega
      rw [e, get?_writeSlot, e8, ite_eq_left (by omega), sumsByte_eq _ (by omega)]
  · -- the rows
    have hq0 := hq
    obtain ⟨t, h1, h2, hq⟩ := hq
    have hr := hq.rows hrow
    have hc := (inChunk_iff hrow).1 hq
    have hle := chunkLen_pos (n := x.n) (t := t) (by have := h.le; omega)
    have hN : 96 * (rowChunk * t) + 96 * chunkLen x.n t ≤ 96 * min (rowChunk * x.c.stop) x.n := by
      unfold rowChunk at *
      omega
    have hs : ¬ InRange x.sl 104 q := fun hs ↦ (h.geo.rowsApart q hr).2 (slotV_slots ⟨h.w, hs⟩)
    rw [hR q hr (by unfold rowChunk at *; omega) (by omega)]
    show _ = (writeSlot _ x.sl _).get? q
    rw [writeSlot_off hs, get?_chunks hrow, ite_eq_left (rowsOf_iff.1 hq0)]

end

end ProverX64V3Clmul.KeccakGkr.RowsSums
