module

public import ProverX64V3Clmul.Ntt.HandOver.Rows
public import ProverAsm.Contract.Commit.TransformJobs
public import ProverAsm.Model.Ntt.Drivers.Gathered

/-!
# `GatheredPass::run`'s closure: the copies between the window and its buffers

A task gathers a group's rows into a buffer, transforms them there and drains the buffer back to the
window. Each of the closure's loops copies `N` pieces of `P` bytes, piece `q` from `src q` to `dst q`:

- `Copied`: memory after the first `n` pieces, with the bytes `Stk` (the callee's stack, the frame's
  spill slots) unstated; `Copied.succ` is one iteration, on pieces apart (`Pieces`);
- `Placing`: the words of a group in the window: word `x` of the buffer is lane `lane x` of the
  domain's row `row x` (`placing_rows`, a group of whole rows; `placing_lanes`, the 64 lanes of a
  staged group). Its index in the window's words is `Placing.ix`; `posOf` is that index as the code
  counts it, by rows of pieces;
- `pieces_drain`, `pieces_gather`: the pieces of a drain and of a gather are apart;
- `drained_bytes`: after a drain the group's cells of the window hold the buffer's words, the others are
  kept; `gathered_bytes`: after a gather the buffer's words are the group's cells.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.HandOver (inRange_base inRange_add')

/-! ## Offsets from one base -/

public section

/-- Offsets below `2^64` from one base are told apart by their addresses. -/
theorem ofs_inj {w : BitVec 64} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : w + BitVec.ofNat 64 a = w + BitVec.ofNat 64 b) : a = b := by
  rw [← toNat_add_ofNat_sub w ha, ← toNat_add_ofNat_sub w hb, h]

/-- A range at an offset from a base, on another offset from it. -/
theorem inRange_ofs {w : BitVec 64} {o P b : Nat} (ho : o + P ≤ 2 ^ 64) (hb : b < 2 ^ 64) :
    InRange (w + BitVec.ofNat 64 o) P (w + BitVec.ofNat 64 b) ↔ o ≤ b ∧ b < o + P := by
  constructor
  · intro h
    obtain ⟨e, hi⟩ := inRange_base h
    generalize (w + BitVec.ofNat 64 b - (w + BitVec.ofNat 64 o)).toNat = t at e hi
    rw [NativeRustcX64.Sym.addr_add] at e
    have := ofs_inj (by omega) hb e
    omega
  · rintro ⟨h1, h2⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [← NativeRustcX64.Sym.addr_add]
    exact inRange_add' (by omega)

end

/-! ## Pieces copied -/

@[expose] public section

/-- **Memory after the first `n` pieces**: each holds its source's bytes at the loop's start `d0`; the
other bytes but `Stk`'s are `d0`'s. -/
structure Copied (d0 : DataMem) (dst src : Nat → BitVec 64) (P : Nat) (Stk : BitVec 64 → Prop) (n : Nat)
    (d : DataMem) : Prop where
  done : ∀ q < n, ∀ i < P, d.get? (dst q + BitVec.ofNat 64 i) = d0.get? (src q + BitVec.ofNat 64 i)
  same : SameOutside d0 d fun p ↦ (∃ q < n, InRange (dst q) P p) ∨ Stk p
  kept : Kept d0 d

/-- **The `N` pieces are apart**: no piece's bytes in another's copy, no source's bytes in a copy, and
neither in `Stk`. -/
structure Pieces (dst src : Nat → BitVec 64) (P N : Nat) (Stk : BitVec 64 → Prop) : Prop where
  dst_dst : ∀ q < N, ∀ q' < N, q ≠ q' → ∀ i < P, ¬ InRange (dst q') P (dst q + BitVec.ofNat 64 i)
  src_dst : ∀ q < N, ∀ q' < N, ∀ i < P, ¬ InRange (dst q') P (src q + BitVec.ofNat 64 i)
  dst_stk : ∀ q < N, ∀ i < P, ¬ Stk (dst q + BitVec.ofNat 64 i)
  src_stk : ∀ q < N, ∀ i < P, ¬ Stk (src q + BitVec.ofNat 64 i)

/-- **The words of a group in the window**: word `x < n` of the buffer is lane `lane x` of the domain's row
`row x`, a row the window holds; distinct words at distinct places. -/
structure Placing (gp : Gathered) (n : Nat) (row lane : Nat → Nat) : Prop where
  lo : ∀ x < n, gp.firstRow ≤ row x
  hi : ∀ x < n, row x < gp.firstRow + gp.held
  lane_lt : ∀ x < n, lane x < gp.numNtts
  inj : ∀ x < n, ∀ y < n, row x = row y → lane x = lane y → x = y

/-- The index of the buffer's word `x` in the window's words. -/
def ixOf (gp : Gathered) (row lane : Nat → Nat) (x : Nat) : Nat := (row x - gp.firstRow) * gp.numNtts + lane x

/-- The index as the code counts it: rows of `W` words `RS` apart from `base`, each in pieces of `pc` words
`ps` apart. -/
def posOf (base W RS pc ps x : Nat) : Nat := base + x / W * RS + x % W / pc * ps + x % pc

/-- The rows of a group: residue `r` of block `b`, a row of `N` words each. -/
def rowR (gp : Gathered) (b r x : Nat) : Nat := b * gp.B + r + x / gp.numNtts * gp.step

/-- The rows of a staged group: the batch `tb` of residues of block `b`, eight lanes of each in a row of 64. -/
def rowS (gp : Gathered) (b tb x : Nat) : Nat := b * gp.B + (8 * tb + x / 8 % 8) + x / 64 * gp.step

end

public section

section
variable {d0 d d' : DataMem} {dst src : Nat → BitVec 64} {P N n : Nat} {Stk : BitVec 64 → Prop}

/-- No piece copied. -/
theorem Copied.zero : Copied d0 dst src P Stk 0 d0 :=
  ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ ↦ rfl, fun _ h ↦ h⟩

/-- A source's bytes are the loop's start's. -/
theorem Copied.srcAt (hA : Pieces dst src P N Stk) (h : Copied d0 dst src P Stk n d) (hn : n ≤ N) {q i : Nat}
    (hq : q < N) (hi : i < P) : d.get? (src q + BitVec.ofNat 64 i) = d0.get? (src q + BitVec.ofNat 64 i) :=
  h.same _ fun hp ↦ hp.elim (fun ⟨q', hq', hin⟩ ↦ hA.src_dst q hq q' (by omega) i hi hin) (hA.src_stk q hq i hi)

/-- **One iteration**: piece `n` copied, other bytes but `Stk`'s kept. -/
theorem Copied.succ (hA : Pieces dst src P N Stk) (h : Copied d0 dst src P Stk n d) (hn : n < N)
    (hc : ∀ i < P, d'.get? (dst n + BitVec.ofNat 64 i) = d.get? (src n + BitVec.ofNat 64 i))
    (hs : SameOutside d d' fun p ↦ InRange (dst n) P p ∨ Stk p) (hk : Kept d d') :
    Copied d0 dst src P Stk (n + 1) d' := by
  refine ⟨fun q hq i hi ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ hk p (h.kept p hp)⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
    · rw [hs _ fun hw ↦ hw.elim (hA.dst_dst q (by omega) n hn (by omega) i hi) (hA.dst_stk q (by omega) i hi)]
      exact h.done q hq i hi
    · rw [hc i hi]; exact h.srcAt hA (Nat.le_of_lt hn) hn hi
  · rw [hs p fun hw ↦ hp (hw.imp (fun hw ↦ ⟨n, Nat.lt_succ_self n, hw⟩) id)]
    exact h.same p fun hw ↦ hp (hw.imp (fun ⟨q, hq, hw⟩ ↦ ⟨q, Nat.lt_succ_of_lt hq, hw⟩) id)

/-- More bytes unstated. -/
theorem Copied.mono (h : Copied d0 dst src P Stk n d) {Stk' : BitVec 64 → Prop} (hs : ∀ p, Stk p → Stk' p) :
    Copied d0 dst src P Stk' n d := ⟨h.done, fun p hp ↦ h.same p fun h' ↦ hp (h'.imp_right (hs p)), h.kept⟩

/-- A step that changes only `Stk` keeps the pieces. -/
theorem Copied.frame (hA : Pieces dst src P N Stk) (h : Copied d0 dst src P Stk n d) (hn : n ≤ N)
    (hs : SameOutside d d' Stk) (hk : Kept d d') : Copied d0 dst src P Stk n d' :=
  ⟨fun q hq i hi ↦ by rw [hs _ (hA.dst_stk q (by omega) i hi)]; exact h.done q hq i hi,
    fun p hp ↦ by rw [hs p fun hw ↦ hp (.inr hw)]; exact h.same p hp, fun p hp ↦ hk p (h.kept p hp)⟩

end

/-! ## The group's place in the window -/

section
variable {gp : Gathered}

/-- A row of a block the window holds is in the window. -/
theorem row_win (hok : gp.Ok) {p : Nat} (hb : p / gp.B ∈ gp.blocks) :
    gp.firstRow ≤ p ∧ p < gp.firstRow + gp.held := by
  have hB : 0 < gp.B := pow_pos' _
  rw [Gathered.mem_blocks] at hb
  obtain ⟨a, ha⟩ := hok.first
  obtain ⟨c, hc⟩ := hok.held
  have hf : gp.firstBlock = a := by rw [Gathered.firstBlock, ha, Nat.mul_div_cancel_left _ hB]
  have hh : gp.held / gp.B = c := by rw [hc, Nat.mul_div_cancel_left _ hB]
  rw [hf, hh] at hb
  have h1 : a * gp.B ≤ p := (Nat.le_div_iff_mul_le hB).mp hb.1
  have h2 : p < (a + c) * gp.B := (Nat.div_lt_iff_lt_mul hB).mp hb.2
  rw [Nat.add_mul] at h2
  rw [ha, hc, Nat.mul_comm gp.B a, Nat.mul_comm gp.B c]
  exact ⟨h1, h2⟩

/-- **A group of whole rows**: residue `r` of block `b`. -/
theorem placing_rows (hok : gp.Ok) (hN : 0 < gp.numNtts) {b r : Nat} (hb : b ∈ gp.blocks) (hr : r < gp.step) :
    Placing gp (2 ^ gp.g * gp.numNtts) (rowR gp b r) (· % gp.numNtts) := by
  have hx : ∀ x < 2 ^ gp.g * gp.numNtts, x / gp.numNtts < 2 ^ gp.g := fun x hx ↦
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)
  have hw : ∀ x < 2 ^ gp.g * gp.numNtts, gp.firstRow ≤ rowR gp b r x ∧ rowR gp b r x < gp.firstRow + gp.held :=
    fun x h ↦ row_win hok (by
      unfold rowR; rw [(gp.group_row hok.layer_g b r _ hr (hx x h)).1]; exact hb)
  refine ⟨fun x h ↦ (hw x h).1, fun x h ↦ (hw x h).2, fun x _ ↦ Nat.mod_lt _ hN, fun x h y h' h1 h2 ↦ ?_⟩
  have e1 := (gp.group_row hok.layer_g b r _ hr (hx x h)).2.2.2
  have e2 := (gp.group_row hok.layer_g b r _ hr (hx y h')).2.2.2
  unfold rowR at h1
  rw [h1, e2] at e1
  rw [← Nat.div_add_mod' x gp.numNtts, ← Nat.div_add_mod' y gp.numNtts, h2, e1]

/-- The residue a staged group's word takes. -/
theorem residue_lt (h8 : 3 ≤ gp.logStep) {tb x : Nat} (htb : tb < gp.step / 8) : 8 * tb + x / 8 % 8 < gp.step := by
  have : 2 ^ 3 ∣ gp.step := Nat.pow_dvd_pow 2 h8
  have := Nat.mod_lt (x / 8) (show 0 < 8 by decide)
  omega

/-- **A staged group**: the batch `tb` of residues of block `b`, the octet `o` of lanes. -/
theorem placing_lanes (hok : gp.Ok) (h8 : 3 ≤ gp.logStep) {b tb o : Nat} (hb : b ∈ gp.blocks)
    (htb : tb < gp.step / 8) (ho : 8 * o + 8 ≤ gp.numNtts) :
    Placing gp (2 ^ gp.g * 64) (rowS gp b tb) (fun x ↦ 8 * o + x % 8) := by
  have hx : ∀ x < 2 ^ gp.g * 64, x / 64 < 2 ^ gp.g := fun x hx ↦
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)
  have hw : ∀ x < 2 ^ gp.g * 64, gp.firstRow ≤ rowS gp b tb x ∧ rowS gp b tb x < gp.firstRow + gp.held :=
    fun x h ↦ row_win hok (by
      unfold rowS; rw [(gp.group_row hok.layer_g b _ _ (residue_lt h8 htb) (hx x h)).1]; exact hb)
  refine ⟨fun x h ↦ (hw x h).1, fun x h ↦ (hw x h).2, fun x _ ↦ ?_, fun x h y h' h1 h2 ↦ ?_⟩
  · have := Nat.mod_lt x (show 0 < 8 by decide); omega
  have e1 := gp.group_row hok.layer_g b _ _ (residue_lt (x := x) h8 htb) (hx x h)
  have e2 := gp.group_row hok.layer_g b _ _ (residue_lt (x := y) h8 htb) (hx y h')
  unfold rowS at h1
  rw [h1] at e1
  have h3 := e1.2.1.symm.trans e2.2.1
  have h4 := e1.2.2.2.symm.trans e2.2.2.2
  omega

/-- The code's index of a group's word, whole rows: any piece, `piece_stride` the piece. -/
theorem posOf_rows (hok : gp.Ok) {b r pc : Nat} (hb : b ∈ gp.blocks) (hpc : pc ∣ gp.numNtts) (x : Nat) :
    posOf ((b * gp.B + r - gp.firstRow) * gp.numNtts) gp.numNtts (gp.step * gp.numNtts) pc pc x =
      ixOf gp (rowR gp b r) (· % gp.numNtts) x := by
  have hf : gp.firstRow ≤ b * gp.B := by
    have := (row_win hok (p := b * gp.B) (by rw [Nat.mul_div_cancel _ (show 0 < gp.B from pow_pos' _)]; exact hb)).1
    exact this
  have h1 : x % gp.numNtts / pc * pc + x % pc = x % gp.numNtts := by
    rw [← Nat.mod_mod_of_dvd x hpc]; exact Nat.div_add_mod' _ _
  unfold posOf ixOf rowR
  rw [Nat.add_assoc, h1, show b * gp.B + r + x / gp.numNtts * gp.step - gp.firstRow =
    (b * gp.B + r - gp.firstRow) + x / gp.numNtts * gp.step by omega, Nat.add_mul, Nat.mul_assoc]

/-- The code's index of a group's word, staged: pieces of 8 lanes, a row of the window apart. -/
theorem posOf_lanes (hok : gp.Ok) {b tb o : Nat} (hb : b ∈ gp.blocks) (x : Nat) :
    posOf ((b * gp.B + 8 * tb - gp.firstRow) * gp.numNtts + 8 * o) 64 (gp.step * gp.numNtts) 8 gp.numNtts x =
      ixOf gp (rowS gp b tb) (fun x ↦ 8 * o + x % 8) x := by
  have hf : gp.firstRow ≤ b * gp.B :=
    (row_win hok (p := b * gp.B) (by rw [Nat.mul_div_cancel _ (show 0 < gp.B from pow_pos' _)]; exact hb)).1
  have h1 : x % 64 / 8 = x / 8 % 8 := by omega
  unfold posOf ixOf rowS
  rw [h1, show b * gp.B + (8 * tb + x / 8 % 8) + x / 64 * gp.step - gp.firstRow =
    (b * gp.B + 8 * tb - gp.firstRow) + x / 64 * gp.step + x / 8 % 8 by omega, Nat.add_mul, Nat.add_mul,
    Nat.mul_assoc]
  dsimp only
  omega

/-- The code's index of piece `k` of row `i`, and its words end to end. -/
theorem posOf_piece {base W RS pc ps K i k j : Nat} (hW : W = K * pc) (hk : k < K) (hj : j < pc) :
    posOf base W RS pc ps ((i * K + k) * pc + j) = base + i * RS + k * ps + j := by
  have hp : 0 < pc := by omega
  have hlt : k * pc + j < W := by rw [hW]; exact mul_add_lt hk hj
  have e : (i * K + k) * pc + j = i * W + (k * pc + j) := by rw [hW]; ring
  have h1 := div_mod_of_lt (a := i) hlt
  have h2 := div_mod_of_lt (a := k) hj
  have h3 := div_mod_of_lt (a := i * K + k) hj
  unfold posOf
  rw [h3.2, e, h1.1, h1.2, h2.1]

variable {n : Nat} {row lane : Nat → Nat}

theorem Placing.ix_lt (h : Placing gp n row lane) {x : Nat} (hx : x < n) :
    ixOf gp row lane x < gp.held * gp.numNtts := by
  have h1 := h.lo x hx; have h2 := h.hi x hx
  exact mul_add_lt (by omega) (h.lane_lt x hx)

theorem Placing.ix_inj (h : Placing gp n row lane) {x y : Nat} (hx : x < n) (hy : y < n)
    (he : ixOf gp row lane x = ixOf gp row lane y) : x = y := by
  have e1 := div_mod_of_lt (a := row x - gp.firstRow) (h.lane_lt x hx)
  have e2 := div_mod_of_lt (a := row y - gp.firstRow) (h.lane_lt y hy)
  unfold ixOf at he
  rw [he] at e1
  have h1 := h.lo x hx; have h2 := h.lo y hy
  exact h.inj x hx y hy (by have := e1.1.symm.trans e2.1; omega) (e1.2.symm.trans e2.2)

/-- The address of a group's word is its cell's. -/
theorem winAddr_ix (w : BitVec 64) (x : Nat) :
    winAddr w gp.numNtts gp.firstRow (row x) (lane x) = w + BitVec.ofNat 64 (8 * ixOf gp row lane x) := rfl

end

/-! ## The window after a drain, the buffer after a gather -/

section
variable {gp : Gathered} {n : Nat} {row lane : Nat → Nat} {w a : BitVec 64} {d0 d : DataMem}
  {Stk : BitVec 64 → Prop} {pc N : Nat}

/-- The pieces of the window: piece `q` is at its first word, `pc` words end to end. -/
@[expose] def winPiece (gp : Gathered) (row lane : Nat → Nat) (w : BitVec 64) (pc q : Nat) : BitVec 64 :=
  w + BitVec.ofNat 64 (8 * ixOf gp row lane (q * pc))

/-- The pieces of the buffer, end to end. -/
@[expose] def bufPiece (a : BitVec 64) (pc q : Nat) : BitVec 64 := a + BitVec.ofNat 64 (8 * (q * pc))

/-- **The window's pieces**: `N` of `pc` words, each end to end in the window. -/
@[expose] def Runs (gp : Gathered) (row lane : Nat → Nat) (pc N : Nat) : Prop :=
  ∀ q < N, ∀ j < pc, ixOf gp row lane (q * pc + j) = ixOf gp row lane (q * pc) + j

theorem runs_of_pos {base W RS ps K R : Nat} (hW : W = K * pc)
    (h : ∀ x, posOf base W RS pc ps x = ixOf gp row lane x) : Runs gp row lane pc (R * K) := by
  intro q hq j hj
  have hK : 0 < K := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq
  have e := Nat.div_add_mod' q K
  have hk := Nat.mod_lt q hK
  have h1 := posOf_piece (base := base) (RS := RS) (ps := ps) (i := q / K) hW hk hj
  have h0 := posOf_piece (base := base) (RS := RS) (ps := ps) (i := q / K) hW hk (Nat.lt_of_le_of_lt (Nat.zero_le j) hj)
  rw [e] at h1 h0
  rw [Nat.add_zero, Nat.add_zero] at h0
  rw [← h, ← h, h1, h0]

/-- A piece's address as the code computes it, from the row's start. -/
theorem winPiece_pos {base W RS ps K i k : Nat} (hW : W = K * pc) (hpc : 0 < pc) (hk : k < K)
    (h : ∀ x, posOf base W RS pc ps x = ixOf gp row lane x) :
    winPiece gp row lane w pc (i * K + k) = w + BitVec.ofNat 64 (8 * (base + i * RS + k * ps)) := by
  unfold winPiece
  rw [← h, ← Nat.add_zero ((i * K + k) * pc), posOf_piece hW hk hpc, Nat.add_zero]

theorem piece_lt {q j : Nat} (hq : q < N) (hj : j < pc) : q * pc + j < N * pc := mul_add_lt hq hj

/-- Byte `i` of the window's piece `q`. -/
theorem winPiece_byte (hR : Runs gp row lane pc N) {q i : Nat} (hq : q < N) (hi : i < 8 * pc) :
    winPiece gp row lane w pc q + BitVec.ofNat 64 i =
      w + BitVec.ofNat 64 (8 * ixOf gp row lane (q * pc + i / 8) + i % 8) := by
  unfold winPiece
  rw [NativeRustcX64.Sym.addr_add, hR q hq (i / 8) (by omega)]
  congr 2; omega

section
variable (hpl : Placing gp (N * pc) row lane) (hR : Runs gp row lane pc N)
  (hw : NoWrap w (8 * (gp.held * gp.numNtts)))
include hpl hR hw

/-- A byte of the window is in piece `q` exactly when its word is one of the piece's. -/
theorem winPiece_mem {q c : Nat} (hq : q < N) (hc : c < 8 * (gp.held * gp.numNtts))
    (h : InRange (winPiece gp row lane w pc q) (8 * pc) (w + BitVec.ofNat 64 c)) :
    ∃ j < pc, c / 8 = ixOf gp row lane (q * pc + j) := by
  unfold NoWrap at hw
  have hp : 0 < pc := by
    have := (inRange_base h).2; omega
  have h1 := hpl.ix_lt (piece_lt hq (show pc - 1 < pc by omega))
  rw [hR q hq _ (by omega)] at h1
  unfold winPiece at h
  rw [inRange_ofs (by omega) (by omega)] at h
  exact ⟨c / 8 - ixOf gp row lane (q * pc), by omega, by rw [hR q hq _ (by omega)]; omega⟩

/-- **The drain's pieces are apart**: the buffer off the window, both off `Stk`. -/
theorem pieces_drain
    (hab : ∀ i < 8 * (N * pc), ¬ InRange w (8 * (gp.held * gp.numNtts)) (a + BitVec.ofNat 64 i))
    (hws : ∀ i < 8 * (gp.held * gp.numNtts), ¬ Stk (w + BitVec.ofNat 64 i))
    (has : ∀ i < 8 * (N * pc), ¬ Stk (a + BitVec.ofNat 64 i)) :
    Pieces (winPiece gp row lane w pc) (bufPiece a pc) (8 * pc) N Stk := by
  have hb : ∀ q < N, ∀ i < 8 * pc, 8 * ixOf gp row lane (q * pc + i / 8) + i % 8 < 8 * (gp.held * gp.numNtts) :=
    fun q hq i hi ↦ by have := hpl.ix_lt (piece_lt hq (show i / 8 < pc by omega)); omega
  have hs : ∀ q < N, ∀ i < 8 * pc, 8 * (q * pc) + i < 8 * (N * pc) := fun q hq i hi ↦ by
    have := piece_lt hq (show i / 8 < pc by omega); omega
  refine ⟨fun q hq q' hq' hne i hi hin ↦ ?_, fun q hq q' hq' i hi hin ↦ ?_, fun q hq i hi ↦ ?_, fun q hq i hi ↦ ?_⟩
  · rw [winPiece_byte hR hq hi] at hin
    obtain ⟨j, hj, e⟩ := winPiece_mem hpl hR hw hq' (hb q hq i hi) hin
    have := hpl.ix_inj (piece_lt hq (show i / 8 < pc by omega)) (piece_lt hq' hj) (by omega)
    have e1 := (div_mod_of_lt (a := q) (show i / 8 < pc by omega)).1
    rw [this, (div_mod_of_lt (a := q') hj).1] at e1
    exact hne e1.symm
  · obtain ⟨t, ht, e⟩ : ∃ t < 8 * pc, winPiece gp row lane w pc q' + BitVec.ofNat 64 t =
        bufPiece a pc q + BitVec.ofNat 64 i := ⟨_, (inRange_base hin).2, (inRange_base hin).1⟩
    refine hab _ (hs q hq i hi) ?_
    unfold bufPiece at e
    rw [NativeRustcX64.Sym.addr_add] at e
    rw [← e, winPiece_byte hR hq' ht]
    exact inRange_add' (hb q' hq' _ ht)
  · rw [winPiece_byte hR hq hi]; exact hws _ (hb q hq i hi)
  · unfold bufPiece; rw [NativeRustcX64.Sym.addr_add]; exact has _ (hs q hq i hi)

/-- **The gather's pieces are apart**: the same, copied the other way. -/
theorem pieces_gather (ha : NoWrap a (8 * (N * pc)))
    (hab : ∀ i < 8 * (N * pc), ¬ InRange w (8 * (gp.held * gp.numNtts)) (a + BitVec.ofNat 64 i))
    (hws : ∀ i < 8 * (gp.held * gp.numNtts), ¬ Stk (w + BitVec.ofNat 64 i))
    (has : ∀ i < 8 * (N * pc), ¬ Stk (a + BitVec.ofNat 64 i)) :
    Pieces (bufPiece a pc) (winPiece gp row lane w pc) (8 * pc) N Stk := by
  have hA := pieces_drain hpl hR hw hab hws has
  have hs : ∀ q < N, 8 * (q * pc) + 8 * pc ≤ 8 * (N * pc) := fun q hq ↦ by
    have : (q + 1) * pc ≤ N * pc := Nat.mul_le_mul_right _ hq
    rw [Nat.succ_mul] at this; omega
  unfold NoWrap at ha
  refine ⟨fun q hq q' hq' hne i hi hin ↦ ?_, fun q hq q' hq' i hi hin ↦ ?_, hA.src_stk, hA.dst_stk⟩
  · have h1 := hs q hq; have h2 := hs q' hq'
    unfold bufPiece at hin
    rw [NativeRustcX64.Sym.addr_add, inRange_ofs (by omega) (by omega)] at hin
    have e1 := (div_mod_of_lt (a := q) (show i / 8 < pc by omega)).1
    have e2 := (div_mod_of_lt (a := q') (show q * pc + i / 8 - q' * pc < pc by omega)).1
    rw [show q' * pc + (q * pc + i / 8 - q' * pc) = q * pc + i / 8 by omega] at e2
    exact hne (e1.symm.trans e2)
  · obtain ⟨e, ht⟩ := inRange_base hin
    refine hA.src_dst q' hq' q hq _ ht ?_
    rw [e]; exact inRange_add' hi

/-- **After a drain**: a group's cell holds its word's bytes of the buffer, the window's other cells are kept. -/
theorem drained_bytes (hws : ∀ i < 8 * (gp.held * gp.numNtts), ¬ Stk (w + BitVec.ofNat 64 i))
    (h : Copied d0 (winPiece gp row lane w pc) (bufPiece a pc) (8 * pc) Stk N d) :
    (∀ x < N * pc, ∀ u < 8, d.get? (winAddr w gp.numNtts gp.firstRow (row x) (lane x) + BitVec.ofNat 64 u) =
        d0.get? (off a (8 * x) + BitVec.ofNat 64 u)) ∧
      ∀ p l, gp.firstRow ≤ p → p < gp.firstRow + gp.held → l < gp.numNtts →
        (∀ x < N * pc, ¬ (row x = p ∧ lane x = l)) → ∀ u < 8,
        d.get? (winAddr w gp.numNtts gp.firstRow p l + BitVec.ofNat 64 u) =
          d0.get? (winAddr w gp.numNtts gp.firstRow p l + BitVec.ofNat 64 u) := by
  refine ⟨fun x hx u hu ↦ ?_, fun p l h1 h2 hl hno u hu ↦ ?_⟩
  · have hp : 0 < pc := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hx
    have hq : x / pc < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)
    have hj := Nat.mod_lt x hp
    have ex := Nat.div_add_mod' x pc
    have hd := h.done (x / pc) hq (8 * (x % pc) + u) (by omega)
    rw [winPiece_byte hR hq (by omega), show (8 * (x % pc) + u) / 8 = x % pc by omega,
      show (8 * (x % pc) + u) % 8 = u by omega, ex] at hd
    unfold bufPiece at hd
    rw [NativeRustcX64.Sym.addr_add, show 8 * (x / pc * pc) + (8 * (x % pc) + u) = 8 * x + u by omega] at hd
    unfold off
    rw [winAddr_ix, NativeRustcX64.Sym.addr_add, NativeRustcX64.Sym.addr_add, hd]
  · have hc : (p - gp.firstRow) * gp.numNtts + l < gp.held * gp.numNtts := mul_add_lt (by omega) hl
    unfold winAddr off
    rw [NativeRustcX64.Sym.addr_add]
    refine h.same _ fun hin ↦ hin.elim (fun ⟨q, hq, hin⟩ ↦ ?_) (hws _ (by omega))
    obtain ⟨j, hj, e⟩ := winPiece_mem hpl hR hw hq (by omega) hin
    have hx := piece_lt hq hj
    rw [show (8 * ((p - gp.firstRow) * gp.numNtts + l) + u) / 8 = (p - gp.firstRow) * gp.numNtts + l by omega] at e
    have e1 := div_mod_of_lt (a := p - gp.firstRow) hl
    have e2 := div_mod_of_lt (a := row (q * pc + j) - gp.firstRow) (hpl.lane_lt _ hx)
    unfold ixOf at e
    rw [e] at e1
    have := hpl.lo _ hx
    exact hno _ hx ⟨by have := e1.1.symm.trans e2.1; omega, e2.2.symm.trans e1.2⟩

omit hpl hw in
/-- **After a gather**: the buffer's word holds its cell's bytes of the window. -/
theorem gathered_bytes (h : Copied d0 (bufPiece a pc) (winPiece gp row lane w pc) (8 * pc) Stk N d) :
    ∀ x < N * pc, ∀ u < 8, d.get? (off a (8 * x) + BitVec.ofNat 64 u) =
      d0.get? (winAddr w gp.numNtts gp.firstRow (row x) (lane x) + BitVec.ofNat 64 u) := by
  intro x hx u hu
  have hp : 0 < pc := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hx
  have hq : x / pc < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)
  have hj := Nat.mod_lt x hp
  have ex := Nat.div_add_mod' x pc
  have hd := h.done (x / pc) hq (8 * (x % pc) + u) (by omega)
  rw [winPiece_byte hR hq (by omega), show (8 * (x % pc) + u) / 8 = x % pc by omega,
    show (8 * (x % pc) + u) % 8 = u by omega, ex] at hd
  unfold bufPiece at hd
  rw [NativeRustcX64.Sym.addr_add, show 8 * (x / pc * pc) + (8 * (x % pc) + u) = 8 * x + u by omega] at hd
  unfold off
  rw [winAddr_ix, NativeRustcX64.Sym.addr_add, NativeRustcX64.Sym.addr_add, hd]

end

end

end

end ProverX64V3Clmul.Ntt.Gathered
