module

public import ProverAsm.Commit.X64.Twiddle
public import ProverX64V3Clmul.Ntt.GatheredRun.SweepRows
import ProverAsm.Heavy

/-!
# `run_layers`: the rows between its sweeps

- `stage L`: the sub-block's rows before layer `L`, from the input `F`. `stage_first`, `stage_next`, `stage_last`.
- `oct_next`, `quad_next`, `lone_next`: a block's rows after a sweep of three, two and one layers, as the leaves'
  contracts give them. They are `oct_rows`, `quad_rows` and `lone_rows` of the closure in `GatheredPass::run`, for a
  first layer that is not the sub-block's.
- `Alive L p`: the sweep from layer `L` does the block of row `p`: there is no list of live rows, or the block holds a
  live row. The next sweep's blocks are parts of these (`Alive.mono`).
- `RowsAt ip L b`: in the sweep from layer `L`, with the first `b` blocks done. The other blocks' input is at `ip`: the
  source in the first sweep, if there is one, and the buffer after it. It says nothing of the rows that are not alive.
-/

namespace ProverAsm.Commit.X64.RunLayers.Wide

open NativeRustcX64 LeanVM.Parameters ProverAsm.Model.Ntt
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.GatheredRun (fused_at tw_of half_lt0 half_lt quarter_lt0 quarter_lt lanesOf layersWide
  bytes_of_kAt kAt_of_bytes)

set_option Elab.async false

@[expose] public section

/-- **The sub-block before layer `L`**: the layers from `first` up to `L`, of the input `F`. -/
def stage (D N first outer sub : Nat) (F : Buf) (L : Nat) : Buf :=
  layers (groupTw (AdditiveNtt.standard D).twiddle outer sub) (N - outer) (first - outer) (L - first) F

/-- The rows that `run_layers` reads: the source's, or the buffer's if there is no source. -/
def input (a : RunLayersArgs) : Buf :=
  (a.src.map fun s => lanesOf a.numNtts s.2).getD (lanesOf a.numNtts a.buf)

/-- The sub-block of the call `a` before layer `L`. -/
def stageA (D : Nat) (a : RunLayersArgs) (L : Nat) : Buf := stage D a.N a.first a.outer a.sub (input a) L

/-- The layers of the sweep from layer `L`. -/
def rad (a : RunLayersArgs) (L : Nat) : Nat := radixLayers (a.N - L)

/-- **The sweep from layer `L` does the block of row `p`**: there is no list of live rows, or the block holds one. -/
def Alive (a : RunLayersArgs) (L p : Nat) : Prop := liveBlock (a.live.map (·.2)) (a.N - L) p = true

/-- **In the sweep from layer `L`, with `b` blocks done**: of the rows whose blocks the sweep does, those of the done
blocks are in the buffer, and the input of the others is at `ip`. -/
def RowsAt (D : Nat) (a : RunLayersArgs) (ip : BitVec 64) (L b : Nat) (d : DataMem) : Prop :=
  ∀ p < 2 ^ (a.N - a.outer), ∀ l < a.numNtts, Alive a L p →
    (p / 2 ^ (a.N - L) < b →
      kAt d (a.bufPtr + BitVec.ofNat 64 (8 * (p * a.numNtts + l))) = stageA D a (L + rad a L) p l) ∧
    (¬ p / 2 ^ (a.N - L) < b → kAt d (ip + BitVec.ofNat 64 (8 * (p * a.numNtts + l))) = stageA D a L p l)

end

public section

variable {D N first outer sub L b : Nat} {F f : Buf}

/-! ## The stages -/

theorem stage_first : stage D N first outer sub F first = F := by
  unfold stage
  rw [Nat.sub_self]
  rfl

/-- **A sweep takes a stage to the next one.** -/
theorem stage_next (hN : N ≤ D) (ho : outer ≤ first) (h1 : first ≤ L) (h2 : L < N) :
    stage D N first outer sub F (L + radixLayers (N - L)) =
      sweep (AdditiveNtt.standard D) N outer sub L (stage D N first outer sub F L) := by
  rw [sweep_eq D N outer sub L hN (Nat.le_trans ho h1) h2]
  unfold stage
  rw [show L + radixLayers (N - L) - first = L - first + radixLayers (N - L) by omega, layers_add,
    show first - outer + (L - first) = L - outer by omega]

/-- **The last stage is the contract's result.** -/
theorem stage_last {a : RunLayersArgs} (hN : a.N ≤ D) (ho : a.outer ≤ a.first) : stageA D a a.N = layersWide D a := by
  unfold layersWide runLayersSub
  rw [runLayersLoop_none D a.N a.outer a.sub hN _ _ _ _ ho (Nat.le_refl _)]
  rfl

/-! ## A block of a sweep -/

/-- A block's number in the domain. -/
theorem dom_lt (h1 : outer ≤ L) (hs : sub < 2 ^ outer) (hb : b < 2 ^ (L - outer)) :
    sub * 2 ^ (L - outer) + b < 2 ^ L := by
  have h := mul_add_lt hs hb
  rwa [← Nat.pow_add, Nat.add_sub_cancel' h1] at h

/-- A slab's rows, and a block's slabs. -/
theorem slabs {c : Nat} (h1 : outer ≤ L) (hc : c ≤ N - L) :
    N - outer - (L - outer) - c = N - L - c ∧ 2 ^ (N - L) = 2 ^ c * 2 ^ (N - L - c) := by
  refine ⟨by omega, ?_⟩
  rw [← Nat.pow_add, Nat.add_sub_cancel' hc]

/-- **A block of a sweep of three layers**, as its leaf gives it. -/
theorem oct_next (hD : D ≤ 63) (hN : N ≤ D) (h1 : outer ≤ L) (hs : sub < 2 ^ outer) (hb : b < 2 ^ (L - outer))
    (h3 : radixLayers (N - L) = 3) {k r l : Nat} (hk : k < 8) (hr : r < 2 ^ (N - L - 3)) :
    sweep (AdditiveNtt.standard D) N outer sub L f (b * 2 ^ (N - L) + (k * 2 ^ (N - L - 3) + r)) l =
      (runSchedule radix8Schedule
        #[twiddleOf D L (sub * 2 ^ (L - outer) + b),
          twiddleOf D (L + 1) (2 * (sub * 2 ^ (L - outer) + b)),
          twiddleOf D (L + 1) (2 * (sub * 2 ^ (L - outer) + b) + 1),
          twiddleOf D (L + 2) (4 * (sub * 2 ^ (L - outer) + b)),
          twiddleOf D (L + 2) (4 * (sub * 2 ^ (L - outer) + b) + 1),
          twiddleOf D (L + 2) (4 * (sub * 2 ^ (L - outer) + b) + 2),
          twiddleOf D (L + 2) (4 * (sub * 2 ^ (L - outer) + b) + 3)]
        ((List.range 8).map fun i => f (b * 2 ^ (N - L) + (i * 2 ^ (N - L - 3) + r)) l)).getD k 0 := by
  have hle : 3 ≤ N - L := by
    have h := radixLayers_le (N - L)
    rwa [h3] at h
  have hgb := dom_lt h1 hs hb
  obtain ⟨e1, e2⟩ := slabs h1 hle
  unfold sweep
  simp only [h3, ↓reduceIte]
  generalize sub * 2 ^ (L - outer) = B at hgb ⊢
  rw [e2, ← e1, fused_at (a := 3) _ _ _ hk (by rw [e1]; exact hr)]
  rw [radix8_eq D L (B + b) (by omega), tw_of hD (by omega) hgb,
    tw_of hD (by omega) (half_lt0 hgb),
    tw_of hD (by omega) (half_lt (c := 1) hgb (by decide)),
    tw_of hD (by omega) (quarter_lt0 hgb),
    tw_of hD (by omega) (quarter_lt (c := 1) hgb (by decide)),
    tw_of hD (by omega) (quarter_lt (c := 2) hgb (by decide)),
    tw_of hD (by omega) (quarter_lt (c := 3) hgb (by decide))]
  rfl

/-- **A block of a sweep of two layers**, as its leaf gives it. -/
theorem quad_next (hD : D ≤ 63) (hN : N ≤ D) (h1 : outer ≤ L) (hs : sub < 2 ^ outer) (hb : b < 2 ^ (L - outer))
    (h3 : radixLayers (N - L) = 2) {k r l : Nat} (hk : k < 4) (hr : r < 2 ^ (N - L - 2)) :
    sweep (AdditiveNtt.standard D) N outer sub L f (b * 2 ^ (N - L) + (k * 2 ^ (N - L - 2) + r)) l =
      (runSchedule radix4Schedule
        #[twiddleOf D L (sub * 2 ^ (L - outer) + b),
          twiddleOf D (L + 1) (2 * (sub * 2 ^ (L - outer) + b)),
          twiddleOf D (L + 1) (2 * (sub * 2 ^ (L - outer) + b) + 1)]
        ((List.range 4).map fun i => f (b * 2 ^ (N - L) + (i * 2 ^ (N - L - 2) + r)) l)).getD k 0 := by
  have hle : 2 ≤ N - L := by
    have h := radixLayers_le (N - L)
    rwa [h3] at h
  have hgb := dom_lt h1 hs hb
  obtain ⟨e1, e2⟩ := slabs h1 hle
  unfold sweep
  simp only [h3, show ¬ (2 = 3) by decide, ↓reduceIte]
  generalize sub * 2 ^ (L - outer) = B at hgb ⊢
  rw [e2, ← e1, fused_at (a := 2) _ _ _ hk (by rw [e1]; exact hr)]
  rw [tw_of hD (by omega) hgb, tw_of hD (by omega) (half_lt0 hgb),
    tw_of hD (by omega) (half_lt (c := 1) hgb (by decide))]
  rfl

/-- **A block of a sweep of one layer**, as its leaf gives it. -/
theorem lone_next (hD : D ≤ 63) (hN : N ≤ D) (h1 : outer ≤ L) (hs : sub < 2 ^ outer) (hb : b < 2 ^ (L - outer))
    (h3 : radixLayers (N - L) = 1) {r l : Nat} (hr : r < 2 ^ (N - L - 1)) :
    sweep (AdditiveNtt.standard D) N outer sub L f (b * 2 ^ (N - L) + r) l =
        (bfly (twiddleOf D L (sub * 2 ^ (L - outer) + b)) (f (b * 2 ^ (N - L) + r) l)
          (f (b * 2 ^ (N - L) + (2 ^ (N - L - 1) + r)) l)).1 ∧
      sweep (AdditiveNtt.standard D) N outer sub L f (b * 2 ^ (N - L) + (2 ^ (N - L - 1) + r)) l =
        (bfly (twiddleOf D L (sub * 2 ^ (L - outer) + b)) (f (b * 2 ^ (N - L) + r) l)
          (f (b * 2 ^ (N - L) + (2 ^ (N - L - 1) + r)) l)).2 := by
  have hle : 1 ≤ N - L := by
    have h := radixLayers_le (N - L)
    rwa [h3] at h
  have hgb := dom_lt h1 hs hb
  obtain ⟨e1, e2⟩ := slabs h1 hle
  rw [Nat.pow_one] at e2
  have hsw : ∀ p, sweep (AdditiveNtt.standard D) N outer sub L f p l =
      layerPass (fun b => (AdditiveNtt.standard D).twiddle L (sub * 2 ^ (L - outer) + b)) (N - outer) (L - outer)
        f p l := fun p => by
    unfold sweep
    simp only [h3, show ¬ (1 = 3) by decide, show ¬ (1 = 2) by decide, ↓reduceIte]
  rw [hsw, hsw]
  unfold layerPass
  rw [e1]
  generalize hH : 2 ^ (N - L - 1) = H at e2 hr ⊢
  rw [e2]
  obtain ⟨d1, d2⟩ := div_mod_of_lt (a := b) (show r < 2 * H by omega)
  obtain ⟨d3, d4⟩ := div_mod_of_lt (a := b) (show H + r < 2 * H by omega)
  simp only [d1, d2, d3, d4, hr, show ¬ H + r < H by omega, ↓reduceIte, Nat.mod_eq_of_lt hr, Nat.add_mod_left,
    tw_of hD (show L < D by omega) hgb]
  have e : b * (2 * H) + r + H = b * (2 * H) + (H + r) := by omega
  rw [e]
  exact ⟨rfl, rfl⟩

/-! ## The blocks that a sweep does -/

section
variable {a : RunLayersArgs}

/-- With no list, a sweep does each block. -/
theorem alive_none (h : a.live = none) (L p : Nat) : Alive a L p := by
  unfold Alive
  rw [h]
  rfl

/-- **With a list `rs`**: a row of `rs` is in the block. -/
theorem alive_some {x : BitVec 64} {rs : List Nat} (h : a.live = some (x, rs)) {L p : Nat} :
    Alive a L p ↔ ∃ q ∈ rs, q / 2 ^ (a.N - L) = p / 2 ^ (a.N - L) := by
  unfold Alive
  rw [h]
  show (rs.any fun q => q / 2 ^ (a.N - L) == p / 2 ^ (a.N - L)) = true ↔ _
  simp only [List.any_eq_true, beq_iff_eq]

/-- The rows of one block. -/
theorem Alive.congr {L p p' : Nat} (h : Alive a L p) (e : p / 2 ^ (a.N - L) = p' / 2 ^ (a.N - L)) : Alive a L p' := by
  cases hl : a.live with
  | none => exact alive_none hl L p'
  | some s =>
    obtain ⟨q, hq, hq'⟩ := (alive_some (x := s.1) (rs := s.2) hl).mp h
    exact (alive_some (x := s.1) (rs := s.2) hl).mpr ⟨q, hq, hq'.trans e⟩

/-- **A block of a later sweep is a part of a block of this one.** -/
theorem Alive.mono {L L' p : Nat} (h : Alive a L' p) (hL : L ≤ L') : Alive a L p := by
  cases hl : a.live with
  | none => exact alive_none hl L p
  | some s =>
    obtain ⟨q, hq, hq'⟩ := (alive_some (x := s.1) (rs := s.2) hl).mp h
    refine (alive_some (x := s.1) (rs := s.2) hl).mpr ⟨q, hq, ?_⟩
    have e : 2 ^ (a.N - L) = 2 ^ (a.N - L') * 2 ^ (a.N - L - (a.N - L')) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hq']

end

/-! ## Rows in memory -/

/-- A word that no byte changes. -/
theorem kAt_congr {d d' : DataMem} {x : BitVec 64}
    (h : ∀ i < 8, d'.get? (x + BitVec.ofNat 64 i) = d.get? (x + BitVec.ofNat 64 i)) : kAt d' x = kAt d x :=
  congrArg (fun n => K.ofLane (UInt64.ofNat n)) (wordOf_congr h)

/-- A byte of `M` bytes at `p` that is off a part of them. -/
theorem off_part {p : BitVec 64} {M u n x : Nat} (hw : p.toNat + M ≤ 2 ^ 64) (h : u + n ≤ M) (hx : x < M)
    (ho : x < u ∨ u + n ≤ x) : ¬ InRange (p + BitVec.ofNat 64 u) n (p + BitVec.ofNat 64 x) := fun hq => by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.not_lt_zero _ hq
  · have e1 : (p + BitVec.ofNat 64 u).toNat = p.toNat + u := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
    have e2 : (p + BitVec.ofNat 64 x).toNat = p.toNat + x := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
    have h' := (NativeRustcX64.Sym.inRange_iff (by omega)).1 hq
    omega

/-- A part of the bytes at `p`. -/
theorem in_part {p q : BitVec 64} {M u n : Nat} (h : u + n ≤ M)
    (hq : InRange (p + BitVec.ofNat 64 u) n q) : InRange p M q := by
  have hlt : (q - (p + BitVec.ofNat 64 u)).toNat < n := hq
  rw [← BarFix.at_off (p + BitVec.ofNat 64 u) q, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_ofLt (by omega)

/-- Row `p` is in the sub-block of `R` rows: its word `l` is one of the `R n` words. -/
theorem word_lt {R n p l : Nat} (hp : p < R) (hl : l < n) : p * n + l < R * n := mul_add_lt hp hl

/-- A row that is not of block `b`: its words are off the block's. -/
theorem word_off {M n p l b : Nat} (hM : 0 < M) (hl : l < n) (h : p / M ≠ b) :
    p * n + l < b * (M * n) ∨ b * (M * n) + M * n ≤ p * n + l := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · refine .inl ?_
    have h1 : p < b * M := (Nat.div_lt_iff_lt_mul hM).mp h
    have h2 := mul_add_lt h1 hl
    rwa [Nat.mul_assoc] at h2
  · refine .inr ?_
    have h1 : (b + 1) * M ≤ p := (Nat.le_div_iff_mul_le hM).mp h
    have h2 := Nat.mul_le_mul_right n h1
    rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul] at h2
    exact Nat.le_trans h2 (Nat.le_add_right _ _)

section
variable {a : RunLayersArgs} {ip : BitVec 64} {d d' : DataMem}

/-- The sub-block's rows are `2 ^ (L - outer)` blocks. -/
theorem rows_split (h1 : a.outer ≤ L) (h2 : L ≤ a.N) :
    2 ^ (a.N - a.outer) = 2 ^ (L - a.outer) * 2 ^ (a.N - L) := by
  rw [← Nat.pow_add]
  congr 1
  omega

/-- **One block more is done.** The block's bytes in the buffer change, and no byte of the other rows. -/
theorem RowsAt.step (h : RowsAt D a ip L b d) (hL1 : a.outer ≤ L) (hL2 : L ≤ a.N) (hb : b < 2 ^ (L - a.outer))
    (hw : a.bufPtr.toNat + 8 * (2 ^ (a.N - a.outer) * a.numNtts) ≤ 2 ^ 64)
    (hsame : ∀ q, InRange a.bufPtr (8 * (2 ^ (a.N - a.outer) * a.numNtts)) q →
      ¬ InRange (a.bufPtr + BitVec.ofNat 64 (8 * (b * (2 ^ (a.N - L) * a.numNtts))))
        (8 * (2 ^ (a.N - L) * a.numNtts)) q → d'.get? q = d.get? q)
    (hip : ip = a.bufPtr ∨ ∀ q, InRange ip (8 * (2 ^ (a.N - a.outer) * a.numNtts)) q → d'.get? q = d.get? q)
    (hin : ∀ s < 2 ^ (a.N - L), ∀ l < a.numNtts,
      kAt d' (a.bufPtr + BitVec.ofNat 64 (8 * ((b * 2 ^ (a.N - L) + s) * a.numNtts + l))) =
        stageA D a (L + rad a L) (b * 2 ^ (a.N - L) + s) l) :
    RowsAt D a ip L (b + 1) d' := fun p hp l hl ha => by
  have hM : 0 < 2 ^ (a.N - L) := Nat.two_pow_pos _
  have hlt := word_lt hp hl
  have hsp := rows_split hL1 hL2
  -- the block is in the buffer
  have hbk : b * (2 ^ (a.N - L) * a.numNtts) + 2 ^ (a.N - L) * a.numNtts ≤ 2 ^ (a.N - a.outer) * a.numNtts := by
    have h1 := Nat.mul_le_mul_right (2 ^ (a.N - L) * a.numNtts) (show b + 1 ≤ 2 ^ (L - a.outer) from hb)
    rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc (2 ^ (L - a.outer)), ← hsp] at h1
    exact h1
  -- a word of another block, in the buffer
  have hbuf : p / 2 ^ (a.N - L) ≠ b → kAt d' (a.bufPtr + BitVec.ofNat 64 (8 * (p * a.numNtts + l))) =
      kAt d (a.bufPtr + BitVec.ofNat 64 (8 * (p * a.numNtts + l))) := fun hne => kAt_congr fun i hi => by
    have ho := word_off (n := a.numNtts) hM hl hne
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hsame _ (inRange_ofLt (by omega)) (off_part hw (by omega) (by omega) (by omega))
  refine ⟨fun hlt' => ?_, fun hge => ?_⟩
  · by_cases he : p / 2 ^ (a.N - L) = b
    · have e : b * 2 ^ (a.N - L) + p % 2 ^ (a.N - L) = p := by
        rw [← he]
        exact Nat.div_add_mod' p _
      have hv := hin (p % 2 ^ (a.N - L)) (Nat.mod_lt _ hM) l hl
      rwa [e] at hv
    · exact (hbuf he).trans ((h p hp l hl ha).1 (by omega))
  · refine Eq.trans ?_ ((h p hp l hl ha).2 (by omega))
    rcases hip with rfl | hip
    · exact hbuf (by omega)
    · refine kAt_congr fun i hi => ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hip _ (inRange_ofLt (by omega))

/-- **After the last block** the rows are in the buffer, at the next sweep's stage. -/
theorem RowsAt.done (h : RowsAt D a ip L (2 ^ (L - a.outer)) d) (hL1 : a.outer ≤ L) (hL2 : L ≤ a.N) :
    RowsAt D a a.bufPtr (L + rad a L) 0 d := fun p hp l hl ha =>
  ⟨fun h' => absurd h' (Nat.not_lt_zero _), fun _ => (h p hp l hl (ha.mono (Nat.le_add_right _ _))).1
    ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [← rows_split hL1 hL2]; exact hp))⟩

/-- **The sweep skips the blocks from `b` to `b'`**: it does none of them. -/
theorem RowsAt.skip {b' : Nat} (h : RowsAt D a ip L b d) (hb : b ≤ b')
    (hs : ∀ p, Alive a L p → p / 2 ^ (a.N - L) < b' → p / 2 ^ (a.N - L) < b) : RowsAt D a ip L b' d :=
  fun p hp l hl ha => ⟨fun h1 => (h p hp l hl ha).1 (hs p ha h1), fun h1 => (h p hp l hl ha).2 (by omega)⟩

/-- The rows where no byte of the buffer or of the input changes. -/
theorem RowsAt.agree (h : RowsAt D a ip L b d)
    (hs : ∀ q, InRange a.bufPtr (8 * (2 ^ (a.N - a.outer) * a.numNtts)) q ∨
      InRange ip (8 * (2 ^ (a.N - a.outer) * a.numNtts)) q → d'.get? q = d.get? q) : RowsAt D a ip L b d' :=
  fun p hp l hl ha => by
  have hlt := word_lt hp hl
  refine ⟨fun hc => (kAt_congr fun i hi => ?_).trans ((h p hp l hl ha).1 hc),
    fun hc => (kAt_congr fun i hi => ?_).trans ((h p hp l hl ha).2 hc)⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs _ (.inl (inRange_ofLt (by omega)))
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs _ (.inr (inRange_ofLt (by omega)))

/-- **A word of a block's input.** -/
theorem RowsAt.input (h : RowsAt D a ip L b d) (hL1 : a.outer ≤ L) (hL2 : L ≤ a.N) (hb : b < 2 ^ (L - a.outer))
    (ha : Alive a L (b * 2 ^ (a.N - L))) {s l : Nat} (hs : s < 2 ^ (a.N - L)) (hl : l < a.numNtts) :
    kAt d (ip + BitVec.ofNat 64 (8 * ((b * 2 ^ (a.N - L) + s) * a.numNtts + l))) =
      stageA D a L (b * 2 ^ (a.N - L) + s) l :=
  (h _ (by rw [rows_split hL1 hL2]; exact mul_add_lt hb hs) l hl
    (ha.congr (by rw [(div_mod_of_lt hs).1, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]))).2
    (by rw [(div_mod_of_lt hs).1]; exact Nat.lt_irrefl b)

/-- The words of a list in memory are its rows. -/
theorem lanes_at {xs : List K} {x : BitVec 64} (h : KsAt d x xs) {R p l : Nat} (hx : xs.length = R * a.numNtts)
    (hp : p < R) (hl : l < a.numNtts) :
    kAt d (x + BitVec.ofNat 64 (8 * (p * a.numNtts + l))) = lanesOf a.numNtts xs p l := by
  have hlt : p * a.numNtts + l < xs.length := by
    rw [hx]
    exact word_lt hp hl
  refine (kAt_of_bytes (v := xs.getD (p * a.numNtts + l) 0) (ProverAsm.Commit.X64.Twiddle.KsAt.word h hlt)).trans ?_
  unfold lanesOf
  exact (ite_eq_left hl).symm

end

#guard_axioms stage_last
#guard_axioms oct_next
#guard_axioms quad_next
#guard_axioms lone_next
#guard_axioms Alive.mono
#guard_axioms RowsAt.step
#guard_axioms RowsAt.skip
#guard_axioms lanes_at

end

end ProverAsm.Commit.X64.RunLayers.Wide
