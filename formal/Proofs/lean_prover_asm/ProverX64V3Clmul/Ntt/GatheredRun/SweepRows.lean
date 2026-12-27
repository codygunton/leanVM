module

public import ProverX64V3Clmul.Ntt.GatheredRun.LayersWide
public import ProverAsm.Commit.X64.RunLayers.Oct.Contract
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: the rows between the sweeps of the window's first block

The closure runs the layers of the window's first block itself, a sweep of one, two or three layers at a time
(`radixLayers`), each sweep one block at a time.

- `GJob.stageG L`: the group before layer `L`. It is `GJob.msgG` at the first layer and `GJob.blockG` after the last.
- `GJob.sweepG L b`: the group in the sweep from layer `L`, with its first `b` blocks done.
- `oct_rows`, `quad_rows`, `lone_rows`: a block's rows from the leaf's contract are those of `GJob.stageG` after the
  sweep.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 LeanVM.Parameters ProverAsm.Model.Ntt
open ProverAsm.Runtime hiding Buf
open ProverAsm.Commit.X64.RunLayers (kAt OctArgs QuadArgs LoneArgs)
open ProverAsm.Statement.Commit

set_option Elab.async false

@[expose] public section

/-- The message's rows of a group, 0 past its 64 words. -/
def GJob.srcG (y : GJob) (x t : Nat) : Buf := fun i j => if j < 64 then y.msgG x t i j else 0

/-- **The group before layer `L`** of the window's first block. -/
def GJob.stageG (y : GJob) (x t L : Nat) : Buf :=
  layers (groupTw (AdditiveNtt.standard y.gp.D).twiddle y.gp.layer y.gp.firstBlock) y.gp.g 0 (L - y.gp.layer)
    (y.srcG x t)

/-- The layers that are left before layer `L`. -/
def GJob.left (y : GJob) (L : Nat) : Nat := y.gp.layer + y.gp.g - L

/-- The layers of the sweep from layer `L`. -/
def GJob.radix (y : GJob) (L : Nat) : Nat := radixLayers (y.left L)

/-- **The group in the sweep from layer `L`**, with its first `b` blocks done. -/
def GJob.sweepG (y : GJob) (x t L b : Nat) : Buf := fun p l =>
  if p / 2 ^ y.left L < b then y.stageG x t (L + y.radix L) p l else y.stageG x t L p l

end

public section

variable {y : GJob} {x t L b : Nat}

/-! ## The first and the last layer -/

theorem stageG_first {i j : Nat} (hj : j < 64) : y.stageG x t y.gp.layer i j = y.msgG x t i j := by
  unfold GJob.stageG
  rw [Nat.sub_self]
  exact ite_eq_left hj

theorem stageG_last (hok : y.gp.Ok) (hx : BlockIx y y.gp.firstBlock x t) {i j : Nat} (hi : i < 2 ^ y.gp.g)
    (hj : j < 64) : y.stageG x t (y.gp.layer + y.gp.g) i j = y.blockG y.gp.firstBlock x t i j := by
  rw [← blockG_eq hok hx (buf := fun _ _ => 0) (src := y.srcG x t) (fun i _ j hj => ite_eq_left hj)
    (fun i j hj => ite_eq_right (Nat.not_lt.mpr hj)) hi hj]
  unfold runLayersSub
  rw [runLayersLoop_none y.gp.D (y.gp.layer + y.gp.g) y.gp.layer y.gp.firstBlock hok.layer_g _ _ _ _ (Nat.le_refl _)
    (Nat.le_refl _)]
  unfold GJob.stageG
  rw [Nat.add_sub_cancel_left, Nat.sub_self]
  rfl

/-! ## A sweep -/

/-- The sweep's layers. -/
theorem radix_le (hL : L < y.gp.layer + y.gp.g) : 0 < y.radix L ∧ y.radix L ≤ y.left L ∧ y.radix L ≤ 3 :=
  ⟨radixLayers_pos _ (by unfold GJob.left; omega), radixLayers_le _, radixLayers_le_three _⟩

/-- **The group after a sweep.** -/
theorem stageG_sweep (hok : y.gp.Ok) (h1 : y.gp.layer ≤ L) (h2 : L < y.gp.layer + y.gp.g) :
    y.stageG x t (L + y.radix L) =
      sweep (AdditiveNtt.standard y.gp.D) (y.gp.layer + y.gp.g) y.gp.layer y.gp.firstBlock L (y.stageG x t L) := by
  rw [sweep_eq y.gp.D (y.gp.layer + y.gp.g) y.gp.layer y.gp.firstBlock L hok.layer_g h1 h2]
  unfold GJob.stageG
  have e : L + y.radix L - y.gp.layer = L - y.gp.layer + y.radix L := by omega
  rw [e, layers_add, Nat.zero_add, Nat.add_sub_cancel_left]
  rfl

theorem sweepG_zero : y.sweepG x t L 0 = y.stageG x t L :=
  funext fun _ => funext fun _ => ite_eq_right (Nat.not_lt_zero _)

/-- The blocks of a sweep hold the group's rows. -/
theorem rows_split (h1 : y.gp.layer ≤ L) (h2 : L ≤ y.gp.layer + y.gp.g) :
    2 ^ y.gp.g = 2 ^ (L - y.gp.layer) * 2 ^ y.left L := by
  rw [← Nat.pow_add]
  unfold GJob.left
  congr 1
  omega

theorem sweepG_all (h1 : y.gp.layer ≤ L) (h2 : L ≤ y.gp.layer + y.gp.g) {p l : Nat} (hp : p < 2 ^ y.gp.g) :
    y.sweepG x t L (2 ^ (L - y.gp.layer)) p l = y.stageG x t (L + y.radix L) p l :=
  ite_eq_left ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [← rows_split h1 h2]; exact hp))

/-- **One block more.** -/
theorem sweepG_step {p l : Nat} : y.sweepG x t L (b + 1) p l =
    if p / 2 ^ y.left L = b then y.stageG x t (L + y.radix L) p l else y.sweepG x t L b p l := by
  unfold GJob.sweepG
  rcases Nat.lt_trichotomy (p / 2 ^ y.left L) b with h | h | h
  · rw [ite_eq_left (Nat.lt_succ_of_lt h), ite_eq_right (Nat.ne_of_lt h), ite_eq_left h]
  · rw [ite_eq_left (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-! ## The twiddles -/

/-- The model's twiddle is the specification's. -/
theorem tw_of {D l k : Nat} (hD : D ≤ 63) (hl : l < D) (hk : k < 2 ^ l) :
    (AdditiveNtt.standard D).twiddle l k = twiddleOf D l k := by
  rw [twiddle_eq D l k hD hl hk]
  unfold twiddleOf
  rw [show D - l - 1 + 1 = D - l by omega]

/-- A block of the next layer. -/
theorem half_lt0 {l k : Nat} (hk : k < 2 ^ l) : 2 * k < 2 ^ (l + 1) := by
  rw [Nat.pow_succ]
  omega

theorem half_lt {l k c : Nat} (hk : k < 2 ^ l) (hc : c < 2) : 2 * k + c < 2 ^ (l + 1) := by
  rw [Nat.pow_succ]
  omega

/-- A block two layers down. -/
theorem quarter_lt0 {l k : Nat} (hk : k < 2 ^ l) : 4 * k < 2 ^ (l + 2) := by
  rw [Nat.pow_add]
  omega

theorem quarter_lt {l k c : Nat} (hk : k < 2 ^ l) (hc : c < 4) : 4 * k + c < 2 ^ (l + 2) := by
  rw [Nat.pow_add]
  omega

/-! ## A row of a fused sweep -/

/-- **Row `k e + r` of block `b` in a fused sweep.** -/
theorem fused_at {a g c b k r l : Nat} (sched : List (Nat × Nat × Nat)) (tw : Nat → Array K) (f : Buf)
    (hk : k < 2 ^ a) (hr : r < 2 ^ (g - c - a)) :
    fusedPass a sched tw g c f (b * (2 ^ a * 2 ^ (g - c - a)) + (k * 2 ^ (g - c - a) + r)) l =
      (runSchedule sched (tw b) ((List.range (2 ^ a)).map fun i =>
        f (b * (2 ^ a * 2 ^ (g - c - a)) + (i * 2 ^ (g - c - a) + r)) l)).getD k 0 := by
  have hlt : k * 2 ^ (g - c - a) + r < 2 ^ a * 2 ^ (g - c - a) := mul_add_lt hk hr
  obtain ⟨d1, d2⟩ := div_mod_of_lt (a := b) hlt
  obtain ⟨d3, d4⟩ := div_mod_of_lt (a := k) hr
  unfold fusedPass
  simp only [d1, d2, d3, d4, pos, Nat.add_assoc]

/-- The three numbers of a sweep: its blocks, a block's slabs, a slab's rows. -/
theorem slabs {a : Nat} (h1 : y.gp.layer ≤ L) (ha : a ≤ y.left L) :
    y.gp.layer + y.gp.g - y.gp.layer - (L - y.gp.layer) - a = y.left L - a ∧
      2 ^ y.left L = 2 ^ a * 2 ^ (y.left L - a) := by
  refine ⟨by unfold GJob.left; omega, ?_⟩
  rw [← Nat.pow_add, Nat.add_sub_cancel' ha]

section
variable (hok : y.gp.Ok) (h63 : y.gp.D ≤ 63) (h1 : y.gp.layer ≤ L) (h2 : L < y.gp.layer + y.gp.g)
  (hs : y.gp.firstBlock < 2 ^ y.gp.layer) (hb : b < 2 ^ (L - y.gp.layer))
include hok h63 h1 h2 hs hb

omit hok h63 h2 in
/-- The block's number in the domain. -/
theorem dom_lt : y.gp.firstBlock * 2 ^ (L - y.gp.layer) + b < 2 ^ L := by
  have h := mul_add_lt hs hb
  rwa [← Nat.pow_add, Nat.add_sub_cancel' h1] at h

/-- **A block of a sweep of three layers**, from the leaf's result. -/
theorem oct_rows (h3 : y.radix L = 3) {k r l : Nat} (hk : k < 8) (hr : r < 2 ^ (y.left L - 3)) :
    y.stageG x t (L + y.radix L) (b * 2 ^ y.left L + (k * 2 ^ (y.left L - 3) + r)) l =
      (runSchedule radix8Schedule
        #[twiddleOf y.gp.D L (y.gp.firstBlock * 2 ^ (L - y.gp.layer) + b),
          twiddleOf y.gp.D (L + 1) (2 * (y.gp.firstBlock * 2 ^ (L - y.gp.layer) + b)),
          twiddleOf y.gp.D (L + 1) (2 * (y.gp.firstBlock * 2 ^ (L - y.gp.layer) + b) + 1),
          twiddleOf y.gp.D (L + 2) (4 * (y.gp.firstBlock * 2 ^ (L - y.gp.layer) + b)),
          twiddleOf y.gp.D (L + 2) (4 * (y.gp.firstBlock * 2 ^ (L - y.gp.layer) + b) + 1),
          twiddleOf y.gp.D (L + 2) (4 * (y.gp.firstBlock * 2 ^ (L - y.gp.layer) + b) + 2),
          twiddleOf y.gp.D (L + 2) (4 * (y.gp.firstBlock * 2 ^ (L - y.gp.layer) + b) + 3)]
        ((List.range 8).map fun i =>
          y.stageG x t L (b * 2 ^ y.left L + (i * 2 ^ (y.left L - 3) + r)) l)).getD k 0 := by
  have hle := (radix_le h2).2.1
  rw [h3] at hle
  have hD := hok.layer_g
  have hl : y.left L = y.gp.layer + y.gp.g - L := rfl
  have hgb := dom_lt h1 hs hb
  obtain ⟨e1, e2⟩ := slabs h1 hle
  rw [stageG_sweep hok h1 h2]
  unfold sweep
  have hrad : radixLayers (y.gp.layer + y.gp.g - L) = 3 := h3
  simp only [hrad, ↓reduceIte]
  generalize y.gp.firstBlock * 2 ^ (L - y.gp.layer) = B at hgb ⊢
  rw [e2, ← e1, fused_at (a := 3) _ _ _ hk (by rw [e1]; exact hr)]
  rw [radix8_eq y.gp.D L (B + b) (by omega), tw_of h63 (by omega) hgb,
    tw_of h63 (by omega) (half_lt0 hgb),
    tw_of h63 (by omega) (half_lt (c := 1) hgb (by decide)),
    tw_of h63 (by omega) (quarter_lt0 hgb),
    tw_of h63 (by omega) (quarter_lt (c := 1) hgb (by decide)),
    tw_of h63 (by omega) (quarter_lt (c := 2) hgb (by decide)),
    tw_of h63 (by omega) (quarter_lt (c := 3) hgb (by decide))]
  rfl

/-- **A block of a sweep of two layers**, from the leaf's result. -/
theorem quad_rows (h3 : y.radix L = 2) {k r l : Nat} (hk : k < 4) (hr : r < 2 ^ (y.left L - 2)) :
    y.stageG x t (L + y.radix L) (b * 2 ^ y.left L + (k * 2 ^ (y.left L - 2) + r)) l =
      (runSchedule radix4Schedule
        #[twiddleOf y.gp.D L (y.gp.firstBlock * 2 ^ (L - y.gp.layer) + b),
          twiddleOf y.gp.D (L + 1) (2 * (y.gp.firstBlock * 2 ^ (L - y.gp.layer) + b)),
          twiddleOf y.gp.D (L + 1) (2 * (y.gp.firstBlock * 2 ^ (L - y.gp.layer) + b) + 1)]
        ((List.range 4).map fun i =>
          y.stageG x t L (b * 2 ^ y.left L + (i * 2 ^ (y.left L - 2) + r)) l)).getD k 0 := by
  have hle := (radix_le h2).2.1
  rw [h3] at hle
  have hD := hok.layer_g
  have hl : y.left L = y.gp.layer + y.gp.g - L := rfl
  have hgb := dom_lt h1 hs hb
  obtain ⟨e1, e2⟩ := slabs h1 hle
  rw [stageG_sweep hok h1 h2]
  unfold sweep
  have hrad : radixLayers (y.gp.layer + y.gp.g - L) = 2 := h3
  simp only [hrad, show ¬ (2 = 3) by decide, ↓reduceIte]
  generalize y.gp.firstBlock * 2 ^ (L - y.gp.layer) = B at hgb ⊢
  rw [e2, ← e1, fused_at (a := 2) _ _ _ hk (by rw [e1]; exact hr)]
  rw [tw_of h63 (by omega) hgb, tw_of h63 (by omega) (half_lt0 hgb),
    tw_of h63 (by omega) (half_lt (c := 1) hgb (by decide))]
  rfl

/-- **A block of a sweep of one layer**, from the leaf's result. -/
theorem lone_rows (h3 : y.radix L = 1) {r l : Nat} (hr : r < 2 ^ (y.left L - 1)) :
    y.stageG x t (L + y.radix L) (b * 2 ^ y.left L + r) l =
        (bfly (twiddleOf y.gp.D L (y.gp.firstBlock * 2 ^ (L - y.gp.layer) + b))
          (y.stageG x t L (b * 2 ^ y.left L + r) l)
          (y.stageG x t L (b * 2 ^ y.left L + (2 ^ (y.left L - 1) + r)) l)).1 ∧
      y.stageG x t (L + y.radix L) (b * 2 ^ y.left L + (2 ^ (y.left L - 1) + r)) l =
        (bfly (twiddleOf y.gp.D L (y.gp.firstBlock * 2 ^ (L - y.gp.layer) + b))
          (y.stageG x t L (b * 2 ^ y.left L + r) l)
          (y.stageG x t L (b * 2 ^ y.left L + (2 ^ (y.left L - 1) + r)) l)).2 := by
  have hle := (radix_le h2).2.1
  rw [h3] at hle
  have hD := hok.layer_g
  have hl : y.left L = y.gp.layer + y.gp.g - L := rfl
  have hgb := dom_lt h1 hs hb
  obtain ⟨e1, e2⟩ := slabs h1 hle
  rw [Nat.pow_one] at e2
  have hrad : radixLayers (y.gp.layer + y.gp.g - L) = 1 := h3
  have hsw : ∀ p, y.stageG x t (L + y.radix L) p l =
      layerPass (fun b => (AdditiveNtt.standard y.gp.D).twiddle L (y.gp.firstBlock * 2 ^ (L - y.gp.layer) + b))
        (y.gp.layer + y.gp.g - y.gp.layer) (L - y.gp.layer) (y.stageG x t L) p l := fun p => by
    rw [stageG_sweep hok h1 h2]
    unfold sweep
    simp only [hrad, show ¬ (1 = 3) by decide, show ¬ (1 = 2) by decide, ↓reduceIte]
  rw [hsw, hsw]
  unfold layerPass
  rw [e1]
  generalize hH : 2 ^ (y.left L - 1) = H at e2 hr ⊢
  rw [e2]
  obtain ⟨d1, d2⟩ := div_mod_of_lt (a := b) (show r < 2 * H by omega)
  obtain ⟨d3, d4⟩ := div_mod_of_lt (a := b) (show H + r < 2 * H by omega)
  simp only [d1, d2, d3, d4, hr, show ¬ H + r < H by omega, ↓reduceIte, Nat.mod_eq_of_lt hr, Nat.add_mod_left,
    tw_of h63 (show L < y.gp.D by omega) hgb]
  have e : b * (2 * H) + r + H = b * (2 * H) + (H + r) := by omega
  rw [e]
  exact ⟨rfl, rfl⟩

end

/-! ## Words in memory -/

/-- The word that the leaves read is the bytes' word. -/
theorem kAt_of_bytes {d : DataMem} {a : BitVec 64} {v : K} (h : BytesAt d a v.toBytes) : kAt d a = v := by
  have hw : WordAt d a 8 v.lane.toNat := ProverAsm.Bus.X64.wordAt_of_usizeAt ⟨UInt64.toNat_lt _, by
    show BytesAt d a (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofNat v.lane.toNat))
    rw [UInt64.ofNat_toNat]
    exact h⟩
  unfold kAt
  rw [hw.2, UInt64.ofNat_toNat]

/-- The bytes of a word that is data memory. -/
theorem bytes_of_kAt {d : DataMem} {a : BitVec 64} {v : K} (hm : Mapped d a 8) (h : kAt d a = v) :
    BytesAt d a v.toBytes := fun i hi => by
  have hi8 : i < 8 := by rwa [ProverAsm.Commit.X64.Keep.length_toBytes] at hi
  subst h
  rw [← getD_at _ 0 hi]
  exact lane_byte hm hi8

end

#guard_axioms stageG_last
#guard_axioms oct_rows
#guard_axioms quad_rows
#guard_axioms lone_rows

end ProverX64V3Clmul.Ntt.GatheredRun
