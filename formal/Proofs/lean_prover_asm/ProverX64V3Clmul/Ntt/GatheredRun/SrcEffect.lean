module

public import ProverAsm.Contract.Commit.TransformJobs
public import ProverAsm.Runtime.ThereOf
import ProverAsm.Heavy

/-!
# A gathered pass whose source is the window: what its claims compute and need

The pass reads its rows from the window: the buffer's own rows (`Source.replicas`), or copies of the window's first
block (`Source.inPlace`). So a claim's effect depends on memory. That of a pass that stages a lane-major message does
not.
These facts are on the model and on bytes. No code is run.

- `gatheredG_reads`: a word of the pass's result depends on the words of the same lane, in the window's rows of the
  same residue only. `Reads` (`Sites/Commit/Owned.lean`) is weaker: it lets a task read rows that no task owns, and such
  a row of `winBuf` is memory outside the window.
- `gatheredEff_in`: in a claim's bytes the effect is the pass's result on the window as it was. The tasks run one after
  the other, but none reads a row that another one writes.
- `gatheredEff_local`: two memories that agree on a claim's bytes have the same bytes there after it.
- `srcNeed_le`: the words that a claim's stage and scratch need are at most the window's.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs ProverAsm.Model.Ntt

set_option Elab.async false

@[expose] public section

/-- **A source in the window.** -/
def InWindow (src : Source) : Prop := src = .replicas ∨ src = .inPlace

/-- The task that owns the window's byte `b`, in batches of `batch` residues. -/
def byteTask (gp : Gathered) (batch b : Nat) : Nat := (gp.firstRow + b / 8 / gp.numNtts) % gp.step / batch

/-- **The bytes that claim `c` writes**: the window's at `w`, in the rows of its tasks. -/
def ClaimBytes (gp : Gathered) (batch : Nat) (w : BitVec 64) (c : Claim) (q : BitVec 64) : Prop :=
  ∃ b < 8 * (gp.held * gp.numNtts), q = w + BitVec.ofNat 64 b ∧ c.start ≤ byteTask gp batch b ∧
    byteTask gp batch b < c.stop

/-- **The words that a claim's stage and scratch need**, for a source in the window: a group of `2 ^ g` rows, once for
the replicas; twice in place, if the window has more than one block. -/
def srcNeed (gp : Gathered) (inPlace : Bool) : Nat :=
  2 ^ gp.g * gp.numNtts + if inPlace && decide (1 < gp.held / gp.B) then 2 ^ gp.g * gp.numNtts else 0

end

public section

/-! ## The layers keep a word's lane, block and residue -/

/-- **The layers run on each lane alone.** -/
theorem layers_alone (tw : Nat → Nat → K) (logD : Nat) (p l : Nat) : ∀ (count first : Nat) (f : Buf),
    layers tw logD first count f p l = layers tw logD first count (fun q _ => f q l) p l
  | 0, _, _ => rfl
  | count + 1, first, f => by
    show layers tw logD (first + 1) count (layerPass (tw first) logD first f) p l =
      layers tw logD (first + 1) count (layerPass (tw first) logD first fun q _ => f q l) p l
    rw [layers_alone tw logD p l count (first + 1) (layerPass (tw first) logD first f),
      layers_alone tw logD p l count (first + 1) (layerPass (tw first) logD first fun q _ => f q l)]
    rfl

variable {gp : Gathered}

/-- The step divides a block. -/
theorem step_dvd : gp.step ∣ gp.B := by
  unfold Gathered.step Gathered.B Gathered.logStep
  exact Nat.pow_dvd_pow 2 (Nat.sub_le _ _)

/-- A block has a row. -/
theorem block_pos : 0 < gp.B := by
  unfold Gathered.B
  exact Nat.two_pow_pos _

/-- **A row of a window's row's block is in the window.** -/
theorem window_block (hgp : gp.Ok) {p q : Nat} (h1 : gp.firstRow ≤ p) (h2 : p < gp.firstRow + gp.held)
    (h : q / gp.B = p / gp.B) : gp.firstRow ≤ q ∧ q < gp.firstRow + gp.held := by
  have hB := block_pos (gp := gp)
  obtain ⟨u, hu⟩ := hgp.first
  obtain ⟨v, hv⟩ := hgp.held
  rw [hu] at h1 h2 ⊢
  rw [hv, ← Nat.mul_add] at h2 ⊢
  have h3 : u ≤ p / gp.B := (Nat.le_div_iff_mul_le hB).mpr (by rw [Nat.mul_comm]; exact h1)
  have h4 : p / gp.B < u + v := (Nat.div_lt_iff_lt_mul hB).mpr (by rw [Nat.mul_comm]; exact h2)
  rw [← h] at h3 h4
  constructor
  · rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hB).mp h3
  · rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hB).mp h4

/-- **A word of the pass's result** depends on the words of its lane in the window's rows of its residue. -/
theorem gatheredG_reads (hgp : gp.Ok) {src : Source} (hsrc : InWindow src) {f f' : Buf} {p l : Nat}
    (h1 : gp.firstRow ≤ p) (h2 : p < gp.firstRow + gp.held)
    (h : ∀ q, gp.firstRow ≤ q → q < gp.firstRow + gp.held → q % gp.step = p % gp.step → f q l = f' q l) :
    gatheredG gp src f p l = gatheredG gp src f' p l := by
  unfold gatheredG
  rw [layers_alone _ _ _ _ _ _ (src.buf gp.B gp.firstRow gp.numNtts f),
    layers_alone _ _ _ _ _ _ (src.buf gp.B gp.firstRow gp.numNtts f')]
  refine congrFun (gatheredLayers_reads _ hgp.layer_g _ _ p fun q hq => ?_) l
  obtain ⟨hb, hr⟩ := Prod.mk.inj hq
  have hb : q / gp.B = p / gp.B := hb
  have hr : q % gp.step = p % gp.step := hr
  refine funext fun _ => ?_
  rcases hsrc with rfl | rfl
  · obtain ⟨h3, h4⟩ := window_block hgp h1 h2 hb
    exact h q h3 h4 hr
  · -- the first block's row of the same residue
    have hB := block_pos (gp := gp)
    have hlt := Nat.mod_lt q hB
    have hle : gp.B ≤ gp.held := Nat.le_of_dvd (by omega) hgp.held
    refine h (gp.firstRow + q % gp.B) (Nat.le_add_right _ _) (by omega) ?_
    obtain ⟨u, hu⟩ := Nat.dvd_trans step_dvd hgp.first
    rw [hu, Nat.mul_add_mod, Nat.mod_mod_of_dvd _ step_dvd]
    exact hr

/-! ## The tasks of a claim -/

/-- The owner of a row of the window. -/
theorem own_window (hgp : gp.Ok) (batch : Nat) {p : Nat} (h1 : gp.firstRow ≤ p) (h2 : p < gp.firstRow + gp.held) :
    gatheredOwnOf gp batch p = some (p % gp.step / batch) := by
  have hB := block_pos (gp := gp)
  have hc : gp.firstBlock ≤ p / 2 ^ (gp.D - gp.layer) ∧
      p / 2 ^ (gp.D - gp.layer) < gp.firstBlock + gp.held / gp.B := by
    refine ⟨Nat.div_le_div_right h1, (Nat.div_lt_iff_lt_mul hB).mpr ?_⟩
    show p < (gp.firstRow / gp.B + gp.held / gp.B) * gp.B
    rw [Nat.add_mul, Nat.div_mul_cancel hgp.first, Nat.div_mul_cancel hgp.held]
    exact h2
  unfold gatheredOwnOf gatheredOwn
  exact ite_eq_left hc

/-- **A list of tasks, each reading its own slots only**: the slot `p` of the task `t` has the value from the start. -/
theorem foldl_own_reads {β : Type} {own : Nat → Option Nat} {G : (Nat → β) → Nat → β} {p t : Nat}
    (hp : own p = some t) (hG : ∀ v v', (∀ q, own q = own p → v q = v' q) → G v p = G v' p) :
    ∀ (l : List Nat) (v : Nat → β), l.Nodup → t ∈ l → l.foldl (fun d i => ownEff own G i d) v p = G v p
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: l, v, hn, h => by
    obtain ⟨hal, hn⟩ := List.nodup_cons.mp hn
    rw [List.foldl_cons]
    by_cases hat : a = t
    · subst hat
      -- the later tasks leave the slot
      have out : ∀ (l : List Nat) (v : Nat → β), a ∉ l → l.foldl (fun d i => ownEff own G i d) v p = v p := by
        intro l
        induction l with
        | nil => exact fun _ _ => rfl
        | cons b l ih =>
          intro v hb
          rw [List.foldl_cons, ih _ fun h => hb (List.mem_cons_of_mem _ h)]
          show (if own p = some b then G v p else v p) = v p
          refine ite_eq_right fun e => hb ?_
          rw [hp] at e
          cases e
          exact List.mem_cons_self
      rw [out l _ hal]
      show (if own p = some a then G v p else v p) = G v p
      exact ite_eq_left hp
    · rw [foldl_own_reads hp hG l _ hn ((List.mem_cons.mp h).resolve_left (Ne.symm hat))]
      refine hG _ _ fun q hq => ?_
      show (if own q = some a then G v q else v q) = v q
      refine ite_eq_right fun e => hat ?_
      rw [hq, hp] at e
      exact (Option.some.inj e).symm

/-- A row of the window's byte `b` is in the window. -/
theorem byte_row {b : Nat} (hb : b < 8 * (gp.held * gp.numNtts)) :
    gp.firstRow + b / 8 / gp.numNtts < gp.firstRow + gp.held := by
  have h8 : b / 8 < gp.held * gp.numNtts := by omega
  have : b / 8 / gp.numNtts < gp.held := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  omega

/-- **In a claim's bytes the effect is the pass's result on the window as it was.** -/
theorem gatheredEff_in (hgp : gp.Ok) {src : Source} (hsrc : InWindow src) {batch : Nat} {w : BitVec 64}
    (hn : 8 * (gp.held * gp.numNtts) ≤ 2 ^ 64) {c : Claim} (d : DataMem) {b : Nat}
    (hb : b < 8 * (gp.held * gp.numNtts)) (h1 : c.start ≤ byteTask gp batch b) (h2 : byteTask gp batch b < c.stop) :
    (gatheredEff gp src batch w c d).get? (w + BitVec.ofNat 64 b) =
      some ((gatheredG gp src (winBuf d w gp.numNtts gp.firstRow) (gp.firstRow + b / 8 / gp.numNtts)
        (b / 8 % gp.numNtts)).toBytes.getD (b % 8) 0) := by
  have hrow := byte_row (gp := gp) hb
  have hle := Nat.le_add_right gp.firstRow (b / 8 / gp.numNtts)
  have hown := own_window hgp batch hle hrow
  have e : (w + BitVec.ofNat 64 b - w).toNat = b := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold gatheredEff writeWin
  rw [get?_writeBytes _ _ _ _ _ hn, e, ite_eq_left hb]
  have hfold : loopEff (ownEff (gatheredOwnOf gp batch) fun f p => gatheredG gp src f p) c
      (winBuf d w gp.numNtts gp.firstRow) (gp.firstRow + b / 8 / gp.numNtts) =
      gatheredG gp src (winBuf d w gp.numNtts gp.firstRow) (gp.firstRow + b / 8 / gp.numNtts) := by
    have ht : byteTask gp batch b ∈ List.range' c.start (c.stop - c.start) :=
      List.mem_range'_1.mpr ⟨h1, by omega⟩
    refine foldl_own_reads (G := fun f p => gatheredG gp src f p) hown (fun v v' hv => ?_) _ _
      (List.nodup_range' 1 (by decide)) ht
    funext l
    refine gatheredG_reads hgp hsrc hle hrow fun q h3 h4 h5 => ?_
    rw [hv q (by rw [own_window hgp batch h3 h4, hown, h5])]
  exact congrArg (fun v : Nat → K => some ((v (b / 8 % gp.numNtts)).toBytes.getD (b % 8) 0)) hfold

/-- **Two memories that agree on a claim's bytes** have the same bytes there after the claim. -/
theorem gatheredEff_local (hgp : gp.Ok) {src : Source} (hsrc : InWindow src) {batch : Nat} {w : BitVec 64}
    (hn : 8 * (gp.held * gp.numNtts) ≤ 2 ^ 64) {c : Claim} {d d' : DataMem}
    (h : ∀ q, ClaimBytes gp batch w c q → d'.get? q = d.get? q) {q : BitVec 64} (hq : ClaimBytes gp batch w c q) :
    (gatheredEff gp src batch w c d').get? q = (gatheredEff gp src batch w c d).get? q := by
  obtain ⟨b, hb, rfl, h1, h2⟩ := hq
  rw [gatheredEff_in hgp hsrc hn d' hb h1 h2, gatheredEff_in hgp hsrc hn d hb h1 h2]
  have hpos : 0 < gp.numNtts := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.mul_zero] at hb
    exact Nat.not_lt_zero _ hb
  have hl : b / 8 % gp.numNtts < gp.numNtts := Nat.mod_lt _ hpos
  refine congrArg (fun x : K => some (x.toBytes.getD (b % 8) 0)) ?_
  refine gatheredG_reads hgp hsrc (Nat.le_add_right _ _) (byte_row hb) fun r h3 h4 h5 => ?_
  -- the word of the same lane in the row `r` is one of the claim's
  unfold winBuf
  refine congrArg (fun n => K.ofLane (UInt64.ofNat n)) (wordOf_congr fun i hi => ?_)
  obtain ⟨u, rfl⟩ : ∃ u, r = gp.firstRow + u := ⟨r - gp.firstRow, by omega⟩
  have hu : u < gp.held := by omega
  have hw : u * gp.numNtts + b / 8 % gp.numNtts < gp.held * gp.numNtts := by
    have : (u + 1) * gp.numNtts ≤ gp.held * gp.numNtts := Nat.mul_le_mul_right _ hu
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hdiv : (8 * (u * gp.numNtts + b / 8 % gp.numNtts) + i) / 8 / gp.numNtts = u := by
    rw [show (8 * (u * gp.numNtts + b / 8 % gp.numNtts) + i) / 8 = u * gp.numNtts + b / 8 % gp.numNtts by omega,
      Nat.mul_comm u, Nat.mul_add_div hpos, Nat.div_eq_of_lt hl, Nat.add_zero]
  have htask : byteTask gp batch (8 * (u * gp.numNtts + b / 8 % gp.numNtts) + i) = byteTask gp batch b := by
    unfold byteTask
    rw [hdiv, h5]
  refine h _ ⟨8 * (u * gp.numNtts + b / 8 % gp.numNtts) + i, by omega, ?_, by rw [htask]; exact h1,
    by rw [htask]; exact h2⟩
  unfold winAddr off
  rw [Nat.add_sub_cancel_left, BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## The words that a claim needs -/

/-- A group is in a block. -/
theorem group_le (hgp : gp.Ok) : 2 ^ gp.g ≤ gp.B := by
  unfold Gathered.B
  have := hgp.layer_g
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- **A claim's stage and scratch are not larger than the window**, for a window with a row. -/
theorem srcNeed_le (hgp : gp.Ok) (hheld : 0 < gp.held) (inPlace : Bool) :
    srcNeed gp inPlace ≤ gp.held * gp.numNtts := by
  have hB := block_pos (gp := gp)
  have hg := Nat.mul_le_mul_right gp.numNtts (group_le hgp)
  have h1 : gp.B ≤ gp.held := Nat.le_of_dvd hheld hgp.held
  have h2 := Nat.mul_le_mul_right gp.numNtts h1
  unfold srcNeed
  split
  · next h =>
    have h3 : 1 < gp.held / gp.B := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    have h4 : 2 * gp.B ≤ gp.held := (Nat.le_div_iff_mul_le hB).mp h3
    have h5 := Nat.mul_le_mul_right gp.numNtts h4
    rw [Nat.mul_assoc] at h5
    omega
  · omega

/-- **A claim needs a word**, if a row has one. -/
theorem srcNeed_pos (h : 0 < gp.numNtts) (inPlace : Bool) : 0 < srcNeed gp inPlace :=
  Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.two_pow_pos _) h) (Nat.le_add_right _ _)

/-- **The need of a pass that `planFit` allows**: `g` is at most `planFit (2 ^ 17) num_ntts`, so a group has at most
`2 ^ 17` words or two rows. -/
theorem srcNeed_fit (hfit : gp.g ≤ planFit (2 ^ 17) gp.numNtts) (inPlace : Bool) :
    srcNeed gp inPlace ≤ max (2 ^ 18) (4 * gp.numNtts) := by
  have hm : max (2 ^ 17 / gp.numNtts) 2 ≠ 0 := by omega
  have h1 : 2 ^ gp.g ≤ max (2 ^ 17 / gp.numNtts) 2 :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) hfit) (Nat.log2_self_le hm)
  have h2 := Nat.mul_le_mul_right gp.numNtts h1
  have h3 : 2 ^ 17 / gp.numNtts * gp.numNtts ≤ 2 ^ 17 := Nat.div_mul_le_self _ _
  have h4 : max (2 ^ 17 / gp.numNtts) 2 * gp.numNtts ≤ max (2 ^ 17) (2 * gp.numNtts) := by
    rcases Nat.le_total (2 ^ 17 / gp.numNtts) 2 with h | h
    · rw [Nat.max_eq_right h]
      exact Nat.le_max_right _ _
    · rw [Nat.max_eq_left h]
      exact Nat.le_trans h3 (Nat.le_max_left _ _)
  unfold srcNeed
  split <;> omega

end

#guard_axioms gatheredG_reads
#guard_axioms gatheredEff_in
#guard_axioms gatheredEff_local
#guard_axioms srcNeed_le
#guard_axioms srcNeed_fit

end ProverX64V3Clmul.Ntt.GatheredRun
