module

public import ProverAsm.Model.KeccakGkr.Witness.Equiv
public import ProverAsm.Model.KeccakGkr.Open.Commit
public import ProverAsm.Runtime.Sites.BlocksLink
public import ProverX64V3Clmul.Mle.MleEval.Pre
import ProverAsm.Heavy

/-!
# `from_committed`: the extent and the model

`extent_word`: word `p` of the extent that the tasks wrote, from the committed column in memory (`decodeCommitted`), is the word of the
model's extent.
-/

namespace ProverAsm.Witness.X64.FromCommitted

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit
open LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.KeccakGkr.Witness

public section

/-- The committed inputs of block `g` read the column below `25 n`. -/
theorem committedInputs_congr {n g : Nat} (hg : 512 * (g + 1) ≤ n) {a b : Nat → UInt64} (h : ∀ j < 25 * n, a j = b j) :
    committedInputs n g a = committedInputs n g b := by
  unfold committedInputs
  refine congrArg (fun f : Fin 512 → KeccakState ↦ Array.ofFn f) (funext fun i ↦ ?_)
  refine congrArg (fun f : Fin 25 → UInt64 ↦ (Vector.ofFn f : KeccakState)) (funext fun l ↦ h _ ?_)
  have h1 := l.isLt
  have h2 := i.isLt
  have h3 : (l.val + 1) * n ≤ 25 * n := Nat.mul_le_mul_right n h1
  rw [Nat.add_mul, Nat.one_mul] at h3
  omega

/-- The column in memory, as its elements. -/
theorem decode_col {d : DataMem} {a : BitVec 64} {col : Array K} (h : KsAt d a col.toList) {N : Nat} (hN : N ≤ col.size) :
    ∀ j < N, decodeCommitted a N d j = ProverAsm.Model.KeccakGkr.Witness.colBuf col j := fun j hj ↦ by
  have hw := ProverX64V3Clmul.Mle.MleEval.ksAt_word h (i := j) (by rw [Array.length_toList]; omega)
  unfold decodeCommitted ProverAsm.Model.KeccakGkr.Witness.colBuf
  rw [ite_eq_left hj, hw.2]
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- **A word of the extent.** -/
theorem extent_word {d : DataMem} {a : BitVec 64} {col : Array K} {sh : Shape} {inst : Nat} (h : KsAt d a col.toList)
    (hv : 512 * ((inst + 511) / 512) ≤ sh.n) (hN : 25 * sh.n ≤ col.size) {p : Nat} (hp : p < 320000 * ((inst + 511) / 512)) :
    extVal ((inst + 511) / 512) (fun g ↦ committedInputs sh.n g (decodeCommitted a (25 * sh.n) d)) p =
      ((List.range ((inst + 511) / 512)).foldl
        (fun m g ↦ fromCommittedChunk sh (ProverAsm.Model.KeccakGkr.Witness.colBuf col) (Extent.new 0 ((inst + 511) / 512) fun _ ↦ 0) g m) ⟨fun _ ↦ 0, fun _ ↦ 0⟩).ext p := by
  generalize (inst + 511) / 512 = w at *
  have hw : 0 < w := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hp
  have hg : p / 12800 % w < w := Nat.mod_lt _ hw
  have hr : p / 12800 / w < 25 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by omega)]
    omega
  have hk : p % 12800 < 12800 := Nat.mod_lt _ (by decide)
  have he : p = ((p / 12800 / w) * w + p / 12800 % w) * 12800 + p % 12800 := by
    rw [Nat.div_add_mod' (p / 12800) w, Nat.div_add_mod' p 12800]
  have hW := (MWrites.range _ _ _ w fun g hg ↦
      fromCommittedChunk_mwrites (shape := sh) (committed := ProverAsm.Model.KeccakGkr.Witness.colBuf col) (e := Extent.new 0 w fun _ ↦ 0)
        (written := w) ⟨rfl, rfl⟩ hg fun _ ↦ 0) ⟨fun _ ↦ 0, fun _ ↦ 0⟩ p
  dsimp only at hW
  rw [hW.2.1 ⟨_, hg, _, hr, _, hk, he⟩]
  unfold extVal
  dsimp only
  rw [committedInputs_congr (by have := Nat.mul_le_mul_left 512 hg; omega) (decode_col h hN)]

#guard_axioms extent_word

end

end ProverAsm.Witness.X64.FromCommitted
