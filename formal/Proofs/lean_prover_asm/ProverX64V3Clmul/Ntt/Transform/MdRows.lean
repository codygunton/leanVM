module

public import ProverX64V3Clmul.Ntt.Transform.MdRecord
import ProverAsm.Contract.Commit.Equiv
import ProverAsm.Commit.X64.Twiddle
import ProverAsm.Commit.X64.Digests
import ProverAsm.Heavy

/-!
# `transform`: the window's rows from directive 820 on

- `Call.RowsD`: each word of the window is the codeword's before the layers from `deep_start` on.
- `Call.TilesAt.row`: after the transpose, row `q` of the first replica holds the lanes' words `q`.
- `Call.RowsD.of_replicas`: with no gathered pass, the replicas of the lanes are these rows.
- `Call.RowsD.codeword`: with no deep layer, they are the codeword's.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.Transpose (TCapture)

set_option Elab.async false

@[expose] public section

/-- **The window before the deep layers**: word `l` of row `r`. -/
def Call.RowsD (c : Call) (d : DataMem) : Prop :=
  ∀ r < c.a.windowRows, ∀ l < c.a.numNtts, BytesAt d (off c.a.w (8 * (r * c.a.numNtts + l)))
    (beforeDeepAt c.a.N c.a.start (planDeepStart c.T c.a.N c.a.numNtts c.a.start) c.a.lane
      (c.a.firstRow + r) l).toBytes

end

public section

/-- No stage from `n` to `n`. -/
theorem stagesBetween_self (N n : Nat) (a : Array K) : stagesBetween N n n a = a := by
  cases n with
  | zero => rfl
  | succ n => simp [stagesBetween]

/-- With no layer before the deep pass, the rows are the lanes' replicas. -/
theorem beforeDeepAt_start (N start : Nat) (lane : Nat → Array K) {r : Nat} (hr : r < 2 ^ N) (l : Nat) :
    beforeDeepAt N start start lane r l = (lane l).getD (r % 2 ^ (N - start)) 0 := by
  rw [beforeDeepAt, stagesBetween_self, replicated, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [hr]

/-- With no deep layer, they are the codeword's. -/
theorem beforeDeepAt_full {N start : Nat} (h : start ≤ N) (lane : Nat → Array K) (r l : Nat) :
    beforeDeepAt N start N lane r l = codewordAt N start lane r l := by
  obtain ⟨κ, rfl⟩ : ∃ κ, N = κ + start := ⟨N - start, by omega⟩
  exact ProverAsm.Contract.Commit.Equiv.beforeDeepAt_all κ start lane r l

theorem zero_toBytes : (0 : K).toBytes = List.replicate 8 0 := by
  decide +kernel

section
variable {c : Call} {d d' : DataMem}

/-- The rows in memory that keeps the window. -/
theorem Call.RowsD.keep (h : c.RowsD d)
    (hs : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → d'.get? q = d.get? q) : c.RowsD d' := by
  intro r hr l hl j hj
  have hj8 : j < 8 := by simpa [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes] using hj
  have hrow : (r + 1) * c.a.numNtts ≤ c.a.windowRows * c.a.numNtts := Nat.mul_le_mul_right _ hr
  rw [Nat.succ_mul] at hrow
  refine (hs _ ?_).trans (h r hr l hl j hj)
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ProverAsm.Runtime.inRange_ofLt (by omega)

variable [Host]

/-- **The codeword's rows**, when no layer is left for a deep pass. -/
theorem Call.RowsD.codeword (h : c.RowsD d) (hp : Pre c)
    (hd : c.a.N ≤ planDeepStart c.T c.a.N c.a.numNtts c.a.start) :
    ∀ r < c.a.windowRows, ∀ l < c.a.numNtts, BytesAt d (off c.a.w (8 * (r * c.a.numNtts + l)))
      (codewordAt c.a.N c.a.start c.a.lane (c.a.firstRow + r) l).toBytes := by
  obtain ⟨_, _, -, -, -, -, hsN, -⟩ := hp.args
  have hle := planDeepStart_le (T := c.T) (numNtts := c.a.numNtts) hsN
  intro r hr l hl
  have h1 := h r hr l hl
  rwa [Nat.le_antisymm hle hd, beforeDeepAt_full hsN] at h1

/-- **The transpose's words**: word `l` of row `q` of the message's rows is lane `l`'s word `q`. -/
theorem Call.TilesAt.row (h : c.TilesAt d) (hp : Pre c) {q l : Nat} (hq : q < 2 ^ (c.a.N - c.a.start))
    (hl : l < c.a.numNtts) :
    BytesAt d (off c.a.w (8 * (q * c.a.numNtts + l))) ((c.a.lane l).getD q 0).toBytes := by
  obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, -, hlen, hnl0, -⟩ := hp.args
  obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmsg, -⟩ := hp.pre
  have hle := hp.lanes_le
  obtain ⟨h0, hdv⟩ := ProverAsm.Model.Ntt.tileRows_dvd c.a.numNtts (c.a.N - c.a.start)
  generalize ht : ProverAsm.Model.Ntt.tileRows c.a.numNtts (2 ^ (c.a.N - c.a.start)) = tr at h0 hdv
  have hi : q / tr < c.tcap.tiles := by
    show q / tr < 2 ^ (c.a.N - c.a.start) / ProverAsm.Model.Ntt.tileRows c.a.numNtts (2 ^ (c.a.N - c.a.start))
    rw [ht]
    exact Nat.div_lt_div_of_lt_of_dvd hdv hq
  have hmod := Nat.mod_lt q h0
  have hjr : (q % tr + 1) * c.a.numNtts ≤ tr * c.a.numNtts := Nat.mul_le_mul_right _ hmod
  have hj : q % tr * c.a.numNtts + l < c.tcap.chunk := by
    show q % tr * c.a.numNtts + l < ProverAsm.Model.Ntt.tileRows c.a.numNtts (2 ^ (c.a.N - c.a.start)) * c.a.numNtts
    rw [ht]
    rw [Nat.succ_mul] at hjr
    omega
  have h1 := h _ hi _ hj
  have hdm := Nat.div_add_mod q tr
  have ea : c.tcap.outAddr (q / tr) (q % tr * c.a.numNtts + l) = off c.a.w (8 * (q * c.a.numNtts + l)) := by
    show c.a.w + BitVec.ofNat 64 (8 * (q / tr *
      (ProverAsm.Model.Ntt.tileRows c.a.numNtts (2 ^ (c.a.N - c.a.start)) * c.a.numNtts) +
        (q % tr * c.a.numNtts + l))) = _
    rw [ht, off]
    congr 3
    rw [← Nat.mul_assoc, ← Nat.add_assoc, ← Nat.add_mul, Nat.mul_comm (q / tr) tr, hdm]
  have e1 : (q % tr * c.a.numNtts + l) % c.a.numNtts = l := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hl]
  have e2 : (q % tr * c.a.numNtts + l) / c.a.numNtts = q % tr := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hl, Nat.add_zero]
  have es : c.tcap.srcIdx (q / tr) (q % tr * c.a.numNtts + l) =
      if l < c.a.numNtts - c.a.nLanes then none
      else some ((c.a.numNtts - 1 - l) * 2 ^ (c.a.N - c.a.start) + q) := by
    show (if (q % tr * c.a.numNtts + l) % c.a.numNtts < c.a.numNtts - c.a.nLanes then none
      else some ((c.a.numNtts - 1 - (q % tr * c.a.numNtts + l) % c.a.numNtts) * 2 ^ (c.a.N - c.a.start) +
        q / tr * ProverAsm.Model.Ntt.tileRows c.a.numNtts (2 ^ (c.a.N - c.a.start)) +
          (q % tr * c.a.numNtts + l) / c.a.numNtts)) = _
    rw [e1, e2, ht, Nat.add_assoc, Nat.mul_comm (q / tr) tr, hdm]
  have hv : (c.a.lane l).getD q 0 = if l < c.a.numNtts - c.a.nLanes then 0
      else c.a.msg.getD ((c.a.numNtts - 1 - l) * 2 ^ (c.a.N - c.a.start) + q) 0 := by
    rw [TransformArgs.lane, laneMsg, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    simp [hq]
  rw [ea] at h1
  unfold TCapture.tileBytes at h1
  rw [es] at h1
  rw [hv]
  by_cases hpad : l < c.a.numNtts - c.a.nLanes
  · rw [ite_eq_left hpad] at h1 ⊢
    rw [zero_toBytes]
    exact h1
  · rw [ite_eq_right hpad] at h1 ⊢
    have hidx : (c.a.numNtts - 1 - l) * 2 ^ (c.a.N - c.a.start) + q < c.a.msg.length := by
      have hb : (c.a.numNtts - 1 - l + 1) * 2 ^ (c.a.N - c.a.start) ≤ c.a.nLanes * 2 ^ (c.a.N - c.a.start) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at hb
      rw [hlen]
      omega
    have hw := ProverAsm.Commit.X64.Twiddle.KsAt.word hmsg hidx
    have hb := ProverAsm.Commit.X64.bytesOf_of_bytesAt hw
    rw [ProverAsm.Commit.X64.RunLayers.length_wordBytes] at hb
    have h1 : BytesAt d (off c.a.w (8 * (q * c.a.numNtts + l))) (NativeRustcX64.bytesOf c.m0.dmem
      (c.a.msgPtr + BitVec.ofNat 64 (8 * ((c.a.numNtts - 1 - l) * 2 ^ (c.a.N - c.a.start) + q))) 8) := h1
    rw [hb] at h1
    exact h1

/-- **The replicas of the lanes are the rows before the deep layers**, when no gathered pass runs. -/
theorem Call.RowsD.of_replicas (hp : Pre c) (hrl : ¬ ReadsLanes c.T c.a.N c.a.numNtts c.a.start)
    (hds : planDeepStart c.T c.a.N c.a.numNtts c.a.start = c.a.start)
    (h : ∀ r < c.a.windowRows, ∀ l < c.a.numNtts, BytesAt d (off c.a.w (8 * (r * c.a.numNtts + l)))
      ((c.a.lane l).getD (r % 2 ^ (c.a.N - c.a.start)) 0).toBytes) : c.RowsD d := by
  have hrows := hp.rows_full hrl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, h1, -⟩ := hp.pre
  intro r hr l hl
  rw [hds, show c.a.firstRow = 0 by omega, Nat.zero_add, beforeDeepAt_start _ _ _ (by omega)]
  exact h r hr l hl

end

end

#guard_axioms Call.TilesAt.row
#guard_axioms Call.RowsD.of_replicas
#guard_axioms Call.RowsD.codeword

end ProverX64V3Clmul.Ntt.Transform
