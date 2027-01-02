import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.Entry
import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.Segs
import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.End
import ProverAsm.Model.Execute.EmitMatch
import ProverAsm.Heavy

/-!
# The steps of the loop's serial iterations, and their rows

- `em k`: what the iteration `k` hands the trace; `ems n`: the first `n`;
- **`passE5`**: the steps `ems 5` lead from the call's start to the dispatch of `pred`;
- `rowW`: the rows of the iterations from `a` as words; **`held_of`**: a `RowSet` whose jump table has one chunk of them holds the steps `ems n`.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt)
open LeanVM.Parameters
open ProverAsm.Model.Execute (Plan WalkState walkEmits stepEmit stepFrom emitOf runHint hintStep)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Walk execInterp execDriver reach prep toExecStop)
open ProverAsm.Model.Trace (Emit esCnt esBc)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute.WalkMem ProverX64V3Clmul.Execute.SegRun.Top
open Cells1216 (wf)

/-! ## The steps -/

/-- **The step of the iteration `k`.** -/
def em (k : Nat) : Emit := ⟨0, UInt32.ofNat (F k), .jump 1 1 g, [F k, F k, F k + 1], 0, Vector.replicate 4 0⟩

/-- The steps of the first `n` iterations. -/
def ems (n : Nat) : List Emit := (List.range n).map em

theorem ems_succ (n : Nat) : ems (n + 1) = ems n ++ [em n] := by
  unfold ems
  rw [List.range_succ, List.map_append]
  rfl

theorem stepFrom_eq {k : Nat} (hk : k < 22) : ∃ m bc, stepFrom thePlan (M (cellsK k) (cntK k)) (runK k k k) = some (m, { runK k k k with streams := #[⟨some ents, k + 1⟩], bytecodeCount := bc }) := by
  obtain ⟨r0, -, -, -, -, -⟩ := frame_ok hk
  have hint : runHint (M (cellsK k) (cntK k)) (runK k k k) theHint 0 = .ok (M (cellsP k) (cntK k), { runK k k k with streams := #[⟨some ents, k + 1⟩] }) := by
    have h : runHint (M (cellsK k) (cntK k)) (runK k k k) theHint 0 = ProverAsm.Model.Execute.runAt (F k) 0 2 >>= fun b ↦ ProverAsm.Model.Execute.popStream #[⟨some ents, k⟩] 0 2 >>= fun x ↦
      ProverAsm.Model.Execute.putRun (M (cellsK k) (cntK k)) b x.1 >>= fun m ↦ pure (m, { runK k k k with streams := x.2 }) := rfl
    rw [h, r0, ok_bind, pop_ok hk, ok_bind, puts_ok hk, ok_bind]
    rfl
  have hf : (thePlan.hintsAt (runK k k k).pc).foldlM hintStep (M (cellsK k) (cntK k), runK k k k) = .ok (M (cellsP k) (cntK k), { runK k k k with streams := #[⟨some ents, k + 1⟩] }) := by
    show (runHint (M (cellsK k) (cntK k)) (runK k k k) theHint 0 >>= pure) = _
    rw [hint]
    rfl
  unfold stepFrom
  rw [hf]
  exact ⟨_, _, rfl⟩

theorem step_emit {k : Nat} (hk : k < 22) : stepEmit thePlan theProg (M (cellsK k) (cntK k)) (runK k k k) = em k := by
  obtain ⟨m, bc, h⟩ := stepFrom_eq hk
  unfold stepEmit
  rw [h]
  rfl

/-- **The walk of one iteration hands on one step.** -/
theorem walk_emit {k : Nat} (hk : k < 22) : walkEmits thePlan theProg (toExecStop (.at 0 0 (k + 1))) (St k).2.2 (St k).1 (St k).2.1 = [em k] := by
  have hd : ∀ j, ProverAsm.Model.Execute.walkHead thePlan (runK j j j) = .ok false := fun j ↦ head_ok (cs := cellsK j) (n := cntK j)
  have hr : ∀ j, thePlan.reached (.at 0 0 (k + 1)) (runK j j j) = (j == k + 1) := fun j ↦ by
    simp [Plan.reached, thePlan, runK]
  refine (ProverAsm.Model.Execute.walkEmits_eq_step (hd k) ((hr k).trans (by simp)) (serial_step hk)).trans ?_
  show stepEmit thePlan theProg (M (cellsK k) (cntK k)) (runK k k k) :: walkEmits thePlan theProg (.at 0 0 (k + 1)) #[] (M (cellsK (k + 1)) (cntK (k + 1))) (runK (k + 1) (k + 1) (k + 1)) = _
  rw [step_emit hk, walkEmits]
  simp only [hd, hr, beq_self_eq_true, ↓reduceIte]

/-- The walk to the first marked instruction does no step. -/
theorem walk_emit0 : walkEmits thePlan theProg .first (St 0).2.2 (St 0).1 (St 0).2.1 = [] := by
  have hd : ProverAsm.Model.Execute.walkHead thePlan (runK 0 0 0) = .ok false := head_ok (k := 0) (s := 0) (b := 0) (cs := cellsK 0) (n := cntK 0)
  have hr : thePlan.reached .first (runK 0 0 0) = true := by
    simp [Plan.reached, thePlan, runK]
  show walkEmits thePlan theProg .first #[] (M (cellsK 0) (cntK 0)) (runK 0 0 0) = _
  rw [walkEmits]
  simp only [hd, hr, ↓reduceIte]

/-! ## The counts -/

theorem ems_cells {n c : Nat} (h : F n ≤ c) : esCnt (ems n) c = 0 := by
  unfold esCnt
  refine List.count_eq_zero.2 fun hc ↦ ?_
  obtain ⟨e, he, hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
  have hk := List.mem_range.1 hk
  have hc : c ∈ [F k, F k, F k + 1] := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  unfold F at *
  omega

theorem ems_bc (n : Nat) : esBc (ems n) 0 = n := by
  unfold esBc
  rw [List.countP_eq_length.2 fun e he ↦ by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
    rfl]
  unfold ems
  simp

/-- **The counts of `St n`** are those of the steps. -/
theorem counts_ems : ∀ n, n ≤ 22 → (St n).1.cnt = esCnt (ems n) ∧ (St n).2.1.bytecodeCount = esBc (ems n)
  | 0, _ => counts0.2
  | n + 1, hn => by
    obtain ⟨h1, h2⟩ := counts_ems n (by omega)
    constructor
    · funext c
      have hw := ProverAsm.Model.Execute.walkStep_cnt thePlan theProg (serial_step (k := n) (by omega)) c
      rw [show stepEmit thePlan theProg (St n).1 (St n).2.1 = em n from step_emit (by omega)] at hw
      have hs : esCnt (ems (n + 1)) c = esCnt (ems n) c + (em n).cells.count c := by
        rw [ems_succ]
        unfold esCnt
        rw [List.flatMap_append, List.count_append]
        simp
      rw [hs, ← h1]
      exact hw
    · funext i
      have hs : esBc (ems (n + 1)) i = esBc (ems n) i + if i = 0 then 1 else 0 := by
        rw [ems_succ]
        unfold esBc
        rw [List.countP_append]
        congr 1
        show (if decide ((0 : UInt32).toNat = i) then 0 + 1 else 0) = _
        by_cases h : i = 0
        · subst h; rfl
        · rw [ite_eq_right h, ite_eq_right (by simpa using fun e ↦ h e.symm)]
      rw [hs, ← h2]
      show (if i = 0 then n + 1 else 0) = (if i = 0 then n else 0) + _
      split <;> rfl

theorem counts_ok {k : Nat} (hk : k ≤ 22) : CountsOk (St k).1 (St k).2.1 := by
  refine ⟨⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩, fun i hi ↦ cellsK_at ?_⟩
  · show (cellsK k i).count ≤ cntK k
    unfold cellsK cntK
    split
    · rename_i h
      have : k ≠ 0 := fun e ↦ by subst e; unfold F at h; omega
      rw [ite_eq_right this]
      split
      · exact Nat.le_refl 2
      · exact Nat.le_succ 1
    · exact Nat.zero_le _
  · show cntK k ≤ 30 * k
    unfold cntK
    split <;> omega
  · show (if i = 0 then k else 0) ≤ k
    split <;> omega
  · have hi : N0 ≤ i := hi
    unfold N0 at hi
    unfold F
    omega

/-! ## The way to the dispatch -/

section
variable [Kraken.Labels] {c : SegRun.Top.Ctx}

theorem pass_rows (h1 : c.plan = thePlan) (h2 : c.prog = theProg) (h3 : c.x0 = St 0) : ∀ k, k ≤ 5 → Serial.PassRows c (St 0) (St 0) (St k) (ems k)
  | 0, _ => by
    have h := Serial.PassRows.first (c := c) (s := St 0) (y := St 0) (es' := []) ⟨[], rfl, fun y rs h ↦ by rw [h3]; exact h⟩ (counts_ok (Nat.zero_le _)).2 (by rw [h1]; exact first)
    rw [h1, h2, walk_emit0] at h
    exact h
  | k + 1, hk => by
    have h := (pass_rows h1 h2 h3 k (by omega)).next (counts_ok (by omega)).2 (by rw [h1]; exact walk_one (k := k) (by omega))
    rw [h1, h2, walk_emit (by omega)] at h
    rw [ems_succ]
    exact h

/-- The pass to the dispatch. -/
theorem pass5 (h1 : c.plan = thePlan) (h3 : c.x0 = St 0) (h4 : c.threads = 2) : Pass c (St 0) (St 0) pred 22 (St 5) where
  walk := by rw [h1]; exact first
  prep := by rw [h1, h4]; exact ready
  cont := fun r h ↦ by rw [h3]; exact h

/-- **The steps of the serial iterations, for the dispatch.** -/
theorem passE5 (h1 : c.plan = thePlan) (h2 : c.prog = theProg) (h3 : c.x0 = St 0) (h4 : c.threads = 2) (h5 : c.es0 = []) : PassE c pred 22 (St 5) (ems 5) := by
  have e : (execDriver c.plan).prepare (St 5) (reach pred 22) = St 5 := by rw [h1]; exact prepared
  have h := Serial.A2.passE_of (pass_rows h1 h2 h3 5 (Nat.le_refl _)) (pass5 h1 h3 h4) (by
    rw [e, h5]
    exact {
      counts := counts_ok (by decide)
      cnts := counts_ems 5 (by decide)
      marks := fun pc l st h h' ↦ by
        rw [h1] at h
        obtain ⟨-, rfl⟩ := plan_lists h
        cases h'
        show ProverAsm.Model.Segments.mayBeLoop ents.size = true
        unfold ents
        rw [Array.size_ofFn]
        decide
      inv := T0_inv.1
      streams := by rw [h1]; exact Nat.le_refl _
      ins := by rw [h1, h2]; exact theIns })
  rwa [e] at h

end

/-! ## The rows -/

/-- **The jump table's words** for the iterations from `a`: each row has 24 bytes: `pc` 0, the frame, the counts 0, 1, 0, the instruction's count. -/
def rowW (a j : Nat) : BitVec 64 := if j % 3 = 0 then BitVec.ofNat 64 (F (a + j / 3) * 2 ^ 32) else if j % 3 = 1 then BitVec.ofNat 64 (2 ^ 32) else BitVec.ofNat 64 (j / 3 * 2 ^ 32)

/-- A row's fields. -/
def rowF (a i : Nat) : List (Nat × Nat × Nat) := [(0, 4, 0), (4, 4, F (a + i)), (8, 4, 0), (12, 4, 1), (16, 4, 0), (20, 4, i)]

theorem rows_ems : ∀ n, n ≤ 22 → stepRows 4 [] (ems n) = (List.range n).map (rowF 0) ∧ ∀ j, j ≠ 4 → stepRows j [] (ems n) = []
  | 0, _ => ⟨rfl, fun _ _ ↦ rfl⟩
  | n + 1, hn => by
    obtain ⟨h1, h2⟩ := rows_ems n (by omega)
    have app : ∀ (j : Nat) (l es : List Emit) (e : Emit), stepRows j es (l ++ [e]) = stepRows j es l ++ stepRows j (es ++ l) [e] := by
      intro j l
      induction l with
      | nil => intro es e; rw [List.append_nil]; rfl
      | cons b l ih =>
        intro es e
        show _ ++ stepRows j (es ++ [b]) (l ++ [e]) = (_ ++ stepRows j (es ++ [b]) l) ++ _
        rw [ih, List.append_assoc (as := es), List.append_assoc]
        rfl
    have one : ∀ j, stepRows j (ems n) [em n] = if (4 : Nat) = j then [rowFields (em n) (ProverAsm.Model.Trace.rowCounts (em n) (esCnt (ems n))) (esBc (ems n) 0)] else [] := fun j ↦ List.append_nil _
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [ems_succ, app, h1, List.nil_append, one, ite_eq_left rfl, List.range_succ, List.map_append]
      refine congrArg _ (congrArg (fun x ↦ [x]) ?_)
      have c0 := ems_cells (n := n) (Nat.le_refl (F n))
      have c1 := ems_cells (n := n) (Nat.le_succ (F n))
      have hc : ProverAsm.Model.Trace.rowCounts (em n) (esCnt (ems n)) = [0, 1, 0] := by
        have e : ProverAsm.Model.Trace.readCountsN [F n, F n, F n + 1] (esCnt (ems n)) = [0, 1, 0] := by
          simp only [ProverAsm.Model.Trace.readCountsN, ProverAsm.Model.Trace.cntBump, c0, c1, ↓reduceIte, Nat.succ_ne_self]
        show (List.range 3).map (fun j ↦ (ProverAsm.Model.Trace.readCountsN [F n, F n, F n + 1] (esCnt (ems n))).getD j 0) = _
        rw [e]
        rfl
      rw [hc, ems_bc]
      have hf : (UInt32.ofNat (F n)).toNat = F n := by
        rw [UInt32.toNat_ofNat']
        unfold F
        omega
      show [(0, 4, 0), (4, 4, (UInt32.ofNat (F n)).toNat), (8, 4, 0), (12, 4, 1), (16, 4, 0), (20, 4, n)] = _
      rw [hf]
      unfold rowF
      rw [Nat.zero_add]
    · rw [ems_succ, app, h2 j hj, List.nil_append, List.nil_append, one, ite_eq_right (Ne.symm hj)]

section
variable {d : DataMem} {a ck : BitVec 64}

/-- **A row's fields in the chunk.** -/
theorem row_at {s n i : Nat} (h : Has d (ck, 393216, wf (rowW s))) (hi : i < n) (hn : n ≤ 16384) (hs : s + n ≤ 30) : ∀ f ∈ rowF s i, WordAt d (ck + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 f.1) f.2.1 f.2.2 := by
  have add : ∀ x y, ck + BitVec.ofNat 64 x + BitVec.ofNat 64 y = ck + BitVec.ofNat 64 (x + y) := fun x y ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hF : F (s + i) = 65536 + 2 * (s + i) := rfl
  have w0 : (rowW s (3 * i)).toNat = F (s + i) * 2 ^ 32 := by
    unfold rowW
    rw [ite_eq_left (by omega), show 3 * i / 3 = i by omega, BitVec.toNat_ofNat]
    omega
  have w1 : (rowW s (3 * i + 1)).toNat = 2 ^ 32 := by
    unfold rowW
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rfl
  have w2 : (rowW s (3 * i + 2)).toNat = i * 2 ^ 32 := by
    unfold rowW
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show (3 * i + 2) / 3 = i by omega, BitVec.toNat_ofNat]
    omega
  intro f hf
  rw [add]
  have p : ∀ (j o v : Nat), o + 4 ≤ 8 → j < 3 → (rowW s (3 * i + j)).toNat / 256 ^ o % 256 ^ 4 = v → WordAt d (ck + BitVec.ofNat 64 (24 * i + (8 * j + o))) 4 v := fun j o v ho hj hv ↦ by
    have := has_part h (3 * i + j) o 4 ho (by omega) hv
    rwa [show 8 * (3 * i + j) + o = 24 * i + (8 * j + o) by omega] at this
  simp only [rowF, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact p 0 0 _ (by decide) (by decide) (by rw [Nat.add_zero, w0]; dsimp only; omega)
  · exact p 0 4 _ (by decide) (by decide) (by rw [Nat.add_zero, w0]; dsimp only; omega)
  · exact p 1 0 _ (by decide) (by decide) (by rw [w1]; rfl)
  · exact p 1 4 _ (by decide) (by decide) (by rw [w1]; rfl)
  · exact p 2 0 _ (by decide) (by decide) (by rw [w2]; dsimp only; omega)
  · exact p 2 4 _ (by decide) (by decide) (by rw [w2]; dsimp only; omega)

/-- The `RowSet` with one chunk `ck` of jumps, the chunks' `Vec` at `ro`. -/
def rh1 (ro ck : BitVec 64) : List RowsHdr := [⟨⟨0, 8⟩, []⟩, ⟨⟨0, 8⟩, []⟩, ⟨⟨0, 8⟩, []⟩, ⟨⟨0, 8⟩, []⟩, ⟨⟨1, ro⟩, [⟨16384, ck⟩]⟩, ⟨⟨0, 8⟩, []⟩]

theorem rh1_blocks {ro ck : BitVec 64} : rowSetBlocks (rh1 ro ck) = [(ro, 24), (ck, 393216)] := by
  simp [rowSetBlocks, rh1, rowBytes, RowsHdr.blocks, VecHdr.block]

/-- The chunk's header. -/
def ckW (ck : BitVec 64) (n j : Nat) : BitVec 64 := if j = 0 then 16384 else if j = 1 then ck else BitVec.ofNat 64 n

/-- **The tables of `n` jumps.** -/
theorem rows1_of {st cn ro : BitVec 64} {k s n : Nat} (h : Has d (a, 288, wf (raW st cn ro 1 1 n k s))) (hr : Has d (ro, 24, wf (ckW ck n))) (h0 : 0 < n) (hn : n ≤ 30) :
    (rh1 ro ck).length = 6 ∧ ∀ j < 6, RowsAt d (a + 48#64 + BitVec.ofNat 64 (32 * j)) (tableHdr (rh1 ro ck) j) (if j = 4 then n else 0) := by
  have add : ∀ x y, a + 48#64 + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (48 + x + y) := fun x y ↦ by
    rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc]
  have gen : ∀ j < 6, ∀ (v : VecHdr) (l : Nat), raW st cn ro 1 1 n k s (6 + 4 * j) = v.cap → raW st cn ro 1 1 n k s (6 + 4 * j + 1) = v.ptr → raW st cn ro 1 1 n k s (6 + 4 * j + 2) = BitVec.ofNat 64 l →
      l ≤ v.cap.toNat → VecHdrAt d (a + 48#64 + BitVec.ofNat 64 (32 * j)) v l := fun j hj v l e0 e1 e2 hl ↦ by
    have e := add (32 * j) 0
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at e
    rw [e]
    exact has_vec h (48 + 32 * j) v l (by omega) (by omega) (by rw [show (48 + 32 * j) / 8 = 6 + 4 * j by omega, e0]) (by rw [show (48 + 32 * j) / 8 = 6 + 4 * j by omega, e1])
      (by rw [show (48 + 32 * j) / 8 = 6 + 4 * j by omega, e2]) hl
  have len : ∀ j < 6, ∀ v, (raW st cn ro 1 1 n k s (6 + 4 * j + 3)).toNat = v → WordAt d (a + 48#64 + BitVec.ofNat 64 (32 * j) + 24#64) 8 v := fun j hj v e ↦ by
    rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, add]
    exact has_word h _ v (by omega) (by omega) (by rw [show (48 + 32 * j + 24) / 8 = 6 + 4 * j + 3 by omega, e])
  have hv : VecHdrAt d ro ⟨16384, ck⟩ n := by
    have := has_vec hr 0 ⟨16384, ck⟩ n rfl (by decide) rfl rfl rfl (by show n ≤ 16384; omega)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  refine ⟨rfl, fun j hj ↦ ?_⟩
  have empty : ∀ i (hi : i < ([] : List VecHdr).length), ([] : List VecHdr)[i].cap.toNat = chunkRows ∧
      VecHdrAt d ((8 : BitVec 64) + BitVec.ofNat 64 (24 * i)) ([] : List VecHdr)[i] (min chunkRows (0 - chunkRows * i)) := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨gen 0 (by decide) ⟨0, 8⟩ 0 rfl rfl rfl (Nat.le_refl _), len 0 (by decide) 0 rfl, (by show 0 = (0 + 16384 - 1) / 16384; rfl), empty⟩
  · exact ⟨gen 1 (by decide) ⟨0, 8⟩ 0 rfl rfl rfl (Nat.le_refl _), len 1 (by decide) 0 rfl, (by show 0 = (0 + 16384 - 1) / 16384; rfl), empty⟩
  · exact ⟨gen 2 (by decide) ⟨0, 8⟩ 0 rfl rfl rfl (Nat.le_refl _), len 2 (by decide) 0 rfl, (by show 0 = (0 + 16384 - 1) / 16384; rfl), empty⟩
  · exact ⟨gen 3 (by decide) ⟨0, 8⟩ 0 rfl rfl rfl (Nat.le_refl _), len 3 (by decide) 0 rfl, (by show 0 = (0 + 16384 - 1) / 16384; rfl), empty⟩
  · refine ⟨gen 4 (by decide) ⟨1, ro⟩ 1 rfl rfl rfl (Nat.le_refl _), len 4 (by decide) n (by show (BitVec.ofNat 64 n).toNat = n; rw [BitVec.toNat_ofNat]; omega), ?_, fun i hi ↦ ?_⟩
    · show 1 = (n + 16384 - 1) / 16384
      omega
    · obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
      refine ⟨rfl, ?_⟩
      show VecHdrAt d (ro + BitVec.ofNat 64 (24 * 0)) ⟨16384, ck⟩ (min 16384 (n - 16384 * 0))
      rw [show BitVec.ofNat 64 (24 * 0) = 0#64 from rfl, BitVec.add_zero, show min 16384 (n - 16384 * 0) = n by omega]
      exact hv
  · exact ⟨gen 5 (by decide) ⟨0, 8⟩ 0 rfl rfl rfl (Nat.le_refl _), len 5 (by decide) 0 rfl, (by show 0 = (0 + 16384 - 1) / 16384; rfl), empty⟩

/-- **The rows of the steps `ems n`.** -/
theorem held_of {st cn ro la : BitVec 64} {k s n : Nat} (h : Has d (a, 288, wf (raW st cn ro 1 1 n k s))) (hr : Has d (ro, 24, wf (ckW ck n))) (hc : Has d (ck, 393216, wf (rowW 0))) (h0 : 0 < n) (hn : n ≤ 22)
    (hv : VecHdrAt d la ⟨0, 8⟩ 0) : RowsHeld d (a + 48#64) la (ems n) #[] (rowSetBlocks (rh1 ro ck) ++ (⟨0, 8⟩ : VecHdr).block lanesBytes) := by
  obtain ⟨-, hR⟩ := rows1_of h hr h0 (by omega)
  obtain ⟨e4, e0⟩ := rows_ems n hn
  refine ⟨rh1 ro ck, ⟨0, 8⟩, rfl, ⟨rfl, fun j hj ↦ ?_⟩, hv, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
  have hT := hR j hj
  by_cases h4 : j = 4
  · subst h4
    rw [e4]
    rw [ite_eq_left rfl] at hT
    refine ⟨by rw [List.length_map, List.length_range]; exact hT, fun i fs hi f hf ↦ ?_⟩
    rw [List.getElem?_map] at hi
    obtain ⟨i', hi', rfl⟩ := Option.map_eq_some_iff.1 hi
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hi'
    rw [List.getElem_range] at hf
    rw [List.length_range] at hlt
    have := row_at hc hlt (by omega) (by omega) f hf
    have e : WalkMem.rowAddr (tableHdr (rh1 ro ck) 4) (rowBytes.getD 4 0) i = ck + BitVec.ofNat 64 (24 * i) := by
      unfold WalkMem.rowAddr chunkRows
      rw [show i / 16384 = 0 by omega, show i % 16384 = i by omega]
      rfl
    rw [e]
    exact this
  · rw [e0 j h4]
    rw [ite_eq_right h4] at hT
    exact ⟨hT, fun i fs hi ↦ by cases hi⟩

end

#guard_axioms passE5
#guard_axioms held_of

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
