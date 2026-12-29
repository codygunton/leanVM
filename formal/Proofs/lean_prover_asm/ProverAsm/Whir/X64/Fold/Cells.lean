module

public import ProverX64V3Clmul.KeccakGkr.StepSums.Job

/-!
# A pool job that rewrites the elements of a table

The jobs of WHIR's fold rounds give each task a chunk of `w` `F192` elements of one output buffer,
    and write each of its
elements once. `Cells` is such an output: element `i` gets the value `f i old` of its old value.

- `Cells.eff`: a claim's effect, `Cells.reg` a task's bytes; the tasks are on disjoint regions (`taskRegions`).
- `Cells.Upto`: the claim's elements in the middle of the walk: those below `m` have their new value.
    `Cells.upto_end`:
  past the claim's last element, memory in the claim's bytes is the claim's effect.
- `Cells.tasksRun_at`: all the tasks leave each element's new value.
-/

namespace ProverAsm.Whir.X64.Fold

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul (KeccakGkr.Prove.eq_add_of_inRange KeccakGkr.Prove.inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.StepSums (eOf eOf_congr bytesAt_eOf toBytes_length f192At_of_getD)

@[expose] public section

/-- **The output of a job**: a buffer of `N` elements, `w` a task, element `i`'s new value a function of its old
    one. -/
structure Cells where
  buf : BitVec 64
  N : Nat
  w : Nat
  tasks : Nat
  f : Nat → E → E

namespace Cells

variable (y : Cells)

/-- Element `i`'s address. -/
abbrev elA (i : Nat) : BitVec 64 := y.buf + BitVec.ofNat 64 (24 * i)

/-- Element `i`'s new value, from the memory `d`. -/
def newE (d : DataMem) (i : Nat) : E := y.f i (eOf d (y.elA i))

/-- Element `i`'s bytes. -/
def elReg (i : Nat) (p : BitVec 64) : Prop := InRange (y.elA i) 24 p

/-- Element `i`'s effect. -/
def elEff (i : Nat) (d : DataMem) : DataMem := writeBytes d (y.elA i) (fun o => (y.newE d i).toBytes.getD o 0) 24

/-- Task `t`'s first element. -/
def lo (t : Nat) : Nat := y.w * t

/-- Task `t`'s end. -/
def hi (t : Nat) : Nat := y.w * t + y.w

/-- **Task `t`**: its chunk's elements. -/
def task : Nat → DataMem → DataMem := rangeTask y.elEff y.N y.lo y.hi

/-- Task `t`'s bytes. -/
def reg : Nat → BitVec 64 → Prop := rangeReg y.elReg y.N y.lo y.hi

/-- **The job's effect**: a claim's tasks in order. -/
def eff : Claim → DataMem → DataMem := regionsEff y.task y.tasks

/-- **A claim's bytes**: its tasks' elements. -/
def W : Claim → BitVec 64 → Prop := regionsW y.reg y.tasks

/-- **The claim's elements in the middle of its walk** from the memory `d0`: those below `m` have their new value. -/
def Upto (d0 : DataMem) (c : Claim) (m : Nat) (d : DataMem) : Prop :=
  ∀ i, y.lo c.start ≤ i → i < y.lo c.stop → i < y.N →
    BytesAt d (y.elA i) (if i < m then y.newE d0 i else eOf d0 (y.elA i)).toBytes

end Cells

end

public section

namespace Cells

variable {y : Cells}

theorem lo_succ (t : Nat) : y.lo (t + 1) = y.hi t := by simp only [lo, hi]; ring

theorem lo_mono {s t : Nat} (h : s ≤ t) : y.lo s ≤ y.lo t := Nat.mul_le_mul_left _ h

theorem hi_le {s t : Nat} (h : s < t) : y.hi s ≤ y.lo t := by rw [← lo_succ]; exact lo_mono h

/-- The task of an element. -/
theorem task_of {i s e : Nat} (h1 : y.lo s ≤ i) (h2 : i < y.lo e) : ∃ t, s ≤ t ∧ t < e ∧ y.lo t ≤ i ∧ i < y.hi t := by
  have hw : 0 < y.w := Nat.pos_of_ne_zero fun h => by simp [lo, h] at h2
  refine ⟨i / y.w, (Nat.le_div_iff_mul_le hw).2 (by rw [Nat.mul_comm]; exact h1),
    Nat.div_lt_of_lt_mul h2, Nat.mul_div_le _ _, ?_⟩
  rw [← lo_succ]
  exact Nat.lt_mul_div_succ i hw

/-- A byte `o < 24` of element `i`. -/
theorem elReg_of_lt {i o : Nat} (ho : o < 24) : y.elReg i (y.elA i + BitVec.ofNat 64 o) :=
    KeccakGkr.Prove.inRange_of_lt _ ho

theorem elA_off (i o : Nat) : y.elA i + BitVec.ofNat 64 o = y.buf + BitVec.ofNat 64 (24 * i + o) := by
  rw [elA, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- An element's byte is a byte of the buffer. -/
theorem elReg_buf {i : Nat} (hi : i < y.N) {p : BitVec 64} (hp : y.elReg i p) : InRange y.buf (24 * y.N) p := by
  obtain ⟨j, hj, rfl⟩ := KeccakGkr.Prove.eq_add_of_inRange hp
  rw [elA_off]
  exact KeccakGkr.Prove.inRange_of_lt _ (by omega)

/-- **A claim's byte** is one of an element of its tasks. -/
theorem W_iff {c : Claim} (hc : c.stop ≤ y.tasks) {p : BitVec 64} :
    y.W c p ↔ ∃ i, y.lo c.start ≤ i ∧ i < y.lo c.stop ∧ i < y.N ∧ ∃ o < 24, p = y.elA i + BitVec.ofNat 64 o := by
  constructor
  · rintro ⟨t, h1, h2, h3, e, h4, h5, h6, hr⟩
    obtain ⟨o, ho, rfl⟩ := KeccakGkr.Prove.eq_add_of_inRange hr
    exact ⟨e, le_trans (lo_mono h1) h4, lt_of_lt_of_le h5 (hi_le h2), h6, o, ho, rfl⟩
  · rintro ⟨i, h1, h2, h3, o, ho, rfl⟩
    obtain ⟨t, t1, t2, t3, t4⟩ := task_of h1 h2
    exact ⟨t, t1, t2, by omega, i, t3, t4, h3, elReg_of_lt ho⟩

/-- A claim's byte is a byte of the buffer. -/
theorem W_buf {c : Claim} {p : BitVec 64} (h : y.W c p) : InRange y.buf (24 * y.N) p := by
  obtain ⟨_, -, -, -, e, -, -, hen, hr⟩ := h
  exact elReg_buf hen hr

theorem newE_congr {d d' : DataMem} {i : Nat} (h : ∀ p, y.elReg i p → d.get? p = d'.get? p) : y.newE d i = y.newE d'
    i := by
  unfold newE
  rw [eOf_congr fun j hj => h _ (elReg_of_lt hj)]

/-- Two addresses of the buffer. -/
theorem buf_inj {b : BitVec 64} {M i j : Nat} (hnw : NoWrap b M) (hi : i < M) (hj : j < M)
    (h : b + BitVec.ofNat 64 i = b + BitVec.ofNat 64 j) : i = j := by
  rw [BitVec.add_comm b, BitVec.add_comm b] at h
  have h' := congrArg (· - b) h
  simp only [BitVec.add_sub_cancel] at h'
  have := congrArg BitVec.toNat h'
  unfold NoWrap at hnw
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact this

/-- **The elements are tasks on disjoint regions**, for a buffer that does not wrap around and does not hold the
    word at
`cell`. -/
theorem el_taskRegions {cell : BitVec 64} (hnw : NoWrap y.buf (24 * y.N))
    (hcell : ∀ i < 8, ¬ InRange y.buf (24 * y.N) (cell + BitVec.ofNat 64 i)) :
    TaskRegions y.elEff y.elReg y.N cell where
  writes x _ d p hp := by
    rw [elEff, get?_writeBytes _ _ _ _ _ (by decide), ite_eq_right (show ¬ (p - y.elA x).toNat < 24 from hp)]
  reads x _ d d' hdd p hp := by
    have hp' : (p - y.elA x).toNat < 24 := hp
    rw [elEff, elEff, get?_writeBytes _ _ _ _ _ (by decide), get?_writeBytes _ _ _ _ _ (by decide), ite_eq_left hp',
      ite_eq_left hp', newE_congr hdd]
  disjoint x x' hx hx' hne p hp hp' := by
    obtain ⟨j, hj, rfl⟩ := KeccakGkr.Prove.eq_add_of_inRange hp
    obtain ⟨j', hj', he⟩ := KeccakGkr.Prove.eq_add_of_inRange hp'
    rw [elA_off, elA_off] at he
    have := buf_inj hnw (by omega) (by omega) he
    omega
  cell x hx i hi hp := hcell i hi (elReg_buf hx hp)

/-- The tasks' ranges are disjoint. -/
theorem ranges : RangesDisjoint y.lo y.hi := by
  intro t t' htt j h1 h2 ⟨h1', h2'⟩
  rcases Nat.lt_or_gt_of_ne htt with h | h
  · have := y.hi_le h; omega
  · have := y.hi_le h; omega

/-- **The chunks are tasks on disjoint regions.** -/
theorem taskRegions {cell : BitVec 64} (hnw : NoWrap y.buf (24 * y.N))
    (hcell : ∀ i < 8, ¬ InRange y.buf (24 * y.N) (cell + BitVec.ofNat 64 i)) (T : Nat) :
    TaskRegions y.task y.reg T cell :=
  (el_taskRegions hnw hcell).ranges ranges T

/-- **An element after all the tasks**: its new value. -/
theorem tasksRun_at {cell : BitVec 64} (hT : TaskRegions y.elEff y.elReg y.N cell) (hN : y.N ≤ y.lo y.tasks)
    (d : DataMem) {i o : Nat} (hi : i < y.N) (ho : o < 24) :
    (tasksRun y.task y.tasks d).get? (y.elA i + BitVec.ofNat 64 o) = some ((y.newE d i).toBytes.getD o 0) := by
  obtain ⟨t, -, ht, hlo, hhi⟩ := task_of (y := y) (s := 0) (e := y.tasks) (by simp [lo]) (lt_of_lt_of_le hi hN)
  have hsub : (y.elA i + BitVec.ofNat 64 o - y.elA i).toNat = o := by
    rw [BitVec.add_comm (y.elA i), BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [task, (hT.rangeTasks_get? ranges y.tasks d _).1 t ht i hlo hhi hi (elReg_of_lt ho), elEff,
    get?_writeBytes _ _ _ _ _ (by decide), hsub, ite_eq_left ho]

/-- **A claim's elements at its entry.** -/
theorem upto_start {d0 : DataMem} {c : Claim} (hc : c.stop ≤ y.tasks) (hm : ∀ p, y.W c p → (d0.get? p).isSome) :
    y.Upto d0 c (y.lo c.start) d0 := by
  intro i h1 h2 h3
  rw [ite_eq_right (by omega)]
  exact bytesAt_eOf fun o ho => hm _ ((W_iff hc).2 ⟨i, h1, h2, h3, o, ho, rfl⟩)

/-- The bound may pass the last element. -/
theorem Upto.past {d0 d : DataMem} {c : Claim} {m m' : Nat} (h : y.Upto d0 c m d) (hm : m = m' ∨ (y.N ≤ m ∧
    y.N ≤ m')) :
    y.Upto d0 c m' d := by
  intro i h1 h2 h3
  have := h i h1 h2 h3
  rcases hm with rfl | ⟨a, b⟩
  · exact this
  · rw [ite_eq_left (by omega)] at this ⊢
    exact this

/-- **Some more elements written.** -/
theorem Upto.write {d0 d d' : DataMem} {c : Claim} {m n : Nat} (h : y.Upto d0 c m d)
    (hnew : ∀ i, m ≤ i → i < m + n → i < y.N → BytesAt d' (y.elA i) (y.newE d0 i).toBytes)
    (hold : ∀ i, i < y.N → i < m ∨ m + n ≤ i → ∀ o < 24,
      d'.get? (y.elA i + BitVec.ofNat 64 o) = d.get? (y.elA i + BitVec.ofNat 64 o)) : y.Upto d0 c (m + n) d' := by
  intro i h1 h2 h3
  by_cases hin : m ≤ i ∧ i < m + n
  · rw [ite_eq_left hin.2]
    exact hnew i hin.1 hin.2 h3
  · have ho := h i h1 h2 h3
    have e : (if i < m + n then y.newE d0 i else eOf d0 (y.elA i)) = if i < m then y.newE d0 i else eOf d0
      (y.elA i) := by
      by_cases him : i < m
      · rw [ite_eq_left him, ite_eq_left (by omega)]
      · rw [ite_eq_right him, ite_eq_right (by omega)]
    rw [e]
    intro o hoo
    rw [hold i h3 (by omega) o (by rwa [toBytes_length] at hoo)]
    exact ho o hoo

/-- **Past the claim's last element**, the claim's bytes are its effect's. -/
theorem upto_end {cell : BitVec 64} (hT : TaskRegions y.elEff y.elReg y.N cell) {d0 d : DataMem} {c : Claim}
    (hc : c.stop ≤ y.tasks) {m : Nat} (hm : y.lo c.stop ≤ m ∨ y.N ≤ m) (h : y.Upto d0 c m d) {p : BitVec 64}
    (hp : y.W c p) : d.get? p = (y.eff c d0).get? p := by
  have hTT : TaskRegions y.task y.reg y.tasks cell := hT.ranges ranges y.tasks
  obtain ⟨i, h1, h2, h3, o, ho, rfl⟩ := (W_iff hc).1 hp
  obtain ⟨t, t1, t2, hlo, hhi⟩ := task_of h1 h2
  have hpx := elReg_of_lt (y := y) (i := i) ho
  have hb := h i h1 h2 h3
  rw [ite_eq_left (show i < m by omega)] at hb
  rw [hb o (by rw [toBytes_length]; exact ho)]
  have hr : regionAt y.reg y.tasks t (y.elA i + BitVec.ofNat 64 o) := ⟨by omega, i, hlo, hhi, h3, hpx⟩
  rw [eff, regionsEff, loopEff, hTT.foldl_get?_of_mem c.start (c.stop - c.start) d0 hr, ite_eq_left ⟨t1, by omega⟩,
    taskAt, ite_eq_left (show t < y.tasks by omega), task, rangeTask,
    hT.foldl_get?_of_mem (y.lo t) _ d0 (t := i) ⟨h3, hpx⟩, ite_eq_left ⟨hlo, by omega⟩, taskAt,
    ite_eq_left h3, elEff, get?_writeBytes _ _ _ _ _ (by decide), BitVec.add_comm (y.elA i), BitVec.add_sub_cancel,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_left ho, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [toBytes_length]; exact ho), Option.getD_some]

end Cells

end

#guard_axioms Cells.tasksRun_at
#guard_axioms Cells.upto_end

end ProverAsm.Whir.X64.Fold
