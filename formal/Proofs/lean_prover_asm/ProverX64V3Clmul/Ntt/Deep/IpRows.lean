module

public import ProverX64V3Clmul.Ntt.Deep.IpSite
import ProverAsm.Heavy

/-!
# `DeepPass::in_place`'s closure on the pool: the rows of a task

- `ipArgs`: the arguments of `run_layers` for a task, in the worker's lines, from the window's rows.
- `layersWide_deep`: that call leaves the deep layers of the task's rows (`deepRows`), the block for the sink.
- `window_rows`: the task's rows in the window, as a list of words. `words_at`: any mapped words as a list.
- `nttAt_agree`: the table where its bytes agree.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.GatheredRun (getD_at lane_byte lanesOf lanes_ofFn layersWide layers_lane)
open ProverX64V3Clmul.Ntt.HandOver (ksAt_of_agree)

set_option Elab.async false

@[expose] public section

/-- **The call of `run_layers` for task `i`**: the buffer is the worker's lines, with the words `xs`; the source is the
task's rows in the window, with the words `ys`. -/
def ipArgs (x : IpArgs) (i : Nat) (p : BitVec 64) (xs ys : List K) : RunLayersArgs :=
  ⟨x.p.logD, p, xs, some (x.rowAddr i, ys), x.p.numNtts, x.p.deepStart, x.p.logD - x.lt, x.ft + i, none⟩

/-- Word `l` of row `r` of task `i`, in the memory `d`. -/
def taskWord (x : IpArgs) (d : DataMem) (i r l : Nat) : K :=
  winBuf d x.w x.p.numNtts x.firstRow ((x.ft + i) * 2 ^ x.lt + r) l

/-- Task `i`'s rows, end to end. -/
def taskWords (x : IpArgs) (d : DataMem) (i : Nat) : List K :=
  List.ofFn (n := 2 ^ x.lt * x.p.numNtts) fun j => taskWord x d i (j.val / x.p.numNtts) (j.val % x.p.numNtts)

end

public section

/-- Any words of memory, as a list. -/
theorem words_at {d : DataMem} {a : BitVec 64} {n : Nat} (hm : Mapped d a (8 * n)) (hw : NoWrap a (8 * n)) :
    ∃ xs : List K, xs.length = n ∧ KsAt d a xs := by
  refine ⟨List.ofFn (n := n * 1) fun i =>
      (fun r l => K.ofLane (UInt64.ofNat (wordOf d (off a (8 * (r * 1 + l))) 8))) (i.val / 1) (i.val % 1),
    by rw [List.length_ofFn, Nat.mul_one],
    ProverAsm.Commit.X64.Keep.ksAt_ofFn (f := fun r l => K.ofLane (UInt64.ofNat (wordOf d (off a (8 * (r * 1 + l))) 8)))
      (by rwa [Nat.mul_one]) fun r hr l hl t ht => ?_⟩
  have ht8 : t < 8 := by rwa [ProverAsm.Commit.X64.Keep.length_toBytes] at ht
  rw [← getD_at _ 0 ht]
  refine lane_byte (fun j hj => ?_) ht8
  rw [off, ProverAsm.Runtime.add_ofNat_add]
  exact hm _ (by omega)

/-- `NttAt` where the table's bytes agree. -/
theorem nttAt_agree {d d' : DataMem} {p ev tb : BitVec 64} {dim : Nat} (h : NttAt d p ev tb dim)
    (he : ∀ r ∈ nttRegions p ev tb dim, ∀ j < r.2,
      d'.get? (r.1 + BitVec.ofNat 64 j) = d.get? (r.1 + BitVec.ofNat 64 j)) : NttAt d' p ev tb dim := by
  have hp : ∀ j < 48, d'.get? (p + BitVec.ofNat 64 j) = d.get? (p + BitVec.ofNat 64 j) := fun j hj =>
    he (p, nttBytes) List.mem_cons_self j hj
  have vec : ∀ {o n : Nat} {b : BitVec 64}, o + 24 ≤ 48 → VecAt d (p + BitVec.ofNat 64 o) b n →
      VecAt d' (p + BitVec.ofNat 64 o) b n := fun {o n b} ho ⟨cap, h1, h2, h3, h4⟩ => by
    have at' : ∀ j < 24, d'.get? (p + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
        d.get? (p + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun j hj => by
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact hp _ (by omega)
    refine ⟨cap, ProverAsm.Bus.X64.UsizeAt.of_eq h1 fun j hj => at' j (by omega),
      ProverAsm.Bus.X64.UsizeAt.of_eq h2 fun j hj => ?_, ProverAsm.Bus.X64.UsizeAt.of_eq h3 fun j hj => ?_, h4⟩
    · rw [off, ProverAsm.Runtime.add_ofNat_add]
      exact at' _ (by omega)
    · rw [off, ProverAsm.Runtime.add_ofNat_add]
      exact at' _ (by omega)
  obtain ⟨⟨v1, k1⟩, v2, k2⟩ := h
  refine ⟨⟨?_, ksAt_of_agree k1 (he (ev, 8 * (nttEvals dim).length) (by simp [nttRegions]))⟩, vec (by decide) v2,
    ksAt_of_agree k2 fun j hj => he (tb, tableBytes * dim) (by simp [nttRegions]) j (by
      rw [ProverAsm.Commit.X64.RunLayers.length_nttTables] at hj
      simp only [tableBytes]
      omega)⟩
  have e : p = p + BitVec.ofNat 64 0 := (BitVec.add_zero p).symm
  rw [e] at v1 ⊢
  exact vec (by decide) v1

/-- The low byte of a word that is one byte. -/
theorem low_byte {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) (hv : v < 256) : WordAt d a 1 v := by
  have e := WordAt.byte h (i := 0) (by decide)
  refine ⟨fun j hj => h.1 j (by omega), ?_⟩
  simp only [wordOf, List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e, Option.getD_some,
    Nat.pow_zero, Nat.div_one, Nat.mul_one, Nat.add_zero, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt hv

section
variable {x : IpArgs} {d : DataMem} {i r l : Nat}

theorem IpArgs.Shape.chunk_pos (h : x.Shape) : 0 < x.chunk := Nat.mul_pos h.pos (Nat.two_pow_pos _)

theorem IpArgs.Shape.len_eq (h : x.Shape) : x.len = x.tasks * x.chunk := by
  obtain ⟨q, hq⟩ := h.held
  unfold IpArgs.len IpArgs.tasks IpArgs.chunk
  rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), Nat.mul_comm (2 ^ x.lt) q, Nat.mul_assoc,
    Nat.mul_comm (2 ^ x.lt)]

/-- A task of the window. -/
theorem IpArgs.Shape.task_le (h : x.Shape) {i : Nat} (hi : i < x.tasks) : i * x.chunk + x.chunk ≤ x.len := by
  rw [h.len_eq, ← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hi

theorem IpArgs.Shape.tasks_le (h : x.Shape) : x.tasks ≤ x.len := by
  rw [h.len_eq]
  exact Nat.le_mul_of_pos_right _ h.chunk_pos

theorem IpArgs.chunk_eq (x : IpArgs) : x.chunk = 2 ^ x.lt * x.p.numNtts := Nat.mul_comm _ _

theorem length_taskWords : (taskWords x d i).length = x.chunk := by
  unfold taskWords
  rw [List.length_ofFn, x.chunk_eq]

theorem length_deepRows (p : Plan) (lt k : Nat) (f : Buf) : (deepRows p lt k f).length = 2 ^ lt * p.numNtts := by
  unfold deepRows
  rw [List.length_map, List.length_range]

/-- Task `i`'s first row in the domain. -/
theorem IpArgs.Shape.first_eq (h : x.Shape) (i : Nat) : (x.ft + i) * 2 ^ x.lt = x.firstRow + i * 2 ^ x.lt := by
  rw [Nat.add_mul]
  unfold IpArgs.ft
  rw [Nat.div_mul_cancel h.first]

/-- The address of a word of task `i`. -/
theorem IpArgs.Shape.word_addr (h : x.Shape) (i r l : Nat) : off (x.rowAddr i) (8 * (r * x.p.numNtts + l)) =
    winAddr x.w x.p.numNtts x.firstRow ((x.ft + i) * 2 ^ x.lt + r) l := by
  unfold off IpArgs.rowAddr winAddr
  rw [ProverAsm.Runtime.add_ofNat_add, h.first_eq,
    show x.firstRow + i * 2 ^ x.lt + r - x.firstRow = i * 2 ^ x.lt + r by omega, Nat.add_mul, Nat.mul_assoc,
    ← x.chunk_eq, ← Nat.mul_add, ← Nat.add_assoc]

/-- **The task's rows in the window**, as their words. -/
theorem window_rows (h : x.Shape) (hm : ∀ j < 8 * x.chunk, (d.get? (x.rowAddr i + BitVec.ofNat 64 j)).isSome)
    (hw : NoWrap (x.rowAddr i) (8 * x.chunk)) : KsAt d (x.rowAddr i) (taskWords x d i) := by
  refine ProverAsm.Commit.X64.Keep.ksAt_ofFn (by rwa [← x.chunk_eq]) fun r hr l hl t ht => ?_
  have ht8 : t < 8 := by rwa [ProverAsm.Commit.X64.Keep.length_toBytes] at ht
  rw [← getD_at _ 0 ht, h.word_addr]
  refine lane_byte (fun j hj => ?_) ht8
  rw [← h.word_addr, off, ProverAsm.Runtime.add_ofNat_add]
  have h1 : (r + 1) * x.p.numNtts ≤ 2 ^ x.lt * x.p.numNtts := Nat.mul_le_mul_right _ hr
  rw [Nat.add_mul, Nat.one_mul, ← x.chunk_eq] at h1
  exact hm _ (by omega)

/-- A sub-block of the domain. -/
theorem IpArgs.Shape.sub_lt (h : x.Shape) (hi : i < x.tasks) : x.ft + i < 2 ^ (x.p.logD - x.lt) := by
  have e1 := h.first_eq i
  have e2 : x.tasks * 2 ^ x.lt = x.held := Nat.div_mul_cancel h.held
  have e3 : (i + 1) * 2 ^ x.lt ≤ x.tasks * 2 ^ x.lt := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, Nat.one_mul] at e3
  have e4 : 2 ^ x.p.logD = 2 ^ (x.p.logD - x.lt) * 2 ^ x.lt := by
    rw [← Nat.pow_add, Nat.sub_add_cancel h.le]
  have hd := h.dom
  have hp : 0 < 2 ^ x.lt := Nat.two_pow_pos _
  refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ x.lt) ?_
  rw [← e4]
  omega

theorem deepRows_eq (p : Plan) (lt k : Nat) (f : Buf) : deepRows p lt k f =
    List.ofFn (n := 2 ^ lt * p.numNtts) fun j => (fun r l => layers (AdditiveNtt.standard p.logD).twiddle p.logD
      p.deepStart (p.logD - p.deepStart) f (k * 2 ^ lt + r) l) (j.val / p.numNtts) (j.val % p.numNtts) := by
  refine List.ext_getElem (by rw [length_deepRows, List.length_ofFn]) fun j h1 h2 => ?_
  simp only [deepRows, List.getElem_map, List.getElem_range, List.getElem_ofFn]

/-- **The call leaves the deep layers of the task's rows.** -/
theorem layersWide_deep (h : x.Shape) (p : BitVec 64) (xs : List K) (hr : r < 2 ^ x.lt) (hl : l < x.p.numNtts) :
    layersWide x.p.logD (ipArgs x i p xs (taskWords x d i)) r l =
      layers (AdditiveNtt.standard x.p.logD).twiddle x.p.logD x.p.deepStart (x.p.logD - x.p.deepStart)
        (winBuf d x.w x.p.numNtts x.firstRow) ((x.ft + i) * 2 ^ x.lt + r) l := by
  -- the window's rows, 0 past the lanes
  let G : Buf := fun p l => if l < x.p.numNtts then winBuf d x.w x.p.numNtts x.firstRow p l else 0
  have e := deep_block x.p x.lt h.sub h.le h.deep (lanesOf x.p.numNtts xs)
    (some (lanesOf x.p.numNtts (taskWords x d i))) (x.ft + i) G (fun r hr l => by
      show lanesOf x.p.numNtts (taskWords x d i) r l = if l < x.p.numNtts then _ else 0
      by_cases hl : l < x.p.numNtts
      · rw [ite_eq_left hl]
        exact lanes_ofFn (R := 2 ^ x.lt) (fun r l => taskWord x d i r l) hr hl
      · rw [ite_eq_right hl]
        exact ite_eq_right hl) r hr l
  exact Eq.trans e (layers_lane _ _ _ _ G _ (fun _ => ite_eq_left hl) _)

end

end

#guard_axioms window_rows
#guard_axioms layersWide_deep
#guard_axioms nttAt_agree

end ProverX64V3Clmul.Ntt.Deep
