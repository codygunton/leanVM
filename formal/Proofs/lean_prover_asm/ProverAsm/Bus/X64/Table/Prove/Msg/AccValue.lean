module

public import ProverAsm.Bus.X64.Table.Prove.Msg.AccState
public import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Value
import all ProverAsm.Bus.X64.Table.Prove.Bind.Large.Value
import ProverAsm.Bus.X64.Table.Jobs.Sums
import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Ran
import ProverAsm.Runtime.Sites.BusTable
import ProverAsm.Runtime.Sites.Commit.Merkle
import ProverAsm.Heavy

/-!
# A table's first active round: the sum of the workers' slots is the message

- `part3`: one of the three accumulators. `slots_sum`: the words behind the first slots are those of three times eight unreduced elements, whose values are the sums of the slots' lanes.
- `message_sum`: the workers' sums are the model's, each of three elements from four groups of words. `state_all`: the claims' vectors are the whole state.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.FieldE
open ProverAsm.Bus.X64.Table.Fold (zeroU toE_zeroU coef_xor)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Contract.Bus.Callees (X8At)
open ProverAsm.Bus.X64.Table.Prove.Bind (upW partO half_zeroU sum_workers tiles_worker xor8 toE_xor8)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- Accumulator `p` of three. -/
def part3 (p : Nat) (a : Vec8 × Vec8 × Vec8) : Vec8 := if p = 0 then a.1 else if p = 1 then a.2.1 else a.2.2

end

public section

/-- A word of a `Prod8` of a slot. -/
theorem prod_word {d : DataMem} {a : BitVec 64} {s : Nat} {u : Nat → F192Unreduced} (h : ProdW d (off a (32 + 8 * s)) u) {l c : Nat} (hl : l < 8) (hc : c < 3) (g : Bool) :
    BitVec.ofNat 64 (wordOf d (off a (32 + 8 * (s + partO l c g))) 8) = half g (coef (u l) c) := by
  have h1 : ByteWord d (off a (32 + 8 * (s + partO l c g))) 8 (half g (coef (u l) c)) := fun t ht ↦ by
    have h2 := h l hl c hc g t ht
    rw [← h2, off, off, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (fun n ↦ d.get? (a + BitVec.ofNat 64 n)) (by unfold partO prodO; omega)
  rw [h1.word.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A slot's words**: three times eight unreduced elements, with the values of the worker's sums. -/
theorem slot_prods {y : ExpandJob} {d : DataMem} {w : Nat} {ks : List Claim} (h : y.K.I w ks d) (h1 : 0 < y.n) (h2 : y.n < 2 ^ 52) : ∃ u : Nat → Nat → F192Unreduced,
    (∀ p < 3, ∀ l < 8, ∀ c < 3, ∀ g, slotW y d w (48 * p + partO l c g) = half g (coef (u p l) c)) ∧ ∀ p < 3, ∀ l < 8, (u p l).reduce.toE = part3 p (y.acc ks) l := by
  rcases h with ⟨rfl, hz⟩ | ⟨-, ⟨q, a1, -⟩, p0, p1, p2⟩
  · refine ⟨fun _ ↦ zeroU, fun p hp l _ c _ g ↦ ?_, fun p hp l _ ↦ ?_⟩
    · have e : half g (coef (zeroU l) c) = 0 := half_zeroU l c g
      exact (ite_eq_left hz.2).trans e.symm
    · refine toE_zeroU.trans ?_
      unfold part3
      split
      · rfl
      · split <;> rfl
  · have hne : wordOf d (y.slot w) 8 ≠ 2 ^ 64 - 1 := by rw [a1.2]; omega
    obtain ⟨u0, b0, v0⟩ := prod8At_iff.mp p0
    obtain ⟨u1, b1, v1⟩ := prod8At_iff.mp p1
    obtain ⟨u2, b2, v2⟩ := prod8At_iff.mp p2
    refine ⟨fun p ↦ if p = 0 then u0 else if p = 1 then u1 else u2, fun p hp l hl c hc g ↦ ?_, fun p hp l hl ↦ ?_⟩
    · refine (ite_eq_right hne).trans ?_
      interval_cases p
      · exact prod_word (s := 48 * 0) b0 hl hc g
      · exact prod_word (s := 48 * 1) b1 hl hc g
      · exact prod_word (s := 48 * 2) b2 hl hc g
    · interval_cases p
      · exact v0 l hl
      · exact v1 l hl
      · exact v2 l hl

/-- **The words behind `n` slots**, as unreduced elements: part `p` is from word `48 p`. -/
theorem slots_sum {y : ExpandJob} {d : DataMem} {cs : List Claim} (hs : ∀ w < y.T, y.K.I w (cs.filter (·.worker == w)) d) (h1 : 0 < y.n) (h2 : y.n < 2 ^ 52) : ∀ n ≤ y.T, ∃ A : Nat → Nat → F192Unreduced,
    (∀ p < 3, ∀ l < 8, ∀ c < 3, ∀ g, sumW y d n (48 * p + partO l c g) = half g (coef (A p l) c)) ∧
      ∀ p < 3, ∀ l < 8, (A p l).reduce.toE = ((List.range n).map fun w ↦ part3 p (y.acc (cs.filter (·.worker == w))) l).sum
  | 0, _ => ⟨fun _ ↦ zeroU, fun _ _ l _ c _ g ↦ (half_zeroU l c g).symm, fun _ _ l _ ↦ toE_zeroU⟩
  | n + 1, hn => by
    obtain ⟨A, a1, a2⟩ := slots_sum hs h1 h2 n (by omega)
    obtain ⟨u, b1, b2⟩ := slot_prods (hs n (by omega)) h1 h2
    refine ⟨fun p l ↦ (A p l).xor (u p l), fun p hp l hl c hc g ↦ ?_, fun p hp l hl ↦ ?_⟩
    · rw [coef_xor, half_xor, ← a1 p hp l hl c hc g, ← b1 p hp l hl c hc g, sumW]
    · rw [List.range_succ, List.map_append, List.sum_append, toE_reduce_xor, a2 p hp l hl, b2 p hp l hl]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-- Four groups of a part, added up. -/
theorem up_sum3 {f : Nat → BitVec 64} {A : Nat → F192Unreduced} {s : Nat} (hs : s < 3) (h : ∀ l < 8, ∀ c < 3, ∀ g, f (48 * s + partO l c g) = half g (coef (A l) c)) {c : Nat} (hc : c < 3) (g : Bool) :
    upW f (12 * s + 4 * c + g.toNat) ^^^ upW f (12 * s + 4 * c + 2 + g.toNat) = half g (coef (xor8 A) c) := by
  unfold xor8
  simp only [coef_xor, half_xor]
  rw [← h 0 (by decide) c hc g, ← h 1 (by decide) c hc g, ← h 2 (by decide) c hc g, ← h 3 (by decide) c hc g, ← h 4 (by decide) c hc g, ← h 5 (by decide) c hc g, ← h 6 (by decide) c hc g, ← h 7 (by decide) c hc g]
  unfold upW partO
  interval_cases s <;> interval_cases c <;> cases g <;> (simp only [Bool.toNat_false, Bool.toNat_true, Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod]; ac_rfl)

theorem part3_add {p l : Nat} {a b : Vec8 × Vec8 × Vec8} : part3 p (add3 a b) l = part3 p a l + part3 p b l := by
  unfold part3
  split
  · rfl
  · split <;> rfl

theorem part3_zero {p l : Nat} : part3 p (zero8, zero8, zero8) l = 0 := by
  unfold part3
  split
  · rfl
  · split <;> rfl

/-- A fold of `add3`, lane by lane. -/
theorem fold_part (F : Nat → Vec8 × Vec8 × Vec8) (p l : Nat) : ∀ (ts : List Nat) (a : Vec8 × Vec8 × Vec8), part3 p (ts.foldl (fun a t ↦ add3 a (F t)) a) l = part3 p a l + (ts.map fun t ↦ part3 p (F t) l).sum
  | [], a => by simp
  | t :: ts, a => by rw [List.foldl_cons, fold_part F p l ts _, part3_add, List.map_cons, List.sum_cons, add_assoc]

/-- **The sum of the slots is the message**, before the constant of the form is added. -/
theorem message_sum {y : ExpandJob} {d : DataMem} {cs : List Claim} (h : SlotsDone y (taskCount y.blocks taskBlocks) cs d) (h1 : 0 < y.n) (h2 : y.n < 2 ^ 52) : ∃ U : Nat → F192Unreduced,
    (∀ p < 3, ∀ k < 3, ∀ g : Bool, upW (sumW y d y.T) (12 * p + 4 * k + g.toNat) ^^^ upW (sumW y d y.T) (12 * p + 4 * k + 2 + g.toNat) = half g (coef (U p) k)) ∧
      ∀ p < 3, (U p).reduce.toE = reduce (part3 p (expandAcc y.s y.mcols y.eqr.toArray y.half)) := by
  obtain ⟨A, a1, a2⟩ := slots_sum h.slot h1 h2 y.T (Nat.le_refl _)
  have hta : cs.flatMap tasksOf = List.range (taskCount y.blocks taskBlocks) := by
    have := Tiles.flatMap_tasks h.tiles
    rw [Nat.sub_zero, ← List.range_eq_range'] at this
    exact this
  have hw := tiles_worker h.tiles
  refine ⟨fun p ↦ xor8 (A p), fun p hp k hk g ↦ up_sum3 hp (a1 p hp) hk g, fun p hp ↦ toE_xor8 (A p) fun l hl ↦ ?_⟩
  rw [a2 p hp l hl]
  have e : ∀ w, part3 p (y.acc (cs.filter (·.worker == w))) l = (((cs.filter (·.worker == w)).flatMap tasksOf).map fun t ↦ part3 p (expandValue y.s y.mcols y.eqr.toArray y.half t) l).sum := fun w ↦ by
    unfold ExpandJob.acc
    rw [fold_part, part3_zero, zero_add]
  simp only [e]
  rw [sum_workers _ cs hw, hta, expandAcc_eq_fold, ProverAsm.Runtime.fold, List.foldl_map, fold_part, part3_zero, zero_add]
  rfl

/-- **The claims' vectors are the whole state.** -/
theorem state_all {y : ExpandJob} {d : DataMem} {cs : List Claim} (h : SlotsDone y (taskCount y.blocks taskBlocks) cs d) (hw : 0 < y.s.width) : ∀ u < 2 * y.side, X8At d (y.vec u) ((expandLarge y.s y.mcols y.eqr.toArray y.half).1 u) := fun u hu ↦ by
  obtain ⟨t, ht, hm⟩ := Bind.pair_cover (blocks := y.blocks) (per := taskBlocks) (by decide) hw hu
  obtain ⟨cl, hc, h1, h2⟩ := tiles_task h.tiles (Nat.zero_le t) ht
  exact h.vecs cl hc t (by simp only [tasksOf, List.mem_range'_1]; omega) u hm

end

#guard_axioms message_sum
#guard_axioms state_all

end ProverAsm.Bus.X64.Table.Prove.Msg
