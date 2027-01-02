module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Free
import all ProverAsm.Bus.X64.Table.Prove.Bind.Large.Acc
import all ProverAsm.Bus.X64.Table.Prove.Bind.Large.Free
import ProverAsm.Bus.X64.Table.Jobs.FoldTask
public import ProverAsm.Bus.X64.Table.Jobs.Block
import ProverAsm.Bus.X64.Table.Jobs.Sums
import ProverAsm.Bus.X64.Table.Jobs.Value
import ProverAsm.Runtime.Sites.BusTable
import ProverAsm.Runtime.Sites.Commit.Merkle
import ProverAsm.Heavy

/-!
# The fold of a large table: the sum of the slots is the message

- `slots_sum`: the words behind the first slots are those of eight unreduced elements a part, whose values are the sums of the slots' lanes.
- `message_sum`: the workers' sums are the model's message.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.FieldE
open ProverAsm.Bus.X64.Table.Fold (zeroU toE_zeroU coef_xor)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- Where the word `(l, c, h)` of a part of a slot is among the slot's words. -/
def partO (l c : Nat) (h : Bool) : Nat := 24 * (l / 4) + (12 * (l % 2) + (4 * c + (2 * (l % 4 / 2) + h.toNat)))

end

public section

/-- A word of a part of a slot. -/
theorem slot_word [Kraken.Labels] {d : DataMem} {a : BitVec 64} {s : Nat} {u : Nat → F192Unreduced} (h : ProdW d (off a (32 + 8 * s)) u) {l c : Nat} (hl : l < 8) (hc : c < 3) (g : Bool) :
    slotW d a (s + partO l c g) = half g (coef (u l) c) := by
  have h1 : ByteWord d (a + BitVec.ofNat 64 (32 + 8 * (s + partO l c g))) 8 (half g (coef (u l) c)) := fun t ht ↦ by
    have h2 := h l hl c hc g t ht
    rw [← h2, BitVec.add_assoc, ← BitVec.ofNat_add, off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (fun n ↦ d.get? (a + BitVec.ofNat 64 n)) (by unfold partO prodO; omega)
  have h3 : ProverAsm.Runtime.WordAt d (a + BitVec.ofNat 64 (32 + 8 * (s + partO l c g))) 8 (half g (coef (u l) c)).toNat := h1.word
  unfold slotW
  rw [h3.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem half_zeroU (l c : Nat) (g : Bool) : half g (coef (zeroU l) c) = 0 := by
  have e : coef (zeroU l) c = 0#128 := by
    unfold coef
    split
    · rfl
    · split <;> rfl
  rw [e]
  cases g <;> decide

/-- **The words behind `n` slots**, as unreduced elements: part `p` is from word `48 p`. -/
theorem slots_sum [Kraken.Labels] {y : FoldJob} {d : DataMem} {cs : List Claim} (hs : ∀ w < y.T, y.K.I w (cs.filter (·.worker == w)) d) : ∀ n ≤ y.T, ∃ A B : Nat → F192Unreduced,
    (∀ l < 8, ∀ c < 3, ∀ g, sumW d y.slots n (partO l c g) = half g (coef (A l) c) ∧ sumW d y.slots n (48 + partO l c g) = half g (coef (B l) c)) ∧
      ∀ l < 8, (A l).reduce.toE = ((List.range n).map fun w ↦ (y.acc (cs.filter (·.worker == w))).1 l).sum ∧ (B l).reduce.toE = ((List.range n).map fun w ↦ (y.acc (cs.filter (·.worker == w))).2 l).sum
  | 0, _ => ⟨zeroU, zeroU, fun l _ c hc g ↦ by
      have e : half g (coef (zeroU l) c) = 0 := half_zeroU l c g
      exact ⟨e.symm, e.symm⟩, fun l _ ↦ ⟨toE_zeroU, toE_zeroU⟩⟩
  | n + 1, hn => by
    obtain ⟨A, B, h1, h2⟩ := slots_sum hs n (by omega)
    obtain ⟨uA, uB, h3, h4⟩ := slot_start ⟨_, hs n (by omega)⟩
    have h4 := h4 _ (hs n (by omega))
    have ea : off y.slots (slotBytes * n) = y.slot n := rfl
    refine ⟨fun l ↦ (A l).xor (uA l), fun l ↦ (B l).xor (uB l), fun l hl c hc g ↦ ?_, fun l hl ↦ ?_⟩
    · obtain ⟨i1, i2⟩ := h1 l hl c hc g
      rw [coef_xor, coef_xor, half_xor, half_xor, ← i1, ← i2, sumW, sumW, ea]
      rcases h3 with ⟨t, pA, pB⟩ | ⟨t, rfl, rfl⟩
      · rw [ite_eq_left t, ite_eq_left t, ← slot_word (s := 0) pA hl hc, ← slot_word (s := 48) pB hl hc, Nat.zero_add]
        exact ⟨rfl, rfl⟩
      · have e : half g (coef (zeroU l) c) = 0 := half_zeroU l c g
        rw [e, ite_eq_right (by rw [t]; decide), ite_eq_right (by rw [t]; decide)]
        exact ⟨(BitVec.xor_zero).symm, (BitVec.xor_zero).symm⟩
    · rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append, toE_reduce_xor, toE_reduce_xor, (h2 l hl).1, (h2 l hl).2, (h4 l hl).1, (h4 l hl).2]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, and_self]

/-- The xor of eight unreduced elements. -/
@[expose] def xor8 (A : Nat → F192Unreduced) : F192Unreduced := (((((((A 0).xor (A 1)).xor (A 2)).xor (A 3)).xor (A 4)).xor (A 5)).xor (A 6)).xor (A 7)

theorem toE_xor8 (A : Nat → F192Unreduced) {v : Nat → E} (h : ∀ l < 8, (A l).reduce.toE = v l) : (xor8 A).reduce.toE = reduce v := by
  unfold xor8
  rw [toE_reduce_xor, toE_reduce_xor, toE_reduce_xor, toE_reduce_xor, toE_reduce_xor, toE_reduce_xor, toE_reduce_xor, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]
  show _ = 0 + v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7
  rw [zero_add]

/-- **The words of `SumWords`** from the slots' words. -/
theorem up_sum {f : Nat → BitVec 64} {A : Nat → F192Unreduced} {s : Nat} (hs : s = 0 ∨ s = 1) (h : ∀ l < 8, ∀ c < 3, ∀ g, f (48 * s + partO l c g) = half g (coef (A l) c)) {c : Nat} (hc : c < 3) (g : Bool) :
    upW f (12 * s + (4 * c + g.toNat)) ^^^ upW f (12 * s + (4 * c + 2 + g.toNat)) = half g (coef (xor8 A) c) := by
  unfold xor8
  simp only [coef_xor, half_xor]
  rw [← h 0 (by decide) c hc g, ← h 1 (by decide) c hc g, ← h 2 (by decide) c hc g, ← h 3 (by decide) c hc g, ← h 4 (by decide) c hc g, ← h 5 (by decide) c hc g, ← h 6 (by decide) c hc g, ← h 7 (by decide) c hc g]
  unfold upW partO
  rcases hs with rfl | rfl <;> interval_cases c <;> cases g <;> (simp only [Bool.toNat_false, Bool.toNat_true, Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod]; ac_rfl)

theorem sum_one {x : E} {k : Nat} : ∀ T, ((List.range T).map fun w ↦ if w = k then x else 0).sum = if k < T then x else 0
  | 0 => rfl
  | T + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_one T]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases h1 : k < T
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left (by omega), add_zero]
    · rw [ite_eq_right h1, zero_add]
      by_cases h2 : T = k
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-- The sums over the workers are the sum over the claims. -/
theorem sum_workers {T : Nat} (f : Nat → E) : ∀ cs : List Claim, (∀ c ∈ cs, c.worker < T) → ((List.range T).map fun w ↦ (((cs.filter (·.worker == w)).flatMap tasksOf).map f).sum).sum = ((cs.flatMap tasksOf).map f).sum
  | [], _ => by simp
  | k :: cs, h => by
    have ih := sum_workers f cs fun c hc ↦ h c (.tail _ hc)
    have e : ∀ w, ((((k :: cs).filter (·.worker == w)).flatMap tasksOf).map f).sum = (if w = k.worker then ((tasksOf k).map f).sum else 0) + (((cs.filter (·.worker == w)).flatMap tasksOf).map f).sum := fun w ↦ by
      by_cases hw : w = k.worker
      · subst hw; simp
      · have : ¬ k.worker = w := fun e ↦ hw e.symm
        simp [this, hw]
    simp only [e]
    rw [List.sum_map_add, ih, List.flatMap_cons, List.map_append, List.sum_append]
    congr 1
    rw [sum_one, ite_eq_left (h k (.head _))]

/-- A fold of `add2`, lane by lane. -/
theorem fold_lanes (F : Nat → Vec8 × Vec8) (l : Nat) : ∀ (ts : List Nat) (a : Vec8 × Vec8), (ts.foldl (fun a t ↦ add2 a (F t)) a).1 l = a.1 l + (ts.map fun t ↦ (F t).1 l).sum ∧ (ts.foldl (fun a t ↦ add2 a (F t)) a).2 l = a.2 l + (ts.map fun t ↦ (F t).2 l).sum
  | [], a => by simp
  | t :: ts, a => by
    rw [List.foldl_cons, (fold_lanes F l ts _).1, (fold_lanes F l ts _).2, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← add_assoc, ← add_assoc]
    exact ⟨rfl, rfl⟩

/-- The accumulators, lane by lane. -/
theorem acc_sum (y : FoldJob) (ks : List Claim) (l : Nat) : (y.acc ks).1 l = ((ks.flatMap tasksOf).map fun t ↦ (foldTaskValue y.s y.state y.r y.half y.eqr.toArray y.atOne t).1 l).sum ∧
    (y.acc ks).2 l = ((ks.flatMap tasksOf).map fun t ↦ (foldTaskValue y.s y.state y.r y.half y.eqr.toArray y.atOne t).2 l).sum := by
  unfold FoldJob.acc
  have := fold_lanes (foldTaskValue y.s y.state y.r y.half y.eqr.toArray y.atOne) l (ks.flatMap tasksOf) (zero8, zero8)
  simpa only [zero8, zero_add] using this

/-- A claim of a tiling has a worker. -/
theorem tiles_worker {T : Nat} : ∀ {a n : Nat} {cs : List Claim}, Tiles T a n cs → ∀ k ∈ cs, k.worker < T
  | _, _, [], _, _, h => absurd h List.not_mem_nil
  | _, _, _ :: _, ⟨_, _, _, h4, h5⟩, _, h => (List.mem_cons.mp h).elim (fun e ↦ e ▸ h4) (tiles_worker h5 _)

/-- **The sum of the slots is the message**, before the constant of the form is added. -/
theorem message_sum [Host] {c : TCall} {r i : Nat} {X : State} {v : BitVec 64 × Nat} {q : BitVec 64} {P : Ptrs} {d : Driver} {rk : E} {e : DataMem} (hv : 4 ≤ varAt c.a r) (h : SlotSums c r (jobF c r i X v q P d rk) e) :
    ∃ U V : F192Unreduced, (∀ k < 3, ∀ g : Bool, upW (sumW e q c.T) (4 * k + g.toNat) ^^^ upW (sumW e q c.T) (4 * k + 2 + g.toNat) = half g (coef U k)) ∧
      (∀ k < 3, ∀ g : Bool, upW (sumW e q c.T) (12 + 4 * k + g.toNat) ^^^ upW (sumW e q c.T) (12 + 4 * k + 2 + g.toNat) = half g (coef V k)) ∧
        U.reduce.toE + (tabOf c.a r i d).form.constant = (foldOf c r i d rk X).2.1 ∧ V.reduce.toE = (foldOf c r i d rk X).2.2 := by
  obtain ⟨cs, ht, hs⟩ := h
  obtain ⟨A, B, h1, h2⟩ := slots_sum (y := jobF c r i X v q P d rk) hs c.T (Nat.le_refl _)
  have h16 : ¬ 2 ^ varAt c.a r < 16 := by have := Nat.pow_le_pow_right (n := 2) (by decide) hv; omega
  have hm : (foldOf c r i d rk X).2 = finish (foldAcc (tabOf c.a r i d).form X rk (2 ^ varAt c.a r) (shrinkEqHigh d.eqr) (oneOf c r)) (tabOf c.a r i d).form.constant := foldAndMessage_large _ _ _ _ _ h16
  have hta : cs.flatMap tasksOf = List.range (tasksN c r) := by
    have := Tiles.flatMap_tasks ht
    rw [Nat.sub_zero, ← List.range_eq_range'] at this
    exact this
  have hw := tiles_worker ht
  have hl : ∀ l, ((List.range c.T).map fun w ↦ ((jobF c r i X v q P d rk).acc (cs.filter (·.worker == w))).1 l).sum = (foldAcc (tabOf c.a r i d).form X rk (2 ^ varAt c.a r) (shrinkEqHigh d.eqr) (oneOf c r)).1 l ∧
      ((List.range c.T).map fun w ↦ ((jobF c r i X v q P d rk).acc (cs.filter (·.worker == w))).2 l).sum = (foldAcc (tabOf c.a r i d).form X rk (2 ^ varAt c.a r) (shrinkEqHigh d.eqr) (oneOf c r)).2 l := fun l ↦ by
    simp only [(acc_sum (jobF c r i X v q P d rk) _ l).1, (acc_sum (jobF c r i X v q P d rk) _ l).2]
    rw [sum_workers _ cs hw, sum_workers _ cs hw, hta, foldAcc_eq_fold, ProverAsm.Runtime.fold, List.foldl_map]
    obtain ⟨f1, f2⟩ := fold_lanes (foldTaskValue (tabOf c.a r i d).form X rk (2 ^ varAt c.a r) (shrinkEqHigh d.eqr) (oneOf c r)) l (List.range (taskCount (2 ^ varAt c.a r / 16) foldBlocks)) (zero8, zero8)
    rw [f1, f2]
    exact ⟨(zero_add _).symm, (zero_add _).symm⟩
  refine ⟨xor8 A, xor8 B, fun k hk g ↦ ?_, fun k hk g ↦ ?_, ?_, ?_⟩
  · have := up_sum (A := A) (s := 0) (.inl rfl) (fun l hl c hc g ↦ by rw [Nat.mul_zero, Nat.zero_add]; exact (h1 l hl c hc g).1) hk g
    rwa [Nat.mul_zero, Nat.zero_add, Nat.zero_add] at this
  · have := up_sum (A := B) (s := 1) (.inr rfl) (fun l hl c hc g ↦ (h1 l hl c hc g).2) hk g
    rw [Nat.mul_one] at this
    rw [show 12 + 4 * k + g.toNat = 12 + (4 * k + g.toNat) by omega, show 12 + 4 * k + 2 + g.toNat = 12 + (4 * k + 2 + g.toNat) by omega]
    exact this
  · rw [hm, toE_xor8 A fun l h ↦ (h2 l h).1.trans (hl l).1]
    rfl
  · rw [hm, toE_xor8 B fun l h ↦ (h2 l h).2.trans (hl l).2]
    rfl

end

#guard_axioms message_sum
#guard_axioms slots_sum
#guard_axioms up_sum
#guard_axioms acc_sum
#guard_axioms sum_workers

end ProverAsm.Bus.X64.Table.Prove.Bind
