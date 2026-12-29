module

public import ProverAsm.Commit.X64.StandardWords
public import ProverAsm.FieldE.F64
public import ProverAsm.Model.Whir.Induce.Subspace
public import ProverAsm.Whir.X64.EvalSk.Contract

/-!
# `eval_sk_at_vks`: its two vectors, in the model and in memory

`Arr d p n f`: `n` words at `p`, the `i`th `f i`. `bitsOf a` are an array's words. The run of the model from pass `i` on
is `runFrom` (`evalSkAtVks_eq`: the result is the run from pass 0), and a step of a pass is `skPass_zero` or
`skPass_succ` by hand (`runFrom_pass`).
-/

namespace ProverAsm.Whir.X64.EvalSk

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.FieldE ProverAsm.Model.Whir.Induce
open ProverAsm.Commit.X64.Standard (W ksAt_of_words usizeAt_of_W)

@[expose] public section

/-- `n` words at `p`, the `i`th `f i`. -/
def Arr (d : DataMem) (p : BitVec 64) (n : Nat) (f : Nat → BitVec 64) : Prop :=
  ∀ i < n, ∀ t < 8, d.get? (p + BitVec.ofNat 64 (8 * i + t)) = some (byteOf (f i) t)

/-- An array's words. -/
def bitsOf (a : Array K) (i : Nat) : BitVec 64 := (a.getD i 0).lane.toBitVec

/-- `next_s` on words. -/
def nextW (s r : BitVec 64) : BitVec 64 := mul64 s s ^^^ mul64 r s

/-- The model from pass `i` on. -/
def runFrom (N i : Nat) (st : Array K × Array K) : Array K × Array K :=
  (List.range' i (N - i)).foldl (fun st i ↦ skPass i (N - i) 0 st) st

/-- The model's state before the first pass. -/
def init (N : Nat) : Array K × Array K :=
  ((Array.replicate (N + 1) 0).set! 0 1, (List.range N).toArray.map fun i ↦ K.ofBits (2 ^ (i + 1)))

end

public section

/-! ## The model -/

theorem evalSkAtVks_eq {N : Nat} (h : N ≠ 0) : evalSkAtVks N = (runFrom N 0 (init N)).1 := by
  unfold evalSkAtVks runFrom init
  simp only [h, if_false, Nat.sub_zero, List.range_eq_range']

theorem runFrom_end (N : Nat) (st : Array K × Array K) : runFrom N N st = st := by
  simp [runFrom]

theorem runFrom_pass {N i : Nat} (h : i < N) (st : Array K × Array K) :
    runFrom N i st = runFrom N (i + 1) (skPass i (N - i) 0 st) := by
  unfold runFrom
  rw [show N - i = (N - (i + 1)) + 1 by omega, List.range'_succ, List.foldl_cons]

theorem skPass_end {i L j : Nat} (h : L ≤ j) (st : Array K × Array K) : skPass i L j st = st := by
  rw [skPass, dif_neg (by omega)]

theorem skPass_zero {i L : Nat} (h : 0 < L) (a b : Array K) :
    skPass i L 0 (a, b) = skPass i L 1 (a.set! (i + 1) (nextS (b.getD 0 0) (a.getD i 0)), b) := by
  rw [skPass, dif_pos h]
  simp

theorem skPass_succ {i L j : Nat} (h : j + 1 < L) (a b : Array K) :
    skPass i L (j + 1) (a, b) = skPass i L (j + 2) (a, b.set! j (nextS (b.getD (j + 1) 0) (a.getD i 0))) := by
  rw [skPass, dif_pos h]
  simp

theorem nextW_eq (s r : K) : (nextS s r).lane.toBitVec = nextW s.lane.toBitVec r.lane.toBitVec := by
  have h : kOf (nextW s.lane.toBitVec r.lane.toBitVec) = nextS s r := by
    unfold nextW nextS
    rw [kOf_xor, kOf_mul64, kOf_mul64, kOf_lane, kOf_lane]
  rw [← h]
  rfl

theorem bitsOf_set {a : Array K} {i : Nat} (h : i < a.size) (v : K) (j : Nat) :
    bitsOf (a.set! i v) j = if j = i then v.lane.toBitVec else bitsOf a j := by
  unfold bitsOf
  by_cases hj : j = i
  · subst hj
    simp [Array.getD_eq_getD_getElem?, h]
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne (Ne.symm hj), hj]

theorem size_init (N : Nat) : (init N).1.size = N + 1 ∧ (init N).2.size = N := by
  simp [init]

theorem init_sks (N i : Nat) : bitsOf (init N).1 i = if i = 0 then 1#64 else 0#64 := by
  unfold init
  rw [bitsOf_set (by simp)]
  by_cases h : i = 0
  · simp only [h, if_true]; rfl
  · simp only [h, if_false]
    unfold bitsOf
    rcases Nat.lt_or_ge i (N + 1) with h1 | h1 <;> simp [Array.getD_eq_getD_getElem?, h1] <;> rfl

theorem init_layer {N i : Nat} (h : i < N) : bitsOf (init N).2 i = BitVec.ofNat 64 (2 ^ (i + 1)) := by
  unfold init bitsOf
  simp only [Array.getD_eq_getD_getElem?]
  simp [h]
  rfl

/-! ## Memory -/

theorem Arr.congr {d d' : DataMem} {p : BitVec 64} {n : Nat} {f f' : Nat → BitVec 64} (h : Arr d p n f)
    (hf : ∀ i < n, f' i = f i)
    (hd : ∀ i < 8 * n, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : Arr d' p n f' :=
  fun i hi t ht => by rw [hd _ (by omega), hf i hi]; exact h i hi t ht

/-- **One word written.** -/
theorem Arr.set {d d' : DataMem} {p : BitVec 64} {n j : Nat} {f f' : Nat → BitVec 64} (h : Arr d p n f)
    (hf : ∀ i < n, i ≠ j → f' i = f i)
    (hj : ∀ t < 8, d'.get? (p + BitVec.ofNat 64 (8 * j + t)) = some (byteOf (f' j) t))
    (hd : ∀ i < 8 * n, (i < 8 * j ∨ 8 * j + 8 ≤ i) →
      d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : Arr d' p n f' := by
  intro i hi t ht
  by_cases he : i = j
  · subst he; exact hj t ht
  · rw [hd _ (by omega) (by omega), hf i hi he]
    exact h i hi t ht

/-- **Words written after the first `n`.** -/
theorem Arr.append {d d' : DataMem} {p : BitVec 64} {n m : Nat} {f : Nat → BitVec 64} (h : Arr d p n f)
    (hj : ∀ i < m, ∀ t < 8, d'.get? (p + BitVec.ofNat 64 (8 * (n + i) + t)) = some (byteOf (f (n + i)) t))
    (hd : ∀ i < 8 * n, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : Arr d' p (n + m) f := by
  intro i hi t ht
  rcases Nat.lt_or_ge i n with hn | hn
  · rw [hd _ (by omega)]; exact h i hn t ht
  · have := hj (i - n) (by omega) t ht
    rwa [show n + (i - n) = i by omega] at this

theorem Arr.word {d : DataMem} {p : BitVec 64} {n : Nat} {f : Nat → BitVec 64} (h : Arr d p n f) {i : Nat}
    (hi : i < n) : W d (p + BitVec.ofNat 64 (8 * i)) (f i) := fun t ht => by
  rw [addr_add]; exact h i hi t ht

/-- **An array in memory** is the statement's list of words. -/
theorem Arr.ksAt {d : DataMem} {p : BitVec 64} {a : Array K} (hnw : NoWrap p (8 * a.size))
    (h : Arr d p a.size (bitsOf a)) : KsAt d p a.toList := by
  have hl : a.toList = (a.toList.map fun x => x.lane.toBitVec).map kOf := by
    rw [List.map_map]
    exact (List.map_id _).symm.trans (List.map_congr_left fun x _ => rfl)
  rw [hl]
  refine ksAt_of_words (by simpa using hnw) fun g hg => ?_
  have hg' : g < a.size := by simpa using hg
  have := h.word hg'
  have e : (a.toList.map fun x => x.lane.toBitVec).getD g 0 = bitsOf a g := by
    unfold bitsOf
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, hg']
  rw [e]
  exact this

end

end ProverAsm.Whir.X64.EvalSk
