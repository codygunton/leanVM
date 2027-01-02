module

public import ProverX64V3Clmul.Whir.Project.Body.PjKit
public import ProverX64V3Clmul.Whir.InduceBasis.Dot

/-!
# The closure of `Terms::project`: the patterns' pass in the model, and the data that it reads

- `PP`, `PB`: the projection after the patterns below `p` of a sweep, and after the blocks below `h` of pattern `p`.
- `pairs_word`, `stack_word`, `bools_byte`: a word of a pattern's table, a word of the stack, a tag, in memory. `rep_tag`: a block's repeat tag. `block_get`: a word of a block of the range.
- `lowDot_limb`: a limb of a pattern's dot with a block, reduced once.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk
open ProverX64V3Clmul.Whir.ChunkWalk
open ProverX64V3Clmul.Whir.InduceBasis (xs xs_congr wd wd_inv sum_limb)
open ProverX64V3Clmul.Whir.InducePacked (packBytes packBytes_get)
open ProverAsm.Model.Whir.StackOpen (Projection lowDot blockOf)
open ProverAsm.Contract.Whir (pairs8)
open ProverAsm.Field.Lanes (red pl ph)

@[expose] public section

section
variable (y : Project.Lay) (t : Nat)

/-- After the patterns below `p` of sweep `s`. -/
def PP (s p : Nat) : Projection := (y.T.patterns.zipIdx.take p).foldl (Projection.patternPass y.T (words y t) (rep y t) (sLo s) (sHi y t s)) (prS y t s)
/-- After the blocks below `h` of pattern `p`. -/
def PB (s p h : Nat) : Projection := (List.range' (sLo s) (h - sLo s)).foldl (Projection.patStep y.T (words y t) (rep y t) (y.pat p) p) (PP y t s p)
/-- Block `h` of the range. -/
def bk (h : Nat) : Array K := blockOf y.T.lowVars (words y t) h

end

end

public section

section
variable {y : Project.Lay} {t : Nat}

theorem PP_zero (s : Nat) : PP y t s 0 = prS y t s := rfl

theorem PP_last (s : Nat) : PP y t s y.P = prM y t s := by
  unfold PP prM
  rw [List.take_of_length_le (by simp [Project.Lay.P])]

theorem PB_zero (s p : Nat) : PB y t s p (sLo s) = PP y t s p := by unfold PB; rw [Nat.sub_self]; rfl

theorem PB_succ {s p h : Nat} (hh : sLo s ≤ h) : PB y t s p (h + 1) = Projection.patStep y.T (words y t) (rep y t) (y.pat p) p (PB y t s p h) h := by
  unfold PB
  rw [show h + 1 - sLo s = (h - sLo s) + 1 by omega, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul, Nat.add_sub_cancel' hh]

theorem PB_last {s p : Nat} (hp : p < y.P) : PB y t s p (sHi y t s) = PP y t s (p + 1) := by
  have hl : p < y.T.patterns.zipIdx.length := by rw [List.length_zipIdx]; exact hp
  have e : y.T.patterns.zipIdx[p] = (y.pat p, p) := by
    rw [List.getElem_zipIdx, Nat.zero_add]
    congr 1
    exact (List.getD_eq_getElem _ _ hp).symm
  unfold PP
  rw [List.take_add_one, List.getElem?_eq_getElem hl, e, List.foldl_append]
  rfl

/-! ## The range's words and tags -/

theorem words_size (n : Nums y t) (h10 : y.T.lowVars = 10) : (words y t).size = 1024 * len y t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := n
  show (y.stack.extract (w0 y t + (lo y t <<< y.T.lowVars)) (w0 y t + (hi y t <<< y.T.lowVars))).size = _
  rw [h10, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Array.size_extract]
  unfold len; omega

theorem words_get (n : Nums y t) (h10 : y.T.lowVars = 10) {i : Nat} (hi : i < 1024 * len y t) : (words y t).getD i 0 = y.stack.getD (w1 y t + i) 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := n
  show (y.stack.extract (w0 y t + (lo y t <<< y.T.lowVars)) (w0 y t + (Body.hi y t <<< y.T.lowVars))).getD i 0 = _
  unfold len at hi
  rw [h10, Nat.shiftLeft_eq, Nat.shiftLeft_eq, show w0 y t + Body.hi y t * 2 ^ 10 = w0 y t + lo y t * 2 ^ 10 + 1024 * (Body.hi y t - lo y t) by omega,
    ProverAsm.Model.Whir.Induce.getD_extract _ _ _ _ _ hi (by omega)]
  unfold w1; rw [Nat.mul_comm (lo y t)]

theorem block_get (n : Nums y t) (h10 : y.T.lowVars = 10) {h : Nat} (hh : h < len y t) :
    (bk y t h).size = 1024 ∧ ∀ x < 1024, (bk y t h).getD x 0 = y.stack.getD (w1 y t + 1024 * h + x) 0 := by
  have hs := words_size n h10
  unfold bk blockOf
  rw [h10, show (h + 1) * 2 ^ 10 = h * 2 ^ 10 + 1024 by omega]
  refine ⟨by rw [Array.size_extract]; omega, fun x hx ↦ ?_⟩
  rw [ProverAsm.Model.Whir.Induce.getD_extract _ _ _ _ _ hx (by omega), words_get n h10 (by omega), show w1 y t + (h * 2 ^ 10 + x) = w1 y t + 1024 * h + x by omega]

theorem rep_tag (n : Nums y t) {h : Nat} (hh : h < len y t) : (h < nRep y t → rep y t h = y.T.repeats.getD (ln y t * nB y + lo y t + h) false ∧ hasRep y t) ∧ (¬ h < nRep y t → rep y t h = false) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := n
  show (_ → (taskReps y.T y.per y.nR t).getD h false = _ ∧ _) ∧ (_ → (taskReps y.T y.per y.nR t).getD h false = _)
  have e : taskReps y.T y.per y.nR t = if hasRep y t then y.T.repeats.extract (ln y t * nB y + lo y t) (ln y t * nB y + hi y t) else #[] := rfl
  rw [e]
  unfold nRep
  by_cases hr : hasRep y t
  · rw [ite_eq_left hr, ite_eq_left hr]
    have hr' : ln y t * nB y + hi y t ≤ y.T.repeats.size := hr
    unfold len at hh ⊢
    refine ⟨fun _ ↦ ⟨?_, hr⟩, fun h ↦ absurd hh h⟩
    rw [show ln y t * nB y + hi y t = ln y t * nB y + lo y t + (hi y t - lo y t) by omega, ProverAsm.Model.Whir.Induce.getD_extract _ _ _ _ _ hh (by omega)]
  · rw [ite_eq_right hr, ite_eq_right hr]
    exact ⟨fun h ↦ absurd h (Nat.not_lt_zero _), fun _ ↦ rfl⟩

end

/-! ## Data in memory -/

section
variable {d : DataMem} {a : BitVec 64}

theorem pairs_word {low : Array E} (h : BytesAt d a (pairs8 low)) {m q l : Nat} (hm : m < low.size / 8) (hq : q < 8) (hl : l < 3) :
    W8 d (a + BitVec.ofNat 64 (192 * m + 8 * wd q l)) (limb (low.getD (8 * m + q) 0) l) := fun j hj ↦ by
  obtain ⟨h1, h2, h3⟩ := wd_inv q hq l hl
  have e : pairs8 low = (List.range (low.size / 8)).flatMap fun g ↦ packBytes fun i ↦ low.getD (8 * g + i) 0 := rfl
  have hl' : (pairs8 low).length = 192 * (low.size / 8) := by
    rw [e]; simp [List.length_flatMap, InduceBasis.length_packBytes, Nat.mul_comm]
  have hlt : 192 * m + (8 * wd q l + j) < (pairs8 low).length := by omega
  rw [shift_add, Nat.add_assoc, h _ hlt, ← List.getD_eq_getElem (d := 0), e, flat_get _ 192 (fun _ ↦ InduceBasis.length_packBytes _) _ m hm _ (by omega),
    packBytes_get _ h1 hj, h2, h3]

theorem stack_word {s : Array K} (hw : NoWrap a (s.toList.flatMap K.toBytes).length) (h : BytesAt d a (s.toList.flatMap K.toBytes)) {i : Nat} (hi : i < s.size) :
    W8 d (a + BitVec.ofNat 64 (8 * i)) (s.getD i 0).lane.toBitVec := by
  have hl : (s.toList.flatMap K.toBytes).length = 8 * s.toList.length := by simp [List.length_flatMap, length_kBytes, Nat.mul_comm]
  have h := ks_word (d := d) (a := a) (xs := s.toList) ⟨by rw [← hl]; exact hw, h⟩ (i := i) (by simpa using hi)
  have := W8.of_wordAt h
  rw [ofNat_toNat] at this
  rwa [ProverAsm.Model.Whir.Induce.array_getD_toList s i 0] at this

theorem bools_byte {l : List Bool} (h : BytesAt d a (Project.Lay.bools l)) {i : Nat} (hi : i < l.length) : d.get? (a + BitVec.ofNat 64 i) = some (if l.getD i false then 1 else 0) := by
  rw [h i (by simpa [Project.Lay.bools] using hi), List.getD_eq_getElem _ _ hi]
  simp [Project.Lay.bools]

end

/-! ## The dot -/

/-- **A limb of a pattern's dot**, reduced once. -/
theorem lowDot_limb (low : Array E) {b : Array K} (hb : b.size = 1024) {l : Nat} (hl : l < 3) :
    limb (lowDot low b) l = red (xs (fun i ↦ pl (limb (low.getD i 0) l) (b.getD i 0).lane.toBitVec) 1024) (xs (fun i ↦ ph (limb (low.getD i 0) l) (b.getD i 0).lane.toBitVec) 1024) := by
  have e : ∀ n, LeanVM.Prover.sumRange n (fun x ↦ ofK (b.getD x 0) * low.getD x 0) = (List.range n).foldl (fun acc i ↦ acc + low.getD i 0 * ofK (b.getD i 0)) 0 := fun n ↦ by
    induction n with
    | zero => simp [LeanVM.Prover.sumRange]
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih, mul_comm (low.getD n 0)]
      simp only [LeanVM.Prover.sumRange, Nat.fold_succ]
  unfold lowDot
  rw [e, hb]
  exact sum_limb _ _ hl _

end

end ProverX64V3Clmul.Whir.Project.Body
