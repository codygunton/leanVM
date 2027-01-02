import ProverX64V3Clmul.Runtime.Witness.Joint.States.Good
import ProverAsm.Model.KeccakGkr.Stage.ProveRet
import ProverAsm.Witness.X64.FromCommitted.Post
import Common.Log2Ceil
import ProverAsm.Heavy

/-!
# The Keccak reduction's values in a memory of words

Words that `put_word` names are the layouts of the Keccak stage: scalars (`f192_put`), vectors of scalars (`vecE_put`), columns (`slice_put`), and the witness that `from_committed` makes of a column
(`witness_put`) for 1 to 512 steps, which is one block of 320000 words. The words are the model's own terms. None is evaluated.

`column_exists`: for any inputs, the column that `write_committed` writes.
-/

namespace ProverAsm.Witness.KeccakValues

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Witness.TwoState
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverX64V3Clmul.Runtime.Witness.Joint (Put)
open ProverX64V3Clmul.KeccakGkr.Prove (WitnessMAt ExtentAt PairVecEAt blockWords)
open ProverAsm.Model.KeccakGkr.Stage (stageWitness packLog)
open ProverAsm.Witness.X64.FromCommitted (natAt_mk)

/-- The memory has the words of `es`. -/
def Words (d : DataMem) (es : List Put) : Prop := ∀ e ∈ es, ∀ i < e.2.1, d.get? (e.1 + BitVec.ofNat 64 i) = some (e.2.2 i)

/-- Word `k` of the scalars `xs`. -/
def limbs (xs : List E) (k : Nat) : Nat :=
  let e := xs.getD (k / 3) 0
  (if k % 3 = 0 then e.c0 else if k % 3 = 1 then e.c1 else e.c2).lane.toNat

theorem limbs_lt (xs : List E) (k : Nat) : limbs xs k < 2 ^ 64 := UInt64.toNat_lt _

variable {d : DataMem} {es : List Put} {R : BitVec 64 → Prop}

/-- A word of a list. -/
theorem lput_word (hw : Words d es) {a : BitVec 64} {l : List Nat} (he : lput a l ∈ es) (k : Nat) {v : Nat} (hk : k < l.length) (hv : l[k]? = some v) (h64 : v < 2 ^ 64) :
    ProverAsm.Runtime.WordAt d (a + BitVec.ofNat 64 (8 * k)) 8 v := by
  have e : l.getD k 0 = v := by rw [List.getD_eq_getElem?_getD, hv]; rfl
  have := put_word (k := k) hw he hk (by rw [e]; exact h64) rfl
  rwa [e] at this

/-- A region that holds the words lies in `R`. -/
def Covers (R : BitVec 64 → Prop) (a : BitVec 64) (n : Nat) : Prop := a.toNat + n ≤ 2 ^ 63 ∧ ∀ q, InRange a n q → R q

theorem covers_all {a : BitVec 64} {n : Nat} (h : a.toNat + n ≤ 2 ^ 63) : Covers (fun _ ↦ True) a n := ⟨h, fun _ _ ↦ trivial⟩

theorem Covers.sub {a : BitVec 64} {n o k : Nat} (h : Covers R a n) (hk : o + k ≤ n) : ∀ q, InRange (a + BitVec.ofNat 64 o) k q → R q := fun q hq ↦ h.2 q (by
  have h1 := h.1
  have ea : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
  exact (NativeRustcX64.Sym.inRange_iff (by omega)).mpr (by omega))

/-- **A scalar.** -/
theorem f192_put (hw : Words d es) {a : BitVec 64} {n : Nat} {xs : List E} (he : wput a (3 * n) (limbs xs) ∈ es) (hc : Covers R a (24 * n)) {i : Nat} (hi : i < n) :
    F192At R d (a + BitVec.ofNat 64 (24 * i)) (xs.getD i 0) := by
  have w : ∀ j < 3, ProverAsm.Runtime.WordAt d (a + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (8 * j)) 8 (limbs xs (3 * i + j)) := fun j hj ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact put_word hw he (by omega) (limbs_lt _ _) (by omega)
  have r : ∀ j < 3, ∀ q, InRange (a + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (8 * j)) 8 q → R q := fun j hj q hq ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hq
    exact hc.sub (by omega) q hq
  have e : ∀ j < 3, limbs xs (3 * i + j) = (if j = 0 then (xs.getD i 0).c0 else if j = 1 then (xs.getD i 0).c1 else (xs.getD i 0).c2).lane.toNat := fun j hj ↦ by
    unfold limbs
    rw [show (3 * i + j) / 3 = i by omega, show (3 * i + j) % 3 = j by omega]
  have h0 := natAt_mk (w 0 (by decide)) (r 0 (by decide))
  have h1 := natAt_mk (w 1 (by decide)) (r 1 (by decide))
  have h2 := natAt_mk (w 2 (by decide)) (r 2 (by decide))
  rw [e 0 (by decide), show a + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (8 * 0) = a + BitVec.ofNat 64 (24 * i) from BitVec.add_zero _] at h0
  rw [e 1 (by decide)] at h1
  rw [e 2 (by decide)] at h2
  exact ⟨h0, h1, h2⟩

/-- **The scalars of a list**, `n` of them or more. -/
theorem slice_put (hw : Words d es) {a : BitVec 64} {n : Nat} {xs : List E} (he : wput a (3 * n) (limbs xs) ∈ es) (hn : xs.length ≤ n) (hc : Covers R a (24 * n)) (h0 : a.toNat ≠ 0) (h8 : a.toNat % 8 = 0) :
    SliceAt 24 8 (F192At R) d a.toNat xs := by
  have h1 := hc.1
  refine ⟨h0, h8, by omega, fun i hi ↦ ?_⟩
  have h := f192_put hw he hc (Nat.lt_of_lt_of_le hi hn)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
  rwa [show BitVec.ofNat 64 (a.toNat + 24 * i) = a + BitVec.ofNat 64 (24 * i) by rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]]

/-- The three words of a `Vec` at `o` bytes from `p`. -/
structure HdrAt (d : DataMem) (p : BitVec 64) (cap ptr len : Nat) : Prop where
  cap : ProverAsm.Runtime.WordAt d p 8 cap
  ptr : ProverAsm.Runtime.WordAt d (p + 8#64) 8 ptr
  len : ProverAsm.Runtime.WordAt d (p + 16#64) 8 len

/-- **A `Vec` of scalars.** -/
theorem vecE_put (hw : Words d es) {a p : BitVec 64} {n : Nat} {xs : List E} (hp : HdrAt d p n a.toNat xs.length) (he : wput a (3 * n) (limbs xs) ∈ es) (hn : xs.length ≤ n) (hc : Covers R a (24 * n))
    (h0 : a.toNat ≠ 0) (h8 : a.toNat % 8 = 0) (hr : Covers R p 24) : VecEAt R d p xs := by
  have h1 := hc.1
  refine ⟨n, a.toNat, natAt_mk hp.cap fun q hq ↦ ?_, natAt_mk hp.ptr fun q hq ↦ ?_, natAt_mk hp.len fun q hq ↦ ?_, hn, by omega, slice_put hw he hn hc h0 h8⟩
  · exact hr.sub (o := 0) (k := 8) (by decide) q (by rwa [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero _])
  · exact hr.sub (o := 8) (by decide) q hq
  · exact hr.sub (o := 16) (by decide) q hq

/-- **A `Vec` of pairs of scalars.** -/
theorem pairs_put (hw : Words d es) {a p : BitVec 64} {n : Nat} {xs : List E} (hp : HdrAt d p n a.toNat (xs.length / 2)) (he : wput a (3 * (2 * n)) (limbs xs) ∈ es) (h2 : xs.length % 2 = 0)
    (hn : xs.length ≤ 2 * n) (hc : Covers R a (24 * (2 * n))) (h0 : a.toNat ≠ 0) (h8 : a.toNat % 8 = 0) (hr : Covers R p 24) : PairVecEAt R d p xs := by
  have h1 := hc.1
  refine ⟨n, a.toNat, natAt_mk hp.cap fun q hq ↦ ?_, natAt_mk hp.ptr fun q hq ↦ ?_, natAt_mk hp.len fun q hq ↦ ?_, h2, by omega, by omega, slice_put hw he hn hc h0 h8⟩
  · exact hr.sub (o := 0) (k := 8) (by decide) q (by rwa [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero _])
  · exact hr.sub (o := 8) (by decide) q hq
  · exact hr.sub (o := 16) (by decide) q hq

/-! ## The column and the witness -/

/-- **A column**: the words at `a`. -/
theorem column_put (hw : Words d es) {a : BitVec 64} {col : Array K} (he : wput a col.size (fun k ↦ (col.getD k 0).lane.toNat) ∈ es) (hc : Covers R a (8 * col.size)) (h0 : a.toNat ≠ 0)
    (h8 : a.toNat % 8 = 0) : SliceAt 8 8 (KAt R) d a.toNat col.toList := by
  have h1 := hc.1
  refine ⟨h0, h8, by rw [Array.length_toList]; omega, fun i hi ↦ ?_⟩
  rw [Array.length_toList] at hi
  have h := natAt_mk (put_word hw he hi (UInt64.toNat_lt _) rfl) (hc.sub (o := 8 * i) (by omega))
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some] at h
  rw [show BitVec.ofNat 64 (a.toNat + 8 * i) = a + BitVec.ofNat 64 (8 * i) by rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq], Array.getElem_toList]
  exact h

theorem small_log {steps : Nat} (h : steps ≤ 512) : LeanVM.log2Ceil steps ≤ 9 := by
  rw [LeanVM.log2Ceil_eq_clog]
  exact Nat.clog_le_of_le_pow (by omega)

theorem packLog_small {steps : Nat} (h : steps ≤ 512) : packLog steps = 5 := by
  have : LeanVM.log2Ceil steps ≤ 9 := small_log h
  show max (LeanVM.log2Ceil steps) 9 - 4 = 5
  omega

/-- **The rebuilt witness of 1 to 512 steps**: one extent of one block, and no padding. -/
theorem witness_small {steps : Nat} (h1 : 1 ≤ steps) (h2 : steps ≤ 512) (col : Array K) (fresh : ProverAsm.Model.KeccakGkr.Witness.Buf) :
    ∃ f, stageWitness steps col fresh = ⟨⟨9, 12⟩, [⟨0, 1, f⟩], 1, none⟩ := by
  have hs : ProverAsm.Model.KeccakGkr.Stage.toGkrShape (ProverAsm.Model.Orch.shape steps) = ⟨9, 12⟩ := by
    have : LeanVM.log2Ceil steps ≤ 9 := small_log h2
    show (⟨max (LeanVM.log2Ceil steps) 9, 12⟩ : ProverAsm.Model.KeccakGkr.Witness.Shape) = _
    rw [Nat.max_eq_right this]
  have hw : (steps + 511) / 512 = 1 := by omega
  unfold stageWitness
  rw [hs]
  simp only [ProverAsm.Model.KeccakGkr.Witness.fromCommitted, ProverAsm.Model.KeccakGkr.Witness.padding, hw]
  rw [ite_eq_right (by decide)]
  exact ⟨_, rfl⟩

/-- **A `Vec` of the words of a function.** -/
theorem words_put (hw : Words d es) {p b : BitVec 64} {N : Nat} {f : Nat → UInt64} (hp : HdrAt d p N b.toNat N) (he : wput b N (fun k ↦ (f k).toNat) ∈ es) (hr : Covers R p 24) (hc : Covers R b (8 * N))
    (h0 : b.toNat ≠ 0) (h8 : b.toNat % 8 = 0) : VecAt R 8 8 (fun d p (w : UInt64) ↦ NatAt R d p 8 w.toNat) d p ((List.range N).map f) := by
  have h1 := hc.1
  have hl : ((List.range N).map f).length = N := by rw [List.length_map, List.length_range]
  refine ⟨N, b.toNat, natAt_mk hp.cap fun q hq ↦ ?_, natAt_mk hp.ptr fun q hq ↦ ?_, natAt_mk (by rw [hl]; exact hp.len) fun q hq ↦ ?_, Nat.le_of_eq hl, by omega, h0, h8, by rw [hl]; omega, fun i hi ↦ ?_⟩
  · exact hr.sub (o := 0) (k := 8) (by decide) q (by rwa [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero _])
  · exact hr.sub (o := 8) (by decide) q hq
  · exact hr.sub (o := 16) (by decide) q hq
  · rw [hl] at hi
    rw [List.getElem_map, List.getElem_range, show BitVec.ofNat 64 (b.toNat + 8 * i) = b + BitVec.ofNat 64 (8 * i) by rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]]
    exact natAt_mk (put_word (k := i) hw he hi (UInt64.toNat_lt _) rfl) (hc.sub (by omega))

/-- **The rebuilt witness in memory**: its 11 words at `w`, its extent's 5 at `x`, the block's words at `b`. -/
theorem witness_put (hw : Words d es) {w x b : BitVec 64} {f : ProverAsm.Model.KeccakGkr.Witness.Buf} (h1 : lput w [1, x.toNat, 1, 2 ^ 64 - 1, 0, 0, 0, 0, 9, 12, 1] ∈ es)
    (h2 : lput x [320000, b.toNat, 320000, 0, 1] ∈ es) (h3 : wput b 320000 (fun k ↦ (f k).toNat) ∈ es) (r1 : Covers R w 88) (r2 : Covers R x 40) (r3 : Covers R b 2560000)
    (hx : x.toNat ≠ 0 ∧ x.toNat % 8 = 0) (hb : b.toNat ≠ 0 ∧ b.toNat % 8 = 0) : WitnessMAt R d w ⟨⟨9, 12⟩, [⟨0, 1, f⟩], 1, none⟩ := by
  have W : ∀ k < 11, ∀ {v : Nat}, ([1, x.toNat, 1, 2 ^ 64 - 1, 0, 0, 0, 0, 9, 12, 1] : List Nat)[k]? = some v → v < 2 ^ 64 → NatAt R d (w + BitVec.ofNat 64 (8 * k)) 8 v := fun k hk v hv h64 ↦
    natAt_mk (lput_word hw h1 k hk hv h64) (r1.sub (by omega))
  have X : ∀ k < 5, ∀ {v : Nat}, ([320000, b.toNat, 320000, 0, 1] : List Nat)[k]? = some v → v < 2 ^ 64 → NatAt R d (x + BitVec.ofNat 64 (8 * k)) 8 v := fun k hk v hv h64 ↦
    natAt_mk (lput_word hw h2 k hk hv h64) (r2.sub (by omega))
  have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 (8 * 0) = a := fun a ↦ BitVec.add_zero a
  have hx1 := r2.1
  have hb1 := r3.1
  refine ⟨⟨1, x.toNat, z w ▸ W 0 (by decide) rfl (show 1 < 2 ^ 64 by decide), W 1 (by decide) rfl x.isLt, W 2 (by decide) rfl (show 1 < 2 ^ 64 by decide), Nat.le_refl 1, show 1 < 2 ^ 63 by decide, hx.1, hx.2, by simp; omega, fun i hi ↦ ?_⟩,
    W 3 (by decide) rfl (by decide), W 8 (by decide) rfl (show 9 < 2 ^ 64 by decide), W 9 (by decide) rfl (show 12 < 2 ^ 64 by decide), W 10 (by decide) rfl (show 1 < 2 ^ 64 by decide)⟩
  have hi : i < 1 := hi
  obtain rfl : i = 0 := by omega
  rw [show BitVec.ofNat 64 (x.toNat + 40 * 0) = x by rw [Nat.mul_zero, Nat.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]]
  have e : blockWords * 1 = 320000 := by decide
  refine ⟨?_, X 3 (by decide) rfl (show 0 < 2 ^ 64 by decide), X 4 (by decide) rfl (show 1 < 2 ^ 64 by decide)⟩
  show VecAt R 8 8 _ d x ((List.range (blockWords * 1)).map f)
  rw [e]
  have hh : HdrAt d x 320000 b.toNat 320000 := ⟨z x ▸ lput_word hw h2 0 (show 0 < 5 by decide) rfl (by decide), lput_word hw h2 1 (show 1 < 5 by decide) rfl b.isLt, lput_word hw h2 2 (show 2 < 5 by decide) rfl (by decide)⟩
  exact words_put hw hh h3 ⟨by omega, fun q hq ↦ r2.sub (o := 0) (k := 24) (by decide) q (by rwa [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero _])⟩ r3 hb.1 hb.2

/-- **The column that the build writes for given inputs**, 64 slots of `2^(P + 4)` words. -/
theorem column_exists (P : Nat) (inputs : Array KeccakState) : ∃ col : Array K, col.size = 64 * 2 ^ (P + 4) ∧ ProverAsm.Model.KeccakGkr.Witness.WrittenBy P inputs col := by
  refine ⟨Array.ofFn (n := 64 * 2 ^ (P + 4)) fun i ↦ K.ofLane (ProverAsm.Model.KeccakGkr.Witness.writeCommitted ⟨P + 4, 12⟩ inputs (fun _ ↦ 0) (64 * 2 ^ (P + 4)) (fun _ ↦ 0) i), Array.size_ofFn,
    fun _ ↦ 0, 64 * 2 ^ (P + 4), fun _ ↦ 0, fun i hi ↦ ?_⟩
  have hi : i < 64 * 2 ^ (P + 4) := by omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hi]
  rfl

#guard_axioms witness_small
#guard_axioms witness_put
#guard_axioms column_exists
#guard_axioms vecE_put

end ProverAsm.Witness.KeccakValues
