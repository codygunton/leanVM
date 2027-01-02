module

public import ProverAsm.Whir.Rec.Sparse.Elems
public import ProverAsm.Whir.Rec.Sparse.Stage
public import ProverAsm.Whir.Rec.Sparse.Marks
public import ProverX64V3Clmul.Whir.FillStrips.Contract
import ProverX64V3Clmul.Whir.FillStrips.Base
import ProverAsm.Heavy

/-!
# The sparse arm: the first pass's data (x86-64)

- `fill_src_congr`: what the closure finds does not change when the bytes that it reads stay.
- `fillD`: the data of the first pass from the sizes and the sorted nonzeros; `fillD_fit`: its sizes are in order. `fillA`: where the closure finds it.
- `nz_bytes`, `occ_bytes`: the nonzeros and the marks as the contract has them.
-/

namespace ProverAsm.Whir.Rec.Sparse

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Contract.Sort
open ProverX64V3Clmul.Whir.FillStrips
open ProverX64V3Clmul.Whir.Chunks (TabAt)
open LeanVM.Protocol.KeccakHash (wordBytes)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The first pass's data**: `2 ^ (μ - 10)` rows, `2 ^ ρ` replicas, the sorted nonzeros `ys` and their windows' marks. -/
def fillD (μ ρ : Nat) (ys : List (Nat × E)) : FillData where
  k := μ - 10
  R := ρ
  occ := ((List.range (2 ^ (ρ + (μ - 10)))).map (marked ys)).toArray
  nz := ys

/-- **Where its closure finds it** in the recursive prover's frame: the marks at `o`, the nonzeros at `p`, the twiddles' tables at `ev` and `tb`, the buffer at `v`. -/
def fillA (m0 : MachineData) (o p ev tb v : BitVec 64) : FillAt where
  env := fr m0 3136
  winP := fr m0 2096
  occV := fr m0 376
  nzV := fr m0 608
  lwP := fr m0 944
  ntt := fr m0 1168
  ldP := fr m0 936
  rowsP := fr m0 456
  stripP := fr m0 600
  stageP := fr m0 952
  keepP := fr m0 2088
  occB := o
  nzB := p
  ev := ev
  tb := tb
  stage := v

end

public section

/-- Lists of `n` bytes each, one after the other. -/
theorem flat_bytes {α : Type} {d : DataMem} {n : Nat} {f : α → List UInt8} (hf : ∀ x, (f x).length = n) : ∀ {a : BitVec 64} {xs : List α}, (∀ i (hi : i < xs.length), BytesAt d (off a (n * i)) (f xs[i])) → BytesAt d a (xs.flatMap f)
  | _, [], _ => fun i hi ↦ absurd hi (Nat.not_lt_zero _)
  | a, x :: xs, h => fun i hi ↦ by
    have hx := hf x
    have h0 : BytesAt d (off a (n * 0)) (f x) := h 0 (Nat.zero_lt_succ _)
    rw [Nat.mul_zero, off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    have ih := flat_bytes (d := d) (a := off a n) (xs := xs) hf fun j hj ↦ by
      have := h (j + 1) (Nat.succ_lt_succ hj)
      have e : off (off a n) (n * j) = off a (n * (j + 1)) := by rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm]
      rw [e]
      exact this
    simp only [List.flatMap_cons, List.length_append, hx] at hi
    simp only [List.flatMap_cons, List.getElem_append, hx]
    split
    · rename_i hl
      exact h0 i (by omega)
    · rename_i hl
      have := ih (i - n) (by omega)
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show n + (i - n) = i by omega] at this
      exact this

theorem pair_bytes {d : DataMem} {a : BitVec 64} {pv : Nat × E} (h : UsizeEAt d a pv) : BytesAt d a (wordBytes pv.1.toUInt64 ++ pv.2.toBytes) := by
  have hw : (wordBytes pv.1.toUInt64).length = 8 := NativeRustc.length_wordBytes _
  intro j hj
  rw [List.length_append, eBytes_length, hw] at hj
  rw [List.getElem_append]
  split
  · rename_i hl
    exact h.1.2 j (by rw [hw] at hl; exact hl)
  · rename_i hl
    have := h.2 (j - 8) (by rw [eBytes_length]; omega)
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (j - 8) = j by omega] at this
    simp only [hw]
    exact this

theorem nz_bytes {d : DataMem} {p : BitVec 64} {μ ρ : Nat} {ys : List (Nat × E)} (h : ElemsAt UsizeEAt 32 d p ys) : BytesAt d p (nzBytes (fillD μ ρ ys)) :=
  flat_bytes (n := 32) (fun x ↦ by rw [List.length_append, eBytes_length]; rfl) fun i hi ↦ pair_bytes (h i hi)

theorem fillD_occ (μ ρ : Nat) (ys : List (Nat × E)) : (fillD μ ρ ys).occ.size = 2 ^ (ρ + (μ - 10)) ∧ ∀ w < 2 ^ (ρ + (μ - 10)), (fillD μ ρ ys).occ.getD w false = marked ys w := by
  have hs : (fillD μ ρ ys).occ.size = 2 ^ (ρ + (μ - 10)) := by simp [fillD]
  refine ⟨hs, fun w hw ↦ ?_⟩
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hs]; exact hw)]
  simp [fillD]

theorem occ_bytes {d : DataMem} {o : BitVec 64} {μ ρ : Nat} {ys : List (Nat × E)} (h : MarksAt d o (2 ^ (ρ + (μ - 10))) ys) : BytesAt d o ((fillD μ ρ ys).occ.toList.map fun b ↦ if b then 1 else 0) := fun i hi ↦ by
  have hi' : i < 2 ^ (ρ + (μ - 10)) := by simpa [fillD] using hi
  rw [h i hi']
  simp [fillD]

theorem marked_iff {ys : List (Nat × E)} {w : Nat} : marked ys w = true ↔ ∃ pv ∈ ys, pv.1 / 1024 = w := by simp [marked]

theorem fillD_fit {μ ρ : Nat} {ys : List (Nat × E)} (hμ : 12 ≤ μ) (hd : μ + ρ ≤ 27) (hs : ys.Pairwise fun x y ↦ x.1 ≤ y.1) (hlt : ∀ pv ∈ ys, pv.1 < 2 ^ (μ + ρ)) : (fillD μ ρ ys).Fit := by
  have e : (fillD μ ρ ys).dim = μ + ρ := by show ρ + (μ - 10) + 10 = _; omega
  refine ⟨by rw [e]; exact hd, (fillD_occ μ ρ ys).1, hs, fun pv h ↦ by rw [e]; exact hlt pv h, fun w hw ↦ ?_⟩
  rw [(fillD_occ μ ρ ys).2 w hw]
  exact marked_iff

/-- **The data stays** when the bytes that a claim reads stay. -/
theorem fill_src_congr [Kraken.Labels] {A : FillAt} {D : FillData} {d d' : DataMem} (h : FillSrc A D d) (e : ∀ q, fillRd A D q → d'.get? q = d.get? q) : FillSrc A D d' := by
  have at' : ∀ {a : BitVec 64} {n i : Nat}, i < n → InRange a n (a + BitVec.ofNat 64 i) := fun {a n i} hi ↦ inRange_lt' hi
  have w : ∀ {a : BitVec 64} {v : Nat}, (∀ q, InRange a 8 q → fillRd A D q) → WordAt d a 8 v → WordAt d' a 8 v := fun hr hw ↦ hw.of_agree fun i hi ↦ e _ (hr _ (at' hi))
  have b : ∀ {a : BitVec 64} {bs : List UInt8}, (∀ q, InRange a bs.length q → fillRd A D q) → BytesAt d a bs → BytesAt d' a bs := fun hr hb i hi ↦ (e _ (hr _ (at' hi))).trans (hb i hi)
  have sub : ∀ {a : BitVec 64} {o n N : Nat} {q}, InRange (a + BitVec.ofNat 64 o) n q → o + n ≤ N → InRange a N q := fun hq hn ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)
  refine ⟨fun i v hi ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, b (fun q hq ↦ .inr (.inr (.inr (.inr (.inl ?_))))) h.occ, b (fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inl ?_)))))) h.nz, ?_, ⟨b (fun q hq ↦ ?_) h.tab.1, h.tab.2⟩, ⟨b (fun q hq ↦ ?_) h.lanes.1, h.lanes.2⟩, fun c hc ↦ b (fun q hq ↦ ?_) (h.consts c hc)⟩
  · have : i < 10 := (List.getElem?_eq_some_iff.mp hi).1
    exact w (fun q hq ↦ .inl (sub hq (by omega))) (h.env i v hi)
  · refine w (fun x hx ↦ .inr (.inl ⟨q.1, ?_, hx⟩)) (h.nums q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · obtain ⟨h1, h2, h3⟩ := h.vecs q hq
    have hv : ∀ x, InRange q.1 24 x → fillRd A D x := fun x hx ↦ .inr (.inr (.inl ⟨q.1, by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with rfl | rfl <;> simp, hx⟩))
    exact ⟨fun i hi ↦ by rw [e _ (hv _ (at' hi))]; exact h1 i hi, w (fun x hx ↦ hv x (sub (o := 8) hx (by omega))) h2, w (fun x hx ↦ hv x (sub (o := 16) hx (by omega))) h3⟩
  · simpa using hq
  · rwa [show (nzBytes D).length = 32 * D.nz.length from ?_] at hq
    unfold nzBytes
    generalize D.nz = l
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_append, eBytes_length, show (wordBytes x.1.toUInt64).length = 8 from NativeRustc.length_wordBytes _, List.length_cons]; omega
  · exact Eqs.ntt (fun i hi ↦ e _ (.inr (.inr (.inr (.inl (at' hi)))))) (fun i hi ↦ e _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl (at' hi)))))))))
      (fun i hi ↦ e _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (at' hi)))))))))) h.ntt
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))))
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨c, hc, ?_⟩)))))))))
    rwa [show (wordBytes c.2).length = 8 from NativeRustc.length_wordBytes _] at hq

end

#guard_axioms fill_src_congr
#guard_axioms fillD_fit
#guard_axioms nz_bytes
#guard_axioms occ_bytes

end ProverAsm.Whir.Rec.Sparse
