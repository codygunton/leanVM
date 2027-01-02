module

public import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Sum
public import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Grow
public import ProverAsm.Contract.Bus.TableInputs
public import ProverAsm.Bus.X64.ProductsInto.Facts
import ProverAsm.Bus.X64.Sret.Bufs
import ProverAsm.Bus.X64.LayoutTables.Pair.Frame
import ProverAsm.Runtime.Fragment
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Heavy

/-!
# A form in the frame

`FormIn`: a form of a table at an offset of the frame, its buffers held. `limbs_at`, `esAt_limbs`: an array of field elements by words, as the sum has them.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Bus.X64.ProductsInto
open ProverAsm.Model.Bus.Balance (BusForm)
open LeanVM.Parameters

set_option linter.unusedSectionVars false
set_option Elab.async false

@[expose] public section

/-- Limb `j` of an element. -/
def lim (x : E) (j : Nat) : BitVec 64 := if h : j < 3 then limbW x ⟨j, h⟩ else 0

/-- The block of a products' buffer of capacity `c`. -/
def prodBlock (p : BitVec 64) (c : Nat) : List (BitVec 64 × Nat) := if c = 0 then [] else [(p, 40 * c)]

/-- One form added to the running one: coefficients pointwise, the products appended, the constants added. -/
def addForm (f g : BusForm) : BusForm := ⟨Array.zipWith (· + ·) f.coeffs g.coeffs, f.prods ++ g.prods, f.constant + g.constant⟩

/-- **The data of a form**: its coefficients at `cp` and its products at `pp`, whose buffer has capacity `cap`. -/
structure FormData (d : DataMem) (cap : Nat) (cp pp : BitVec 64) (f : BusForm) : Prop where
  coeffs : EsAt d cp f.coeffs.toList
  prods : ProdsAt d pp f.prods
  fits : f.prods.length ≤ cap
  cap : 40 * cap < 2 ^ 63
  cptr : cp ≠ 0 ∧ cp.toNat % 8 = 0
  pptr : pp ≠ 0 ∧ pp.toNat % 8 = 0

/-- The nine words of a form with `k` products. -/
def formWords (n : Nat) (cp : BitVec 64) (cap : Nat) (pp : BitVec 64) (k : Nat) (c : E) : List (BitVec 64) :=
  [BitVec.ofNat 64 n, cp, BitVec.ofNat 64 n, BitVec.ofNat 64 cap, pp, BitVec.ofNat 64 k, lim c 0, lim c 1, lim c 2]

/-- The blocks of a form. -/
abbrev formBlocks (cp : BitVec 64) (n : Nat) (pp : BitVec 64) (cap : Nat) : List (BitVec 64 × Nat) := (cp, 24 * n) :: prodBlock pp cap

end

public section

theorem lim_add (x y : E) (j : Nat) : lim (x + y) j = lim x j ^^^ lim y j := by
  unfold lim
  by_cases h : j < 3
  · simp only [h, ↓reduceDIte]
    match j, h with
    | 0, _ | 1, _ | 2, _ => rfl
  · simp only [h, ↓reduceDIte]
    rfl

theorem lim_of {j : Nat} (h : j < 3) (x : E) : lim x j = limbW x ⟨j, h⟩ := by
  unfold lim
  simp only [h, ↓reduceDIte]

/-- The words of an array. -/
theorem limbs_at [Kraken.Labels] {d : DataMem} {a : BitVec 64} {xs : List E} (h : EsAt d a xs) : ∀ e < xs.length, ∀ j < 3, WordAt d (limbAt a e j) 8 (lim (xs.getD e 0) j).toNat := fun e he j hj ↦ by
  refine ProverAsm.Transcript.X64Tier.wordAt_of_bytes fun i hi ↦ ?_
  have hl : (xs.flatMap E.toBytes).length = 24 * xs.length := flatMap_length_uniform _ E.toBytes_length xs
  have h1 := inBytes_getElem? xs he hj hi
  have h2 := h.2 (24 * e + (8 * j + i)) (by omega)
  rw [List.getElem?_eq_getElem (by omega)] at h1
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc, h2, h1, lim_of hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]
  rfl

/-- An array from its words. -/
theorem esAt_limbs [Kraken.Labels] {d : DataMem} {a : BitVec 64} {xs : List E} (hw : NoWrap a (24 * xs.length)) (h : ∀ e < xs.length, ∀ j < 3, WordAt d (limbAt a e j) 8 (lim (xs.getD e 0) j).toNat) : EsAt d a xs := by
  refine ⟨hw, bytesAt_of_get? fun q hq ↦ ?_⟩
  rw [flatMap_length_uniform _ E.toBytes_length xs] at hq
  have hq' : 24 * (q / 24) + (8 * (q % 24 / 8) + q % 8) = q := by omega
  have he : q / 24 < xs.length := by omega
  have key := inBytes_getElem? xs he (show q % 24 / 8 < 3 by omega) (show q % 8 < 8 by omega)
  have hb := known_word (d := { dmem := d }) (h (q / 24) he (q % 24 / 8) (by omega)) (i := q % 8) (by omega)
  have hb : d.get? (limbAt a (q / 24) (q % 24 / 8) + BitVec.ofNat 64 (q % 8)) = _ := hb
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc, hq'] at hb
  rw [hq'] at key
  rw [hb, key, lim_of (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]
  rfl

/-- One element's three words. -/
theorem const_limbs [Kraken.Labels] {d : DataMem} {a : BitVec 64} {c : E} (hw : NoWrap a 24) (h : BytesAt d a c.toBytes) : ∀ j < 3, WordAt d (a + BitVec.ofNat 64 (8 * j)) 8 (lim c j).toNat := fun j hj ↦ by
  have := limbs_at (xs := [c]) ⟨hw, by simpa using h⟩ 0 Nat.one_pos j hj
  rwa [show limbAt a 0 j = a + BitVec.ofNat 64 (8 * j) by unfold limbAt; rw [Nat.mul_zero, Nat.zero_add]] at this

theorem const_bytes [Kraken.Labels] {d : DataMem} {a : BitVec 64} {c : E} (hw : NoWrap a 24) (h : ∀ j < 3, WordAt d (a + BitVec.ofNat 64 (8 * j)) 8 (lim c j).toNat) : BytesAt d a c.toBytes := by
  have := (esAt_limbs (d := d) (a := a) (xs := [c]) hw fun e he j hj ↦ by
    obtain rfl : e = 0 := by simpa using he
    have := h j hj
    rwa [show limbAt a 0 j = a + BitVec.ofNat 64 (8 * j) by unfold limbAt; rw [Nat.mul_zero, Nat.zero_add]]).2
  simpa using this

/-- Products at another place. -/
theorem prodsAt_moved {d d' : DataMem} {a b : BitVec 64} {ps : List (Nat × Nat × E)} (h : ProdsAt d b ps) (hw : NoWrap a (40 * ps.length))
    (hs : ∀ i < 40 * ps.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (b + BitVec.ofNat 64 i)) : ProdsAt d' a ps := by
  refine ⟨hw, fun i hi ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.2 i hi
  have key : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 40 * ps.length → BytesAt d (off b o) bs → BytesAt d' (off a o) bs := fun {o bs} ho hb j hj ↦ by
    have := hb j hj
    unfold off at this ⊢
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this ⊢
    exact (hs _ (by omega)).trans this
  have w8 : ∀ n : UInt64, (LeanVM.Protocol.KeccakHash.wordBytes n).length = 8 := fun n ↦ by simp [LeanVM.Protocol.KeccakHash.wordBytes]
  exact ⟨⟨h1.1, key (by rw [w8]; omega) h1.2⟩, ⟨h2.1, key (by rw [w8]; omega) h2.2⟩, key (by rw [E.toBytes_length]; omega) h3⟩

/-- Products, and more after them. -/
theorem prodsAt_append {d : DataMem} {a : BitVec 64} {ps qs : List (Nat × Nat × E)} (h : ProdsAt d a ps) (h' : ProdsAt d (a + BitVec.ofNat 64 (40 * ps.length)) qs) (hw : NoWrap a (40 * (ps ++ qs).length)) : ProdsAt d a (ps ++ qs) := by
  refine ⟨hw, fun i hi ↦ ?_⟩
  by_cases hl : i < ps.length
  · simpa only [List.getElem_append_left hl] using h.2 i hl
  · have hl' : i - ps.length < qs.length := by rw [List.length_append] at hi; omega
    have := h'.2 (i - ps.length) hl'
    have e : ∀ o, off (a + BitVec.ofNat 64 (40 * ps.length)) (40 * (i - ps.length) + o) = off a (40 * i + o) := fun o ↦ by
      unfold off
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 40 * ps.length + (40 * (i - ps.length) + o) = 40 * i + o by omega]
    have e0 := e 0
    rw [Nat.add_zero, Nat.add_zero] at e0
    rw [e0, e 8, e 16] at this
    simpa only [List.getElem_append_right (Nat.le_of_not_lt hl)] using this

theorem FormData.keep {d d' : DataMem} {cap : Nat} {cp pp : BitVec 64} {f : BusForm} (h : FormData d cap cp pp f) (hs : OwnSame (formBlocks cp f.coeffs.size pp cap) d d') : FormData d' cap cp pp f := by
  have hl : f.coeffs.toList.length = f.coeffs.size := Array.length_toList
  refine { h with coeffs := ProverAsm.Bus.X64.Sret.esAt_congr h.coeffs fun i hi ↦ hs _ List.mem_cons_self _ (inRange_lt' (by rwa [hl] at hi)), prods := ProverAsm.Bus.X64.Sret.prodsAt_congr h.prods fun i hi ↦ hs (pp, 40 * cap) ?_ _ (inRange_lt' ?_) }
  · have := h.fits
    refine List.mem_cons_of_mem _ ?_
    unfold prodBlock
    rw [ite_eq_right (show ¬ cap = 0 by omega)]
    exact List.mem_singleton.mpr rfl
  · have := h.fits
    simp only
    omega

theorem mem_prodBlock {p : BitVec 64} {c : Nat} {b : BitVec 64 × Nat} (h : b ∈ prodBlock p c) : c ≠ 0 ∧ b = (p, 40 * c) := by
  unfold prodBlock at h
  split at h
  · exact absurd h List.not_mem_nil
  · exact ⟨‹_›, List.mem_singleton.mp h⟩

end

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
