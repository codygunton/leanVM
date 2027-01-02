import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.ColValues
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Room
import ProverAsm.Heavy

/-!
# A `Vec` of claims in memory, and its growth

`ClaimsIn.app`: the claims of a `Vec` whose bytes are at a new place, and the claims written after them. `item_words`: a claim from its seven words.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Shim.ProveJoin.BusTables
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance
open ProverAsm.Statement.Bus (EsAt VecEAt)
open ProverAsm.Bus.X64.BodyKit (OwnSame inRange_lt')
open ProverAsm.Bus.X64.ProductsInto (limbW)
open LeanVM.Parameters LeanVM.Protocol.Verifier

section
variable {d d' : DataMem} {own own' : List (BitVec 64 × Nat)}

theorem usize_move {a b : BitVec 64} {n : Nat} (h : UsizeAt d a n) (hs : ∀ i < 8, d'.get? (b + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : UsizeAt d' b n :=
  ProverAsm.Bus.X64.usizeAt_of_wordAt (WordAt.of_bytes (ProverAsm.Bus.X64.wordAt_of_usizeAt h) hs) h.1

/-- **A claim whose 56 bytes are copied**, its point's block as it was. -/
theorem item_move {a b : BitVec 64} {c : ColumnClaim} (h : ColumnClaimAt d a c ∧ VecHeld own d a c.point) (ho : ∀ x ∈ own, x ∈ own') (hs : OwnSame own d d') (hb : ∀ i < 56, d'.get? (b + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    ColumnClaimAt d' b c ∧ VecHeld own' d' b c.point := by
  obtain ⟨⟨-, c2, c3⟩, p, ⟨⟨cap, v1, v2, v3, v4⟩, e⟩, hh⟩ := h
  have part : ∀ {o n : Nat}, o + n ≤ 56 → ∀ i < n, d'.get? (off b o + BitVec.ofNat 64 i) = d.get? (off a o + BitVec.ofNat 64 i) := fun ho i hi ↦ by rw [off_add, off_add]; exact hb _ (by omega)
  have V : VecEAt d' b p c.point := ⟨⟨cap, usize_move v1 fun i hi ↦ hb i (by omega), usize_move v2 (part (by omega)), usize_move v3 (part (by omega)), v4⟩, ProverAsm.Bus.X64.Sret.esAt_congr e (held_same hh hs)⟩
  refine ⟨⟨⟨p, V⟩, usize_move c2 (part (by omega)), fun i hi ↦ ?_⟩, p, V, held_sub hh ho⟩
  have h24 : i < 24 := by rwa [NativeProver.Transcript.length_toBytes] at hi
  exact (part (o := 32) (n := 24) (by omega) i h24).trans (c3 i hi)

/-- **A claim from its words.** -/
theorem item_words {a q : BitVec 64} {pt : List E} {col : Nat} {v : E} (w0 : WordAt d a 8 pt.length) (w1 : WordAt d (a + BitVec.ofNat 64 8) 8 q.toNat) (w2 : WordAt d (a + BitVec.ofNat 64 16) 8 pt.length) (w3 : WordAt d (a + BitVec.ofNat 64 24) 8 col)
    (w4 : BytesAt d (a + BitVec.ofNat 64 32) v.toBytes) (hc : col < 2 ^ 64) (hq : q ≠ 0 ∧ q.toNat % 8 = 0) (hn : pt.length < 2 ^ 63) (he : EsAt d q pt) (hh : Held own q (24 * pt.length)) : ColumnClaimAt d a ⟨col, pt, v⟩ ∧ VecHeld own d a pt := by
  have V : VecEAt d a q pt := ⟨⟨pt.length, ProverAsm.Bus.X64.usizeAt_of_wordAt w0 (by omega), ProverAsm.Bus.X64.usizeAt_of_wordAt w1 q.isLt, ProverAsm.Bus.X64.usizeAt_of_wordAt w2 (by omega), le_rfl, hn, hq⟩, he⟩
  exact ⟨⟨⟨q, V⟩, ProverAsm.Bus.X64.usizeAt_of_wordAt w3 hc, w4⟩, q, V, hh⟩

/-- **More claims**: the old ones' bytes are at `cb'`, and `l` is written after them. -/
theorem ClaimsIn.app {p p' cb cb' : BitVec 64} {cap cap' : Nat} {cs l : List ColumnClaim} (h : ClaimsIn own d p cb cap cs) (ho : ∀ x ∈ own, x ∈ own') (hs : OwnSame own d d') (hb : ∀ i < 56 * cs.length, d'.get? (cb' + BitVec.ofNat 64 i) = d.get? (cb + BitVec.ofNat 64 i))
    (w0 : WordAt d' p' 8 cap') (w1 : WordAt d' (p' + BitVec.ofNat 64 8) 8 cb'.toNat) (w2 : WordAt d' (p' + BitVec.ofNat 64 16) 8 (cs.length + l.length)) (hc : cs.length + l.length ≤ cap') (hc' : cap' < 2 ^ 64) (hp : cb' ≠ 0 ∧ cb'.toNat % 8 = 0)
    (hl : ∀ i (hi : i < l.length), ColumnClaimAt d' (off cb' (56 * (cs.length + i))) l[i] ∧ VecHeld own' d' (off cb' (56 * (cs.length + i))) l[i].point) : ClaimsIn own' d' p' cb' cap' (cs ++ l) := by
  refine ⟨ProverAsm.Bus.X64.usizeAt_of_wordAt w0 hc', ProverAsm.Bus.X64.usizeAt_of_wordAt w1 cb'.isLt, ProverAsm.Bus.X64.usizeAt_of_wordAt (by rw [List.length_append]; exact w2) (by rw [List.length_append]; omega), by rw [List.length_append]; exact hc, hp, fun i hi ↦ ?_⟩
  by_cases h1 : i < cs.length
  · rw [List.getElem_append_left h1]
    refine item_move (h.items i h1) ho hs fun j hj ↦ ?_
    rw [off_add, off_add]
    exact hb _ (by omega)
  · have h2 : i - cs.length < l.length := by rw [List.length_append] at hi; omega
    have := hl (i - cs.length) h2
    rw [List.getElem_append_right (by omega)]
    rwa [show cs.length + (i - cs.length) = i by omega] at this

/-- **The claims in a later memory.** -/
theorem ClaimsIn.keep {p cb : BitVec 64} {cap : Nat} {cs : List ColumnClaim} (h : ClaimsIn own d p cb cap cs) (ho : ∀ x ∈ own, x ∈ own') (hs : OwnSame own d d') (hb : ∀ i < 56 * cs.length, d'.get? (cb + BitVec.ofNat 64 i) = d.get? (cb + BitVec.ofNat 64 i))
    (hf : ∀ i < 24, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : ClaimsIn own' d' p cb cap cs := by
  have part : ∀ {o n : Nat}, o + n ≤ 24 → ∀ i < n, d'.get? (off p o + BitVec.ofNat 64 i) = d.get? (off p o + BitVec.ofNat 64 i) := fun ho i hi ↦ by rw [off_add]; exact hf _ (by omega)
  refine ⟨usize_move h.capW fun i hi ↦ hf i (by omega), usize_move h.buf (part (by omega)), usize_move h.len (part (by omega)), h.le, h.ptr, fun i hi ↦ item_move (h.items i hi) ho hs fun j hj ↦ ?_⟩
  rw [off_add]
  exact hb _ (by omega)

end

/-! ## Conditions -/

section
variable [Kraken.Labels] {E : Env}

theorem ad_nat {a b : Sym} {x y : Nat} (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y) : (ad a b).eval E = BitVec.ofNat 64 (x + y) := by
  rw [ad_eval, ha, hb, BitVec.ofNat_add]

theorem ml_nat {a : Sym} {x n : Nat} (ha : a.eval E = BitVec.ofNat 64 x) : (ml a n).eval E = BitVec.ofNat 64 (x * n) := by
  show BinOp.mul.apply .W64 (a.eval E) (BitVec.ofNat 64 n) = _
  rw [ha, mul_nat]

theorem ult_nat {a b : Sym} {x y : Nat} {t : Bool} (h : (SBool.cmp .ult .W64 a b).eval E = t) (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : t = true ↔ x < y := by
  rw [ult_iff h, ha, hb, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem isE_nat {a b : Sym} {x y : Nat} {t : Bool} (h : (isE a b).eval E = t) (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : t = true ↔ x = y := by
  rw [isE_iff h, ha, hb]
  refine ⟨fun e ↦ ?_, fun e ↦ by rw [e]⟩
  have := congrArg BitVec.toNat e
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

theorem not_eval {b : SBool} {t : Bool} (h : (SBool.not b).eval E = t) : b.eval E = !t := by
  have h : (!(b.eval E)) = t := h
  rw [← h, Bool.not_not]

/-- `a ≤ b`, as the code tests it. -/
theorem ule_nat {a b : Sym} {x y : Nat} {t : Bool} (h : (SBool.or (.cmp .ult .W64 a b) (isE a b)).eval E = t) (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : t = true ↔ x ≤ y := by
  have h : ((SBool.cmp .ult .W64 a b).eval E || (isE a b).eval E) = t := h
  have h1 := ult_nat (E := E) rfl ha hb hx hy
  have h2 := isE_nat (E := E) rfl ha hb hx hy
  rw [← h, Bool.or_eq_true, h1, h2]
  omega

end

#guard_axioms ClaimsIn.app
#guard_axioms ClaimsIn.keep
#guard_axioms item_words

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
