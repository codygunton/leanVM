module

public import ProverAsm.Bus.X64.LeafFns.Push.Child
public import ProverAsm.Bus.X64.Balance.Build.CoordL
import ProverAsm.Contract.Prove.ImageTransform

/-!
# `leaf::accumulate_form`: the form and the coordinate in memory

- `Es`, `Prs`: the coefficients and the products in their buffers; `es_iff`, `prs_iff`: as the contract has them;
- `FormAt`: a form with its three buffers' words known; `formAt_of`, `FormAt.bus`: from and to `BusFormAt`;
- `child_coord`: a `Sum`'s coordinate `j` at its buffer plus `32 j`, in a memory that keeps the inputs.
-/

namespace ProverAsm.Bus.X64.LeafFns.Form

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Statement.Commit
open ProverAsm.Runtime
open ProverAsm.Statement.Bus (ProdsAt EsAt)
open ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Balance (Coord BusForm)
open ProverAsm.Bus.X64.Balance (toLC toLCs toLCs_length coordAt_toLC)
open ProverAsm.Bus.X64.LeafFns.Push (Sub TCoordsAt.get usize_unique' off_off)
open ProverAsm.Contract.Prove.EntryImage (inRange_base)
open ProverAsm.Bus.X64.LayoutOf.Body (Blk vblk)

@[expose] public section

/-- The coefficients from `cp`. -/
def Es (d : DataMem) (cp : BitVec 64) (cs : Array E) : Prop := ∀ i (h : i < cs.size), BytesAt d (off cp (24 * i)) cs[i].toBytes

/-- A product at `a`. -/
def PrAt (d : DataMem) (a : BitVec 64) (q : Nat × Nat × E) : Prop := UsizeAt d a q.1 ∧ UsizeAt d (off a 8) q.2.1 ∧ BytesAt d (off a 16) q.2.2.toBytes

/-- The products from `pp`. -/
def Prs (d : DataMem) (pp : BitVec 64) (ps : List (Nat × Nat × E)) : Prop := ∀ i (h : i < ps.length), PrAt d (off pp (40 * i)) ps[i]

/-- The coefficients' header: the capacity word, the buffer, the length. -/
structure Hd where
  cc : Nat
  cp : BitVec 64
  n : Nat

/-- What a form's header says. -/
structure HdOk (h : Hd) (f : BusForm) : Prop where
  size : f.coeffs.size = h.n
  le : h.n ≤ h.cc
  lt : h.cc < 2 ^ 63
  ne : h.cp ≠ 0
  al : h.cp.toNat % 8 = 0
  nw : NoWrap h.cp (24 * h.n)

/-- A products' buffer of `cap` entries at `pp` with room for `n`. -/
structure BufOk (pp : BitVec 64) (cap n : Nat) : Prop where
  le : n ≤ cap
  lt : 40 * cap < 2 ^ 63
  ne : pp ≠ 0
  al : pp.toNat % 8 = 0
  nw : NoWrap pp (40 * n)

/-- **The form at `a`**, its coefficients' header `h`, its products in the buffer of `cap` entries at `pp`. -/
structure FormAt (d : DataMem) (a : BitVec 64) (h : Hd) (pp : BitVec 64) (cap : Nat) (f : BusForm) : Prop where
  hd : HdOk h f
  buf : BufOk pp cap f.prods.length
  w0 : UsizeAt d a h.cc
  w1 : UsizeAt d (off a 8) h.cp.toNat
  w2 : UsizeAt d (off a 16) h.n
  w3 : UsizeAt d (off a 24) cap
  w4 : UsizeAt d (off a 32) pp.toNat
  w5 : UsizeAt d (off a 40) f.prods.length
  k : BytesAt d (off a 48) f.constant.toBytes
  es : Es d h.cp f.coeffs
  prs : Prs d pp f.prods

end

public section

variable {d d' : DataMem} {a pp : BitVec 64} {f : BusForm} {h : Hd} {cap : Nat}

theorem flat_len (xs : List E) : (xs.flatMap E.toBytes).length = 24 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.length_append, ih, Push.eBytes_length, List.length_cons]; omega

theorem flat_get : ∀ (xs : List E) (i j : Nat) (hi : i < xs.length), j < 24 → (xs.flatMap E.toBytes)[24 * i + j]? = xs[i].toBytes[j]?
  | x :: xs, 0, j, _, hj => by
    rw [List.flatMap_cons, List.getElem?_append_left (by rw [Push.eBytes_length]; omega)]
    simp
  | x :: xs, i + 1, j, hi, hj => by
    have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [Push.eBytes_length]; omega), Push.eBytes_length, show 24 * (i + 1) + j - 24 = 24 * i + j by omega,
      flat_get xs i j hi' hj]
    rfl

theorem es_of {cp : BitVec 64} {cs : Array E} (h : EsAt d cp cs.toList) : Es d cp cs := fun i hi j hj ↦ by
  have hj' : j < 24 := by rw [Push.eBytes_length] at hj; exact hj
  have h1 := h.2 (24 * i + j) (by rw [flat_len, Array.length_toList]; omega)
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, h1, ← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, flat_get _ i j (by rwa [Array.length_toList]) hj',
    Array.getElem_toList]

theorem of_es {cp : BitVec 64} {cs : Array E} (hn : NoWrap cp (24 * cs.size)) (h : Es d cp cs) : EsAt d cp cs.toList := by
  refine ⟨by rwa [Array.length_toList], fun t ht ↦ ?_⟩
  have ht' : t < 24 * cs.size := by rw [flat_len, Array.length_toList] at ht; exact ht
  have hi : t / 24 < cs.size := by omega
  have h1 := h (t / 24) hi (t % 24) (by rw [Push.eBytes_length]; omega)
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * (t / 24) + t % 24 = t by omega] at h1
  rw [h1, ← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
  have h2 := flat_get cs.toList (t / 24) (t % 24) (by rwa [Array.length_toList]) (by omega)
  rw [show 24 * (t / 24) + t % 24 = t by omega, Array.getElem_toList] at h2
  exact h2.symm

theorem prs_of {ps : List (Nat × Nat × E)} (h : ProdsAt d pp ps) : Prs d pp ps := fun i hi ↦ by
  obtain ⟨h1, h2, h3⟩ := h.2 i hi
  exact ⟨h1, by rw [off_off]; exact h2, by rw [off_off]; exact h3⟩

theorem of_prs {ps : List (Nat × Nat × E)} (hn : NoWrap pp (40 * ps.length)) (h : Prs d pp ps) : ProdsAt d pp ps := ⟨hn, fun i hi ↦ by
  obtain ⟨h1, h2, h3⟩ := h i hi
  rw [off_off] at h2 h3
  exact ⟨h1, h2, h3⟩⟩

/-- **From the contract's form.** -/
theorem formAt_of (hb : BusFormAt d a f) (hp : UsizeAt d (off a 32) pp.toNat) (hc : UsizeAt d (off a 24) cap) (hlt : 40 * cap < 2 ^ 63) :
    ∃ cc cp, UsizeAt d (off a 8) cp.toNat ∧ FormAt d a ⟨cc, cp, f.coeffs.size⟩ pp cap f := by
  obtain ⟨⟨cp, ⟨cc, a0, a1, a2, a3, a4, a5, a6⟩, he⟩, ⟨q, ⟨cap', b0, b1, b2, b3, b4, b5, b6⟩, hq⟩, hk⟩ := hb
  rw [off_off] at b1 b2
  obtain rfl : cap' = cap := usize_unique' b0 hc
  obtain rfl : q = pp := BitVec.eq_of_toNat_eq (usize_unique' b1 hp)
  have hl : f.coeffs.toList.length = f.coeffs.size := Array.length_toList
  rw [hl] at a2 a3
  exact ⟨cc, cp, a1, ⟨rfl, a3, a4, a5, a6, hl ▸ he.1⟩, ⟨b3, hlt, b5, b6, hq.1⟩, a0, a1, a2, b0, b1, b2, hk, es_of he, prs_of hq⟩

/-- **To the contract's form.** -/
theorem FormAt.bus (F : FormAt d a h pp cap f) : BusFormAt d a f := by
  have hl : f.coeffs.toList.length = h.n := Array.length_toList.trans F.hd.size
  refine ⟨⟨h.cp, ⟨h.cc, F.w0, F.w1, by rw [hl]; exact F.w2, by rw [hl]; exact F.hd.le, F.hd.lt, F.hd.ne, F.hd.al⟩, of_es (by rw [F.hd.size]; exact F.hd.nw) F.es⟩,
    ⟨pp, ⟨cap, F.w3, by rw [off_off]; exact F.w4, by rw [off_off]; exact F.w5, F.buf.le, by have := F.buf.lt; omega, F.buf.ne, F.buf.al⟩, of_prs F.buf.nw F.prs⟩, F.k⟩

theorem FormAt.cp_word (F : FormAt d a h pp cap f) : BitVec.ofNat 64 (wordOf d (off a 8) 8) = h.cp := by
  rw [(ProverAsm.Bus.X64.wordAt_of_usizeAt F.w1).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The first 24 bytes of two forms with one header** are the same. -/
theorem FormAt.head (F : FormAt d a h pp cap f) {pp' : BitVec 64} {cap' : Nat} {f' : BusForm} (F' : FormAt d' a h pp' cap' f') {i : Nat} (hi : i < 24) :
    d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) := by
  have key : ∀ {o v}, UsizeAt d (off a o) v → UsizeAt d' (off a o) v → o ≤ i → i < o + 8 → d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) :=
    fun {o v} h1 h2 h3 h4 ↦ by
      have e1 := ProverAsm.Bus.X64.bytes_of_usizeAt h1 (i - o) (by omega)
      have e2 := ProverAsm.Bus.X64.bytes_of_usizeAt h2 (i - o) (by omega)
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show o + (i - o) = i by omega] at e1 e2
      exact e2.trans e1.symm
  have z : off a 0 = a := BitVec.add_zero a
  rcases Nat.lt_or_ge i 8 with h1 | h1
  · exact key (o := 0) (z.symm ▸ F.w0) (z.symm ▸ F'.w0) (Nat.zero_le _) (by omega)
  rcases Nat.lt_or_ge i 16 with h2 | h2
  · exact key (o := 8) F.w1 F'.w1 h1 (by omega)
  · exact key (o := 16) F.w2 F'.w2 h2 (by omega)

/-! ## The coordinate -/

mutual
theorem coordAt_of {d : DataMem} : ∀ {p : BitVec 64} (c : Coord), TCoordAt d p (toLC c) → CoordAt d p c
  | _, .const _, h => h
  | _, .col _, h => h
  | _, .scaled _ _, h => h
  | _, .prod _ _ _, h => h
  | _, .index, h => h
  | _, .publicCol _, h => h
  | _, .sum cs, ⟨h6, q, hv, hnw, hcs⟩ => ⟨h6, q, by rw [toLCs_length] at hv; exact hv, by rw [toLCs_length] at hnw; exact hnw, coordsAt_of cs hcs⟩

theorem coordsAt_of {d : DataMem} : ∀ {p : BitVec 64} (cs : List Coord), TCoordsAt d p (toLCs cs) → CoordsAt d p cs
  | _, [], _ => trivial
  | _, c :: cs, ⟨h1, h2⟩ => ⟨coordAt_of c h1, coordsAt_of cs h2⟩
end

theorem coords_get : ∀ {p : BitVec 64} {cs : List Coord}, CoordsAt d p cs → ∀ {j : Nat} (hj : j < cs.length), CoordAt d (off p (32 * j)) cs[j]
  | p, c :: cs, h, 0, _ => by simpa [off] using h.1
  | p, c :: cs, h, j + 1, hj => by
    have := coords_get h.2 (j := j) (Nat.lt_of_succ_lt_succ hj)
    rwa [off, off, BitVec.add_assoc, ← BitVec.ofNat_add, show 32 + 32 * j = 32 * (j + 1) by omega] at this

/-- **A `Sum`'s coordinate `j`** in a memory that keeps the mapped inputs. -/
theorem child_coord {inputs : BitVec 64 → Prop} {m : DataMem} {a p : BitVec 64} {cs : List Coord}
    (hQ : ∀ d, (∀ q, inputs q → d.get? q = m.get? q) → CoordAt d a (.sum cs)) (hp : UsizeAt m (off a 16) p.toNat) {d : DataMem}
    (hd : ∀ q, inputs q → (m.get? q).isSome → d.get? q = m.get? q) {j : Nat} (hj : j < cs.length) : CoordAt d (off p (32 * j)) cs[j] := by
  have hj' : j < (toLCs cs).length := by rw [toLCs_length]; exact hj
  have h := Push.TCoordAt.child (cs := toLCs cs) (fun d hd ↦ coordAt_toLC (.sum cs) (hQ d hd)) hp hd hj'
  refine coordAt_of _ ?_
  have e : (toLCs cs)[j] = toLC cs[j] := by
    simp only [ProverAsm.Bus.X64.Balance.toLCs_eq_map, List.getElem_map]
  rwa [e] at h

end

#guard_axioms formAt_of
#guard_axioms FormAt.bus
#guard_axioms child_coord

end ProverAsm.Bus.X64.LeafFns.Form
