module

public import ProverAsm.Bus.X64.Sort.QsK.SsLeaf

/-!
# The small sort inlined in a quicksort: what its steps in the frame's top share

The insertions' and the merge's steps (`QsK.SsUU`, `QsK.SsRng`) on runs of pairs: one appended (`run_snoc`), one or
two set (`run_set`, `run_set2`), one read (`run_get`). Their cuts' regions: `Parts D` and apart, for a cut with none,
one or two regions past the frame's top (`parts_of`, `hap_zero`, `hap_one`, `hap_two`). The ghosts an edge sets, read
from its check (`gOf_of`), and the code's arithmetic on them.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.Ss

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs
open ProverAsm.Bus.X64.Sort.SmallP (regions_of)

set_option Elab.async false

@[expose] public section

/-! ## Runs of pairs -/

/-- A byte no range of `lim` covers. -/
theorem not_lim [Kraken.Labels] {E : Env} {lim : List (Nat × Nat × Nat)} {p : BitVec 64}
    (h : ∀ q ∈ lim, ∀ b n, E.regions[q.1]? = some (b, n) → p.toNat < b.toNat + q.2.1 ∨ b.toNat + q.2.2 ≤ p.toNat) :
    ¬InLim E lim p := fun ⟨q, hq, b, n, hb, h1, h2⟩ => by rcases h q hq b n hb with h | h <;> omega

/-- A run of pairs, one more at its end. -/
theorem run_snoc {d : DataMem} {a : BitVec 64} {M : List T} {x : T} (hv : ElemsAt PairAt 16 d a M)
    (hx : PairAt d (el a M.length) x) : ElemsAt PairAt 16 d a (M ++ [x]) :=
  ElemsAt.append.mpr ⟨hv, fun j hj => by
    obtain rfl : j = 0 := by simp at hj; omega
    simpa [off] using hx⟩

/-- A run's element `j` set. -/
theorem run_set {d d' : DataMem} {a : BitVec 64} {M : List T} {j : Nat} {x : T} (hv : ElemsAt PairAt 16 d a M)
    (hx : PairAt d' (el a j) x) (hnw : a.toNat + 16 * M.length < 2 ^ 64)
    (he : ∀ p : BitVec 64, a.toNat ≤ p.toNat → p.toNat < a.toNat + 16 * M.length →
      (p.toNat < a.toNat + 16 * j ∨ a.toNat + 16 * j + 16 ≤ p.toNat) → d'.get? p = d.get? p) :
    ElemsAt PairAt 16 d' a (M.set j x) :=
  ElemsAt.set pairAt_local hv hx fun t ht hout => he _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
    (by rw [toNat_add_ofNat _ _ (by omega)]; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)

/-- A run of pairs, two elements set. -/
theorem run_set2 {d d' : DataMem} {a : BitVec 64} {M : List T} {j : Nat} {x y : T} (hv : ElemsAt PairAt 16 d a M)
    (hx : PairAt d' (el a j) x) (hy : PairAt d' (el a (j + 1)) y) (hnw : a.toNat + 16 * M.length < 2 ^ 64)
    (he : ∀ p : BitVec 64, a.toNat ≤ p.toNat → p.toNat < a.toNat + 16 * M.length →
      (p.toNat < a.toNat + 16 * j ∨ a.toNat + 16 * j + 32 ≤ p.toNat) → d'.get? p = d.get? p) :
    ElemsAt PairAt 16 d' a ((M.set (j + 1) y).set j x) := by
  intro t ht
  simp only [List.length_set] at ht
  by_cases h1 : t = j
  · subst h1; rw [List.getElem_set_self]; exact hx
  rw [List.getElem_set_ne (Ne.symm h1)]
  by_cases h2 : t = j + 1
  · subst h2; rw [List.getElem_set_self]; exact hy
  rw [List.getElem_set_ne (Ne.symm h2)]
  have hjl : 16 * t + 16 ≤ 16 * M.length := by omega
  refine pairAt_local _ _ _ _ (hv t ht) fun u hu => ?_
  rw [off, addr_add]
  apply he <;> rw [toNat_add_ofNat _ _ (by omega)] <;> omega

/-- A run's element, by `getD`. -/
theorem run_get {d : DataMem} {a : BitVec 64} {M : List T} (hv : ElemsAt PairAt 16 d a M) {j : Nat}
    (hj : j < M.length) : PairAt d (el a j) (M.getD j default) := by
  rw [getD_eq hj]; exact hv j hj

/-! ## The regions of the frame's top's cuts -/

section
variable [Host] {Le : T → T → Prop} {rt : Runtime} {S L D : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- `Parts` of a cut from its regions past the frame's top. -/
theorem parts_of {pre : List T} {c : Cut2} {g : Nat → BitVec 64} {rest : List (Nat × Nat)}
    (hrs : c.rs = (17, 56) :: rest)
    (h : ∀ q ∈ rest, 0 < q.2 ∧ (InCur xs m0 pre (g q.1) q.2 ∨ InScr D m0 (g q.1) q.2)) : Parts D xs m0 pre c g := by
  intro r hr b n hb
  obtain ⟨p, hp, rfl, rfl⟩ := regions_of hb
  rw [hrs] at hp
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [List.getElem?_cons_succ] at hp
  exact h p (List.mem_of_getElem? hp)

/-- `Parts` of a cut with none past the frame's top. -/
theorem parts_zero {pre : List T} {c : Cut2} (hrs : c.rs = [(17, 56)]) (g : Nat → BitVec 64) : Parts D xs m0 pre c g :=
  parts_of hrs (fun q hq => by cases hq)

/-- A part of `cur` and one of the scratch's area are apart. -/
theorem apart_cs (hpre : Pre Le rt S L σ xs m0) (hS : 848 ≤ S) {pre : List T} {b b2 : BitVec 64} {n n2 : Nat}
    (h1 : InCur xs m0 pre b n) (h2 : InScr D m0 b2 n2) (hD : D ≤ 848 := by decide) :
    Apart b n b2 n2 ∧ Apart b2 n2 b n := by
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  unfold InCur at h1
  unfold InScr at h2
  unfold Apart
  omega

omit [Host] in
/-- The regions of a cut with none past the frame's top. -/
theorem hap_zero {c : Cut2} (hrs : c.rs = [(17, 56)]) (g : Nat → BitVec 64) :
    ∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 → (c.regions g)[r]? = some (b, n) →
      (c.regions g)[r2]? = some (b2, n2) → (r ∉ c.ro ∨ r2 ∉ c.ro) → Apart b n b2 n2 := by
  intro r r2 b n b2 n2 h1 _ _ hb _ _
  have l1 := regions_lt (B := c.toCut) hb
  rw [show c.toCut.rs = c.rs from rfl, hrs] at l1
  simp only [List.length_cons, List.length_nil] at l1
  omega

omit [Host] in
/-- The regions of a cut with one past the frame's top. -/
theorem hap_one {c : Cut2} {q : Nat × Nat} (hrs : c.rs = [(17, 56), q]) (g : Nat → BitVec 64) :
    ∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 → (c.regions g)[r]? = some (b, n) →
      (c.regions g)[r2]? = some (b2, n2) → (r ∉ c.ro ∨ r2 ∉ c.ro) → Apart b n b2 n2 := by
  intro r r2 b n b2 n2 h1 h2 hne hb hb2 _
  have l1 := regions_lt (B := c.toCut) hb
  have l2 := regions_lt (B := c.toCut) hb2
  rw [show c.toCut.rs = c.rs from rfl, hrs] at l1 l2
  simp only [List.length_cons, List.length_nil] at l1 l2
  omega

/-- The regions of a cut with two past the frame's top, one in `cur` and one in the scratch's area. -/
theorem hap_two (hpre : Pre Le rt S L σ xs m0) (hS : 848 ≤ S) {pre : List T} {c : Cut2} {q1 q2 : Nat × Nat}
    (hrs : c.rs = [(17, 56), q1, q2]) {g : Nat → BitVec 64} (h1 : InCur xs m0 pre (g q1.1) q1.2)
    (h2 : InScr D m0 (g q2.1) q2.2) (hD : D ≤ 848 := by decide) :
    ∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 → (c.regions g)[r]? = some (b, n) →
      (c.regions g)[r2]? = some (b2, n2) → (r ∉ c.ro ∨ r2 ∉ c.ro) → Apart b n b2 n2 := by
  intro r r2 b n b2 n2 hr1 hr2 hne hb hb2 _
  have ap := apart_cs hpre hS h1 h2 hD
  have l1 := regions_lt (B := c.toCut) hb
  have l2 := regions_lt (B := c.toCut) hb2
  rw [show c.toCut.rs = c.rs from rfl, hrs] at l1 l2
  simp only [List.length_cons, List.length_nil] at l1 l2
  rw [Cut.regions_get, hrs] at hb hb2
  rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl <;> rcases (show r2 = 1 ∨ r2 = 2 by omega) with rfl | rfl
  · exact absurd rfl hne
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb hb2
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨rfl, rfl⟩ := hb2
    exact ap.1
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb hb2
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨rfl, rfl⟩ := hb2
    exact ap.2
  · exact absurd rfl hne

end

/-! ## The ghosts and the code's arithmetic -/

/-- The ghosts an edge sets, from its check. -/
theorem gOf_of [Kraken.Labels] {σ' l : List (Nat × Sym)} (h : gsOk σ' l = true) {j : Nat} {x : Sym} (hj : (j, x) ∈ l)
    (E : Env) : gOf σ' E j = x.eval E := by
  unfold gOf; rw [sv_of_gsOk h hj]

/-- `16 + (x + (-16 + y)) = x + y`. -/
theorem add16m (x y : BitVec 64) :
    BitVec.ofNat 64 16 + (x + (BitVec.ofNat 64 m16 + y)) = x + y := by
  rw [← BitVec.add_assoc x, BitVec.add_comm x, BitVec.add_assoc (BitVec.ofNat 64 m16),
    ← BitVec.add_assoc (BitVec.ofNat 64 16), show BitVec.ofNat 64 16 + BitVec.ofNat 64 m16 = 0#64 by decide,
    BitVec.zero_add]

theorem ofInt16 : BitVec.ofInt 64 16 = BitVec.ofNat 64 16 := rfl
theorem ofInt0 (x : BitVec 64) : x + BitVec.ofInt 64 0 = x := BitVec.add_zero x

/-- `16 p - 16`. -/
theorem m16_sh {p : Nat} (hp : 1 ≤ p) : BitVec.ofNat 64 m16 + BitVec.ofNat 64 (16 * p) = BitVec.ofNat 64 (16 * (p - 1)) := by
  rw [show 16 * p = 16 * (p - 1) + 16 by omega, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 (16 * (p - 1))),
    ← BitVec.add_assoc, show BitVec.ofNat 64 m16 + BitVec.ofNat 64 16 = 0#64 by decide, BitVec.zero_add]

/-- `16 x` of `x`'s low `32` bits. -/
theorem ev_sh4w [Kraken.Labels] {E : Env} {x : Sym} {v : Nat} (hx : x.eval E = BitVec.ofNat 64 v) (hv : v < 2 ^ 28) :
    (sh4w x).eval E = BitVec.ofNat 64 (16 * v) := by
  show BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 (x.eval E)) (BitVec.ofNat 64 4) = _
  rw [hx]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, show shiftCount .W32 (BitVec.ofNat 64 4) = 4 from rfl]
  omega

end

end ProverAsm.Bus.X64.Sort.QsK.Ss
