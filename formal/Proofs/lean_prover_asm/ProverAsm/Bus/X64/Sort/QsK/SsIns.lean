module

public import ProverAsm.Bus.X64.Sort.QsK.SsLeaf

/-!
# The small sort inlined in a quicksort: what its steps in the frame's top share

The insertions' and the merge's steps (`QsK.SsUU`, `QsK.SsRng`) on runs of pairs: one appended (`run_snoc`), one or
two set (`run_set`, `run_set2`), one read (`run_get`). Their cuts' regions: `Parts D` and apart, for a cut with none,
one or two regions past the frame's top (`parts_of`, `hap_zero`, `hap_one`, `hap_two`). The ghosts an edge sets, read
from its check (`gOf_of`, `e17_of`), and the code's arithmetic on them. The merge's start (`pmg_start`): the halves
sorted in the scratch (`halves_of`), no step from either end (`ends_zero`).
-/

namespace ProverAsm.Bus.X64.Sort.QsK.Ss

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs
open ProverAsm.Bus.X64.Sort.SmallP (regions_of hl srcL srcR lT rT mT out lT_length rT_length mT_length)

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

/-- The scratch's word `j`, at RSP plus a literal. -/
theorem ev_spW [Kraken.Labels] {m0 : MachineData} {E : Env} {j : Nat} (hj : j < 8)
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56)) :
    (Sym.ptr 0 (-776 + 8 * (j : Int))).eval E = sp m0 + BitVec.ofInt 64 (8 * (j : Int)) := by
  rw [ev_ptr h0, ← sp_eq, BitVec.add_assoc]
  congr 1
  interval_cases j <;> decide

/-- **A pair stored as a comparison chooses**: the pair at region `x`'s base if `c`, else at `y`'s. -/
theorem put_sel [Kraken.Labels] {E : Env} {Sy : SState} {d : MachineData} (hm : Match E Sy d) {r o n : Nat}
    {b : BitVec 64} (hr : E.regions[r]? = some (b, n)) {c : SBool} {x y : Nat}
    (hc : SmallP.cpB Sy r o 16 (selW c x y) = true) (hon : o + 16 ≤ n) {X Y : T} {bx b' : BitVec 64} {nx ny : Nat}
    (hx : E.regions[x]? = some (bx, nx)) (hy : E.regions[y]? = some (b', ny)) (hX : PairAt E.mem0 bx X)
    (hY : PairAt E.mem0 b' Y) : PairAt d.dmem (b + BitVec.ofNat 64 o) (if c.eval E then X else Y) := by
  refine SmallP.put_elem pairAt_moves pairAt_mapped hm hr (src := selW c x y) hc hon (r' := if c.eval E then x else y)
    (o' := 0)
    (fun w _ => by show (if c.eval E then _ else _) = _; split <;> rfl) ?_
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  cases c.eval E
  · show PairAt E.mem0 (E.base y) Y; rw [Env.base_eq hy]; exact hY
  · show PairAt E.mem0 (E.base x) X; rw [Env.base_eq hx]; exact hX

/-- One pair at `a`. -/
theorem run_one {d : DataMem} {a : BitVec 64} {x : T} (hx : PairAt d a x) : ElemsAt PairAt 16 d a [x] :=
  run_snoc (M := []) (fun i hi => absurd hi (by simp)) (by simpa [el] using hx)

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

/-- A run's elements `j1` and `j2` set. -/
theorem run_set_two {d d' : DataMem} {a : BitVec 64} {M : List T} {j1 j2 : Nat} {x y : T}
    (hv : ElemsAt PairAt 16 d a M) (hx : PairAt d' (el a j1) x) (hy : PairAt d' (el a j2) y)
    (hnw : a.toNat + 16 * M.length < 2 ^ 64)
    (he : ∀ p : BitVec 64, a.toNat ≤ p.toNat → p.toNat < a.toNat + 16 * M.length →
      (p.toNat < a.toNat + 16 * j1 ∨ a.toNat + 16 * j1 + 16 ≤ p.toNat) →
      (p.toNat < a.toNat + 16 * j2 ∨ a.toNat + 16 * j2 + 16 ≤ p.toNat) → d'.get? p = d.get? p) :
    ElemsAt PairAt 16 d' a ((M.set j1 x).set j2 y) := by
  intro t ht
  simp only [List.length_set] at ht
  by_cases h2 : t = j2
  · subst h2; rw [List.getElem_set_self]; exact hy
  rw [List.getElem_set_ne (Ne.symm h2)]
  by_cases h1 : t = j1
  · subst h1; rw [List.getElem_set_self]; exact hx
  rw [List.getElem_set_ne (Ne.symm h1)]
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

/-- An edge's ghost `17`, the frame's base, kept. -/
theorem e17_of [Host] {k : Nat} {A B : Cut2} {g : Nat → BitVec 64} {st : MachineState} {Sy : SState}
    (hok : edgeOk2 (σOf B Sy) A B 1 Sy (limOf A) = true) : gOf (σOf B Sy) (A.envAt k g st.data) 17 = g 17 := by
  show (sv _ 17).eval _ = _; rw [sv_low2 hok (by decide)]; rfl

/-- An element `16` on: the one before. -/
theorem pred_el {x s : BitVec 64} {j : Nat} (h : x + BitVec.ofNat 64 16 = el s j) (hj : 1 ≤ j) : x = el s (j - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h' : x + BitVec.ofNat 64 16 + BitVec.ofNat 64 m16 = el s j + BitVec.ofNat 64 16 + BitVec.ofNat 64 m16 := by
    rw [h, el_succ]
  rwa [BitVec.add_assoc, BitVec.add_assoc (el s j), show BitVec.ofNat 64 16 + BitVec.ofNat 64 m16 = 0#64 by decide,
    BitVec.add_zero, BitVec.add_zero] at h'

theorem gsOk_append {σ' l1 l2 : List (Nat × Sym)} (h : gsOk σ' (l1 ++ l2) = true) : gsOk σ' l1 = true ∧ gsOk σ' l2 = true := by
  simpa [gsOk, List.all_append] using h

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

/-- `a - b` of words. -/
theorem ofNat_sub_le {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega)]
  omega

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

/-! ## The merge's start -/

section
variable [Kraken.Labels] (key : T → Nat) {m0 : MachineData} {pre cur : List T} {d : MachineData}

omit [Kraken.Labels] in
/-- The halves sorted in the scratch: the left half's `SL`, the right's `RS` after it. -/
theorem halves_of {SL RS : List T} (hp1 : SL.Perm (srcL cur)) (hs1 : SL.Pairwise fun x y => key x ≤ key y)
    (hv1 : EAt d (sp m0) SL) (hp2 : RS.Perm (srcR cur)) (hs2 : RS.Pairwise fun x y => key x ≤ key y)
    (hv2 : EAt d (el (sp m0) (hl cur)) RS) : SsF.Halves key m0 cur d (SL ++ RS) := by
  have hh : hl cur = cur.length / 2 := rfl
  have e1 : SL.length = hl cur := by rw [hp1.length_eq]; simp only [srcL, List.length_take]; omega
  have e2 : RS.length = cur.length - hl cur := by rw [hp2.length_eq]; simp only [srcR, List.length_drop]
  refine ⟨by simp only [List.length_append]; omega, ?_, ?_, ?_, ?_, ElemsAt.append.mpr ⟨hv1, ?_⟩⟩
  · rw [List.take_left' e1]; exact hp1
  · rw [List.take_left' e1]; exact hs1
  · rw [List.drop_left' e1]; exact hp2
  · rw [List.drop_left' e1]; exact hs2
  · rw [e1]; exact hv2

omit [Kraken.Labels] in
/-- No step from either end: the slice `cur` itself. -/
theorem ends_zero {W : List T} (hWl : W.length = cur.length) (hv : EAt d (SsF.vC m0 pre) cur) :
    SsF.Ends key m0 pre cur W 0 0 0 (hl cur) (cur.length - hl cur) cur d := by
  have hh : hl cur ≤ W.length := by rw [hWl]; exact Nat.div_le_self _ _
  have hmL := mT_length key (L := W) hh
  have hoL : (out key W (hl cur)).length = cur.length := by rw [out, List.length_map, hmL, hWl]
  refine ⟨Nat.zero_le _, le_rfl, Nat.zero_le _, le_rfl, ?_, ?_, rfl, by simp, ?_, hv⟩
  · simp only [List.drop_zero, mT, hWl]
  · rw [Nat.sub_zero, List.take_of_length_le (by rw [hmL, hWl]), List.take_of_length_le (by rw [lT_length]),
      List.take_of_length_le (by rw [rT_length]), mT, hWl]
  · rw [Nat.sub_zero, List.drop_of_length_le le_rfl, List.drop_of_length_le (by rw [hoL])]

/-- **The merge's start**: the halves sorted in the scratch, `cur` in place; the fronts at the halves' firsts, the
backs `16` below their ends, the output's ends at `cur`'s, `h` steps left. -/
theorem pmg_start {Le : T → T → Prop} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List T} {σc : RtState}
    {g : Nat → BitVec 64} (hb : SsF.Base Le rt S σ xs m0 σc pre cur d) (hg : SsF.Gs m0 pre cur g)
    (h2 : 2 ≤ cur.length) (hv : EAt d (SsF.vC m0 pre) cur) {SL RS : List T} (hp1 : SL.Perm (srcL cur))
    (hs1 : SL.Pairwise fun x y => key x ≤ key y) (hv1 : EAt d (sp m0) SL) (hp2 : RS.Perm (srcR cur))
    (hs2 : RS.Pairwise fun x y => key x ≤ key y) (hv2 : EAt d (el (sp m0) (hl cur)) RS)
    (g36 : g 36 = sp m0) (g35 : g 35 = el (sp m0) (hl cur)) (g39 : g 39 + BitVec.ofNat 64 16 = el (sp m0) (hl cur))
    (g38 : g 38 + BitVec.ofNat 64 16 = el (sp m0) cur.length) (g37 : g 37 = SsF.vC m0 pre)
    (g40 : g 40 = el (SsF.vC m0 pre) (cur.length - 1)) (g41 : g 41 = BitVec.ofNat 64 (hl cur)) :
    SsF.PMg Le key rt S σ xs m0 σc pre cur g d := by
  have hh : hl cur = cur.length / 2 := rfl
  have hW := halves_of key hp1 hs1 hv1 hp2 hs2 hv2
  refine ⟨hb, hg, h2, SL ++ RS, 0, 0, 0, hl cur, cur.length - hl cur, cur, hW, by omega,
    ends_zero key hW.1 hv, by rw [el_zero]; exact g36, by rw [Nat.add_zero]; exact g35, g39,
    by rw [Nat.add_sub_cancel' (by omega)]; exact g38, by rw [el_zero]; exact g37, by rw [Nat.sub_zero]; exact g40,
    by rw [Nat.sub_zero]; exact g41⟩

end

/-- At `ss`, unpacked. -/
theorem pss_elim [Host] {Le : T → T → Prop} {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List T}
    {m0 : MachineData} {g : Nat → BitVec 64} (hpre : Pre Le rt S L σ xs m0) {d : MachineData}
    (h : PSs Le rt S σ xs m0 g d) :
    ∃ σc pre cur, d.df = false ∧ cur.length < 33 ∧ RtNow 16 rt S σ xs m0 σc d ∧
      EAt d (reg m0 .rdi) pre ∧ EAt d (SsF.vC m0 pre) cur ∧ (pre ++ cur).Perm xs ∧ Model.Sort.Done Le pre cur ∧
      g 20 = SsF.vC m0 pre ∧ g 21 = BitVec.ofNat 64 cur.length := by
  obtain ⟨hdf, h33, σc, pre, cur, hrt, hv, hp, hd, h20, h21⟩ := h
  have hlb := len_bound hpre
  have hl : pre.length + cur.length = xs.length := by simpa using hp.length_eq
  have h33' : cur.length < 33 := by
    rw [h21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h33
    exact h33
  obtain ⟨h1, h2⟩ := ElemsAt.append.mp hv
  exact ⟨σc, pre, cur, hdf, h33', hrt, h1, by simpa [SsF.vC, off] using h2, hp, hd, h20, h21⟩

/-- An insertion step `8`: the first `8` a sorted permutation `Y`. -/
theorem ins8 {key : T → Nat} {src Y : List T} (h8 : 8 ≤ src.length) (hY : Y.Perm (src.take 8))
    (hs : Y.Pairwise fun x y => key x ≤ key y) : SmallP.Ins key src (Y ++ src.drop 8) 8 := by
  have hl : Y.length = 8 := by rw [hY.length_eq, List.length_take]; omega
  have ht : (Y ++ src.drop 8).take 8 = Y := List.take_left' hl
  exact ⟨by simp only [List.length_append, hl, List.length_drop]; omega, List.drop_left' hl, by rw [ht]; exact hY,
    by rw [ht]; exact hs⟩

/-! ## The inlined `sort4_stable`s: their picks by index -/

/-- A pair's words are words. -/
abbrev Wd (x : T) : Prop := x.1 < 2 ^ 64 ∧ x.2 < 2 ^ 64

theorem ev_ite [Kraken.Labels] {E : Env} (c : SBool) (x y : Sym) :
    (Sym.ite c x y).eval E = if c.eval E then x.eval E else y.eval E := rfl

section
variable (key : T → Nat)

/-- The indices of `a`, `b`, `c`, `d` of the group from `o`, by the key. -/
abbrev nA (cur : List T) (o : Nat) : Nat := if SmallP.ltI key cur (o + 1) o then o + 1 else o
abbrev nB (cur : List T) (o : Nat) : Nat := if SmallP.ltI key cur (o + 1) o then o else o + 1
abbrev nC (cur : List T) (o : Nat) : Nat := if SmallP.ltI key cur (o + 3) (o + 2) then o + 3 else o + 2
abbrev nD (cur : List T) (o : Nat) : Nat := if SmallP.ltI key cur (o + 3) (o + 2) then o + 2 else o + 3

/-- `s4`'s picks by the indices of `a` to `d`. -/
theorem s4_1 (cur : List T) (o : Nat) : (SmallP.s4 (SmallP.ltI key cur) o).1 =
    if SmallP.ltI key cur (nC key cur o) (nA key cur o) then nC key cur o else nA key cur o := by
  simp only [SmallP.s4, nA, nC]

theorem s4_2 (cur : List T) (o : Nat) : (SmallP.s4 (SmallP.ltI key cur) o).2.1 =
    if SmallP.ltI key cur (nC key cur o) (nA key cur o) then nA key cur o else
      if SmallP.ltI key cur (nD key cur o) (nB key cur o) then nC key cur o else nB key cur o := by
  simp only [SmallP.s4, nA, nB, nC, nD]

theorem s4_3 (cur : List T) (o : Nat) : (SmallP.s4 (SmallP.ltI key cur) o).2.2.1 =
    if SmallP.ltI key cur (nD key cur o) (nB key cur o) then nD key cur o else
      if SmallP.ltI key cur (nC key cur o) (nA key cur o) then nB key cur o else nC key cur o := by
  simp only [SmallP.s4, nA, nB, nC, nD]

theorem s4_4 (cur : List T) (o : Nat) : (SmallP.s4 (SmallP.ltI key cur) o).2.2.2 =
    if SmallP.ltI key cur (nD key cur o) (nB key cur o) then nB key cur o else nD key cur o := by
  simp only [SmallP.s4, nB, nD]

variable {key}

theorem nA_le {cur : List T} {o : Nat} : o ≤ nA key cur o ∧ nA key cur o < o + 4 := by unfold nA; split <;> omega
theorem nB_le {cur : List T} {o : Nat} : o ≤ nB key cur o ∧ nB key cur o < o + 4 := by unfold nB; split <;> omega
theorem nC_le {cur : List T} {o : Nat} : o + 2 ≤ nC key cur o ∧ nC key cur o < o + 4 := by
  unfold nC; split <;> omega
theorem nD_le {cur : List T} {o : Nat} : o ≤ nD key cur o ∧ nD key cur o < o + 4 := by unfold nD; split <;> omega

end

theorem ite_notB {α : Type} (c : Bool) (a b : α) : (if (!c) = true then a else b) = if c = true then b else a := by
  cases c <;> rfl

/-- `16 (k - o)` past element `o`. -/
theorem el_off (v : BitVec 64) {o k : Nat} (h : o ≤ k) : el v o + BitVec.ofNat 64 (16 * (k - o)) = el v k := by
  rw [addr_add]; congr 2; omega

theorem toNat16 {k : Nat} (hk : k < 4) : (BitVec.ofNat 64 (16 * k)).toNat = 16 * k := by
  rw [BitVec.toNat_ofNat]; omega

section
variable [Kraken.Labels] {E : Env} {cur : List T} {v : BitVec 64} {r o nr : Nat}
  (hb : E.regions[r]? = some (el v o, nr)) (hv : ElemsAt PairAt 16 E.mem0 v cur) (ho : o + 4 ≤ cur.length)
include hb hv ho

omit [Kraken.Labels] in
/-- Element `o + j` of a group of `cur` at region `r`, its words. -/
theorem wd {j : Nat} (hj : j < 4) : E.load r (16 * j) 8 = BitVec.ofNat 64 (cur.getD (o + j) default).1 ∧
    E.load r (16 * j + 8) 8 = BitVec.ofNat 64 (cur.getD (o + j) default).2 := by
  refine pair_load hb ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, addr_add, ← Nat.mul_add]
  exact hv (o + j) (by omega)

omit [Kraken.Labels] hb in
theorem wd_lt {i : Nat} (hi : i < o + 4) : Wd (cur.getD i default) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact pair_lt (hv i (by omega))

/-- The element at an index `i` of the group, from an index sum. -/
theorem wdx {i : Nat} (hi : o ≤ i) (hi4 : i < o + 4) {c : Nat} {ix : Sym}
    (hix : (ix.eval E).toNat + c = 16 * (i - o)) :
    (kx r c ix 0).eval E = BitVec.ofNat 64 (cur.getD i default).1 ∧
      (kx r c ix 1).eval E = BitVec.ofNat 64 (cur.getD i default).2 := by
  obtain ⟨w0, w1⟩ := wd hb hv ho (j := i - o) (by omega)
  rw [show o + (i - o) = i by omega] at w0 w1
  refine ⟨?_, ?_⟩
  · show E.load r (c + 8 * 0 + (ix.eval E).toNat) 8 = _
    rw [show c + 8 * 0 + (ix.eval E).toNat = 16 * (i - o) by omega]; exact w0
  · show E.load r (c + 8 * 1 + (ix.eval E).toNat) 8 = _
    rw [show c + 8 * 1 + (ix.eval E).toNat = 16 * (i - o) + 8 by omega]; exact w1

end

end

end ProverAsm.Bus.X64.Sort.QsK.Ss
