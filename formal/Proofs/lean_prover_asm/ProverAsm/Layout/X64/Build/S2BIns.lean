module

public import ProverAsm.Layout.X64.Build.S2BSort
public import ProverAsm.Layout.X64.Build.S2BWalksI
public import ProverAsm.Layout.X64.Build.S2BWalksS
public import ProverAsm.Model.Sort.Insert

/-!
# `split_stack` (S2), its placements' sort: the insertion sort

Below `21` pairs `split_stack` sorts them in place (`insertion_sort_shift_left`, inlined): the outer loop at `cO` with
the first `i` pairs sorted; pair
`i` out and the pairs above it one place up, the hole moving down (`cI`, `cI2`, `c1418`; the pairs are `holeAt L h i
y`, `Model.Sort.Insert`); pair `i`
in the hole, and on to `cO` at `i + 1` or to the join.

- `SortAt.two`: the cut's region, two pairs in the pairs' block;
- `ins_keep`, `ins_set`: the pairs across a walk that writes none or one of the two;
- `insEdge`: an edge to a cut of the insertion sort;
- `XO`, `InsAt`, `XI`, `XI2`, `X1418`: the cuts' facts; `ins_done`, `ins_all`: pair `i` in its place.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Sort (IpnsortHoleSpec ElemsAt TripleAt)
open ProverAsm.Model.Sort
open ProverAsm.Model.Witness.Columns (placedCols placedOrder)
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-- A pair as the sort holds it: its column, `variables`, `index`. -/
abbrev Tri : Type := Nat × Nat × Nat

/-- The placed columns' pairs. -/
abbrev trisOf (a : BuildArgs) : List Tri := (placedCols a.layout.placements).map tri

section
variable [Kraken.Labels]

/-! ## The two pairs of a cut -/

/-- **The two pairs of a cut** at ghost `r`, pairs `p` and `p + 1` of the block. -/
def TwoAt (g : Nat → BitVec 64) (r p : Nat) : Prop := g r = g 166 + BitVec.ofNat 64 (24 * p) ∧ p + 2 ≤ (g 167).toNat

/-- A pair's words. -/
def TriW (env : Env) (o : Nat) (x : Tri) : Prop :=
  (Sym.load (rD + 2) o 8).eval env = BitVec.ofNat 64 x.1 ∧ (Sym.load (rD + 2)
      (o + 8) 8).eval env = BitVec.ofNat 64 x.2.1 ∧
    (Sym.load (rD + 2) (o + 16) 8).eval env = BitVec.ofNat 64 x.2.2 ∧ x.1 < 2 ^ 64 ∧ x.2.1 < 2 ^ 64 ∧ x.2.2 < 2 ^ 64

/-- **The words of pair `c`**, at `o` of the cut's two pairs. -/
theorem triW_of {env : Env} {v : BitVec 64} {L : List Tri} {p c o : Nat} (hb : env.base (rD + 2) = v + BitVec.ofNat 64
    (24 * p))
    (hel : ElemsAt TripleAt 24 env.mem0 v L) (hc : c < L.length) (ho : 24 * p + o = 24 * c) : TriW env o
        (L.getD c default) := by
  obtain ⟨h1, h2, h3⟩ := hel c hc
  rw [getD_eq hc]
  have e : ∀ t, off (off v (24 * c)) t = off (v + BitVec.ofNat 64 (24 * p)) (o + t) := fun t => by
    unfold off
    rw [addr_add, addr_add, show 24 * c + t = 24 * p + (o + t) by omega]
  have e0 : off v (24 * c) = off (v + BitVec.ofNat 64 (24 * p)) o := by
    unfold off
    rw [addr_add, ho]
  rw [e0] at h1
  rw [e] at h2 h3
  exact ⟨load_usize hb h1, load_usize hb h2, load_usize hb h3, h1.1, h2.1, h3.1⟩

omit [Kraken.Labels] in
theorem triple_of {d : DataMem} {b v : BitVec 64} {p c o : Nat} (hb : b = v + BitVec.ofNat 64 (24 * p))
    (ho : 24 * p + o = 24 * c) {x : Tri}
    (h1 : UsizeAt d (off b o) x.1) (h2 : UsizeAt d (off b (o + 8)) x.2.1) (h3 : UsizeAt d (off b
        (o + 16)) x.2.2) : TripleAt d (off v (24 * c)) x := by
  have e : ∀ t, off (off v (24 * c)) t = off b (o + t) := fun t => by
    unfold off
    rw [hb, addr_add, addr_add, show 24 * c + t = 24 * p + (o + t) by omega]
  have e0 : off v (24 * c) = off b o := by
    unfold off
    rw [hb, addr_add, ho]
  exact ⟨e0 ▸ h1, (e 8) ▸ h2, (e 16) ▸ h3⟩

/-- **A pair written** at `o` of the cut's two pairs. -/
theorem triple_wr {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) {o : Nat} {v0 v8 v16 : Sym}
    (hw : insWrP S o v0 v8 v16 = true)
    {b v : BitVec 64} (hr : env.regions[rD + 2]? = some (b, 48)) (hn : o + 24 ≤ 48) {x : Tri}
        (h0 : (v0.eval env).toNat = x.1)
    (h8 : (v8.eval env).toNat = x.2.1) (h16 : (v16.eval env).toNat = x.2.2) {p c : Nat} (hb : b = v + BitVec.ofNat 64
        (24 * p))
    (ho : 24 * p + o = 24 * c) : TripleAt d.dmem (off v (24 * c)) x := by
  unfold insWrP at hw
  simp only [Bool.and_eq_true] at hw
  exact triple_of hb ho (usize_of_words hm hw.1.1 hr (by omega) h0) (usize_of_words hm hw.1.2 hr (by omega) h8)
    (usize_of_words hm hw.2 hr (by omega) h16)

/-! ## The cuts' facts -/

/-- **At the outer loop's head** (`cO`) at `i`: the pairs `L`, the first `i` sorted. -/
def XO (σs : RtState) (m0 : MachineData) (a : BuildArgs) (i : Nat) (L : List Tri) (g : Nat → BitVec 64) (σ : RtState)
    (d : MachineData) : Prop :=
  SortAt σs m0 a g σ d ∧ ElemsAt TripleAt 24 d.dmem (g 166) L ∧ L.Perm (trisOf a) ∧ 1 ≤ i ∧ i < L.length ∧
    (L.take i).Pairwise (fun x y => x.2.2 ≤ y.2.2) ∧ TwoAt g 190 (i - 1) ∧ g 191 = BitVec.ofNat 64 (24 * i) ∧
    g 192 = g 166 + BitVec.ofNat 64 (24 * L.length)

/-- **In the inner loop**, pair `i` out, the hole at `h` (it holds `y`), the pairs from `h` on up to `i` above pair
`i`'s index. -/
def InsAt (σs : RtState) (m0 : MachineData) (a : BuildArgs) (i h : Nat) (L : List Tri) (y : Tri) (g : Nat → BitVec 64)
    (σ : RtState)
    (d : MachineData) : Prop :=
  SortAt σs m0 a g σ d ∧ ElemsAt TripleAt 24 d.dmem (g 166) (holeAt L h i y) ∧ L.Perm
      (trisOf a) ∧ 1 ≤ i ∧ i < L.length ∧ h ≤ i ∧
    (L.take i).Pairwise (fun x y => x.2.2 ≤ y.2.2) ∧ (∀ r, h ≤ r → r < i → (L.getD i default).2.2 <
        (L.getD r default).2.2) ∧
    g 191 = BitVec.ofNat 64 (24 * i) ∧ g 192 = g 166 + BitVec.ofNat 64
        (24 * L.length) ∧ g 196 = g 166 + BitVec.ofNat 64 (24 * i) ∧
    (g 198).toNat = (L.getD i default).1 ∧ (g 199).toNat = (L.getD i default).2.1 ∧
        (g 194).toNat = (L.getD i default).2.2

/-- **At `cI`**: the pair below the hole is above pair `i`'s index. -/
def XI (σs : RtState) (m0 : MachineData) (a : BuildArgs) (i h : Nat) (L : List Tri) (y : Tri) (g : Nat → BitVec 64)
    (σ : RtState)
    (d : MachineData) : Prop :=
  InsAt σs m0 a i h L y g σ d ∧ 1 ≤ h ∧ (L.getD i default).2.2 < (L.getD (h - 1) default).2.2 ∧ TwoAt g 195 (h - 1) ∧
    g 193 = BitVec.ofNat 64 (24 * h)

/-- **At `cI2`**: the hole at `h - 1`, a pair below it. -/
def XI2 (σs : RtState) (m0 : MachineData) (a : BuildArgs) (i h : Nat) (L : List Tri) (y : Tri) (g : Nat → BitVec 64)
    (σ : RtState)
    (d : MachineData) : Prop :=
  InsAt σs m0 a i (h - 1) L y g σ d ∧ 2 ≤ h ∧ TwoAt g 197 (h - 2) ∧ g 193 = BitVec.ofNat 64 (24 * h)

/-- **At `c1418`**: the hole at `0`. -/
def X1418 (σs : RtState) (m0 : MachineData) (a : BuildArgs) (i : Nat) (L : List Tri) (y : Tri) (g : Nat → BitVec 64)
    (σ : RtState)
    (d : MachineData) : Prop := InsAt σs m0 a i 0 L y g σ d ∧ g 193 = BitVec.ofNat 64 24

variable {σs σ : RtState} {m0 d : MachineData} {a : BuildArgs} {g g' : Nat → BitVec 64}

omit [Kraken.Labels] in
/-- **The next step's pairs**: pair `i` in the hole, the first `i + 1` sorted, the pairs a permutation. -/
theorem ins_done {i h : Nat} {L : List Tri} (hp : L.Perm (trisOf a)) (hi : i < L.length) (hh : h ≤ i)
    (hs : (L.take i).Pairwise (fun x y => x.2.2 ≤ y.2.2)) (hlo : 0 < h → (L.getD (h - 1) default).2.2 ≤
        (L.getD i default).2.2)
    (hhi : ∀ r, h ≤ r → r < i → (L.getD i default).2.2 < (L.getD r default).2.2) :
    (holeAt L h i (L.getD i default)).Perm (trisOf a) ∧ (holeAt L h i (L.getD i default)).length = L.length ∧
      ((holeAt L h i (L.getD i default)).take (i + 1)).Pairwise (fun x y => x.2.2 ≤ y.2.2) :=
  ⟨(holeAt_perm hh hi).trans hp, holeAt_length hh hi, holeAt_sorted
      (fun h1 h2 => Nat.le_trans h1 h2) hh hi hs hlo fun r h1 h2 => (hhi r h1 h2).le⟩

omit [Kraken.Labels] in
/-- All the pairs sorted: `placedOrder`. -/
theorem ins_all (hc : CarveOk a.layout) {L : List Tri} (hp : L.Perm (trisOf a)) (hs : (L.take L.length).Pairwise
    (fun x y => x.2.2 ≤ y.2.2)) :
    L = (placedOrder a.layout.placements).map tri := by
  rw [List.take_length] at hs
  exact sorted_eq_placedOrder hc hp hs

omit [Kraken.Labels] in
/-- `SortAt` in ghosts that agree below `172`, but at `165`. -/
theorem SortAt.congr (hx : SortAt σs m0 a g σ d) (he : ∀ j < 172, j ≠ 165 → g' j = g j) : SortAt σs m0 a g' σ d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hx
  unfold SortAt
  rw [he 166 (by omega) (by omega), he 167 (by omega) (by omega), he 168 (by omega) (by omega),
      he 171 (by omega) (by omega),
    he 40 (by omega) (by omega), he 22 (by omega) (by omega), he 26 (by omega) (by omega),
    LU_congr_lt fun i hi => he i (by omega) (by omega), gbOf_congr (he 22 (by omega) (by omega)) (he 26 (by omega)
        (by omega))]
  exact ⟨h1.congr fun j hj => he j (by omega) (by omega), h2, h3, h4, h5, h6, h7⟩

omit [Kraken.Labels] in
theorem SortAt.keep (hx : SortAt σs m0 a g σ d) {d' : MachineData}
    (hkb : KeepsB σs m0 σ σ d d') : SortAt σs m0 a g σ d' :=
  ⟨hx.1.keep hkb (fun _ h => h), hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1.keep hkb (fun _ h => h), hx.2.2.2.2.2⟩

omit [Kraken.Labels] in
theorem SortAt.blk (hx : SortAt σs m0 a g σ d) (h0 : 0 < (g 167).toNat) : Blk σs m0 (gbOf g) (g 166,
    24 * (g 167).toNat) σ d :=
  hx.2.2.2.2.1.1 _ (by simp) (by show 0 < 24 * _; omega)

end

/-! ## A walk from a cut of the insertion sort -/

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs}
  {m0 : MachineData} {A : Cut2} {X : (Nat → BitVec 64) → RtState → MachineData → Prop} {g : Nat → BitVec 64} {st st1
      : MachineState} {r p : Nat}
  {S' : SState}

theorem two_region (hAr : A.rs = rsB [(r, 48)]) (g : Nat → BitVec 64) (d : MachineData) (k : Nat) :
    (A.envAt k g d).regions[rD + 2]? = some (g r, 48) := by
  show (A.regions g)[rD + 2]? = _
  rw [Cut.regions_get, hAr]
  rfl

theorem two_base (hAr : A.rs = rsB [(r, 48)]) (g : Nat → BitVec 64) (d : MachineData) (k : Nat) : (A.envAt k g d).base
    (rD + 2) = g r :=
  Env.base_eq (two_region hAr g d k)

/-- **The cut's two pairs** are in the pairs' block. -/
theorem SortAt.two (hAr : A.rs = rsB [(r, 48)]) {σ : RtState} {d : MachineData} (hx : SortAt σs m0 a g σ d)
    (h2 : TwoAt g r p) :
    BlksB σs m0 (A.envAt k g d) [(rD + 2, 0, 48)] g σ d ∧ NoWrap (g r) 48 ∧
      ∀ q, InLim (A.envAt k g d) [(rD + 2, 0, 48)] q → InRange (g r) 48 q := by
  have hb := hx.blk (by have := h2.2; omega)
  have hnw : NoWrap (g r) 48 := by rw [h2.1]; exact noWrap_slot hb.1.1.2.2.2.1 (by have := h2.2; omega)
  have hin : ∀ q, InLim (A.envAt k g d) [(rD + 2, 0, 48)] q → InRange (g r) 48 q := fun q hq =>
    inRange_of_inLim (two_region hAr g d k) hnw (Nat.le_refl _) hq
  refine ⟨⟨(X829.blks (env := A.envAt k g d) hx.1).1, fun q hq => ⟨_, hb, ?_⟩⟩, hnw, hin⟩
  have := hin q hq
  rw [h2.1] at this
  exact inRange_in (by have := h2.2; omega) this

/-- **A byte of the pairs' block off the cut's two pairs** across a walk of the cut. -/
theorem ins_off (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 A X g st)
    (hAr : A.rs = rsB [(r, 48)]) (hAd : A.dirty = dirtyS2 true true ++ [(rD + 2, 0, 48)]) {σ : RtState}
        (hx : SortAt σs m0 a g σ st.data)
    (h2 : TwoAt g r p) (hm : Match (A.envAt k g st.data) S' st1.data) (hw : writesWithin S' (limS2 A) = true) {t : Nat}
    (ht : t < 24 * (g 167).toNat) (ho : t < 24 * p ∨ 24 * p + 48 ≤ t) :
    st1.data.dmem.get? (g 166 + BitVec.ofNat 64 t) = st.data.dmem.get? (g 166 + BitVec.ofNat 64 t) := by
  have hb := hx.blk (by omega)
  have hin : InRange (g 166) (24 * (g 167).toNat) (g 166 + BitVec.ofNat 64 t) := inR _ ht
  have hap : ∀ y ∈ LU a g 27, ¬ InRange y.1 y.2 (g 166 + BitVec.ofNat 64 t) := fun y hy h1 =>
    (List.pairwise_append.mp hx.2.2.2.2.1.2).2.2 _ hy _ (List.mem_singleton_self _) _ h1 hin
  refine (block_byte h hS8 hA hAr hAd hA.p.1.1.2.2.2.1 (hx.two (k := k) hAr h2).1.1 hb.1 hin (hap (g 98, 864)
      (by simp [LU, LO, L1]))
    (hap (g 99, 648) (by simp [LU])) hm hw).elim id fun hq => ?_
  have hr := (hx.two (k := k) hAr h2).2.2 _ hq
  rw [h2.1] at hr
  obtain ⟨j, hj, he⟩ := inRange_eq hr
  rw [addr_add] at he
  have hnw : NoWrap (g 166) (24 * (g 167).toNat) := hb.1.1.2.2.2.1
  unfold NoWrap at hnw
  have hp := h2.2
  have e := congrArg BitVec.toNat he
  rw [toNat_addNoCarry (by omega), toNat_addNoCarry (by omega)] at e
  omega

/-- **The pairs across a walk that writes neither**. -/
theorem ins_keep (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 A X g st)
    (hAr : A.rs = rsB [(r, 48)]) (hAd : A.dirty = dirtyS2 true true ++ [(rD + 2, 0, 48)]) {σ : RtState}
        (hx : SortAt σs m0 a g σ st.data)
    (h2 : TwoAt g r p) (hm : Match (A.envAt k g st.data) S' st1.data) (hw : writesWithin S' (limS2 A) = true)
        (hn : noW S' (rD + 2) 0 48 = true)
    {L : List Tri} (hel : ElemsAt TripleAt 24 st.data.dmem (g 166) L) (hL : L.length ≤ (g 167).toNat) :
    ElemsAt TripleAt 24 st1.data.dmem (g 166) L :=
  ProverAsm.Bus.X64.Sort.ElemsAt.of_eq ProverAsm.Bus.X64.Sort.tripleAt_local hel fun t ht => by
    by_cases ho : t < 24 * p ∨ 24 * p + 48 ≤ t
    · exact ins_off h hS8 hA hAr hAd hx h2 hm hw (by omega) ho
    · have := noW_byte hm hn (two_region hAr g st.data k) (by omega) (show t - 24 * p < 48 by omega)
      rw [h2.1, addr_add, show 24 * p + (0 + (t - 24 * p)) = t by omega] at this
      exact this

/-- **The pairs across a walk that writes one of the two**, pair `c` at `o`, not the other, at `o'`. -/
theorem ins_set (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 A X g st)
    (hAr : A.rs = rsB [(r, 48)]) (hAd : A.dirty = dirtyS2 true true ++ [(rD + 2, 0, 48)]) {σ : RtState}
        (hx : SortAt σs m0 a g σ st.data)
    (h2 : TwoAt g r p) (hm : Match (A.envAt k g st.data) S' st1.data) (hw : writesWithin S'
        (limS2 A) = true) {c o' : Nat}
    (hn : noW S' (rD + 2) o' 24 = true) (ho : (24 * c = 24 * p ∧ o' = 24) ∨ (24 * c = 24 * p + 24 ∧ o' = 0))
    {L : List Tri} (hel : ElemsAt TripleAt 24 st.data.dmem (g 166) L) (hL : L.length ≤ (g 167).toNat) {x : Tri}
    (hwr : TripleAt st1.data.dmem (off (g 166) (24 * c)) x) :
    ElemsAt TripleAt 24 st1.data.dmem (g 166) (L.set c x) :=
  ProverAsm.Bus.X64.Sort.ElemsAt.set ProverAsm.Bus.X64.Sort.tripleAt_local hel hwr fun t ht htc => by
    by_cases ho2 : t < 24 * p ∨ 24 * p + 48 ≤ t
    · exact ins_off h hS8 hA hAr hAd hx h2 hm hw (by omega) ho2
    · have := noW_byte hm hn (two_region hAr g st.data k) (by omega) (show t - 24 * p - o' < 24 by omega)
      rw [h2.1, addr_add, show 24 * p + (o' + (t - 24 * p - o')) = t by omega] at this
      exact this

/-- **An edge to a cut of the insertion sort**, its two pairs new, in the pairs' block. -/
theorem insEdge (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {e : EdgeB}
    {ys : List (Nat × Nat)}
    {dx : List (Nat × Nat × Nat)} {ax : List (Sym × Nat × Int)} (hAr : A.rs = rsB ys)
        (hAd : A.dirty = dirtyS2 true true ++ dx)
    (hAl : A.labels = labs1) (hAa : A.aliases.lookup inTaskS = some (4,
        0)) (hAin : dirtyIn A = true) (hBr : e.B.rs = rsB [(r, 48)])
    (hBb : e.B.bounds = boundsD ++ []) (hBa : e.B.aliases = aliasD ++ ax) (hBo : rD + 2 ∈ e.B.born)
    (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 A X g st) (hb : ∀ σ, X g σ st.data →
    BlksB σs m0 (A.envAt k g st.data) dx g σ st.data)
    (hX : ∀ σ, X g σ st.data → SortAt σs m0 a g σ st.data) (hm : Match (A.envAt k g st.data) S' st1.data)
    (hpc : st1.pc = Host.addrOf (k + e.B.i)) (hσ : ∀ q ∈ e.extra S', 93 ≤ q.1) (hpB : pB (σB e S') [] A e.B = rD + 2)
    (hok : edgeOk2 (σB e S') A e.B (pB (σB e S') [] A e.B) S' (limS2 A) = true)
    (hcov : (covL A (pB (σB e S') [] A e.B) A.dirty).all (covered (σB e S') [] A e.B) = true) {g' : Nat → BitVec 64}
    (hg' : gOf (σB e S') (A.envAt k g st.data) = g') (he : ∀ j < 172, g' j = g j) (h2 : TwoAt g' r p)
    (hax : ∀ q ∈ ax, q.1.eval (e.B.envAt k g' st1.data) = (e.B.envAt k g' st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    {X' : (Nat → BitVec 64) → RtState → MachineData → Prop} (hX' : ∀ σ,
        SortAt σs m0 a g' σ st1.data → X g σ st.data → X' g' σ st1.data) :
    AtQ cold rt S σs T pool wp cell sc a k tb m0 e.B X' g' st1 := by
  subst hg'
  obtain ⟨⟨hB, -, -, h87⟩, hD, σ, hr, hbuf, hx⟩ := id hA.p
  obtain ⟨-, hkb, -⟩ := runB_walk h hS8 hA hAr hAd hB.2.2.2.1 hr hD hbuf (hb σ hx) hm (writes_of_edgeOk2 hok)
  have hx1 := ((hX σ hx).keep hkb).congr fun j hj _ => he j hj
  refine edgeB (X := X) h hS8 hAr hAd hAa hAin hBr hBb hBa hA hb hm hpc hσ hok hcov ?_ hax
      (fun _ h => absurd h List.not_mem_nil)
    fun σ' _ hx' hkb' _ => hX' σ' (((hX σ' hx').keep hkb').congr fun j hj _ => he j hj) hx'
  rw [hpB]
  have hblk := hx1.blk (by have := h2.2; omega)
  have hap : ∀ y ∈ LU a g 27, ∀ q, InRange (g 166) (24 * (g 167).toNat) q → ¬ InRange y.1 y.2 q := fun y hy q h1 h2 =>
    (List.pairwise_append.mp (hX σ hx).2.2.2.2.1.2).2.2 _ hy _ (List.mem_singleton_self _) _ h2 h1
  have e166 := he 166 (by omega)
  have e167 := he 167 (by omega)
  refine fresh2_in (outP_ok h hS8) (p := rD + 2) (by rw [hBr]; rfl) hBo (xn := 48) (by rw [Cut.regions_get, hBr]; rfl)
      (by decide)
    (hx1.two (k := k) (A := e.B) hBr h2).2.1 (fun j hj => by rw [h2.1]; exact inR2 _ (by have := h2.2; omega)) hblk.1
        fun r2 b2 n2 hne hb2 => ?_
  rcases (show r2 < rD + 2 ∨ rD + 3 ≤ r2 by omega) with hlt | hge
  · exact regLo h hS8 hA hAr hAl ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩ h87 hBr (fun j hj => he j (by omega))
      (fun q h1 => hap (g 98, 864) (by simp [LU, LO, L1]) q (by rw [e166, e167] at h1; exact h1))
      (fun q h1 => hap (g 99, 648) (by simp [LU]) q (by rw [e166, e167] at h1; exact h1)) r2 b2 n2 hlt hb2
  · rw [Cut.regions_get, hBr, List.getElem?_eq_none (by show rD + 3 ≤ r2; exact hge)] at hb2
    cases hb2

end

end

end ProverAsm.Layout.X64.Build
