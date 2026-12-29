module

public import ProverAsm.Layout.X64.Build.S2BScanC
public import ProverAsm.Bus.X64.Sort.Kit

/-!
# `split_stack` (S2), its placements' scan: the pairs kept

A walk of the placements writes the frame, `IN_TASK`, the allocations' `Vec` buffers and its extra dirty ranges
(`limB_cases`); none is a byte of the pairs' block, which is apart from those buffers (`Blks`) and was handed out
along the fragment (`FreshB`). So the pairs stay (`pairsB_walk`).

- `limB_cases`: a byte a walk of the placements writes;
- `pairsB_walk`: the pairs across a walk that writes none of their block but its extra dirty ranges;
- `pairSlot_eval`, `noWrap_slot`, `fresh2_in`: the next pair's slot, inside the pairs' block, a born region;
- `XP`: the facts at a push.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution
open LeanVM.Protocol.Verifier (Placement)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {rel : Option (BitVec 64 → Prop)}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A byte a walk of the placements writes**: the frame's, `IN_TASK`'s, an allocated `Vec` buffer's, or one of the
cut's extra dirty ranges'. -/
theorem limB_cases (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hA : At2 k m0 8 Out H A P g st
    rel)
    {xs : List (Nat × Nat)} {dx : List (Nat × Nat × Nat)} (hAr : A.rs = rsB xs)
    (hAd : A.dirty = dirtyS2 true true ++ dx) (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel)
    {σ : RtState} (hb : VecBlks σs m0 true true g σ st.data) {q : BitVec 64}
    (hq : InLim (A.envAt k g st.data) (limS2 A) q) :
    Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨ InRange (g 98) 864 q ∨
      InRange (g 99) 648 q ∨ InLim (A.envAt k g st.data) dx q := by
  rw [show limS2 A = _ from hAd] at hq
  have hreg : ∀ r < rD + 2, (A.envAt k g st.data).regions[r]? =
      ((rsS2 true true)[r]?).map fun p : Nat × Nat => (g p.1, p.2) := fun r hr => by
    show (A.regions g)[r]? = _
    rw [Cut.regions_get, hAr, rsB_lt xs hr]
  have hb4 : (A.envAt k g st.data).regions[4]? = some (tb + addrOf inTaskDtpoffLabel, 1) := by
    rw [hreg 4 (by decide), show (rsS2 true true)[4]? = some (56, 1) from rfl, Option.map_some, hg56]
  rcases inLim_append.mp hq with hq | hq
  · rcases inLim_append.mp hq with hq | hq
    · rcases inLim_append.mp hq with hq | hq
      · rcases inLim_append.mp hq with hq | hq
        · exact .inl (Fragment.inFrag_of_inLim (Fragment.region0 hA (by rw [hAr]; rfl) _) h.frame.noWrap (by decide) hq)
        · exact .inr (.inl (inRange_of_inLim hb4 (hA.wf.noWrap 4 _ _ hb4) (Nat.le_refl _) hq))
      · exact .inr (.inr (.inl (inRange_of_inLim (by rw [hreg _ (by omega)]; rfl) (hb.1 rfl).1.1.2.2.2.1
          (Nat.le_refl _) hq)))
    · exact .inr (.inr (.inr (.inl (inRange_of_inLim (by rw [hreg _ (by omega)]; rfl) (hb.2 rfl).1.1.2.2.2.1
        (Nat.le_refl _) hq))))
  · exact .inr (.inr (.inr (.inr hq)))

/-- **A byte of a block handed out along the fragment**, apart from the allocations' `Vec` buffers, across a walk of
the placements: the same, or in
the cut's extra dirty ranges. -/
theorem block_byte (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st rel)
    {xs : List (Nat × Nat)} {dx : List (Nat × Nat × Nat)} (hAr : A.rs = rsB xs)
        (hAd : A.dirty = dirtyS2 true true ++ dx)
    (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel) {σ : RtState}
        (hv : VecBlks σs m0 true true g σ st.data) {y : BitVec 64 × Nat}
    (hy : FreshB σs σ m0 y st.data) {q : BitVec 64} (hq : InRange y.1 y.2 q) (h98 : ¬ InRange (g 98) 864 q)
        (h99 : ¬ InRange (g 99) 648 q)
    {S' : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S' st1.data) (hw : writesWithin S'
        (limS2 A) = true) :
    st1.data.dmem.get? q = st.data.dmem.get? q ∨ InLim (A.envAt k g st.data) dx q := by
  by_cases hl : InLim (A.envAt k g st.data) (limS2 A) q
  · rcases limB_cases h hA hAr hAd hg56 hv hl with hx | hx | hx | hx | hx
    · exact absurd hx (fresh_byte h hS8 hy.1 hq).2.1
    · exact absurd hx (fresh_byte h hS8 hy.1 hq).2.2
    · exact absurd hx h98
    · exact absurd hx h99
    · exact .inr hx
  · exact .inl (hm.sameOutside_within hA.wf hw _ hl)

/-- **The pairs across a walk of the placements** that writes none of their block's bytes among its extra dirty
ranges. -/
theorem pairsB_walk (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st rel) {xs : List (Nat × Nat)} {dx : List (Nat × Nat × Nat)} (hAr : A.rs = rsB xs)
    (hAd : A.dirty = dirtyS2 true true ++ dx) (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel)
    {σ : RtState} {ps : List (Nat × Placement)} (hx : X829 σs m0 a g σ st.data)
    (hp : PairsB σs m0 a ps g σ st.data) (hlen : ps.length ≤ (g 167).toNat)
    (hdx : ∀ q, InLim (A.envAt k g st.data) dx q → InRange (g 166) (24 * ps.length) q → False)
    {S' : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S' st1.data)
    (hw : writesWithin S' (limS2 A) = true) :
    ProverAsm.Contract.Sort.ElemsAt ProverAsm.Contract.Sort.TripleAt 24 st1.data.dmem (g 166) (ps.map tri) := by
  have hs := hm.sameOutside_within hA.wf hw
  have hvb : VecBlks σs m0 true true g σ st.data :=
    (X829.blks (env := A.envAt k g st.data) hx).1
  obtain ⟨hbl, hpw⟩ := hp.1
  have hmem : (g 166, 24 * (g 167).toNat) ∈ LU a g 27 ++ [(g 166, 24 * (g 167).toNat)] := by simp
  refine ProverAsm.Bus.X64.Sort.ElemsAt.of_eq ProverAsm.Bus.X64.Sort.tripleAt_local hp.2.1 fun i hi => ?_
  rw [List.length_map] at hi
  have hin : InRange (g 166) (24 * (g 167).toNat) (g 166 + BitVec.ofNat 64 i) := by
    exact inR _ (by have := Nat.mul_le_mul_left 24 hlen; omega)
  have hf := (hbl _ hmem (by omega)).1
  refine hs _ fun hq => ?_
  rcases limB_cases h hA hAr hAd hg56 hvb hq with hq | hq | hq | hq | hq
  · exact (fresh_byte h hS8 hf.1 hin).2.1 hq
  · exact (fresh_byte h hS8 hf.1 hin).2.2 hq
  · have h98 : (g 98, 864) ∈ LU a g 27 := by simp [LU, LO, L1]
    exact (List.pairwise_append.mp hpw).2.2 _ h98 _ (List.mem_singleton_self _) _ hq hin
  · have h99 : (g 99, 648) ∈ LU a g 27 := by simp [LU]
    exact (List.pairwise_append.mp hpw).2.2 _ h99 _ (List.mem_singleton_self _) _ hq hin
  · exact hdx _ hq (inR _ hi)

/-- **A region of a cut of the placements up to the allocations'**, `g'` the source's below `165`: the start's bytes,
or one of the `Vec`s'
buffers, apart from a block `y` apart from those. -/
theorem regLo (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {rel : Option
        (BitVec 64 → Prop)}
    (hA : At2 k m0 8 Out H A P g st rel) {xs : List (Nat × Nat)} (hAr : A.rs = rsB xs) (hAl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel)
    (h87 : g 87 = addrOf ".LCPI325_0") {B : Cut2} {ys : List (Nat × Nat)}
    (hBr : B.rs = rsB ys) {g' : Nat → BitVec 64} (he : ∀ j < 165, g' j = g j)
    {y : BitVec 64 × Nat}
    (h98 : ∀ q, InRange y.1 y.2 q → ¬ InRange (g 98) 864 q) (h99 : ∀ q, InRange y.1 y.2 q → ¬ InRange (g 99) 648 q) :
    ∀ r2 b2 n2, r2 < rD + 2 → (B.regions g')[r2]? = some (b2, n2) →
      (0 < n2 ∧ ∀ j < n2, ¬ σs.own (b2 + BitVec.ofNat 64 j) ∧ (m0.dmem.get? (b2 + BitVec.ofNat 64 j)).isSome) ∨
      (0 < n2 ∧ ∀ q, InRange y.1 y.2 q → ¬ InRange b2 n2 q) := by
  intro r2 b2 n2 hr2 hb2
  have hb2' := hb2
  rw [Cut.regions_get, hBr] at hb2'
  rcases (show r2 < rD ∨ r2 = rD ∨ r2 = rD + 1 by omega) with hlt | rfl | rfl
  · refine .inl ⟨?_, fun j hj => ?_⟩
    · rw [rsB_lt _ (by omega), rsS2_lt _ _ hlt] at hb2'
      obtain ⟨q, hq, he'⟩ := Option.map_eq_some_iff.mp hb2'
      rw [← (Prod.mk.inj he').2]
      exact (rsD_ok q (List.mem_of_getElem? hq)).2
    · have hrb : (A.envAt k g st.data).regions[r2]? = some (b2, n2) := by
        show (A.regions g)[r2]? = _
        rw [Cut.regions_get, hAr, rsB_lt _ (by omega), rsS2_lt _ _ hlt]
        rw [rsB_lt _ (by omega), rsS2_lt _ _ hlt] at hb2'
        obtain ⟨q, hq, he'⟩ := Option.map_eq_some_iff.mp hb2'
        rw [hq, Option.map_some, ← he', he q.1 (by have := (rsD_ok q (List.mem_of_getElem? hq)).1; omega)]
      exact rsD_start h hS8 hA (rest := (rsS2 true true).drop rD ++ xs)
        (by rw [hAr]; exact rsB_eq xs) hAl hg h87 hlt hrb hj
  · rw [show (rsB ys)[rD]? = some (98, 864) from rfl, Option.map_some,
      Option.some.injEq, Prod.mk.injEq, he 98 (by omega)] at hb2'
    obtain ⟨rfl, rfl⟩ := hb2'
    exact .inr ⟨by decide, h98⟩
  · rw [show (rsB ys)[rD + 1]? = some (99, 648) from rfl, Option.map_some,
      Option.some.injEq, Prod.mk.injEq, he 99 (by omega)] at hb2'
    obtain ⟨rfl, rfl⟩ := hb2'
    exact .inr ⟨by decide, h99⟩

omit [Host] in
/-- **A region inside a block handed out along the fragment, born at a cut** (its last), is `Fresh2`: each other
region's bytes none of the start's runtime's and data memory at the start, or apart from the block. -/
theorem fresh2_in {Out : BitVec 64 → Prop} (hO : OutOk S σs m0 Out) {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} (hlen : B.rs.length = p + 1) (hborn : p ∈ B.born) {xb : BitVec 64} {xn : Nat}
    (hb : (B.regions g')[p]? = some (xb, xn)) (hpos : 0 < xn) (hnw : NoWrap xb xn) {y : BitVec 64 × Nat}
    (hin : ∀ j < xn, InRange y.1 y.2 (xb + BitVec.ofNat 64 j)) {σ : RtState} {d : MachineData}
    (hf : FreshB σs σ m0 y d)
    (hreg : ∀ r2 b2 n2, r2 ≠ p → (B.regions g')[r2]? = some (b2, n2) →
      (0 < n2 ∧ ∀ j < n2, ¬ σs.own (b2 + BitVec.ofNat 64 j) ∧ (m0.dmem.get? (b2 + BitVec.ofNat 64 j)).isSome) ∨
      (0 < n2 ∧ ∀ q, InRange y.1 y.2 q → ¬ InRange b2 n2 q)) :
    Fresh2 m0 d Out B g' p := by
  obtain ⟨⟨-, -, hmap, -, hsrc⟩, -⟩ := hf
  have hsrc' : ∀ i < xn, σs.own (xb + BitVec.ofNat 64 i) ∨ Unm m0 (xb + BitVec.ofNat 64 i) := fun i hi => by
    obtain ⟨t, ht, he⟩ := inRange_eq (hin i hi)
    rw [he]
    exact hsrc t ht
  refine fresh2_new hlen hborn hb (fun i hi => ?_) hnw (fun r2 b2 n2 hne hb2 _ => ?_) fun i hi => .inl (hO.own _
      (hsrc' i hi))
  · obtain ⟨j, hj, he⟩ := inRange_eq (hin i hi)
    rw [he]
    exact hmap j hj
  · have hn2 : 0 < n2 := by rcases hreg r2 b2 n2 hne hb2 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact h1
    refine Classical.byContradiction fun hap => ?_
    obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hpos hn2 hap
    obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
    obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
    rcases hreg r2 b2 n2 hne hb2 with ⟨-, hs⟩ | ⟨-, hap'⟩
    · obtain ⟨ho, hsome⟩ := hs j hj
      rw [← hj'] at ho hsome
      exact src_quiet (hsrc' i hi) ho hsome
    · exact hap' _ (hin i hi) (by rw [hj']; exact inR _ hj)

end

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- `o + m` bytes into a range that does not wrap, `m` bytes do not wrap. -/
theorem noWrap_slot {b : BitVec 64} {n o m : Nat} (h : NoWrap b n) (hom : o + m ≤ n) :
    NoWrap (b + BitVec.ofNat 64 o) m := by
  unfold NoWrap at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 := Nat.mod_le (b.toNat + o % 2 ^ 64) (2 ^ 64)
  have h2 := Nat.mod_le o (2 ^ 64)
  generalize 2 ^ 64 = M at *
  omega

/-- **The next pair's slot**, `rax + 24 rbp` as the push computes it. -/
theorem pairSlot_eval {env : Env} {len : Nat} (hl : (env.vars 168).toNat = len) :
    slotS.eval env = env.vars 166 + BitVec.ofNat 64 (24 * len) := by
  have e : (env.vars 168 + env.vars 168 * 2) * 8 = BitVec.ofNat 64 (24 * len) := by
    subst hl
    rw [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_mul, BitVec.mul_assoc, ← BitVec.mul_add,
      BitVec.mul_comm]
    rfl
  simp only [slotS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [show (BitVec.ofNat 64 2 : BitVec 64) = 2 from rfl, show (BitVec.ofNat 64 8 : BitVec 64) = 8 from rfl, e]

/-- **At a push** (`cPush k`) of placement `k - 1`: the pairs the placed columns among the first `k - 1`, fewer than
the capacity, placement `k - 1`'s words at ghosts 169, 170, the next pair's slot (ghost 172) right past them. -/
def XP (σs : RtState) (m0 : MachineData) (a : BuildArgs) (k : Nat)
    (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  X829 σs m0 a g σ d ∧ g 171 = g 40 ∧ 0 < k ∧ k ≤ 210 ∧
    (g 168).toNat = (pairsUpTo a.layout.placements (k - 1)).length ∧
    (pairsUpTo a.layout.placements (k - 1)).length < (g 167).toNat ∧
    PairsB σs m0 a (pairsUpTo a.layout.placements (k - 1)) g σ d ∧
    (∃ p, a.layout.placements.getD (k - 1) none = some p ∧ g 169 = BitVec.ofNat 64 p.variableCount ∧
      g 170 = BitVec.ofNat 64 p.index) ∧
    g 172 = g 166 + BitVec.ofNat 64 (24 * (pairsUpTo a.layout.placements (k - 1)).length)

end

end

end ProverAsm.Layout.X64.Build
