module

public import ProverX64V3Clmul.Execute.SegRun.Args.Table

/-!
# `Prediction::args` (x86-64): the cuts' regions

Every cut's first seven regions are the base ones (`baseList`: the frame, the result, the
prediction, `emptyTable`, the three constant pools), all clean (`baseList_clean`); from region 7 on
a cut has windows: the argument's 48 bytes (clean, read-only), or windows into the table's block
(heapish, born).

- `BaseG`: the base regions' ghosts; `BaseG.of` at a cut, `BaseG.gOf` kept by an edge whose ghosts
  are from 22 on;
- `cut_regions`: a cut's regions;
- `fresh_tail`: the windows are fresh at an edge (`Fresh2` from region 7), given each window's
  kind;
- `regsOk_tail`: a cut's regions are `RegsOk`;
- `heap_cov`: a leaf's writes to the block's windows are heapish.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

/-- The base regions. -/
def baseList [Kraken.Labels] (c : Call) : List (BitVec 64 × Nat) :=
  [(c.base, frameSize + 8), (c.out, 32), (c.pr, 96), (addrOf emptyTableLabel, 32),
    (addrOf mulLookupLabel, 16), (addrOf lanesLookupLabel, 16), (addrOf stepLabel, 16)]

/-- The base regions' ghosts. -/
structure BaseG [Kraken.Labels] (c : Call) (g : Nat → BitVec 64) : Prop where
  g17 : g 17 = c.base
  rdi : g Reg64.rdi.idx = c.out
  rsi : g Reg64.rsi.idx = c.pr
  g18 : g 18 = addrOf emptyTableLabel
  g19 : g 19 = addrOf mulLookupLabel
  g20 : g 20 = addrOf lanesLookupLabel
  g21 : g 21 = addrOf stepLabel

end

public section

variable {c : Call}

section
variable [Kraken.Labels]

/-- An edge keeps the base ghosts it does not give. -/
theorem BaseG.keep {g g' : Nat → BitVec 64} (h : BaseG c g)
    (hk : ∀ j < 22, g' j = g j) : BaseG c g' :=
  ⟨by rw [hk 17 (by decide)]; exact h.g17, by rw [hk _ (by decide)]; exact h.rdi,
    by rw [hk _ (by decide)]; exact h.rsi, by rw [hk 18 (by decide)]; exact h.g18,
    by rw [hk 19 (by decide)]; exact h.g19, by rw [hk 20 (by decide)]; exact h.g20,
    by rw [hk 21 (by decide)]; exact h.g21⟩

omit [Kraken.Labels] in
/-- `σ` gives no ghost below all of its own. -/
theorem lookup_lt {σ : List (Nat × Sym)} {m : Nat} (h : ∀ q ∈ σ, m ≤ q.1) {j : Nat} (hj : j < m) :
    σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q t ih =>
    have hq := h q (List.mem_cons_self ..)
    simp only [List.lookup, show (j == q.1) = false from by simp only [beq_eq_false_iff_ne]; omega]
    exact ih fun q' hq' => h q' (List.mem_cons_of_mem _ hq')

/-- A ghost below every one `σ` gives is kept. -/
theorem gOf_lt {σ : List (Nat × Sym)} {m : Nat} (h : ∀ q ∈ σ, m ≤ q.1) {j : Nat}
    (hj : j < m) (env : Env) : gOf σ env j = env.vars j :=
  gOf_keep' (lookup_lt h hj)

/-- An edge whose ghosts are all from `22` keeps the base ghosts. -/
theorem BaseG.gOf {g : Nat → BitVec 64} (hb : BaseG c g) {σ : List (Nat × Sym)}
    (hσ : ∀ q ∈ σ, 22 ≤ q.1) {env : Env} (henv : env.vars = g) : BaseG c (gOf σ env) :=
  hb.keep fun j hj => by rw [gOf_lt hσ hj, henv]

/-- **A cut's regions**: the base ones, then its windows. -/
theorem cut_regions {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {g : Nat → BitVec 64} (hb : BaseG c g) :
    B.regions g = baseList c ++ more.map fun p => (g p.1, p.2) := by
  simp only [Cut.regions, hrs, baseRs, List.cons_append, List.nil_append,
    List.map_cons, baseList, hb.g17, hb.rdi, hb.rsi, hb.g18, hb.g19, hb.g20, hb.g21]

theorem baseList_len : (baseList c).length = 7 := rfl

end

section
variable [Kraken.Labels] (he : Entry c)
include he

/-- **The base regions are clean**, and none empty. -/
theorem baseList_clean : ∀ r < 7, ∀ b n, (baseList c)[r]? = some (b, n) → Clean c b n ∧ 0 < n := by
  intro r hr b n hb
  match r, hr, hb with
  | 0, _, hb => cases hb; exact ⟨he.frame_clean, by decide⟩
  | 1, _, hb => cases hb; exact ⟨he.out_clean, by decide⟩
  | 2, _, hb => cases hb; exact ⟨he.pred_clean, by decide⟩
  | 3, _, hb => cases hb; exact ⟨he.table_clean, by decide⟩
  | 4, _, hb => cases hb; exact ⟨he.const_clean (q := argsConsts[1]) (List.getElem_mem ..), by decide⟩
  | 5, _, hb => cases hb; exact ⟨he.const_clean (q := argsConsts[2]) (List.getElem_mem ..), by decide⟩
  | 6, _, hb => cases hb; exact ⟨he.const_clean (q := argsConsts[3]) (List.getElem_mem ..), by decide⟩

/-- A window's kind: clean, read-only and apart from the frame and the result; or in the heap and
born. -/
abbrev WinKind (B : Cut2) (r : Nat) (b : BitVec 64) (n : Nat) : Prop :=
  (Clean c b n ∧ Apart b n c.base (frameSize + 8) ∧ Apart b n c.out 32 ∧ r ∈ B.ro ∧ r ∉ B.born) ∨
    ((∀ i < n, Heapish c (b + BitVec.ofNat 64 i)) ∧ r ∈ B.born)

omit he [Kraken.Labels] in
/-- The base regions that are not read-only: the frame and the result. -/
theorem base_rw {B : Cut2} (hro : ∀ r < 7, r ∈ B.ro ↔ r ∈ baseRo) {r : Nat} (hr : r < 7)
    (hn : r ∉ B.ro) : r = 0 ∨ r = 1 := by
  rw [hro r hr] at hn
  simp only [baseRo, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  omega

/-- **The windows are fresh** at an edge: each mapped, not wrapping, not empty, of its kind; two
of them apart unless both are read-only. -/
theorem fresh_tail {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    (hro : ∀ r < 7, r ∈ B.ro ↔ r ∈ baseRo) {g' : Nat → BitVec 64}
    (hb : BaseG c g') {m0 d : MachineData} (hm0 : m0 = c.m0)
    (hW : ∀ r, 7 ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) →
      Mapped d.dmem b n ∧ NoWrap b n ∧ 0 < n ∧ WinKind (c := c) B r b n)
    (hpair : ∀ r r2, 7 ≤ r → 7 ≤ r2 → r ≠ r2 → ∀ b n b2 n2, (B.regions g')[r]? = some (b, n) →
      (B.regions g')[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart b n b2 n2) :
    Fresh2 m0 d (Out c) B g' 7 := by
  subst hm0
  have hreg := cut_regions hrs hb
  intro r hr b n hbn
  obtain ⟨hmap, hnw, hpos, hk⟩ := hW r hr b n hbn
  refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 hro2 => ?_, fun hnb i hi => ?_, fun hbn' i hi => ?_⟩
  · by_cases h7 : 7 ≤ r2
    · exact hpair r r2 hr h7 (Ne.symm hne) b n b2 n2 hbn hb2 hro2
    · have hb2' : (baseList c)[r2]? = some (b2, n2) := by
        rw [hreg, List.getElem?_append_left (by rw [baseList_len]; omega)] at hb2; exact hb2
      obtain ⟨hc2, hn2⟩ := baseList_clean he r2 (by omega) b2 n2 hb2'
      rcases hk with ⟨hcl, hf, ho, hrro, -⟩ | ⟨hh, -⟩
      · have hn2' : r2 ∉ B.ro := hro2.resolve_left (not_not.mpr hrro)
        rcases base_rw hro (by omega) hn2' with rfl | rfl
        · cases hb2'; exact hf
        · cases hb2'; exact ho
      · exact apart_of_heapish hpos hn2 hh hc2
  · rcases hk with ⟨hcl, -⟩ | ⟨-, hbr⟩
    · exact hcl.2.2 i hi
    · exact absurd hbr hnb
  · rcases hk with ⟨-, -, -, -, hnbr⟩ | ⟨hh, -⟩
    · exact absurd hbn' hnbr
    · rcases hh i hi with h | h
      · exact .inl (.inl h)
      · exact .inr (Option.isNone_iff_eq_none.mp h)

end

section
variable [Host] {k : Nat} [Kraken.Labels]

/-- **A cut's regions are `RegsOk`**: the base ones clean, each window clean or in a block. -/
theorem regsOk_tail (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {g : Nat → BitVec 64} (hb : BaseG c g) {bl : List (BitVec 64 × Nat)}
    (hW : ∀ r, 7 ≤ r → ∀ b n, (B.regions g)[r]? = some (b, n) → Clean c b n ∨ ∃ q ∈ bl, Within b n q)
    {d : MachineData} : RegsOk c bl (B.envAt k g d) := fun r b n hbn => by
  change (B.regions g)[r]? = some (b, n) at hbn
  by_cases h7 : 7 ≤ r
  · exact hW r h7 b n hbn
  · have hb' : (baseList c)[r]? = some (b, n) := by
      rw [cut_regions hrs hb, List.getElem?_append_left (by rw [baseList_len]; omega)] at hbn
      exact hbn
    exact .inl (baseList_clean he r (by omega) b n hb').1

end

end

end ProverX64V3Clmul.Execute.SegRun.Args
