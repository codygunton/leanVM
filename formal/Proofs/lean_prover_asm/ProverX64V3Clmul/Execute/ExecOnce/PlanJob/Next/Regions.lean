module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.Table

/-!
# `next` (x86-64): the cuts' base regions

Every cut past the entry has the seven base regions (`baseList`): the frame, the iterator, the
pool `.LCPI557_0`, `bcmp`'s GOT slot, the map's header, the names' `Vec`, the flag. From region 7 on
a cut has windows: into the hints and their names (clean, read-only) or into the state's blocks
(outer memory, born).

- `BaseG`: the base regions' ghosts; `BaseG.gOf` kept by an edge whose ghosts are from 25 on;
- `cut_regions`: a cut's regions;
- `block_sub_regions`: a table's block is among its regions.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier

@[expose] public section

variable [Kraken.Labels]

/-- `.LCPI557_0`'s address. -/
abbrev poolAddr : BitVec 64 := (Kraken.label! nextPoolLabel).toBitVec

/-- The base regions. -/
def baseList (c : NC) : List (BitVec 64 × Nat) :=
  [(c.base, frameSize + 8), (c.it, 72), (poolAddr, 16), (gotAddr "bcmp", 8), (c.a.map, 32),
    (c.a.names, 24), (c.a.pr, 1)]

/-- The base regions' ghosts. -/
structure BaseG (c : NC) (g : Nat → BitVec 64) : Prop where
  g17 : g 17 = c.base
  rdi : g Reg64.rdi.idx = c.it
  g18 : g 18 = poolAddr
  g19 : g 19 = gotAddr "bcmp"
  g22 : g 22 = c.a.map
  g23 : g 23 = c.a.names
  g24 : g 24 = c.a.pr

end

public section

variable [Kraken.Labels] {c : NC}

/-- An edge keeps the base ghosts it does not give. -/
theorem BaseG.keep {g g' : Nat → BitVec 64} (h : BaseG c g) (hk : ∀ j < 25, g' j = g j) :
    BaseG c g' :=
  ⟨by rw [hk 17 (by decide)]; exact h.g17, by rw [hk _ (by decide)]; exact h.rdi,
    by rw [hk 18 (by decide)]; exact h.g18, by rw [hk 19 (by decide)]; exact h.g19,
    by rw [hk 22 (by decide)]; exact h.g22, by rw [hk 23 (by decide)]; exact h.g23,
    by rw [hk 24 (by decide)]; exact h.g24⟩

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
    (hj : j < m) (env : Env) : gOf σ env j = env.vars j := by
  simp only [gOf, sv, lookup_lt h hj, Option.getD_none]
  rfl

/-- An edge whose ghosts are all from `25` keeps the base ghosts. -/
theorem BaseG.gOf {g : Nat → BitVec 64} (hb : BaseG c g) {σ : List (Nat × Sym)}
    (hσ : ∀ q ∈ σ, 25 ≤ q.1) {env : Env} (henv : env.vars = g) : BaseG c (gOf σ env) :=
  hb.keep fun j hj => by rw [gOf_lt hσ hj, henv]

/-- **A cut's regions**: the base ones, then its windows. -/
theorem cut_regions {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {g : Nat → BitVec 64} (hb : BaseG c g) :
    B.regions g = baseList c ++ more.map fun p => (g p.1, p.2) := by
  simp only [Cut.regions, hrs, baseRs, List.cons_append, List.nil_append,
    List.map_cons, baseList, hb.g17, hb.rdi, hb.g18, hb.g19, hb.g22, hb.g23, hb.g24]

theorem baseList_len : (baseList c).length = 7 := rfl

/-- A cut's windows: its regions from 7 on. -/
theorem regions_tail {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {g : Nat → BitVec 64} (hb : BaseG c g) {r : Nat} (hr : 7 ≤ r) :
    (B.regions g)[r]? = (more.map fun p => (g p.1, p.2))[r - 7]? := by
  rw [cut_regions hrs hb, List.getElem?_append_right (by rw [baseList_len]; omega), baseList_len]

/-! ## The entry -/

omit [Kraken.Labels] in
/-- A byte of a region apart from a range is not in it. -/
theorem not_inRange_of_apart {a b : BitVec 64} {n m : Nat} (hb : NoWrap b m) (h : Apart a n b m)
    {i : Nat} (hi : i < n) (ha : NoWrap a n) : ¬ InRange b m (a + BitVec.ofNat 64 i) := by
  unfold NoWrap at ha hb
  unfold Apart at h
  rw [inRange_iff hb, toNat_add_ofNat _ _ (by omega)]
  omega

omit [Kraken.Labels] in
/-- A table's block is among its regions. -/
theorem block_sub_regions {size : Nat} {ctrl : BitVec 64} {mask : Nat} {b : Region}
    (hb : b ∈ HashTable.block size ctrl mask) : b ∈ HashTable.regions size ctrl mask := by
  unfold HashTable.regions
  split
  · rename_i h; simp [HashTable.block, h] at hb
  · exact hb


end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
