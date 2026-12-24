module

public import ProverAsm.Layout.X64.Build.D4Step
public import ProverAsm.Layout.X64.Build.D4Gpow

/-!
# The small fill's first edges

From D4's start (`c5`) and from the pages' buffer's first word (`cP4`), below a block of cells: to `cP4` (a page),
to the loop's head `cL4` before the first cell, or to S5's start `c6` (no cell).

- `exec_load`: the execution's words, as the start's, loaded at a cut with S3's regions;
- `fresh_ro1`: the one new region of a cut past S3's, read-only and outer memory's complement;
- `leafD4_edge`: a leaf `leafD4Ok` accepts at a cut of the small fill is an edge `edgeGen` accepts;
- `p6_empty`: the facts at `c6` with no cell.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns (Bufs)

set_option Elab.async false

@[expose] public section

/-- **A leaf `leafD4Ok` accepts, at a cut that is no stop site**, is an edge `edgeGen` and `alOk` accept. -/
theorem leafD4_edge {A B : Cut2} {lf : Leaf} {j : Nat} (h : leafD4Ok A lf = true) (hj : lf.stop = .at j)
    (hB : cutD4 j = some B) (hs : j ∉ stopSites) : edgeGen A B lf.S = true ∧ alOk A B lf.S = true := by
  rcases leafD4_cases h with ⟨j', hj', hst, -⟩ | ⟨j', B', hj', hB', he, hal⟩ | ⟨l, r, hj', -⟩
  · rw [hj] at hj'
    cases hj'
    exact absurd hst hs
  · rw [hj] at hj'
    cases hj'
    rw [hB] at hB'
    cases hB'
    exact ⟨he, hal⟩
  · rw [hj] at hj'
    cases hj'

/-- **The one new region of a cut past S3's**, read-only and not born: its bytes mapped, not wrapping, apart from
each region not read-only, none outer memory. -/
theorem fresh_ro1 [Kraken.Labels] {m0 d : MachineData} {Out : BitVec 64 → Prop} {B : Cut2} {g' : Nat → BitVec 64}
    {p : Nat} (hlen : B.rs.length = p + 1) (hro : p ∈ B.ro) (hnb : p ∉ B.born) {b : BitVec 64} {n : Nat}
    (hb : (B.regions g')[p]? = some (b, n)) (hmap : Mapped d.dmem b n) (hnw : NoWrap b n)
    (happ : ∀ r2 b2 n2, r2 ≠ p → (B.regions g')[r2]? = some (b2, n2) → r2 ∉ B.ro → Apart b n b2 n2)
    (hout : ∀ i < n, ¬ Out (b + BitVec.ofNat 64 i)) : Fresh2 m0 d Out B g' p := by
  intro r hr b' n' hb'
  have hrp : r = p := by
    rcases Nat.lt_or_ge r (p + 1) with h | h
    · omega
    · rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hb'
      cases hb'
  subst hrp
  rw [hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 hor => ?_, fun _ => hout, fun h => absurd h hnb⟩
  rcases hor with h | h
  · exact absurd hro h
  · exact happ r2 b2 n2 hne hb2 h

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **A word of the execution, as at the start**, loaded at a cut with S3's regions first whose ghost 18 is the
execution and whose memory agrees with the start's on it. -/
theorem exec_load {A : Cut2} {ex : List (Nat × Nat)} (hAr : A.rs = rs3 ++ ex) {g : Nat → BitVec 64}
    {d : MachineData} (h18 : g 18 = proveBuildLoc.exec m0)
    (hK : ∀ q, ArgBytes a m0 q → d.dmem.get? q = m0.dmem.get? q) {o n : Nat} (ho : o + 8 ≤ 296)
    (hu : UsizeAt m0.dmem (off (proveBuildLoc.exec m0) o) n) : (A.envAt k g d).load 1 o 8 = BitVec.ofNat 64 n := by
  have hb : (A.envAt k g d).base 1 = proveBuildLoc.exec m0 := by
    show ((A.regions g)[1]?.map (·.1)).getD 0 = _
    rw [Cut.regions_get, hAr, List.getElem?_append_left (by decide), show rs3[1]? = some (18, 296) from rfl]
    exact h18
  refine load_usizeAt ?_
  rw [hb]
  refine usizeAt_agree hu fun i hi => hK _ (.inl ?_)
  show InRange _ _ (proveBuildLoc.exec m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inR _ (by omega)

/-- The memory's pages' `Vec` at the start: its buffer at the execution's word `8`, its length at `16`. -/
theorem pages_vec (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) :
    UsizeAt m0.dmem (off (proveBuildLoc.exec m0) 8) a.pagesBuf.toNat ∧
      UsizeAt m0.dmem (off (proveBuildLoc.exec m0) 16) a.mem.pages.size ∧ a.mem.pages.size ≤ a.pagesCap := by
  obtain ⟨⟨⟨-, -, ⟨cap, hc, h8, h16, hle, -⟩, -⟩, hcap, -⟩, -⟩ := h.args
  have : cap = a.pagesCap := usize_uniq (by simpa [off] using hc) hcap
  subst this
  exact ⟨h8, h16, hle⟩

/-- The first page's address, the pages' buffer's first word at the start. -/
theorem pages_word0 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hs : 0 < a.mem.pages.size) :
    UsizeAt m0.dmem a.pagesBuf (a.pages 0).toNat := by
  obtain ⟨⟨⟨-, -, -, -, hpg⟩, -⟩, -⟩ := h.args
  have := (hpg 0 hs).2.1
  rwa [show off a.pagesBuf (8 * 0) = a.pagesBuf by simp [off]] at this

/-- **The pages' buffer's first word** is the first page, loaded at a cut whose region `r` is the pages' buffer and
whose memory agrees with the start's on the arguments' bytes. -/
theorem page0_load (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {A : Cut2} {g : Nat → BitVec 64}
    {d : MachineData} {r : Nat} (hb : (A.envAt k g d).base r = a.pagesBuf)
    (hK : ∀ q, ArgBytes a m0 q → d.dmem.get? q = m0.dmem.get? q) (hs : 0 < a.mem.pages.size) :
    (A.envAt k g d).load r 0 8 = BitVec.ofNat 64 (a.pages 0).toNat := by
  obtain ⟨-, -, hle⟩ := pages_vec h
  have hcap : a.pagesCap ≠ 0 := by omega
  have hm : (a.pagesBuf, 8 * a.pagesCap) ∈ memBlocks a := by simp [memBlocks, hcap]
  refine load_usizeAt ?_
  rw [hb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine usizeAt_agree (pages_word0 h hs) fun i hi => hK _ (.inr ⟨_, hm, ?_⟩)
  exact inR _ (by omega)

end

/-! ## The conditions -/

section
variable [Kraken.Labels] {env : Env}

theorem lenZ_true (h : lenZ.eval env = true) : env.vars 24 = 0 := by
  simpa [lenZ, SBool.eval, Sym.eval, CmpOp.apply] using h

theorem lenZ_false (h : lenZ.eval env = false) : env.vars 24 ≠ 0 := by
  simpa [lenZ, SBool.eval, Sym.eval, CmpOp.apply] using h

theorem pagesZ_true (h : pagesZ.eval env = true) : env.load 1 16 8 = 0 := by
  simpa [pagesZ, SBool.eval, Sym.eval, CmpOp.apply] using h

theorem pagesZ_false (h : pagesZ.eval env = false) : env.load 1 16 8 ≠ 0 := by
  simpa [pagesZ, SBool.eval, Sym.eval, CmpOp.apply] using h

theorem smallC_false (h : smallC.eval env = false) : (env.vars 24).toNat < 1024 := by
  simp only [smallC, SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.not_eq_false', BitVec.ult,
    decide_eq_true_eq] at h
  simpa using h

theorem smallC_true (h : smallC.eval env = true) : 1024 ≤ (env.vars 24).toNat := by
  simp only [smallC, SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.not_eq_true', BitVec.ult,
    decide_eq_false_iff_not] at h
  simpa using h

/-- A condition among a leaf's holds. -/
theorem cond_of {cs : List (SBool × Bool)} (hc : CondsOk env cs) {c : SBool} {v : Bool} (h : (c, v) ∈ cs) :
    c.eval env = v :=
  mem_of_allOf hc h

end

/-- D4's cut at a directive is one of its cuts. -/
theorem cutD4_dom {j : Nat} {B : Cut2} (h : cutD4 j = some B) :
    (j = 2165 ∧ B = cP4) ∨ (j = 2174 ∧ B = cH4) ∨ (j = 2348 ∧ B = cL4) ∨ (j = 2362 ∧ B = cC4) ∨
      (j = 2370 ∧ B = cG4) ∨ (j = 2382 ∧ B = c6) := by
  unfold cutD4 at h
  split at h <;> simp_all

end

end ProverAsm.Layout.X64.Build
