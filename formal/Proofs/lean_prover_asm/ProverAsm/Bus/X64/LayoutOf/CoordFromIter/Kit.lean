module

public import ProverAsm.Bus.X64.LayoutOf.CoordFromIter.Inv

/-!
# `coords`: the regions every cut has

Every cut's first five regions are `rs0` (the frame, the result's 24 bytes, the GOT slots of `malloc`,
`realloc` and `posix_memalign`) and its dirty ranges the frame's and its born regions' (`StdC`): a standard
cut with `N = 5`, the result (region 1) the one the function writes at its exit (`std_cut`). The input the
function reads, the slice of tuples and their trees, is the function's to read (`slice_mine`, `blk_mine`):
as at the entry at every cut (`Term.mine_kept`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.CoordFromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Bus.X64.LayoutOf
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)
open ProverAsm.Model.Layout.Verifier (FormRs)

set_option Elab.async false

@[expose] public section

/-- The label regions every cut has: the GOT slots. -/
def labsC : List (Label × Nat) :=
  [(gotLabel "malloc", 2), (gotLabel "realloc", 3), (gotLabel "posix_memalign", 4)]

/-- **A standard cut**: its first regions `rs0`, its label regions `labsC`, its dirty ranges on the frame or
born regions. -/
def StdC (c : Cut2) : Bool := c.rs.take 5 == rs0 && c.labels == labsC && DirtyOk F c

/-- The inputs' blocks: the tuples' buffers and trees. -/
abbrev inBlocks (rows : List FormsShape) : List Blk := rows.flatMap FormsShape.blocks

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {fss : List (List FormRs)}
  {rows : List FormsShape} {m0 : MachineData}

/-- The entry state, unpacked. -/
theorem pre_parts (hpre : CoordFromIterPre rt S σ0 fss rows m0) :
    RtPre rt S σ0 m0 ∧ m0.df = false ∧ (rspOf m0).toNat % 16 = 8 ∧ fss.length < 2 ^ 32 ∧
      reg m0 .rdx = off (reg m0 .rsi) (24 * fss.length) ∧ rows.length = fss.length ∧
      (∀ i (h : i < fss.length) (h' : i < rows.length),
        FormsAt m0.dmem (off (reg m0 .rsi) (24 * i)) fss[i] rows[i]) ∧
      (∀ fs ∈ fss, fs.length < 2 ^ 32 ∧ ∀ f ∈ fs, CoordOk f) ∧
      BlocksLive σ0 m0.dmem (inBlocks rows) ∧ Mapped m0.dmem (reg m0 .rdi) 24 ∧
      Mapped m0.dmem (reg m0 .rsi) (24 * fss.length) ∧
      NotOwned σ0 [(reg m0 .rdi, 24), (reg m0 .rsi, 24 * fss.length)] ∧ GotApart (reg m0 .rdi) 24 ∧
      GotApart (reg m0 .rsi) (24 * fss.length) ∧
      Statement.TranscriptTier.Disjoint ([(reg m0 .rdi, 24), (reg m0 .rsi, 24 * fss.length)] ++
        stackRegion m0 S :: inBlocks rows) := hpre

/-- The result, the slice and the inputs' blocks: each not wrapping, apart from the stack. -/
theorem pre_apart (hpre : CoordFromIterPre rt S σ0 fss rows m0) :
    NoWrap (reg m0 .rdi) 24 ∧ NoWrap (reg m0 .rsi) (24 * fss.length) ∧
      Apart (reg m0 .rdi) 24 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      Apart (reg m0 .rsi) (24 * fss.length) (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      (∀ b ∈ inBlocks rows, Apart b.1 b.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hnw, hpw⟩ := pre_parts hpre
  simp only [List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
    forall_eq_or_imp] at hpw
  refine ⟨hnw (reg m0 .rdi, 24) (by simp), hnw (reg m0 .rsi, 24 * fss.length) (by simp), hpw.1.2.1, hpw.2.1.1, fun b hb => ?_⟩
  exact DyingNext.apart_symm (hpw.2.2.1 b hb)

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {fss : List (List FormRs)}
  {rows : List FormsShape} {m0 : MachineData}

/-- **The context of the frame**: 272 bytes, no callee-only regions. -/
theorem ctx (hpre : CoordFromIterPre rt S σ0 fss rows m0) (hS : 272 ≤ S) : Ctx 272 S [] σ0 m0 :=
  Ctx.of_pre (pre_parts hpre).1 hS fun _ h => absurd h not_inRegions_nil

/-- **A byte of the result is the function's** until the exit. -/
theorem out_mine (hpre : CoordFromIterPre rt S σ0 fss rows m0) (hC : Ctx 272 S [] σ0 m0) {i : Nat}
    (hi : i < 24) : Mine [] σ0 S m0 (reg m0 .rdi + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hmap, -, hno, -⟩ := pre_parts hpre
  obtain ⟨hnw, -, hap, -⟩ := pre_apart hpre
  exact mine_of_region hC hmap ⟨hnw, hap⟩
    (fun j hj h => hno _ ⟨_, List.mem_cons_self, DyingNext.inRange_off hj (by omega)⟩ h)
    (fun _ _ => not_inRegions_nil) hi

/-- **A byte of the slice is the function's to read.** -/
theorem slice_mine (hpre : CoordFromIterPre rt S σ0 fss rows m0) (hC : Ctx 272 S [] σ0 m0) {i : Nat}
    (hi : i < 24 * fss.length) : Mine [] σ0 S m0 (reg m0 .rsi + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, hn, -, -, -, -, -, -, hmap, hno, -⟩ := pre_parts hpre
  obtain ⟨-, hnw, -, hap, -⟩ := pre_apart hpre
  exact mine_of_region hC hmap ⟨hnw, hap⟩
    (fun j hj h => hno _ ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, DyingNext.inRange_off hj (by omega)⟩ h)
    (fun _ _ => not_inRegions_nil) hi

/-- **A byte of an input block is the function's to read.** -/
theorem blk_mine (hpre : CoordFromIterPre rt S σ0 fss rows m0) (hC : Ctx 272 S [] σ0 m0) {b : Blk}
    (hb : b ∈ inBlocks rows) {i : Nat} (hi : i < b.2) : Mine [] σ0 S m0 (b.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hrt, -, -, -, -, -, -, -, hbl, -⟩ := pre_parts hpre
  obtain ⟨hlive, hmap, hnw⟩ := hbl b hb
  exact mine_of_region hC hmap ⟨hnw, (pre_apart hpre).2.2.2.2 b hb⟩
    (fun j hj => hrt.2.2.1.1 b hlive j hj) (fun _ _ => not_inRegions_nil) hi

/-- **A GOT slot's byte is the function's to read.** -/
theorem got_mine' (hpre : CoordFromIterPre rt S σ0 fss rows m0) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat}
    (hi : i < 8) : Mine [] σ0 S m0 (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨hrt, -⟩ := pre_parts hpre
  exact ⟨by rw [GotSlots.byte hrt.2.2.2.2.1 hl hi]; rfl, (hrt.2.2.2.2.1.1 _ hl).2.2 i hi,
    hrt.2.2.2.2.2 _ hl i hi, not_inRegions_nil⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fss : List (List FormRs)}
  {rows : List FormsShape} {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

set_option linter.deprecated false in
omit [Host] in
theorem rs_getC (hc : StdC c = true) {i : Nat} (hi : i < 5) : c.rs[i]? = rs0[i]? := by
  simp only [StdC, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1.1, List.getElem?_take, if_pos hi]

theorem region_getC (hc : StdC c = true) {d : MachineData} {i : Nat} (hi : i < 5) :
    (c.envAt k g d).regions[i]? = (rs0[i]?).map fun p => (g p.1, p.2) := by
  show (c.regions g)[i]? = _
  rw [Cut.regions_get, rs_getC hc hi]

omit [Host] in
theorem std_dirty (hc : StdC c = true) : DirtyOk F c = true := by
  simp only [StdC, Bool.and_eq_true] at hc
  exact hc.2

/-- **The bases of the regions every cut has.** -/
theorem baseC (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) c P g st) (hc : StdC c = true) :
    g 17 = rspOf m0 - BitVec.ofNat 64 F ∧ g 5 = reg m0 .rdi ∧ g 18 = gotAddr "malloc" ∧
      g 19 = gotAddr "realloc" ∧ g 20 = gotAddr "posix_memalign" := by
  have hl : c.labels = labsC := by simp only [StdC, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.2
  have hlab : ∀ l j, labsC.lookup l = some j →
      (c.envAt k g st.data).base j = (Kraken.Labels.label! l).toBitVec :=
    fun l j h => hA.m.labels l j (by
      show c.S.labels.lookup l = _; simp only [Cut2.S, init]; rw [hl]; exact h)
  have h2 := hlab (gotLabel "malloc") 2 rfl
  have h3 := hlab (gotLabel "realloc") 3 rfl
  have h4 := hlab (gotLabel "posix_memalign") 4 rfl
  rw [Env.base_eq (region_getC (k := k) (g := g) (d := st.data) hc (i := 2) (by decide))] at h2
  rw [Env.base_eq (region_getC (k := k) (g := g) (d := st.data) hc (i := 3) (by decide))] at h3
  rw [Env.base_eq (region_getC (k := k) (g := g) (d := st.data) hc (i := 4) (by decide))] at h4
  exact ⟨base17 hA, hA.fixed.regs .rdi, h2, h3, h4⟩

/-- **A standard cut is a `StdCut`** with `N = 5`, the result (region 1) apart from the GOT slots. -/
theorem std_cut (hpre : CoordFromIterPre rt S σ0 fss rows m0) (hC : Ctx 272 S [] σ0 m0)
    (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) c P g st) (hc : StdC c = true) :
    StdCut F 5 [1] [] σ0 S m0 c g := by
  obtain ⟨h17, h5, h18, h19, h20⟩ := baseC hA hc
  obtain ⟨hrt, -, -, -, -, -, -, -, -, -, -, -, hgo, -⟩ := pre_parts hpre
  have hnw := (pre_apart hpre).1
  have hr : ∀ i (hi : i < 5), (c.regions g)[i]? = (rs0[i]?).map fun p => (g p.1, p.2) :=
    fun i hi => region_getC (k := k) (d := st.data) hc hi
  have hgot : ∀ l ∈ runtimeSyms, 0 < 8 ∧ NoWrap (gotAddr l) 8 ∧
      ∀ j < 8, Mine [] σ0 S m0 (gotAddr l + BitVec.ofNat 64 j) := fun l hl =>
    ⟨by decide, (hrt.2.2.2.2.1.1 l hl).2.1, fun j hj => got_mine' hpre hl hj⟩
  refine ⟨by rw [hr 0 (by decide), ← h17]; rfl, fun i b n hi0 hi h => ?_, fun i hi b n h => ?_,
    fun i hi => by simp only [List.mem_singleton] at hi; subst hi; decide⟩
  · rw [hr i hi] at h
    match i, hi0, hi with
    | 1, _, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [h5]
      exact ⟨by decide, hnw, fun j hj => out_mine hpre hC hj⟩
    | 2, _, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [h18]; exact hgot _ (by simp [runtimeSyms])
    | 3, _, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [h19]; exact hgot _ (by simp [runtimeSyms])
    | 4, _, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [h20]; exact hgot _ (by simp [runtimeSyms])
  · simp only [List.mem_singleton] at hi
    subst hi
    rw [hr 1 (by decide)] at h
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h5]
    exact hgo

end

end

end ProverAsm.Bus.X64.LayoutOf.CoordFromIter
