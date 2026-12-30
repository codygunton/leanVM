module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.CInv
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
public import ProverX64V3Clmul.Shim.ProgramNew.Coll.SortKit

/-!
# `Program::new`'s collect: the edges' common facts

- `phaseG_ghosts`, `cs_ghosts`: the loop's state reads only its ghosts (`vecGhosts`).
- `cs_stack`: the loop's state across a leaf that writes only the stack.
- `fresh_nb`: a cut's regions from `11` on, each inside a block the function holds, are new at an
  edge (`Fresh2`).
- `load_node`: a load from a live node reads the map's memory at `coll`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverAsm.Bus.X64 (BTree.restBlocks BTree.Live BTree.Agree)

set_option Elab.async false

@[expose] public section

variable {Tb : Prop}

/-! ## Ghosts -/

section
variable [Kraken.Labels] {rt : Runtime} {r : Run}

/-- The ghosts the blocks' loop reads. -/
def phGhosts : List Nat := [31, 36, 40, 60, 61, 62, 63, 64, 65, 66, 67, 72]

/-- **The loop's facts read only their ghosts.** -/
theorem phaseG_ghosts {cj : Nat} {ex : List HeapBlock} {g g' : Nat → BitVec 64} {d : MachineData}
    (hg : ∀ j ∈ phGhosts, g' j = g j) (h : PhaseG rt r cj ex g d) : PhaseG rt r cj ex g' d := by
  have e : ∀ j, j ∈ phGhosts → g' j = g j := hg
  obtain ⟨⟨h1, h2, h3, h31, h4, h5, h6, h7, h8, hw, hs, hrt⟩, hcj, h67, h72⟩ := h
  rw [← e 31 (by decide), ← e 65 (by decide)] at *
  refine ⟨⟨h1, h2, h3, h31, by rw [e 40 (by decide)]; exact h4, by rw [e 36 (by decide)]; exact h5,
    by rw [e 64 (by decide)]; exact h6, by rw [e 66 (by decide)]; exact h7, fun j hj => ?_, hw, hs, hrt⟩,
    hcj, by rw [e 67 (by decide)]; exact h67, by rw [e 72 (by decide)]; exact h72⟩
  rw [e (60 + j) (by interval_cases j <;> decide)]
  exact h8 j hj

/-- **The collect's state reads only its ghosts.** -/
theorem cs_ghosts {cj : Nat} {t : PNode} {hh : Nat} {D : DataMem} {k : Nat} {F live : List HeapBlock}
    {g g' : Nat → BitVec 64} {d : MachineData} (hg : ∀ j ∈ vecGhosts, g' j = g j)
    (h : CS rt r cj t hh D k F live g d) : CS rt r cj t hh D k F live g' d := by
  have e : ∀ j, j ∈ vecGhosts → g' j = g j := hg
  obtain ⟨hp, h1, h77, h2⟩ := h
  have hp' := phaseG_ghosts (fun j hj => e j (by revert j; decide)) hp
  rw [← e 73 (by decide)] at hp' h2
  exact ⟨hp', h1, by rw [e 77 (by decide)]; exact h77, h2⟩

/-- **`BlkG` in memory that agrees on the stacked words and `bytecode.blocks`**, other blocks besides,
the runtime holding them there. -/
theorem blkG_congr3 {cj : Nat} {ex ex' : List HeapBlock} {g : Nat → BitVec 64} {d d' : MachineData}
    (h : BlkG rt r cj ex g d)
    (ha : AgreeBlks ((g 31, 128 * r.prog.length) ::
      bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj) d.dmem d'.dmem)
    (hrt : RtIn True rt r.σ0 r.m0 ((g 31, 128 * r.prog.length) ::
      bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj ++ ex') d') :
    BlkG rt r cj ex' g d' := by
  obtain ⟨h1, h2, h3, h31, h4, h5, h6, h7, h8, hw, hs, -⟩ := h
  obtain ⟨hs', heq⟩ := blocks_congr hs (ha.mono fun b hb => List.mem_cons_of_mem _ hb)
  refine ⟨h1, h2, h3, h31, h4, h5, h6, h7, h8, words_congr hw fun i hi => ?_, hs', by rw [heq]; exact hrt⟩
  rw [stackedOf_length] at hi
  exact ha _ List.mem_cons_self i (by simp only; omega)

/-- `BlkG` with other blocks besides, the runtime holding them. -/
theorem blkG_ex {cj : Nat} {ex ex' : List HeapBlock} {g : Nat → BitVec 64} {d : MachineData}
    (h : BlkG rt r cj ex g d)
    (hrt : RtIn True rt r.σ0 r.m0 ((g 31, 128 * r.prog.length) ::
      bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj ++ ex') d) : BlkG rt r cj ex' g d := by
  obtain ⟨h1, h2, h3, h31, h4, h5, h6, h7, h8, hw, hs, -⟩ := h
  exact ⟨h1, h2, h3, h31, h4, h5, h6, h7, h8, hw, hs, hrt⟩

end

/-! ## Writes on the stack -/

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

omit [Host] in
/-- The `Vec`'s buffer, when it has bytes, is a block the function holds. -/
theorem vec_mem {live : List HeapBlock} {t : PNode} {L : Nat} {buf : BitVec 64} (hL : L ≠ 0) :
    (buf, 32 * L) ∈ collNb live t L buf := by
  have := mem_vecBlock (size := 32) (ptr := buf.toNat) (cap := L) hL
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  exact List.mem_append_right _ (List.mem_append_right _ this)

/-- **The collect's state across writes on the stack.** -/
theorem cs_stack (hr : r.Ok rt S) {cj : Nat} {t : PNode} {hh : Nat} {D : DataMem} {k : Nat}
    {F live : List HeapBlock} {g : Nat → BitVec 64} {d d' : MachineData}
    (h : CS rt r cj t hh D k F live g d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df)
    (hR : ∀ a, R a → scratchRet r.m0 S a) : CS rt r cj t hh D k F live g d' := by
  obtain ⟨hp, hsh, h77, hL, hk', hlive, hag, he, hm, hnw, hnd, hh64⟩ := h
  have hrt := hp.1.2.2.2.2.2.2.2.2.2.2.2
  have hA := RtIn.agree hr.2 hrt hs hR
  refine ⟨phaseG_write hr hp hs hk hdf fun a ha => .inl (hR a ha), hsh, h77, hL, hk', hlive,
    fun b hb i hi => (hA b (List.mem_append_right _ (List.mem_append_left _ hb)) i hi).trans
      (hag b hb i hi), ?_, mapped_congr hm ?_, hnw, hnd, hh64⟩
  · by_cases h0 : t.count = 0
    · have hk0 : k = 0 := by omega
      subst hk0
      intro i hi
      simp at hi
    · refine elems_congr he fun i hi => ?_
      have hx := List.mem_append_right ((g 31, 128 * r.prog.length) ::
        bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj) (vec_mem (live := live) (t := t)
          (buf := g 73) h0)
      have := hA _ hx i (by simp only [List.length_take, entries_length] at hi; omega)
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · intro i hi
    by_cases h0 : t.count = 0
    · omega
    · have hx := List.mem_append_right ((g 31, 128 * r.prog.length) ::
        bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj) (vec_mem (live := live) (t := t)
          (buf := g 73) h0)
      exact hA _ hx i hi

end

/-! ## New regions -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8}
  {prog : List ProverAsm.Model.Execute.Op} {hints : List (Nat × List ProverAsm.Model.Execute.RHint)}
  {cbl : List HeapBlock} {m0 : MachineData} {k : Nat} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A cut's regions from `11` on are new**, each inside a block the function holds, born, and
apart from each other unless both are read-only. -/
theorem fresh_nb (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : BaseOk c = true) {B : Cut2}
    {g' : Nat → BitVec 64} (hbase : ∀ j < 11, (B.regions g')[j]? = (c.regions g)[j]?)
    {nb : List HeapBlock} (hrt : RtIn Tb rt σ0 m0 nb st.data)
    (hin : ∀ q, 11 ≤ q → ∀ b n, (B.regions g')[q]? = some (b, n) →
      0 < n ∧ ∃ x ∈ nb, ∃ o, o + n ≤ x.2 ∧ b = x.1 + BitVec.ofNat 64 o)
    (hborn : ∀ q, 11 ≤ q → q < B.rs.length → q ∈ B.born)
    (hsep : ∀ q q2 b n b2 n2, 11 ≤ q → 11 ≤ q2 → q2 ≠ q → (B.regions g')[q]? = some (b, n) →
      (B.regions g')[q2]? = some (b2, n2) → (q ∉ B.ro ∨ q2 ∉ B.ro) → Apart b n b2 n2)
    {d' : MachineData} (hk : Kept st.data.dmem d'.dmem) : Fresh2 m0 d' (Out σ0 S m0) B g' 11 := by
  have hrt0 := hrt
  obtain ⟨-, σ, hrt', -, -, -, how, -, -⟩ := hrt0
  intro q hq b n hb
  obtain ⟨hn, x, hx, o, hon, rfl⟩ := hin q hq b n hb
  have hl := (how.2 x hx).2.1
  obtain ⟨hmap, hnw, -, -, -, hlt⟩ := hrt'.2.1.1.2.2 x hl
  have hxo : (x.1 + BitVec.ofNat 64 o).toNat = x.1.toNat + o := toNat_add_ofNat _ _ (by omega)
  have hql := regions_lt (B := B.toCut) (g' := g') hb
  refine ⟨fun i hi => hk _ (by rw [Repr.addr_add]; exact hmap _ (by omega)),
    by unfold NoWrap; rw [hxo]; unfold NoWrap at hnw; omega, fun q2 b2 n2 hne hb2 hro => ?_,
    fun h => absurd (hborn q hq hql) h, fun _ i hi => ?_⟩
  · by_cases hq2 : q2 < 11
    · rw [hbase q2 hq2] at hb2
      have hnw2 := hA.wf.noWrap q2 b2 n2 hb2
      have h0 : 0 < n2 := by
        simp only [BaseOk, Bool.and_eq_true, beq_iff_eq] at hc
        have hrs' : c.rs[q2]? = baseRs[q2]? := by rw [← hc.1, List.getElem?_take_of_lt hq2]
        replace hb2 : (c.regions g)[q2]? = some (b2, n2) := hb2
        rw [Cut.regions_get, hrs'] at hb2
        revert hb2
        generalize hqq : baseRs[q2]? = qq
        intro hb2
        cases qq with
        | none => cases hb2
        | some qq =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2
          rw [← hb2.2]
          exact baseRs_pos q2 hq2 qq hqq
      exact apart_sub (apart_base hpre hS hA hc hrt hx hq2 hb2 hnw2 h0) hon hlt
    · exact hsep q q2 _ n b2 n2 hq (by omega) hne hb hb2 hro
  · rw [Repr.addr_add]
    rcases (how.2 x hx).2.2 (o + i) (by omega) with h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)

end


/-! ## An edge of the collect -/

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **An edge between two cuts of the collect**: the regions from `11` on of the target inside blocks
the function holds (born, apart unless both read-only), the frame's writes covered, the rest in born
regions. -/
theorem next_c (hr : r.Ok rt S) (hS : fsz ≤ S) {A B : Cut2}
    {P' : (Nat → BitVec 64) → MachineData → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : r.At S A P g st) (hbA : BaseOk A = true)
    (hbB : BaseOk B = true) {Sl : SState} (hm : Match (A.envAt r.k g st.data) Sl st'.data)
    (hpc : st'.pc = Host.addrOf (r.k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B 11 Sl lim = true) (hσ : ∀ j < 26, σ.lookup j = none)
    {l1 l2 : List (Nat × Nat × Nat)} (hl : A.dirty ++ lim = l1 ++ l2)
    (hc : l1.all (covered σ [] A B) = true)
    (hl2 : l2.all (fun q ↦ A.born.contains q.1 && decide (q.2.2 ≤ sizeAt A.toCut q.1)) = true)
    {nb : List HeapBlock} (hrt : RtIn Tb rt r.σ0 r.m0 nb st.data)
    (hin : ∀ q, 11 ≤ q → ∀ b n, (B.regions (gOf σ (A.envAt r.k g st.data)))[q]? = some (b, n) →
      0 < n ∧ ∃ x ∈ nb, ∃ o, o + n ≤ x.2 ∧ b = x.1 + BitVec.ofNat 64 o)
    (hborn : ∀ q, 11 ≤ q → q < B.rs.length → q ∈ B.born)
    (hsep : ∀ q q2 b n b2 n2, 11 ≤ q → 11 ≤ q2 → q2 ≠ q →
      (B.regions (gOf σ (A.envAt r.k g st.data)))[q]? = some (b, n) →
      (B.regions (gOf σ (A.envAt r.k g st.data)))[q2]? = some (b2, n2) → (q ∉ B.ro ∨ q2 ∉ B.ro) →
      Apart b n b2 n2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt r.k (gOf σ (A.envAt r.k g st.data)) st'.data) =
      (B.envAt r.k (gOf σ (A.envAt r.k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt r.k (gOf σ (A.envAt r.k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt r.k g st.data)) st'.data) :
    r.At S B P' (gOf σ (A.envAt r.k g st.data)) st' :=
  hA.next_out hm hpc hok (fresh_nb hr.2 hS hA hbA
      (base_keep (gOf_lt26 hσ) (rs_of_baseOk hbA) (rs_of_baseOk hbB)) hrt hin hborn hsep
      (hm.kept_ro hA.wf)) hal hbd
    (cov_sort hA hl hc hl2 (fun _ h => h) fun _ h => .inr h) hP

omit [Host] in
/-- A cut without regions past the base has none from `11` on. -/
theorem regions_none11 {B : Cut2} (hB : B.rs.length = 11) {g' : Nat → BitVec 64} {q : Nat}
    (hq : 11 ≤ q) {b : BitVec 64} {n : Nat} (h : (B.regions g')[q]? = some (b, n)) : False := by
  rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at h
  cases h

omit [Host] in
/-- An edge to a cut without regions past the base. -/
theorem fresh_none11 {B : Cut2} (hB : B.rs.length = 11) {g' : Nat → BitVec 64}
    {Q : BitVec 64 → Nat → Prop} : ∀ q, 11 ≤ q → ∀ b n, (B.regions g')[q]? = some (b, n) → Q b n :=
  fun _ hq _ _ h => (regions_none11 hB hq h).elim

omit [Host] in
/-- **A cut with one region past the base** (born, inside the block `x` the function holds): its
regions' facts for an edge (`next_c`). -/
theorem one_reg {B : Cut2} {j sz : Nat} (hB : B.rs = baseRs ++ [(j, sz)]) (hb : B.born = [11])
    {g' : Nat → BitVec 64} {nb : List HeapBlock} {x : HeapBlock} (hx : x ∈ nb) (hsz : 0 < sz)
    (hle : sz ≤ x.2) (hj : g' j = x.1) :
    (∀ q, 11 ≤ q → ∀ b n, (B.regions g')[q]? = some (b, n) →
      0 < n ∧ ∃ x ∈ nb, ∃ o, o + n ≤ x.2 ∧ b = x.1 + BitVec.ofNat 64 o) ∧
    (∀ q, 11 ≤ q → q < B.rs.length → q ∈ B.born) ∧
    (∀ q q2 b n b2 n2, 11 ≤ q → 11 ≤ q2 → q2 ≠ q → (B.regions g')[q]? = some (b, n) →
      (B.regions g')[q2]? = some (b2, n2) → (q ∉ B.ro ∨ q2 ∉ B.ro) → Apart b n b2 n2) := by
  have hreg : ∀ q, 11 ≤ q → ∀ b n, (B.regions g')[q]? = some (b, n) → q = 11 ∧ b = g' j ∧ n = sz := by
    intro q hq b n h
    rw [Cut.regions_get, hB] at h
    rcases Nat.lt_or_ge q 12 with h12 | h12
    · obtain rfl : q = 11 := by omega
      simp only [baseRs, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨rfl, h.1.symm, h.2.symm⟩
    · rw [List.getElem?_eq_none (by simp [baseRs]; omega)] at h
      cases h
  refine ⟨fun q hq b n h => ?_, fun q hq hql => ?_, fun q q2 b n b2 n2 hq hq2 hne h h2 _ => ?_⟩
  · obtain ⟨-, rfl, rfl⟩ := hreg q hq b n h
    exact ⟨hsz, x, hx, 0, by omega, by rw [hj]; exact (BitVec.add_zero _).symm⟩
  · have : B.rs.length = 12 := by rw [hB]; rfl
    rw [hb]; simp only [List.mem_singleton]; omega
  · exact absurd ((hreg q2 hq2 b2 n2 h2).1.trans (hreg q hq b n h).1.symm) hne

omit [Host] in
/-- A region past the base of a cut `baseRs ++ L` is `L`'s. -/
theorem reg_of {B : Cut2} {L : List (Nat × Nat)} (hB : B.rs = baseRs ++ L) {g' : Nat → BitVec 64}
    {q : Nat} (hq : 11 ≤ q) {b : BitVec 64} {n : Nat} (h : (B.regions g')[q]? = some (b, n)) :
    ∃ (hi : q - 11 < L.length), b = g' L[q - 11].1 ∧ n = L[q - 11].2 := by
  have hl : baseRs.length ≤ q := by simp only [baseRs, List.length_cons, List.length_nil]; omega
  rw [Cut.regions_get, hB, List.getElem?_append_right hl, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, he⟩ := h
  simp only [baseRs, List.length_cons, List.length_nil] at ha
  obtain ⟨hi, hai⟩ := List.getElem?_eq_some_iff.mp ha
  simp only [Prod.mk.injEq] at he
  exact ⟨hi, by rw [hai]; exact he.1.symm, by rw [hai]; exact he.2.symm⟩

omit [Host] in
/-- **The regions past the base** of a cut `baseRs ++ L`, born, each within a block the function
holds; those not both read-only apart. -/
theorem regs_of {B : Cut2} {L : List (Nat × Nat)} (hB : B.rs = baseRs ++ L)
    (hb : ∀ i < L.length, 11 + i ∈ B.born) {g' : Nat → BitVec 64} {nb : List HeapBlock}
    (hin : ∀ i (hi : i < L.length), 0 < L[i].2 ∧
      ∃ x ∈ nb, ∃ o, o + L[i].2 ≤ x.2 ∧ g' L[i].1 = x.1 + BitVec.ofNat 64 o)
    (hsep : ∀ i i2 (hi : i < L.length) (hi2 : i2 < L.length), i2 ≠ i →
      (11 + i ∉ B.ro ∨ 11 + i2 ∉ B.ro) → Apart (g' L[i].1) L[i].2 (g' L[i2].1) L[i2].2) :
    (∀ q, 11 ≤ q → ∀ b n, (B.regions g')[q]? = some (b, n) →
      0 < n ∧ ∃ x ∈ nb, ∃ o, o + n ≤ x.2 ∧ b = x.1 + BitVec.ofNat 64 o) ∧
    (∀ q, 11 ≤ q → q < B.rs.length → q ∈ B.born) ∧
    (∀ q q2 b n b2 n2, 11 ≤ q → 11 ≤ q2 → q2 ≠ q → (B.regions g')[q]? = some (b, n) →
      (B.regions g')[q2]? = some (b2, n2) → (q ∉ B.ro ∨ q2 ∉ B.ro) → Apart b n b2 n2) := by
  refine ⟨fun q hq b n h => ?_, fun q hq hql => ?_, fun q q2 b n b2 n2 hq hq2 hne h h2 hro => ?_⟩
  · obtain ⟨hi, rfl, rfl⟩ := reg_of hB hq h
    exact hin _ hi
  · rw [hB, List.length_append] at hql
    have := hb (q - 11) (by simp only [baseRs, List.length_cons, List.length_nil] at hql; omega)
    rwa [show 11 + (q - 11) = q by omega] at this
  · obtain ⟨hi, rfl, rfl⟩ := reg_of hB hq h
    obtain ⟨hi2, rfl, rfl⟩ := reg_of hB hq2 h2
    exact hsep _ _ hi hi2 (by omega) (by rwa [show 11 + (q - 11) = q by omega,
      show 11 + (q2 - 11) = q2 by omega])

end

/-! ## Ghosts an edge gives -/

/-- An edge's `σ` with keys from `26` gives no base ghost. -/
theorem keys_none {σ : List (Nat × Sym)} (h : (σ.map (·.1)).all (26 ≤ ·) = true) :
    ∀ j < 26, σ.lookup j = none := by
  intro j hj
  induction σ with
  | nil => rfl
  | cons q t ih =>
    obtain ⟨a, b⟩ := q
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ha : (j == a) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [List.lookup_cons, ha]
    exact ih h.2

/-! ## The front's tag -/

theorem low8_replaceLow (x : BitVec 64) (y : BitVec 8) : low .W8 (x.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi8 : i < 8 := hi
  simp only [low, BitVec.replaceLow, BitVec.getLsbD_setWidth]
  change (decide (i < 8) && (decide (i < 64) && ((x.drop 8) ++ y).getLsbD i)) = _
  rw [BitVec.getLsbD_append]
  simp [hi8, show i < 64 by omega]

/-- `merge` into the low byte: the low bit is the new byte's. -/
theorem merge8_odd (x y : BitVec 64) : (BinOp.apply .merge .W8 x y).toNat % 2 = y.toNat % 2 := by
  have h := congrArg BitVec.toNat (low8_replaceLow x (low .W8 y))
  have : (BinOp.apply .merge .W8 x y) = x.replaceLow (low .W8 y) := rfl
  rw [this]
  unfold low at h ⊢
  simp only [Width.bits, BitVec.toNat_setWidth] at h ⊢
  omega

/-! ## A tree's nodes -/

open ProverAsm.Bus.X64 in
/-- A node at height `0` is a leaf (368 bytes), above an internal node (464). -/
theorem size_h {D : DataMem} {h : Nat} {par : Option (BitVec 64 × Nat)} {t : PNode}
    (hS : BTree.ShapeAt progGeom D h par t) :
    BTree.size progGeom t = if h = 0 then 368 else 464 := by
  rw [BTree.shapeAt_unfold] at hS
  by_cases h0 : h = 0
  · simp only [h0, ↓reduceIte]
    rw [BTree.size_leaf (hS.2.1 h0)]; rfl
  · simp only [h0, ↓reduceIte]
    rw [BTree.size_internal]
    · rfl
    · intro he
      have := (hS.2.2 (by omega)).1
      rw [he] at this
      simp at this

open ProverAsm.Bus.X64 in
/-- **The path's first node** is the front edge's leaf. -/
theorem step0 {D : DataMem} {h k : Nat} {par : Option (BitVec 64 × Nat)} {t : PNode}
    (hF : BTree.FrontAt progGeom D h par t k) :
    0 < (BTree.path progGeom t k).length ∧
      (BTree.stepAt progGeom t k 0).addr = (BTree.frontEdge t k).1 ∧
      (BTree.stepAt progGeom t k 0).idx = (BTree.frontEdge t k).2 ∧
      (BTree.stepAt progGeom t k 0).size = 368 := by
  obtain ⟨-, hl, hh, -⟩ := BTree.path_chain t h k par hF
  have h0 : 0 < (BTree.path progGeom t k).length := by omega
  have hp0 : (BTree.path progGeom t k).head? = some (BTree.stepAt progGeom t k 0) := by
    rw [List.head?_eq_getElem?, BTree.stepAt_eq h0, List.getElem?_eq_getElem h0]
  rw [hp0] at hh
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hh
  exact ⟨h0, hh.1, hh.2.1, hh.2.2⟩

/-! ## Conditions -/

section
variable [Kraken.Labels] {env : Env} {x : Sym}

theorem c_odd : (SBool.cmp .eq .W8 (.bin .and .W8 x (.lit 1)) (.lit 0)).eval env =
    decide ((x.eval env).toNat % 2 = 0) := by
  have key : ∀ n : Nat, (n % 2 ^ 8 &&& 1 % 2 ^ 64 % 2 ^ 8) = n % 2 := fun n => by
    rw [show 1 % 2 ^ 64 % 2 ^ 8 = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, key] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, key]
    omega

theorem c_ult (y : Sym) : (SBool.cmp .ult .W64 x y).eval env =
    decide ((x.eval env).toNat < (y.eval env).toNat) := by
  simp [SBool.eval, CmpOp.apply, low, BitVec.ult]

theorem c_ult16 (y : Sym) : (SBool.cmp .ult .W16 x y).eval env =
    decide ((x.eval env).toNat % 2 ^ 16 < (y.eval env).toNat % 2 ^ 16) := by
  simp [SBool.eval, CmpOp.apply, low, BitVec.ult, Width.bits]

theorem c_eq (y : Sym) : (SBool.cmp .eq .W64 x y).eval env = decide (x.eval env = y.eval env) := by
  simp only [SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]

omit [Kraken.Labels] in
/-- `zext` of a 16-bit word below `2^16`. -/
theorem zext16_eval {v : BitVec 64} (hv : v.toNat < 2 ^ 16) : UnOp.apply (.zext .W16) .W32 v = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
  omega

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
