module

public import ProverAsm.Bus.X64.LayoutOf.PairSort.Contract
public import ProverAsm.Bus.X64.LayoutOf.PairSort.DriftCuts
public import ProverAsm.Bus.X64.LayoutTables.Frame
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Facts
public import ProverAsm.Runtime.Hole

/-!
# `drift::sort` for pairs: the facts its cuts share

The frame is the 776 bytes below the return address (`LayoutTables.Frame` with no region its callees
write: it calls none on this path). The slice is the function's to read (`Mine`, `v_mine`), so at
every cut it is as at the entry (`key_cur`): the pair `j`'s first word, `key xs j`, at `v + 16 j`.

Every cut carries `Pc`: the direction flag clear, the runtime as at the entry (`RtOk`), the hole left
alone, and the cut's own facts. A leaf whose writes are on the frame keeps the first three
(`leaf_ok`). A region of the slice new at an edge, read only, is `Fresh2` (`fresh_v`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.PairSort.Drift

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame

set_option Elab.async false

@[expose] public section

/-- An edge's check covers its leaf's writes. -/
theorem ww_of_edgeOk2 {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {Sy : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk2 σ A B p Sy lim = true) : writesWithin Sy lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

/-- A return's check covers its leaf's writes. -/
theorem ww_of_exitOk {F : Nat} {A : Cut} {Sy : SState} {a : Sym} {lim : List (Nat × Nat × Nat)}
    (h : exitOk F A Sy a lim = true) : writesWithin Sy lim = true := by
  simp only [exitOk, Bool.and_eq_true] at h
  exact h.2

/-- The first word of the pair `j`. -/
def key (xs : List (List Nat)) (j : Nat) : Nat := (xs.getD j []).headD 0

/-- What every cut carries: the direction flag clear, the runtime as at the entry, the hole left alone,
and the cut's facts `Q`. -/
def Pc [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData)
    (Q : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ RtOk rt σ0 m0 σ0 d ∧ HoleKept m0 d ∧ Q g d

/-- The function's outer memory. -/
abbrev OutD [Kraken.Labels] (σ0 : RtState) (S : Nat) (m0 : MachineData) : BitVec 64 → Prop :=
  Out 776 [] σ0 S m0

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {xs : List (List Nat)} {m0 : MachineData}

/-- **The frame's context.** -/
theorem ctx (hpre : DriftPre rt S σ0 xs m0) (hS : 776 ≤ S) : Ctx rt 776 S [] σ0 m0 :=
  ⟨hpre.1, hS, fun _ h => absurd h not_inRegions_nil⟩

/-- The slice's first words, its pairs' number. -/
theorem flat_len (hpre : DriftPre rt S σ0 xs m0) : xs.flatten.length = 2 * xs.length := by
  have hw := hpre.2.1.1
  rw [List.length_flatten]
  have : xs.map List.length = xs.map fun _ => 2 := List.map_congr_left hw
  rw [this, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]

omit [Host] in
/-- The pair `j`'s first word is the slice's word `2 j`. -/
theorem flat_two : ∀ {xs : List (List Nat)}, (∀ x ∈ xs, x.length = 2) → ∀ {j : Nat}, j < xs.length →
    ∃ h : 2 * j < xs.flatten.length, xs.flatten[2 * j] = key xs j
  | [], _, _, hj => absurd hj (by simp)
  | x :: xs, hw, j, hj => by
    have hx := hw x (List.mem_cons_self ..)
    match x, hx, j with
    | [a, b], _, 0 => exact ⟨by simp, by simp [key]⟩
    | [a, b], _, j + 1 =>
      obtain ⟨h, e⟩ := flat_two (xs := xs) (fun y hy => hw y (List.mem_cons_of_mem _ hy)) (j := j)
        (by simpa using hj)
      have hl : ([a, b] :: xs).flatten.length = 2 + xs.flatten.length := by simp; omega
      refine ⟨by rw [hl]; omega, ?_⟩
      simp only [List.flatten_cons]
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd,
        show 2 * (j + 1) - 2 = 2 * j by omega, e, key, List.getD_cons_succ]

/-- The slice's words. -/
theorem v_usizes (hpre : DriftPre rt S σ0 xs m0) : UsizesAt m0.dmem (reg m0 .rdi) xs.flatten := hpre.2.1.2

/-- **The pair `j`'s first word**, at `v + 16 j`. -/
theorem usize_key (hpre : DriftPre rt S σ0 xs m0) {j : Nat} (hj : j < xs.length) :
    UsizeAt m0.dmem (reg m0 .rdi + BitVec.ofNat 64 (16 * j)) (key xs j) := by
  obtain ⟨h, e⟩ := flat_two hpre.2.1.1 hj
  have := (v_usizes hpre).2 (2 * j) h
  rw [e, off, show 8 * (2 * j) = 16 * j by omega] at this
  exact this

/-- The slice ends below `2^64`. -/
theorem v_end (hpre : DriftPre rt S σ0 xs m0) : (reg m0 .rdi).toNat + 16 * xs.length ≤ 2 ^ 64 := by
  have := (v_usizes hpre).1
  unfold NoWrap at this
  rw [flat_len hpre] at this
  omega

/-- The slice is data memory. -/
theorem v_mapped (hpre : DriftPre rt S σ0 xs m0) : Mapped m0.dmem (reg m0 .rdi) (16 * xs.length) := by
  have := StackOffsets.usizes_mapped (v_usizes hpre)
  rwa [flat_len hpre, show 8 * (2 * xs.length) = 16 * xs.length by omega] at this

/-- **The slice is the function's to read.** -/
theorem v_mine (hpre : DriftPre rt S σ0 xs m0) (hS : 776 ≤ S) {i : Nat} (hi : i < 16 * xs.length) :
    Mine [] σ0 S m0 (reg m0 .rdi + BitVec.ofNat 64 i) := by
  obtain ⟨hall, -⟩ := hpre.2.2.2.1
  obtain ⟨hoff, hown, -⟩ := hall _ (List.mem_singleton_self _)
  exact mine_of_region (ctx hpre hS) (v_mapped hpre) hoff hown (fun _ _ => not_inRegions_nil) hi

/-- The slice is apart from the frame. -/
theorem v_frame (hpre : DriftPre rt S σ0 xs m0) (hS : 776 ≤ S) :
    Apart (reg m0 .rdi) (16 * xs.length) (rspOf m0 - BitVec.ofNat 64 776) 784 := by
  obtain ⟨hall, -⟩ := hpre.2.2.2.1
  exact apart_frame (ctx hpre hS) (hall _ (List.mem_singleton_self _)).1.2

/-- The first words do not descend. -/
theorem key_le (hpre : DriftPre rt S σ0 xs m0) {i j : Nat} (hij : i ≤ j) (hj : j < xs.length) :
    key xs i ≤ key xs j := by
  rcases Nat.lt_or_ge i j with h | h
  · have hp := List.pairwise_iff_getElem.mp hpre.2.2.2.2.2.1 i j (by omega) hj h
    simp only [pairLe, decide_eq_true_eq] at hp
    simp only [key, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < xs.length),
      List.getElem?_eq_getElem hj, Option.getD_some]
    exact hp
  · rw [show i = j by omega]

/-- A first word is below `2^64`. -/
theorem key_lt (hpre : DriftPre rt S σ0 xs m0) {j : Nat} (hj : j < xs.length) : key xs j < 2 ^ 64 :=
  (usize_key hpre hj).1

section
variable {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **The pair `j`'s first word at a cut**, the slice as at the entry. -/
theorem key_cur (hpre : DriftPre rt S σ0 xs m0) (hS : 776 ≤ S)
    (hA : At2 k m0 776 (OutD σ0 S m0) (Hp σ0 m0) c P g st) (hc : DirtyOk 776 c = true) {j : Nat}
    (hj : j < xs.length) :
    UsizeAt st.data.dmem (reg m0 .rdi + BitVec.ofNat 64 (16 * j)) (key xs j) := by
  refine ProverAsm.Bus.X64.UsizeAt.of_eq (usize_key hpre hj) fun i hi => ?_
  have hv := v_end hpre
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact mine_kept (ctx hpre hS) hA hc (v_mine hpre hS (by omega))

/-- A byte of the frame's first 776 bytes. -/
theorem inLim_frame (hpre : DriftPre rt S σ0 xs m0) (hS : 776 ≤ S)
    (hA : At2 k m0 776 (OutD σ0 S m0) (Hp σ0 m0) c P g st) (hc0 : c.rs[0]? = some (17, 784))
    {d : MachineData} {a : BitVec 64} (h : InLim (c.envAt k g d) [(0, 0, 776)] a) :
    ∃ j < 776, a = rspOf m0 - BitVec.ofNat 64 776 + BitVec.ofNat 64 j := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  have hb' : (c.regions g)[0]? = some (b, sz) := hb
  rw [Cut.regions_get, hc0] at hb'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  rw [base17 hA] at h1 h2
  have hlo := rsp_sub (x := rspOf m0) (n := 776) (by omega)
  simp only at h1 h2
  rw [hlo] at h1 h2
  obtain ⟨j, hj, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 776) (a := a) (n := 776)
    (by rw [hlo]; omega) (by rw [hlo]; omega)
  exact ⟨j, hj, rfl⟩

/-- **A leaf whose writes are on the frame** keeps the direction flag, the runtime and the hole. -/
theorem leaf_ok (hpre : DriftPre rt S σ0 xs m0) (hS : 776 ≤ S)
    (hA : At2 k m0 776 (OutD σ0 S m0) (Hp σ0 m0) c P g st) (hc0 : c.rs[0]? = some (17, 784))
    {Sy : SState} {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy [(0, 0, 776)] = true) {Q : (Nat → BitVec 64) → MachineData → Prop}
    (hP : Pc rt σ0 m0 Q g st.data) :
    st'.data.df = false ∧ RtOk rt σ0 m0 σ0 st'.data ∧ HoleKept m0 st'.data := by
  have hC := ctx hpre hS
  obtain ⟨hdf, hrt, hh, -⟩ := hP
  have hs := hm.sameOutside_within hA.wf hw
  have hk := hm.kept_ro hA.wf
  refine ⟨(df_leaf hm).trans hdf, hrt.frame hs hk (fun a h => ?_) (fun l hl t ht h => ?_), hh.trans
    (HoleKept.of_sameOutside hs fun a h => ?_)⟩
  · obtain ⟨j, hj, rfl⟩ := inLim_frame hpre hS hA hc0 h
    exact frame_not_own hC hrt (frame_in hC (by omega)).1 (frame_in hC (by omega)).2
  · obtain ⟨j, hj, he⟩ := inLim_frame hpre hS hA hc0 h
    exact frame_not_got hC (j := j) (by omega) hl ht he.symm
  · obtain ⟨j, hj, rfl⟩ := inLim_frame hpre hS hA hc0 h
    exact hA.kept _ (frame_ok hC (frame_in hC (by omega)).1 (frame_in hC (by omega)).2).1

end

/-- **Bytes of the slice, new at a cut** `B` as read-only regions: `B`'s region 0 the frame, its other
regions read only, none born, those from `p` on within the slice. -/
theorem fresh_v (hpre : DriftPre rt S σ0 xs m0) (hS : 776 ≤ S) {d : MachineData}
    (hk : Kept m0.dmem d.dmem) {B : Cut2} {g' : Nat → BitVec 64}
    (h0 : (B.regions g')[0]? = some (rspOf m0 - BitVec.ofNat 64 776, 784))
    (hro : ∀ r, 0 < r → r < B.rs.length → r ∈ B.ro) (hnb : B.born = []) {p : Nat} (hp : 1 ≤ p)
    (hreg : ∀ r, p ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) →
      0 < n ∧ ∃ o, o + n ≤ 16 * xs.length ∧ b = reg m0 .rdi + BitVec.ofNat 64 o) :
    Fresh2 m0 d (OutD σ0 S m0) B g' p := by
  have hC := ctx hpre hS
  have hv := v_end hpre
  intro r hr b n hb
  obtain ⟨hn, o, hon, rfl⟩ := hreg r hr b n hb
  have hlt : r < B.rs.length := regions_lt (B := B.toCut) hb
  have hbo : (reg m0 .rdi + BitVec.ofNat 64 o).toNat = (reg m0 .rdi).toNat + o :=
    toNat_add_ofNat _ _ (by omega)
  have hmine : ∀ i < n, Mine [] σ0 S m0 (reg m0 .rdi + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact v_mine hpre hS (by omega)
  refine ⟨fun i hi => hk _ (hmine i hi).1, by unfold NoWrap; omega,
    fun r2 b2 n2 hne hb2 hro2 => ?_, fun _ i hi => (hmine i hi).not_out hC,
    fun h => by rw [hnb] at h; cases h⟩
  have hr2 : r2 = 0 := by
    rcases Nat.eq_zero_or_pos r2 with h | h
    · exact h
    · exact absurd hro2 (by
        simp only [not_or, not_not]
        exact ⟨hro r (by omega) hlt, hro r2 h (regions_lt (B := B.toCut) hb2)⟩)
  subst hr2
  rw [h0, Option.some.injEq, Prod.mk.injEq] at hb2
  obtain ⟨rfl, rfl⟩ := hb2
  have hap := v_frame hpre hS
  unfold Apart at hap ⊢
  rw [hbo]
  omega

end

end

end ProverAsm.Bus.X64.LayoutOf.PairSort.Drift
