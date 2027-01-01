module

public import ProverAsm.Commit.X64.Rows.DedupCuts
public import ProverAsm.Commit.X64.Rows.SubsRun
public import ProverAsm.Commit.X64.Rows.PartsRun
public import ProverAsm.Model.Ntt.Drivers.Rebuild
import ProverAsm.Heavy

/-!
# `rows` of a codeword that keeps nothing: the facts of `dedup`

`Kept T w a cnt F`: of the first `a` numbers of `T`, `w` are kept in `F`, the others are in place. `Nums` is the block of
`cnt` numbers with the contents `F`. `Nums.same` and `Nums.write` are the block after a leaf that writes the frame only, or
one number too.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Model.Ntt (dedupConsec)

set_option Elab.async false

@[expose] public section

/-! ## The list -/

/-- `F` with the word `v` at `w`. -/
def setAt (F : Nat → Nat) (w v : Nat) (j : Nat) : Nat := if j = w then v else F j

/-- **`w` of the first `a` numbers of `T` are kept**, at the start of `F`; the numbers from `a` on are in place. -/
structure Kept (T : Nat → Nat) (w a cnt : Nat) (F : Nat → Nat) : Prop where
  pos : 0 < w
  le : w ≤ a
  bound : a ≤ cnt
  list : (List.range w).map F = dedupConsec ((List.range a).map T)
  last : F (w - 1) = T (a - 1)
  rest : ∀ j, a ≤ j → F j = T j

end

public section

/-- One number more at the end: kept if it is not the last one. -/
theorem dedupConsec_snoc (x y : Nat) : ∀ l : List Nat,
    dedupConsec (l ++ [x, y]) = if y = x then dedupConsec (l ++ [x]) else dedupConsec (l ++ [x]) ++ [y]
  | [] => by
    by_cases h : y = x
    · subst h
      simp [dedupConsec]
    · simp [dedupConsec, h, Ne.symm h]
  | a :: l => by
    have ih := dedupConsec_snoc x y l
    have hne : dedupConsec (l ++ [x]) ≠ [] := by
      cases l with
      | nil => simp [dedupConsec]
      | cons b l =>
        simp only [List.cons_append, dedupConsec]
        split
        · split <;> simp
        · simp
    simp only [List.cons_append, dedupConsec, ih]
    by_cases h : y = x
    · simp only [h, ite_true]
    · simp only [h, ite_false]
      cases hl : dedupConsec (l ++ [x]) with
      | nil => exact absurd hl hne
      | cons b bs =>
        simp only [List.cons_append]
        by_cases hb : a = b
        · simp [hb]
        · simp [hb]

section
variable {T F : Nat → Nat} {w a cnt : Nat}

theorem Kept.one (h : 0 < cnt) : Kept T 1 1 cnt T :=
  ⟨by decide, Nat.le_refl _, h, by simp [dedupConsec], rfl, fun _ _ => rfl⟩

/-- The next number is equal to the last one. -/
theorem Kept.skip (h : Kept T w a cnt F) (ha : a < cnt) (he : T a = F (w - 1)) : Kept T w (a + 1) cnt F := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by have := h.pos; have := h.le; omega⟩
  have hl : F (w - 1) = T b := h.last
  refine ⟨h.pos, Nat.le_succ_of_le h.le, ha, ?_, he.symm, fun j hj => h.rest j (by omega)⟩
  have hl' := h.list
  rw [List.range_succ, List.map_append] at hl'
  rw [hl', List.range_succ, List.range_succ, List.map_append, List.map_append, List.append_assoc]
  exact ((dedupConsec_snoc (T b) (T (b + 1)) _).trans (ite_eq_left (he.trans hl))).symm

/-- The next number is another one: it is kept at `w`. -/
theorem Kept.push (h : Kept T w a cnt F) (ha : a < cnt) (hne : T a ≠ F (w - 1)) :
    Kept T (w + 1) (a + 1) cnt (setAt F w (T a)) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by have := h.pos; have := h.le; omega⟩
  have hl : F (w - 1) = T b := h.last
  have hwa := h.le
  refine ⟨Nat.succ_pos _, Nat.succ_le_succ h.le, ha, ?_, by simp [setAt], fun j hj => ?_⟩
  · have hl' := h.list
    rw [List.range_succ, List.map_append] at hl'
    have hm : (List.range w).map (setAt F w (T (b + 1))) = (List.range w).map F :=
      List.map_congr_left fun j hj => by
        have := List.mem_range.mp hj
        simp [setAt, Nat.ne_of_lt this]
    rw [List.range_succ (n := w), List.map_append, hm, h.list, List.range_succ (n := b + 1), List.range_succ (n := b)]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
    refine Eq.trans ?_ (dedupConsec_snoc (T b) (T (b + 1)) _).symm
    rw [ite_eq_right (fun he => hne (he.trans hl.symm))]
    simp [setAt]
  · rw [setAt, ite_eq_right (by omega)]
    exact h.rest j (by omega)

/-- In the scan every number is kept, in its place. -/
theorem Kept.scan {i : Nat} (h : Kept T i i cnt F) (hi : i < cnt) (hne : T i ≠ F (i - 1)) : Kept T (i + 1) (i + 1) cnt F := by
  have h1 := h.push hi hne
  have he : setAt F i (T i) = F := by
    funext j
    unfold setAt
    split
    · rename_i h'; rw [h', h.rest i (Nat.le_refl i)]
    · rfl
  rwa [he] at h1

end

/-! ## The block -/

section
variable [Host]

/-- **The block of `cnt` numbers** at `p`, with the contents `F`. -/
@[expose] def Nums (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (cnt : Nat) (F : Nat → Nat) (p : BitVec 64)
    (d : MachineData) : Prop :=
  Blks rt σ0 m0 [(p, 8 * cnt)] d ∧ ∀ j < cnt, UsizeAt d.dmem (off p (8 * j)) (F j)

variable {k : Nat} {rt : Runtime} {S N n cnt : Nat} {σ0 : RtState} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {F : Nat → Nat} {Sy : SState}
  {b z : Nat}

theorem Nums.of_places (h : PlacesF rt σ0 m0 cnt F cnt (g 24) st.data) : Nums rt σ0 m0 cnt F (g 24) st.data := by
  obtain ⟨⟨h0, h8, σ, hrt, hl, hnb⟩, hw⟩ := h
  exact ⟨⟨σ, hrt, hl, fun b hb => by obtain rfl := List.mem_singleton.mp hb; exact ⟨h0, h8, hnb⟩⟩, hw⟩

/-- The region of a cut that has a part of the block, at the number `b`. -/
@[expose] def BlockPart (c : Cut2) (g : Nat → BitVec 64) (cnt b z : Nat) : Prop :=
  c.rs = rs1 ++ [(33, z)] ∧ g 33 = off (g 24) (8 * b) ∧ 8 * b + z ≤ 8 * cnt

theorem Nums.fits {p : BitVec 64} {d : MachineData} (h : Nums rt σ0 m0 cnt F p d) : p.toNat + 8 * cnt ≤ 2 ^ 64 := by
  obtain ⟨⟨_, -, -, hb⟩, -⟩ := h
  exact (hb _ List.mem_cons_self).2.2.2.1

/-- A byte of the block is not in the frame. -/
theorem Nums.not_frame (hC : Ctx 608 S [] σ0 m0) {p : BitVec 64} {d : MachineData} (h : Nums rt σ0 m0 cnt F p d) {i : Nat}
    (hi : i < 8 * cnt) : ¬((rspOf m0 - BitVec.ofNat 64 608).toNat ≤ (p + BitVec.ofNat 64 i).toNat ∧
      (p + BitVec.ofNat 64 i).toNat < (rspOf m0 - BitVec.ofNat 64 608).toNat + 608) := fun ⟨h1, h2⟩ => by
  obtain ⟨⟨σ, -, -, hb⟩, -⟩ := h
  obtain ⟨hS0, hS1⟩ := hC.stack
  have := hC.hS
  have h0 : (rspOf m0 - BitVec.ofNat 64 608).toNat = (rspOf m0).toNat - 608 := by bv_omega
  rw [h0] at h1 h2
  refine newBlk_not_stack hC (hb _ List.mem_cons_self).2.2 hi ?_
  unfold scratchRet
  rw [inRange_iff (by bv_omega)]
  bv_omega

omit [Host] in
/-- The cut's regions past the seven are in the block. -/
theorem part_in (hp : BlockPart c g cnt b z ∨ c.rs = rs1) : ∀ r, 7 ≤ r → ∀ b' z', (c.regions g)[r]? = some (b', z') →
    ∃ x ∈ [(g 24, 8 * cnt)], ∃ o, b' = x.1 + BitVec.ofNat 64 o ∧ o + z' ≤ x.2 := fun r hr b' z' h => by
  rcases hp with ⟨h1, h2, h3⟩ | h1
  · obtain ⟨-, rfl, rfl⟩ := region8 h1 hr h
    exact ⟨_, List.mem_cons_self, 8 * b, h2, h3⟩
  · rw [no_reg (M := 7) (by rw [h1]; decide) r hr] at h
    cases h

omit [Host] in
theorem size0 (hc : Std1 c = true) : sizeAt c.toCut 0 = 616 :=
  sizeAt_of (g := fun _ => 0) (b := 0) (by rw [region1_get hc (by decide)]; rfl)

/-- **The numbers after a leaf** that writes the frame only. -/
theorem Nums.same (hC : Ctx 608 S [] σ0 m0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true)
    (hstd : StdCut 608 7 [1] [] σ0 S m0 c g) (hN : Nums rt σ0 m0 cnt F (g 24) st.data)
    (hm : Match (c.envAt k g st.data) Sy st1.data) (hp : BlockPart c g cnt b z ∨ c.rs = rs1)
    (hw : writesWithin Sy [(0, 0, 608)] = true) : Nums rt σ0 m0 cnt F (g 24) st1.data := by
  have hl : WriteOk 7 [1] c [(0, 0, 608)] = true := by
    simp only [WriteOk, List.all_cons, List.all_nil, size0 hc]
    decide
  refine ⟨hN.1.leaf hC hA hstd hm hw hl (part_in hp), fun j hj => UsizeAt.of_eq (hN.2 j hj) fun u hu => ?_⟩
  rw [off, addr_add]
  refine hm.sameOutside_within hA.wf hw _ fun ⟨q, hq, b', z', hb, h1, h2⟩ => ?_
  obtain rfl := List.mem_singleton.mp hq
  have hb' : (c.regions g)[0]? = some (b', z') := hb
  rw [region1_eq hA hc (by decide)] at hb'
  cases hb'
  exact hN.not_frame hC (i := 8 * j + u) (by omega) ⟨h1, h2⟩

/-- **The numbers after a leaf** that writes the frame, and the number `b + 1`, in the cut's part of the block. -/
theorem Nums.write (hC : Ctx 608 S [] σ0 m0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true)
    (hstd : StdCut 608 7 [1] [] σ0 S m0 c g) (hN : Nums rt σ0 m0 cnt F (g 24) st.data)
    (hm : Match (c.envAt k g st.data) Sy st1.data) (hp : BlockPart c g cnt b z) (hz : 16 ≤ z)
    (hw : writesWithin Sy [(0, 0, 608), (7, 8, 16)] = true) {v : Sym}
    (hf : ∀ u < 8, findWrite 7 (8 + u) Sy.mem = some (v, u)) :
    Nums rt σ0 m0 cnt (setAt F (b + 1) (v.eval (c.envAt k g st.data)).toNat) (g 24) st1.data := by
  obtain ⟨p1, p2, p3⟩ := id hp
  have hr7 : (c.regions g)[7]? = some (g 33, z) := by rw [Cut.regions_get, p1]; rfl
  have hl : WriteOk 7 [1] c [(0, 0, 608), (7, 8, 16)] = true := by
    simp only [WriteOk, List.all_cons, List.all_nil, size0 hc, sizeAt_of hr7, decide_eq_true hz]
    decide
  refine ⟨hN.1.leaf hC hA hstd hm hw hl (part_in (.inl hp)), fun j hj => ?_⟩
  have hfit := hN.fits
  by_cases hjb : j = b + 1
  · subst hjb
    have h := usize_leaf (off := 8) (v := v) hm (show (c.envAt k g st.data).regions[7]? = _ from hr7) (by omega) hf
    rw [p2, off, addr_add] at h
    rw [setAt, ite_eq_left rfl]
    exact h
  rw [setAt, ite_eq_right hjb]
  refine UsizeAt.of_eq (hN.2 j hj) fun u hu => ?_
  rw [off, addr_add]
  refine hm.sameOutside_within hA.wf hw _ fun ⟨q, hq, b', z', hb, h1, h2⟩ => ?_
  rcases List.mem_cons.mp hq with rfl | hq
  · have hb' : (c.regions g)[0]? = some (b', z') := hb
    rw [region1_eq hA hc (by decide)] at hb'
    cases hb'
    exact hN.not_frame hC (i := 8 * j + u) (by omega) ⟨h1, h2⟩
  · obtain rfl := List.mem_singleton.mp hq
    have hb' : (c.regions g)[7]? = some (b', z') := hb
    rw [hr7] at hb'
    cases hb'
    rw [p2] at h1 h2
    rw [off, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at h1 h2
    dsimp only at h1 h2
    omega

end

end

end ProverAsm.Commit.X64.Rows
