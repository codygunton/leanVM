module

public import ProverAsm.Bus.X64.LayoutTables.DropForm.Facts

/-!
# `drop_glue::<Form>`: the loop's invariant

After `k` entries were handed out and their keys freed, the blocks `F` freed (`Pend`): the iterator
in the state `frAt t h k`, and the freed blocks, the iterator's live nodes and the keys from `k` on
the tree's blocks. After a call of `dying_next` (`back`), the same with the step taken, and the
result its handle. The cuts' facts (`fact`) and the measure (`μ`) each step decreases, read off the
iterator's length.

- `std_regions`, `got_eq`: the frame and the GOT slot at a cut.
- `mem_leaf`: a leaf's writes in the frame keep `Mem`.
- `iterAt_congr`: the iterator in memory that agrees on it and its live nodes.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutTables.DropForm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.DyingNext (InBlocks RtI Keep Mem Front IterAt HandleAt Hn Agree count
  frontAt_congr inRange_off inRange_nat)

set_option Elab.async false

/-! ## The invariant -/

section
variable [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (t : Option Node) (h : Nat) (m0 : MachineData)

/-- **After `k` entries**, their keys freed, the blocks `F` freed: the memory, the iterator in the
state `frAt t h k`; the freed blocks, the iterator's live nodes and the keys from `k` on the tree's
blocks. -/
def Pend (k : Nat) (F : List (BitVec 64 × Nat)) (d : MachineData) : Prop :=
  k ≤ cnt t ∧ Mem rt σ0 m0 (formBlocks t) F d ∧ (∀ f ∈ F, f ∈ formBlocks t) ∧
    (F ++ (frAt t h k).blocks ++ keysOf t k).Perm (formBlocks t) ∧
    IterAt d.dmem (itA m0) (frAt t h k)

/-- **After the step from `k` entries**: as `Pend`, the step taken; the result its handle, whose
node is the ghost `g20` and index `g22`. -/
def Stepped (k : Nat) (F : List (BitVec 64 × Nat)) (g20 g22 : BitVec 64) (d : MachineData) : Prop :=
  k ≤ cnt t ∧ Mem rt σ0 m0 (formBlocks t) F d ∧ (∀ f ∈ F, f ∈ formBlocks t) ∧
    (F ++ (frAt t h k).step.1.blocks ++ keysOf t k).Perm (formBlocks t) ∧
    IterAt d.dmem (itA m0) (frAt t h k).step.1 ∧ HandleAt d.dmem (outA m0) (frAt t h k).step.2.1 ∧
    g20 = ((frAt t h k).step.2.1.map (·.1)).getD 0 ∧
    ∀ x, (frAt t h k).step.2.1 = some x → g22 = BitVec.ofNat 64 x.2.2

/-- **The key of entry `k`** at `g23`, inside a live node of the iterator: the result's node's key. -/
def AtKey (k : Nat) (F : List (BitVec 64 × Nat)) (g23 : BitVec 64) (d : MachineData) : Prop :=
  ∃ n x, t = some n ∧ k < count n ∧ (keyList n)[k]? = some x ∧
    Mem rt σ0 m0 (formBlocks t) F d ∧ (∀ f ∈ F, f ∈ formBlocks t) ∧
    (F ++ LayoutOf.DyingNext.restBlocks n (k + 1) ++ keysFrom n k).Perm (formBlocks t) ∧
    IterAt d.dmem (itA m0) (.edge n h (k + 1)) ∧
    UsizeAt d.dmem g23 x.1.cap ∧ UsizeAt d.dmem (g23 + BitVec.ofNat 64 8) x.1.ptr.toNat ∧
    x.1.cap < 2 ^ 63 ∧ ∃ y ∈ LayoutOf.DyingNext.restBlocks n (k + 1),
      ∀ j < 24, InRange y.1 y.2 (g23 + BitVec.ofNat 64 j)

/-- The cuts after the entry: the loop's head, after `dying_next`, the key, after `free`. -/
def node (j : Nat) : Cut2 := [top, back, ks, fr].getD j fr

/-- The cuts' facts. -/
def fact (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  if j = 0 then ∃ k F, Pend rt σ0 t h m0 k F d
  else if j = 1 then ∃ k F, Stepped rt σ0 t h m0 k F (g 20) (g 22) d
  else if j = 2 then ∃ k F, AtKey rt σ0 t h m0 k F (g 23) d
  else if j = 3 then ∃ k F, Pend rt σ0 t h m0 (k + 1) F d
  else False

/-- The iterator's length. -/
def len (m0 d : MachineData) : Nat := (word d.dmem (itA m0 + BitVec.ofNat 64 64)).toNat

/-- **The measure**: four per entry left, the loop's head last. -/
def μ (m0 : MachineData) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Nat :=
  if j = 0 then 4 * len m0 d + 3
  else if j = 1 then 4 * (len m0 d + if g 20 = 0 then 0 else 1) + 2
  else if j = 2 then 4 * (len m0 d + 1) + 1
  else 4 * len m0 d + 4

end

/-! ## The iterator -/

theorem iterAt_congr {d d' : DataMem} {it : BitVec 64} {fr : Front} (h : IterAt d it fr)
    (hit : ∀ i < 72, d'.get? (it + BitVec.ofNat 64 i) = d.get? (it + BitVec.ofNat 64 i))
    (hag : Agree fr.blocks d d') : IterAt d' it fr := by
  have hu : ∀ o, o + 8 ≤ 72 → ∀ {v}, UsizeAt d (off it o) v → UsizeAt d' (off it o) v :=
    fun o ho v hv => UsizeAt.of_eq hv fun i hi => by rw [off, addr_add]; exact hit _ (by omega)
  have hu0 : ∀ {v}, UsizeAt d it v → UsizeAt d' it v :=
    fun hv => UsizeAt.of_eq hv fun i hi => hit i (by omega)
  cases fr with
  | taken => exact ⟨hu0 h.1, hu 64 (by omega) h.2⟩
  | root n hh =>
    obtain ⟨h0, h8, h16, h24, h64, hF⟩ := h
    exact ⟨hu0 h0, hu 8 (by omega) h8, hu 16 (by omega) h16, hu 24 (by omega) h24, hu 64 (by omega) h64,
      frontAt_congr n hF hag⟩
  | edge n hh k =>
    obtain ⟨hk, h0, h8, h16, h24, h64, hF⟩ := h
    exact ⟨hk, hu0 h0, hu 8 (by omega) h8, hu 16 (by omega) h16, hu 24 (by omega) h24,
      hu 64 (by omega) h64, frontAt_congr n hF hag⟩

/-- The iterator's length word. -/
theorem len_of_usize {m0 d : MachineData} {v : Nat} (h : UsizeAt d.dmem (off (itA m0) 64) v) :
    len m0 d = v := by
  unfold len
  rw [show itA m0 + BitVec.ofNat 64 64 = off (itA m0) 64 from rfl, word_of_usizeAt h, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h.1]

/-- The iterator's length in each state. -/
theorem len_frAt {m0 d : MachineData} {t : Option Node} {h k : Nat} (hk : k ≤ cnt t)
    (hi : IterAt d.dmem (itA m0) (frAt t h k)) : len m0 d = cnt t - k := by
  cases t with
  | none => rw [len_of_usize hi.2]; simp [cnt]
  | some n =>
    simp only [frAt] at hi
    split at hi
    · subst_vars; exact len_of_usize hi.2.2.2.2.1
    · exact len_of_usize hi.2.2.2.2.2.1

/-- **The iterator in later memory**: its bytes as they were, its live nodes not freed. -/
theorem iter_move [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {m0 d d' : MachineData}
    {bs F F' : List (BitVec 64 × Nat)} {fr : Front} (h : IterAt d.dmem (itA m0) fr)
    (hM : Mem rt σ0 m0 bs F d) (hM' : Mem rt σ0 m0 bs F' d')
    (hfr : ∀ b ∈ fr.blocks, b ∈ bs ∧ b ∉ F ∧ b ∉ F')
    (hit : ∀ i < 72, d'.dmem.get? (itA m0 + BitVec.ofNat 64 i) = d.dmem.get? (itA m0 + BitVec.ofNat 64 i)) :
    IterAt d'.dmem (itA m0) fr :=
  iterAt_congr h hit fun b hb i hi => by
    obtain ⟨h1, h2, h3⟩ := hfr b hb
    rw [hM'.2.2 b h1 h3 i hi, hM.2.2 b h1 h2 i hi]

/-! ## A cut's regions -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {bs : List (BitVec 64 × Nat)}
  {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st st' : MachineState}

/-- The cut has the frame and the GOT slot first, with the slot's label. -/
def Std (c : Cut2) : Bool := c.rs.take 2 == rs0 && c.labels == [(gotLabel "free", 1)]

/-- **The frame and the GOT slot** at a cut. -/
theorem std_regions (hA : At2 k m0 128 (Out σ0 S m0 bs) Hn c P g st) (hc : Std c = true) :
    (c.regions g)[0]? = some (base m0, 136) ∧ (c.regions g)[1]? = some (gotAddr "free", 8) := by
  simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc
  have h : ∀ i < 2, c.rs[i]? = rs0[i]? := fun i hi => by
    rw [← hc.1, List.getElem?_take_of_lt hi]
  have h17 : g 17 = base m0 := by
    show g 17 = rspOf m0 - BitVec.ofNat 64 128
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · rw [Cut.regions_get, h 0 (by decide)]; simp [rs0, h17]
  · have hl := hA.m.labels (gotLabel "free") 1 (by
      show (Cut2.S c).labels.lookup _ = _
      simp [Cut2.S, init, hc.2])
    rw [Cut.regions_get, h 1 (by decide)]
    have hb : (c.envAt k g st.data).base 1 = g 18 := by
      show ((c.regions g)[1]?.map (·.1)).getD 0 = _
      rw [Cut.regions_get, h 1 (by decide)]; simp [rs0]
    rw [hb] at hl
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
    rw [hl]; rfl

/-- **The frame** at a cut whose region 0 is the frame. -/
theorem frame0 (hA : At2 k m0 128 (Out σ0 S m0 bs) Hn c P g st) (hc : c.rs[0]? = some (17, 136)) :
    (c.regions g)[0]? = some (base m0, 136) := by
  have h17 : g 17 = base m0 := by
    show g 17 = rspOf m0 - BitVec.ofNat 64 128
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  rw [Cut.regions_get, hc]; simp [h17]

/-- A leaf's writes are in the frame. -/
def FrameLim (lim : List (Nat × Nat × Nat)) : Bool := lim.all fun q => q.1 == 0 && decide (q.2.2 ≤ 136)

variable (C : Ctx rt S σ0 bs m0)
include C

/-- **A byte of a leaf's writes** is in the frame. -/
theorem frame_lim (hA : At2 k m0 128 (Out σ0 S m0 bs) Hn c P g st) (hc : c.rs[0]? = some (17, 136))
    {lim : List (Nat × Nat × Nat)} (hl : FrameLim lim = true) {a : BitVec 64}
    (h : ∃ p ∈ lim, ∃ b sz, (c.envAt k g st.data).regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) :
    (rspOf m0).toNat - 128 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  have r0 := frame0 hA hc
  simp only [FrameLim, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  obtain ⟨hq0, hq1⟩ := hl q hq
  rw [hq0, r0] at hb'
  cases hb'
  rw [C.base_toNat] at h1 h2
  have := C.T; have := C.S128
  omega

/-- **The memory across a leaf** whose writes are in the frame. -/
theorem mem_leaf (hA : At2 k m0 128 (Out σ0 S m0 bs) Hn c P g st) (hc : c.rs[0]? = some (17, 136))
    {Sy : SState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : FrameLim lim = true)
    {F : List (BitVec 64 × Nat)} (hF : ∀ f ∈ F, f ∈ bs)
    (hM : Mem rt σ0 m0 bs F st.data) : Mem rt σ0 m0 bs F st'.data := by
  have hso := hm.sameOutside_within hA.wf hw
  have hk := hm.kept_ro hA.wf
  obtain ⟨hdf, ⟨σ, hrt⟩, hkeep⟩ := hM
  obtain ⟨⟨hinv, hla, hgot⟩, hown, hlive⟩ := hrt
  refine ⟨hm.df.trans hdf, ⟨σ, ⟨rt.inv_frame σ _ _ hinv fun a ho => hso a fun h => ?_,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgot hso fun l hl' i hi h => ?_⟩, hown, hlive⟩,
    fun b hb hbF i hi => ?_⟩
  · obtain ⟨h1, h2⟩ := frame_lim C hA hc hl h
    exact frame_not_own C hF ⟨⟨hinv, hla, hgot⟩, hown, hlive⟩ h1 h2 ho
  · obtain ⟨h1, h2⟩ := frame_lim C hA hc hl h
    exact (frame_facts C h1 h2).2.2.2.1 l hl' i hi rfl
  · rw [← hkeep b hb hbF i hi]
    refine hso _ fun h => ?_
    obtain ⟨h1, h2⟩ := frame_lim C hA hc hl h
    exact (frame_facts C h1 h2).2.2.1 ⟨b, hb, inRange_off hi (C.blk_lt hb)⟩

end

end ProverAsm.Bus.X64.LayoutTables.DropForm

end
