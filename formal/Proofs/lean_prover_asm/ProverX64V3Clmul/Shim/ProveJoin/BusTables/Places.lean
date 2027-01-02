import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Home
import ProverAsm.Heavy

/-!
# Regions by their places

A region of a call's arguments is a range of the frame or of a held block (`Place`). Two regions at separate places are apart (`Sep.apart`). `tags_apart`: so are all the regions of the table sumcheck's call, named by `Tag`, if the blocks are in separate classes.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.Shim.ProveJoin.Rows NativeRustcX64

/-- A range of the frame (`none`) or of a block: the offset and the size. -/
structure Place where
  box : Option (BitVec 64 × Nat)
  lo : Nat
  n : Nat

/-- The region at a place, the frame's words being at `F`. -/
def Place.reg (F : Nat → BitVec 64) (p : Place) : BitVec 64 × Nat :=
  match p.box with
  | none => (F p.lo, p.n)
  | some b => (b.1 + BitVec.ofNat 64 p.lo, p.n)

/-- The place is in the frame or in a held block, and is not empty. -/
def Place.Ok (own : List (BitVec 64 × Nat)) (p : Place) : Prop :=
  0 < p.n ∧ match p.box with
    | none => p.lo + p.n ≤ 2888
    | some b => b ∈ own ∧ p.lo + p.n ≤ b.2

/-- The places have no common byte. -/
def Place.Sep (p p' : Place) : Prop := p.box ≠ p'.box ∨ p.lo + p.n ≤ p'.lo ∨ p'.lo + p'.n ≤ p.lo

theorem Place.Sep.symm {p p' : Place} (h : p.Sep p') : p'.Sep p := by
  rcases h with h | h | h
  exacts [.inl h.symm, .inr (.inr h), .inr (.inl h)]

/-- What the frame and the held blocks are: no range wraps around, and no two have a common byte. -/
structure Boxes (mx : MachineData) (own : List (BitVec 64 × Nat)) : Prop where
  frame : (xf mx 0).toNat + 2888 ≤ 2 ^ 64
  wrap : ∀ b ∈ own, NoWrap b.1 b.2
  off : ∀ b ∈ own, ∀ o < 2888, ¬ InRange b.1 b.2 (xf mx o)
  apart : ∀ b ∈ own, ∀ b' ∈ own, b ≠ b' → ∀ q, InRange b.1 b.2 q → ¬ InRange b'.1 b'.2 q

section
variable {mx : MachineData} {own : List (BitVec 64 × Nat)}

theorem xf_nat (B : Boxes mx own) {o : Nat} (ho : o < 2888) : (xf mx o).toNat = (xf mx 0).toNat + o := by
  have h := B.frame
  have e : xf mx o = xf mx 0 + BitVec.ofNat 64 o := by unfold xf; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]

theorem box_nat {b : BitVec 64 × Nat} (hw : NoWrap b.1 b.2) {o : Nat} (ho : o < b.2) : (b.1 + BitVec.ofNat 64 o).toNat = b.1.toNat + o := by
  have h : b.1.toNat + b.2 ≤ 2 ^ 64 := hw
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]

/-- The address of a place, and that it does not wrap around. -/
theorem Place.Ok.nat (B : Boxes mx own) {p : Place} (h : p.Ok own) : NoWrap (p.reg (xf mx)).1 (p.reg (xf mx)).2 := by
  obtain ⟨box, lo, n⟩ := p
  obtain ⟨h0, h⟩ := h
  cases box with
  | none =>
    have h : lo + n ≤ 2888 := h
    have := B.frame
    show (xf mx lo).toNat + n ≤ 2 ^ 64
    rw [xf_nat B (by simp only at h0; omega)]
    omega
  | some b =>
    obtain ⟨hb, h⟩ := h
    have hw : b.1.toNat + b.2 ≤ 2 ^ 64 := B.wrap b hb
    show (b.1 + BitVec.ofNat 64 lo).toNat + n ≤ 2 ^ 64
    simp only at h0 h
    rw [box_nat (B.wrap b hb) (by omega)]
    omega

/-- A byte of a place, by its offset. -/
theorem Place.byte (p : Place) {q : BitVec 64} (hq : InRange (p.reg (xf mx)).1 (p.reg (xf mx)).2 q) :
    ∃ i, p.lo ≤ i ∧ i < p.lo + p.n ∧ q = (match p.box with | none => xf mx i | some b => b.1 + BitVec.ofNat 64 i) := by
  have hi : (q - (p.reg (xf mx)).1).toNat < p.n := by
    have : (p.reg (xf mx)).2 = p.n := by unfold Place.reg; split <;> rfl
    unfold InRange at hq
    rwa [this] at hq
  refine ⟨p.lo + (q - (p.reg (xf mx)).1).toNat, by omega, by omega, ?_⟩
  obtain ⟨box, lo, n⟩ := p
  cases box with
  | none =>
    show q = xf mx (lo + (q - xf mx lo).toNat)
    unfold xf
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  | some b =>
    show q = b.1 + BitVec.ofNat 64 (lo + (q - (b.1 + BitVec.ofNat 64 lo)).toNat)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.add_comm, BitVec.sub_add_cancel]

/-- **Regions at separate places are apart.** -/
theorem Place.Sep.apart (B : Boxes mx own) {p p' : Place} (h : p.Ok own) (h' : p'.Ok own) (hs : p.Sep p') : Apart (p.reg (xf mx)).1 (p.reg (xf mx)).2 (p'.reg (xf mx)).1 (p'.reg (xf mx)).2 := by
  have pos : ∀ {p : Place}, p.Ok own → 0 < (p.reg (xf mx)).2 := fun {p} h ↦ by
    have : (p.reg (xf mx)).2 = p.n := by unfold Place.reg; split <;> rfl
    rw [this]
    exact h.1
  refine Fragment.apart_of_disjoint (pos h) (pos h') (h.nat B) (h'.nat B) fun q hq hq' ↦ ?_
  obtain ⟨i, hi, hi', e⟩ := p.byte hq
  obtain ⟨j, hj, hj', e'⟩ := p'.byte hq'
  obtain ⟨box, lo, n⟩ := p
  obtain ⟨box', lo', n'⟩ := p'
  obtain ⟨-, h⟩ := h
  obtain ⟨-, h'⟩ := h'
  simp only at hi hi' hj hj' e e' h h'
  have inb : ∀ {b : BitVec 64 × Nat} {i : Nat}, i < b.2 → InRange b.1 b.2 (b.1 + BitVec.ofNat 64 i) := fun hi ↦ ProverAsm.Bus.X64.BodyKit.inRange_lt' hi
  cases box with
  | none =>
    cases box' with
    | none =>
      have := congrArg BitVec.toNat (e.symm.trans e')
      simp only at this h h'
      rw [xf_nat B (o := i) (by omega), xf_nat B (o := j) (by omega)] at this
      rcases hs with hs | hs | hs
      · exact hs rfl
      · simp only at hs; omega
      · simp only at hs; omega
    | some b =>
      refine B.off b h'.1 i (by simp only at h; omega) ?_
      have e1 : xf mx i = b.1 + BitVec.ofNat 64 j := e.symm.trans e'
      rw [e1]
      exact inb (by have := h'.2; omega)
  | some b =>
    cases box' with
    | none =>
      refine B.off b h.1 j (by simp only at h'; omega) ?_
      have e1 : xf mx j = b.1 + BitVec.ofNat 64 i := e'.symm.trans e
      rw [e1]
      exact inb (by have := h.2; omega)
    | some b' =>
      have e : q = b.1 + BitVec.ofNat 64 i := e
      have e' : q = b'.1 + BitVec.ofNat 64 j := e'
      by_cases hb : b = b'
      · subst hb
        have := congrArg BitVec.toNat (e.symm.trans e')
        rw [box_nat (B.wrap b h.1) (by have := h.2; omega), box_nat (B.wrap b h.1) (by have := h'.2; omega)] at this
        rcases hs with hs | hs | hs
        · exact hs rfl
        · simp only at hs; omega
        · simp only at hs; omega
      · exact B.apart b h.1 b' h'.1 hb q (e ▸ inb (by have := h.2; omega)) (e' ▸ inb (by have := h'.2; omega))

end

/-! ## The regions of the table sumcheck's call -/

/-- The names of the regions: the result, the `ProverState`, its blocks, the array of the inputs, the point; for table `t` its coefficients, its products and its part of the slices; the column `c`. -/
inductive Tag where
  | res | ps | heap (b : BitVec 64 × Nat) | arr | point | coeffs (t : Nat) | prods (t : Nat) | slice (t : Nat) | col (c : Nat)

/-- The class of a tag's box. -/
def Tag.cls (com : Nat → Bool) : Tag → Nat
  | .res | .ps => 0
  | .heap _ => 1
  | .arr => 2
  | .point => 3
  | .coeffs _ | .prods _ => 4
  | .slice _ => 5
  | .col c => if com c then 6 else 7

set_option linter.unusedTactic false in
/-- **Separate places**, from separate classes and the separation in each class. -/
theorem tags_sep {P : Tag → Place} {com : Nat → Bool} {K : Nat → Option (BitVec 64 × Nat) → Prop} {ok : Tag → Prop} (hK : ∀ t, ok t → K (t.cls com) (P t).box) (hd : ∀ i j x, K i x → K j x → i = j)
    (h0 : (P .res).Sep (P .ps)) (h1 : ∀ b b', ok (.heap b) → ok (.heap b') → b ≠ b' → (P (.heap b)).Sep (P (.heap b')))
    (h4 : ∀ t t', ok (.coeffs t) → ok (.prods t') → (P (.coeffs t)).Sep (P (.prods t'))) (h4c : ∀ t t', ok (.coeffs t) → ok (.coeffs t') → t ≠ t' → (P (.coeffs t)).Sep (P (.coeffs t')))
    (h4p : ∀ t t', ok (.prods t) → ok (.prods t') → t ≠ t' → (P (.prods t)).Sep (P (.prods t'))) (h5 : ∀ t t', ok (.slice t) → ok (.slice t') → t ≠ t' → (P (.slice t)).Sep (P (.slice t')))
    (h6 : ∀ c c', ok (.col c) → ok (.col c') → c ≠ c' → com c = com c' → (P (.col c)).Sep (P (.col c'))) {x y : Tag} (hx : ok x) (hy : ok y) (hne : x ≠ y) : (P x).Sep (P y) := by
  by_cases hc : x.cls com = y.cls com
  · cases x <;> cases y <;> simp only [Tag.cls] at hc <;> first
      | exact absurd rfl hne
      | omega
      | (split at hc <;> omega)
      | exact h0
      | exact h0.symm
      | exact h1 _ _ hx hy fun e ↦ hne (congrArg _ e)
      | exact h4 _ _ hx hy
      | exact (h4 _ _ hy hx).symm
      | exact h4c _ _ hx hy fun e ↦ hne (congrArg _ e)
      | exact h4p _ _ hx hy fun e ↦ hne (congrArg _ e)
      | exact h5 _ _ hx hy fun e ↦ hne (congrArg _ e)
      | exact h6 _ _ hx hy (fun e ↦ hne (congrArg _ e)) (by
          rename_i c c'
          cases h : com c <;> cases h' : com c' <;> simp [h, h'] at hc ⊢)
  · exact .inl fun e ↦ hc (hd _ _ _ (hK x hx) (e ▸ hK y hy))

/-- The tags in the order of `TableArgs.regions`. -/
def tags (heap : List (BitVec 64 × Nat)) (sta wid : Nat → Nat) : List Tag :=
  (.res :: .ps :: heap.map .heap) ++ [.arr, .point] ++ (List.range 6).flatMap fun t ↦ .coeffs t :: .prods t :: .slice t :: (List.range (wid t)).map fun i ↦ .col (sta t + i)

theorem tags_nodup {heap : List (BitVec 64 × Nat)} {sta wid : Nat → Nat} (hh : heap.Nodup) (hs : ∀ t t', t < t' → t' < 6 → sta t + wid t ≤ sta t') : (tags heap sta wid).Nodup := by
  unfold tags
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_, by simp, ?_⟩, List.nodup_flatMap.mpr ⟨fun t _ ↦ ?_, ?_⟩, ?_⟩
  · refine List.nodup_cons.mpr ⟨by simp, List.nodup_cons.mpr ⟨by simp, hh.map fun _ _ h ↦ Tag.heap.inj h⟩⟩
  · intro a ha b hb e
    subst e
    simp at hb
    rcases hb with rfl | rfl <;> simp at ha
  · refine List.nodup_cons.mpr ⟨by simp, List.nodup_cons.mpr ⟨by simp, List.nodup_cons.mpr ⟨by simp, List.nodup_range.map fun _ _ h ↦ ?_⟩⟩⟩
    have := Tag.col.inj h
    omega
  · refine List.Pairwise.imp_of_mem (fun {t t'} _ ht' hlt ↦ ?_) (List.pairwise_lt_range (n := 6))
    have hs := hs t t' hlt (List.mem_range.mp ht')
    intro x hx hy
    simp only [List.mem_cons, List.mem_map, List.mem_range] at hx hy
    rcases hx with rfl | rfl | rfl | ⟨i, hi, rfl⟩ <;> rcases hy with e | e | e | ⟨j, hj, e⟩ <;> first | (have := Tag.coeffs.inj e; omega) | (have := Tag.prods.inj e; omega) | (have := Tag.slice.inj e; omega) | (have := Tag.col.inj e; omega) | cases e
  · intro a ha b hb e
    subst e
    obtain ⟨t, -, hb⟩ := List.mem_flatMap.mp hb
    simp only [List.mem_cons, List.mem_map, List.mem_range] at hb
    rcases hb with rfl | rfl | rfl | ⟨i, hi, rfl⟩ <;> simp at ha

/-- **All the regions of the call are apart.** -/
theorem tags_apart {mx : MachineData} {own heap : List (BitVec 64 × Nat)} (B : Boxes mx own) {P : Tag → Place} {sta wid : Nat → Nat} (hn : (tags heap sta wid).Nodup) (hok : ∀ t ∈ tags heap sta wid, (P t).Ok own)
    (hs : ∀ x ∈ tags heap sta wid, ∀ y ∈ tags heap sta wid, x ≠ y → (P x).Sep (P y)) : ((tags heap sta wid).map fun t ↦ (P t).reg (xf mx)).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 :=
  List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {x y} hx hy hne ↦ (hs x hx y hy hne).apart B (hok x hx) (hok y hy)) hn)

#guard_axioms tags_apart
#guard_axioms tags_sep

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
