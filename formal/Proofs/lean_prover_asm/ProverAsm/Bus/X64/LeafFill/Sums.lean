module

public import ProverAsm.Bus.X64.LeafFill.Copy

/-!
# `LeafBlock::fill`: the model's turns

- `Ctx.psum z j`: the sum of the first `j` terms at row `z`; `psum_all`: with all of them it is `termsSum`.
- `Ctx.lanesA s`: the output and the index column after `s` turns of the lanes' loop, `lanesA_slot` one turn slot by slot;
  `Ctx.rowsA j`: the same for the rows' loop, `rowsA_succ` one turn.
- `slots_step`: the output after a step that writes the slots `b ..< b + m`.
-/

namespace ProverAsm.Bus.X64.LeafFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (srcVal termsSum fillOnes LeafBlock)
open ProverAsm.FieldE (kOf)
open ProverX64V3Clmul.Pool.GPowers (gWord kOf_gWord)
open ProverAsm.Bus.X64.LayoutTables (E_toBytes_length)

set_option Elab.async false

@[expose] public section

/-- Term `j`'s value at row `z`. -/
def Ctx.tv (x : Ctx) (z j : Nat) : K := srcVal x.colsA z (g ^ z) (x.tm j).1

/-- **The sum of the first `j` terms** at row `z`. -/
def Ctx.psum (x : Ctx) (z j : Nat) : E := (List.range j).foldl (fun a i ↦ a + (x.tm i).2 * ofK (x.tv z i)) 0

/-- **The output and the index column after `s` turns** of the lanes' loop. -/
def Ctx.lanesA (x : Ctx) (s : Nat) : Array (Option E) × Array K :=
  (List.range s).foldl (x.lb.laneStep x.colsA x.z0) (x.ones x.N, Array.ofFn (n := 4) fun i ↦ g ^ (x.z0 + i.1))

/-- The rows that the lanes do. -/
def Ctx.dn (x : Ctx) : Nat := 4 * (x.n / 4)

/-- **The output and the index after `j` turns** of the rows' loop. -/
def Ctx.rowsA (x : Ctx) (j : Nat) : Array (Option E) × K :=
  (List.range j).foldl (x.lb.rowStep x.colsA x.z0 x.dn) (x.lanes, g ^ (x.z0 + x.dn))

end

public section

/-- The word of a power of `g`. -/
theorem gw (n : Nat) : (g ^ n : K).lane.toBitVec = gWord n := by
  have h : kOf (gWord n) = g ^ n := kOf_gWord n
  rw [← h]
  exact (UInt64.toBitVec_ofBitVec _)

theorem rp_gWord (a b : Nat) : rp (gWord a) (gWord b) = gWord (a + b) := by
  rw [← gw, ← gw, ← gw, ← k_mul, pow_add]

theorem foldl_range_getD {α β : Type} (f : β → α → β) (d : α) : ∀ (l : List α) (b : β),
    l.foldl f b = (List.range l.length).foldl (fun a i ↦ f a (l.getD i d)) b := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro b; rfl
  | append_singleton l a ih =>
    intro b
    rw [List.foldl_append, ih, List.length_append, List.length_singleton, List.range_succ, List.foldl_append]
    have : ∀ (r : List Nat), (∀ i ∈ r, i < l.length) → ∀ b, r.foldl (fun a i ↦ f a (l.getD i d)) b =
        r.foldl (fun a' i ↦ f a' ((l ++ [a]).getD i d)) b := by
      intro r
      induction r with
      | nil => intros; rfl
      | cons i r ihr =>
        intro h b
        rw [List.foldl_cons, List.foldl_cons, ihr fun i hi ↦ h i (List.mem_cons_of_mem _ hi)]
        congr 2
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (h i (List.mem_cons_self ..))]
    rw [this _ fun i hi ↦ List.mem_range.mp hi]
    simp

section
variable {x : Ctx}

theorem psum_zero (z : Nat) : x.psum z 0 = 0 := rfl

theorem psum_succ (z j : Nat) : x.psum z (j + 1) = x.psum z j + (x.tm j).2 * ofK (x.tv z j) := by
  simp only [Ctx.psum, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem psum_all (z : Nat) : termsSum x.lb.terms x.colsA z (g ^ z) = x.psum z x.T := by
  unfold termsSum Ctx.psum
  rw [← Array.foldl_toList, foldl_range_getD _ default]
  simp only [Ctx.tv, Ctx.tm, Ctx.T, Array.length_toList]
  congr 1
  funext a i
  have : x.lb.terms.toList.getD i default = x.lb.terms.getD i default := by
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  rw [this]

/-- **A fold that sets the slots `b ..< b + m`**, each from its own content. -/
theorem foldl_set (f : Nat → Option E → Option E) (b : Nat) (X : Array (Option E)) : ∀ m,
    ((List.range m).foldl (fun o i ↦ o.set! (b + i) (f i o[b + i]!)) X).size = X.size ∧
    ∀ p, ((List.range m).foldl (fun o i ↦ o.set! (b + i) (f i o[b + i]!)) X)[p]? =
      if b ≤ p ∧ p < b + m then X[p]?.map (f (p - b)) else X[p]? := by
  intro m
  induction m with
  | zero => exact ⟨rfl, fun p ↦ (ite_eq_right (by omega)).symm⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨(by simpa using h1), fun p ↦ ?_⟩
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, h1]
    by_cases hp : b + m = p
    · subst hp
      rw [ite_eq_left rfl, ite_eq_left (c := b ≤ b + m ∧ b + m < b + (m + 1)) (by omega)]
      by_cases hs : b + m < X.size
      · rw [ite_eq_left hs, getElem!_def, h2, ite_eq_right (by omega), Array.getElem?_eq_getElem hs, show b + m - b = m by omega]
        rfl
      · rw [ite_eq_right hs, Array.getElem?_eq_none (by omega)]; rfl
    · rw [ite_eq_right hp, h2]
      by_cases hq : b ≤ p ∧ p < b + m
      · rw [ite_eq_left hq, ite_eq_left (by omega)]
      · rw [ite_eq_right hq, ite_eq_right (by omega)]

theorem lanesA_step (s : Nat) : x.lanesA (s + 1) = x.lb.laneStep x.colsA x.z0 (x.lanesA s) s := by
  unfold Ctx.lanesA
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem rowsA_step (j : Nat) : x.rowsA (j + 1) = x.lb.rowStep x.colsA x.z0 x.dn (x.rowsA j) j := by
  unfold Ctx.rowsA
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem lanesA_idx : ∀ s, (x.lanesA s).2 = Array.ofFn (n := 4) fun i ↦ g ^ (x.z0 + 4 * s + i.1) := by
  intro s
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [lanesA_step]
    show (x.lanesA s).2.map (· * g ^ 4) = _
    rw [ih]
    apply Array.ext (by simp)
    intro i h1 h2
    simp only [Array.getElem_map, Array.getElem_ofFn]
    rw [← pow_add]
    congr 1
    omega

/-- **A turn of the lanes' loop**, slot by slot. -/
theorem lanesA_slot (s : Nat) : (x.lanesA (s + 1)).1.size = (x.lanesA s).1.size ∧ ∀ p, (x.lanesA (s + 1)).1[p]? =
    if 4 * s ≤ p ∧ p < 4 * s + 4 then (x.lanesA s).1[p]?.map (x.lb.laneSlot (x.psum (x.z0 + p) x.T + x.lb.constPart)) else (x.lanesA s).1[p]? := by
  have hi := lanesA_idx (x := x) s
  have h := foldl_set (fun i ↦ x.lb.laneSlot (x.lb.laneLeaves x.colsA (x.z0 + 4 * s) (x.lanesA s).2)[i]!) (4 * s) (x.lanesA s).1 4
  have e : (x.lanesA (s + 1)).1 = (List.range 4).foldl (fun o i ↦ o.set! (4 * s + i)
      (x.lb.laneSlot (x.lb.laneLeaves x.colsA (x.z0 + 4 * s) (x.lanesA s).2)[i]! o[4 * s + i]!)) (x.lanesA s).1 := by
    rw [lanesA_step]
    rfl
  rw [e]
  refine ⟨h.1, fun p ↦ (h.2 p).trans ?_⟩
  by_cases hp : 4 * s ≤ p ∧ p < 4 * s + 4
  · rw [ite_eq_left hp, ite_eq_left hp]
    congr 2
    have hl : p - 4 * s < 4 := by omega
    have : (x.lb.laneLeaves x.colsA (x.z0 + 4 * s) (x.lanesA s).2)[p - 4 * s]! =
        termsSum x.lb.terms x.colsA (x.z0 + 4 * s + (p - 4 * s)) (x.lanesA s).2[p - 4 * s]! + x.lb.constPart := by
      rw [getElem!_pos _ _ (by simp [LeafBlock.laneLeaves, hl])]
      simp [LeafBlock.laneLeaves]
    rw [this, hi, getElem!_pos _ _ (by simp [hl]), Array.getElem_ofFn, show x.z0 + 4 * s + (p - 4 * s) = x.z0 + p by omega, psum_all]
  · rw [ite_eq_right hp, ite_eq_right hp]

theorem lanesA_size (s : Nat) : (x.lanesA s).1.size = x.N := by
  induction s with
  | zero => exact ones_size x x.N
  | succ s ih => rw [(lanesA_slot s).1, ih]

theorem lanes_eq : x.lanes = (x.lanesA (x.n / 4)).1 := rfl

theorem rowsA_idx (j : Nat) : (x.rowsA j).2 = g ^ (x.z0 + x.dn + j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [rowsA_step]
    show (x.rowsA j).2 * g = _
    rw [ih, ← Nat.add_assoc, pow_succ]

/-- **A turn of the rows' loop.** -/
theorem rowsA_succ (j : Nat) : (x.rowsA (j + 1)).1 = (x.rowsA j).1.set! (x.dn + j)
    (x.lb.rowSlot (x.lb.constPart + x.psum (x.z0 + (x.dn + j)) x.T) (x.rowsA j).1[x.dn + j]!) := by
  have hi := rowsA_idx (x := x) j
  rw [← psum_all, show g ^ (x.z0 + (x.dn + j)) = (x.rowsA j).2 by rw [hi, Nat.add_assoc]]
  rw [rowsA_step]
  rfl

theorem rowsA_size (j : Nat) : (x.rowsA j).1.size = x.N := by
  induction j with
  | zero => exact lanesA_size _
  | succ j ih => rw [rowsA_succ, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, ih]

/-- **The model's `fill`** is the rows' loop after the lanes'. -/
theorem fill_eq : x.lb.fill x.z0 x.out x.colsA = (x.rowsA (x.n - x.dn)).1 := rfl

end

/-- **The output after a step that writes the slots `b ..< b + m`.** -/
theorem slots_step {d d' : DataMem} {a : BitVec 64} {X X' : Array (Option E)} {b m : Nat} {W : BitVec 64 → Prop}
    (h : SlotsAt d a X) (hk : Kept d d') (hs : SameOutside d d' W) (hsz : X'.size = X.size) (hb : b + m ≤ X.size)
    (hW : ∀ q, W q → InRange a (24 * X.size) q → InRange (off a (24 * b)) (24 * m) q)
    (ho : ∀ p, ¬ (b ≤ p ∧ p < b + m) → X'[p]? = X[p]?)
    (hv : ∀ l < m, ∀ v, X'[b + l]? = some (some v) → BytesAt d' (off a (24 * (b + l))) v.toBytes) : SlotsAt d' a X' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [hsz]; exact h1, by rw [hsz]; exact fun i hi ↦ hk _ (h2 i hi), fun i hi u hu t ht ↦ ?_⟩
  have hl : u.toBytes.length = 24 := E_toBytes_length u
  have hu' : X'[i]? = some (some u) := by rw [Array.getElem?_eq_getElem hi, hu]
  by_cases hij : b ≤ i ∧ i < b + m
  · have := hv (i - b) (by omega) u (by rw [show b + (i - b) = i by omega]; exact hu') t ht
    rwa [show b + (i - b) = i by omega] at this
  · rw [ho i hij] at hu'
    rw [hsz] at hi
    have hnw := h1
    unfold NoWrap at hnw
    have ea : (off a (24 * i) + BitVec.ofNat 64 t).toNat = a.toNat + 24 * i + t := by
      unfold off
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
      omega
    rw [hs _ fun hw ↦ ?_]
    · refine h3 i hi u ?_ t ht
      rw [Array.getElem?_eq_getElem hi] at hu'
      exact Option.some.inj hu'
    · have hm : 0 < m := by
        have := hW _ hw ((Sym.inRange_iff h1).mpr (by rw [ea]; omega))
        by_contra hc
        rw [show m = 0 by omega] at this
        simp [InRange] at this
      have eb : (off a (24 * b)).toNat = a.toNat + 24 * b := toNat_add_ofNat _ _ (by omega)
      have := hW _ hw ((Sym.inRange_iff h1).mpr (by rw [ea]; omega))
      rw [Sym.inRange_iff (by rw [eb]; omega), ea, eb] at this
      omega

end

end ProverAsm.Bus.X64.LeafFill
