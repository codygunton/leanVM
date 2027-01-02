module

public import ProverAsm.Bus.X64.Products.Children.FoldWalks
import all ProverAsm.Bus.X64.Products.Children.FoldWalks
public import ProverAsm.Bus.X64.Products.Children.Model
public import ProverAsm.Runtime.Bytes
import ProverAsm.Heavy

/-!
# The children's fold: the values of its walks

- `half_vals`: at 2950 the registers have the limbs of the first pair's fold `A`, and of `A` XOR the second pair's fold `B`.
- `turn_vals`: at the end of turn `t` the frame has the fold of `A` and `B` at the second challenge.
-/

namespace ProverAsm.Bus.X64.Products.Children

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk xo xor64)
open ProverAsm.Model.Gkr (interp)
open ProverAsm.Bus.X64.Products.FoldWord (foldOk_eval foldPlusOk_eval interp_limb)
open LeanVM.Parameters

public section

variable [Kraken.Labels] {env : Env} {S : SState} {d : MachineData}

/-- **The first half of a turn.** -/
theorem half_vals (hm : Match env S d) (h : halfOk S = true) {c : Nat → E} {low : E} (hr : ∀ i < 4, ∀ m < 3, env.vars (31 + 3 * i + m) = lwk m (c i)) (hl : ∀ m < 3, env.vars (20 + m) = lwk m low) :
    ∃ a b : Nat → Sym, S.vreg .mm6 = some [a 0, a 1] ∧ reg d .rdx = (a 2).eval env ∧ S.vreg .mm7 = some [b 0, b 1] ∧ reg d .r10 = (b 2).eval env ∧
      ∀ k < 3, (a k).eval env = lwk k (interp (c 0) (c 1) low) ∧ (b k).eval env = lwk k (interp (c 0) (c 1) low) ^^^ lwk k (interp (c 2) (c 3) low) := by
  have key : ∀ i, i + 1 < 4 → ∀ m < 3, (rowS i m).eval env = lwk m (c i) ^^^ lwk m (c (i + 1)) := fun i hi m hm' ↦ by
    show BinOp.apply .xor .W64 (env.vars (31 + 3 * i + m)) (env.vars (34 + 3 * i + m)) = _
    rw [xor64, hr i (by omega) m hm', show 34 + 3 * i + m = 31 + 3 * (i + 1) + m by omega, hr (i + 1) hi m hm']
  unfold halfOk words3 at h
  cases hv6 : S.vreg .mm6 with
  | none => rw [hv6] at h; simp at h
  | some l6 =>
  cases hv7 : S.vreg .mm7 with
  | none => rw [hv7] at h; simp at h
  | some l7 =>
  cases hd : S.reg .rdx with
  | none => rw [hd] at h; simp at h
  | some x2 =>
  cases h10 : S.reg .r10 with
  | none => rw [h10] at h; simp at h
  | some y2 =>
  rw [hv6, hv7, hd, h10] at h
  simp only [Option.getD_some, Bool.and_eq_true, beq_iff_eq, List.length_append, List.length_cons, List.length_nil, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨h6, h7⟩, -⟩, -⟩, hk⟩ := h
  obtain ⟨x0, x1, rfl⟩ : ∃ x0 x1, l6 = [x0, x1] := List.length_eq_two.mp (by omega)
  obtain ⟨y0, y1, rfl⟩ : ∃ y0 y1, l7 = [y0, y1] := List.length_eq_two.mp (by omega)
  refine ⟨fun k ↦ [x0, x1, x2].getD k (.lit 0), fun k ↦ [y0, y1, y2].getD k (.lit 0), rfl, hm.regs _ _ hd, rfl, hm.regs _ _ h10, fun k hk3 ↦ ?_⟩
  obtain ⟨ha, hb⟩ := hk k hk3
  have e1 := foldOk_eval (env := env) ha
  have e2 := foldPlusOk_eval (env := env) hb
  have h0 : env.vars (31 + k) = lwk k (c 0) := hr 0 (by omega) k hk3
  have h2 : env.vars (37 + k) = lwk k (c 2) := hr 2 (by omega) k hk3
  rw [h0, interp_limb (Y := lowS) hk3 hl (key 0 (by omega))] at e1
  rw [h2, interp_limb (Y := lowS) hk3 hl (key 2 (by omega))] at e2
  exact ⟨e1, e2.trans (by rw [show ([x0, x1] ++ [x2]).getD k (Sym.lit 0) = [x0, x1, x2].getD k (.lit 0) from rfl, show ([x0, x1, x2].getD k (.lit 0)).eval env = _ from e1])⟩

/-- **The second half of a turn** stores the value, for the frame's region at `b`. -/
theorem turn_vals (hm : Match env S d) {t : Nat} (h : turnOk t S = true) {b : BitVec 64} {n : Nat} (hb : env.regions[0]? = some (b, n)) (hn : 2976 + 24 * t ≤ n) {A B high : E}
    (ha : ∀ m < 3, env.vars (26 + m) = lwk m A) (hab : ∀ m < 3, env.vars (29 + m) = lwk m A ^^^ lwk m B) (hh : ∀ m < 3, env.vars (23 + m) = lwk m high) {k : Nat} (hk : k < 3) :
    WordAt d.dmem (b + BitVec.ofNat 64 (2952 + 24 * t + 8 * k)) 8 (lwk k (interp A B high)).toNat := by
  have h := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  unfold wordS at h
  split at h
  · rename_i v hv
    split at hv
    · rename_i v' hv'
      split at hv
      · rename_i hall
        cases hv
        have e := foldOk_eval (env := env) h
        rw [ha k hk, interp_limb (Y := highS) (D := fun m ↦ .var (29 + m)) hk hh hab] at e
        rw [← e]
        refine wordAt_of_digits (BitVec.isLt _) fun i hi ↦ ?_
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem 0 b n hb _ (by omega)]
        unfold memByte
        rw [beq_iff_eq.mp (List.all_eq_true.mp hall i (List.mem_range.mpr hi))]
        show some (Sym.byteOf _ i) = _
        unfold Sym.byteOf
        rw [Nat.pow_mul]
      · cases hv
    · cases hv
  · cases h

end

end ProverAsm.Bus.X64.Products.Children
