module

public import ProverAsm.Bus.X64.Sort.QsP.Walks
public import ProverAsm.Bus.X64.Sort.QsL.PivStep

/-!
# `quicksort<(usize, Placement)>` as a Lomuto `quicksort`

Its element (`EP`: `TripleAt`, 24 bytes, the key `index` the word at `16`) and its shape's facts (`sP_ok`): the copy's
alignment (`bd0_ok`), the code's addresses of the median's candidates, of the element at the left count and at the
count.
-/

namespace ProverAsm.Bus.X64.Sort.QsP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort

set_option Elab.async false

@[expose] public section

/-- An element: `(usize, (variables, index))`. -/
abbrev T := Nat × Nat × Nat

/-- The element, by `index`. -/
def EP : QsL.Elem T sP.sz sP.ko where
  At := TripleAt
  key := fun x => x.2.2
  moves := tripleAt_moves
  mapped := tripleAt_mapped
  hkey := fun _ _ _ h => h.2.2
  hko := by decide

/-- The order: by `index`. -/
abbrev Le (x y : T) : Prop := x.2.2 ≤ y.2.2

/-- The precondition. -/
abbrev Pre [Kraken.Labels] (rt : Runtime) (S L : Nat) (σ : RtState) (xs : List T) (m0 : MachineData) : Prop :=
  QsL.Pre sP EP rt S L σ xs m0

/-! ## The code's arithmetic -/

section
variable [Kraken.Labels] {E : Env}

theorem ev_x3 {a : Sym} {m : Nat} (ha : a.eval E = BitVec.ofNat 64 m) :
    (x3 a).eval E = BitVec.ofNat 64 (3 * m) := by
  show BinOp.apply .add .W64 (a.eval E) (BinOp.apply .mul .W64 (a.eval E) (BitVec.ofNat 64 2)) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [ha, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1
  omega

theorem ev_shl5 {a : Sym} {y : Nat} (ha : a.eval E = BitVec.ofNat 64 y) (hy : 32 * y < 2 ^ 64) :
    (Sym.bin .shl .W64 a (.lit 5)).eval E = BitVec.ofNat 64 (32 * y) := by
  show BinOp.apply .shl .W64 (a.eval E) (BitVec.ofNat 64 5) = _
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, shiftCount, shiftMask, Width.bits, BitVec.setWidth_eq, BitVec.toNat_ofNat]
  rw [ha, show (BitVec.setWidth 8 5#64).toNat &&& 63 = 5 by decide, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : y < 2 ^ 64)]
  congr 1
  omega

/-- The second candidate's address, `v[4 (n / 8)]`. -/
theorem ev_vB {v n : Sym} {w : BitVec 64} {N : Nat} (hv : v.eval E = w) (hn : n.eval E = BitVec.ofNat 64 N)
    (hN : N < 2 ^ 60) : (vBOf v n).eval E = w + BitVec.ofNat 64 (24 * (4 * (N / 8))) := by
  have hq := QsL.ev_q8 hn (by omega)
  have h3 := ev_x3 hq
  rw [vBOf, ev_add, hv, ev_shl5 h3 (by omega)]
  congr 2
  omega

/-- The third candidate's address, `v[7 (n / 8)]`. -/
theorem ev_vC {v n : Sym} {w : BitVec 64} {N : Nat} (hv : v.eval E = w) (hn : n.eval E = BitVec.ofNat 64 N)
    (hN : N < 2 ^ 60) : (vCOf v n).eval E = w + BitVec.ofNat 64 (24 * (7 * (N / 8))) := by
  have hq := QsL.ev_q8 hn (by omega)
  rw [vCOf, ev_add, hv]
  show w + BinOp.apply .mul .W64 ((q8Of n).eval E) (BitVec.ofNat 64 168) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [hq, ← BitVec.ofNat_mul]
  congr 2
  omega

theorem ev_mul8x3 {a : Sym} {k : Nat} (ha : a.eval E = BitVec.ofNat 64 k) :
    (Sym.bin .mul .W64 (x3 a) (.lit 8)).eval E = BitVec.ofNat 64 (24 * k) := by
  show BinOp.apply .mul .W64 ((x3 a).eval E) (BitVec.ofNat 64 8) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [ev_x3 ha, ← BitVec.ofNat_mul]
  congr 1
  omega

end

/-- The frame's base, 96 bytes below RSP at the entry, is 8 past a multiple of 16: the copy at `8` is 16-aligned
(`bd0`). -/
theorem bd0_ok [Kraken.Labels] {env : Env} {b : BitVec 64} (hb : env.regions[0]? = some (b, 104))
    (hal : (b.toNat + 8) % 16 = 0) (hnw : b.toNat + 104 ≤ 2 ^ 64) :
    ∀ q ∈ bd0, (q.1.eval env).toNat < q.2 := by
  intro q hq
  simp only [bd0, List.mem_singleton] at hq
  subst hq
  show (BinOp.apply .and .W64 ((Sym.ptr 0 8).eval env) (BitVec.ofNat 64 15)).toNat < 1
  rw [show (Sym.ptr 0 8).eval env = b + BitVec.ofNat 64 8 from eval_ptr hb 8]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The shape's facts.** -/
theorem sP_ok : QsL.ShapeOk sP where
  hbd env b hb hal hnw := bd0_ok hb hal hnw
  hvB env v n w N hv hn hN := ev_vB hv hn hN
  hvC env v n w N hv hn hN := ev_vC hv hn hN
  hleft env k h30 hk := by
    show (Sym.bin .add .W64 vb (.bin .mul .W64 (x3 (.var 30)) (.lit 8))).eval env = _
    rw [ev_add, ev_mul8x3 (a := .var 30) h30, show vb.eval env = env.vars 20 + BitVec.ofNat 64 24 from ev_add _ _, BitVec.add_assoc,
      ← BitVec.ofNat_add]
    congr 2
    show 24 + 24 * k = 24 * (k + 1)
    omega
  hcnt env k h30 hk := by
    show (Sym.bin .add .W64 (.var 20) (.bin .mul .W64 (x3 (.var 30)) (.lit 8))).eval env = _
    rw [ev_add, ev_mul8x3 (a := .var 30) h30]
    rfl
  hcntOf env eq x k kx h30 hk hx hkx h33 := by
    have e1 : ∀ c : Bool, (if c then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = BitVec.ofNat 64 (if c then 1 else 0) :=
      fun c => by cases c <;> rfl
    have hult : ∀ a b : BitVec 64, a.ult b = decide (a.toNat < b.toNat) := fun _ _ => rfl
    cases eq
    · show BinOp.apply .add .W64 (env.vars 30) (if CmpOp.apply .ult .W64 (x.eval env) (env.vars 33) then
        BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
      simp only [BinOp.apply, CmpOp.apply, low_W64, ext_W64, Bool.false_eq_true, ↓reduceIte, hult, hx, h30,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkx, decide_eq_true_eq]
      split <;> simp [BitVec.ofNat_add]
    · show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (env.vars 30) (BitVec.ofNat 64 (2 ^ 64 - 1)))
        (if CmpOp.apply .ult .W64 (env.vars 33) (x.eval env) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
      simp only [BinOp.apply, CmpOp.apply, low_W64, ext_W64, ↓reduceIte, hult, hx, h30, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hkx, decide_eq_true_eq]
      have hm1 : BitVec.ofNat 64 (2 ^ 64 - 1) = -1#64 := by decide
      rw [hm1, BitVec.sub_neg]
      by_cases hc : (env.vars 33).toNat < kx
      · rw [ite_eq_left hc, ite_eq_right (by omega), Nat.add_zero, BitVec.add_sub_cancel]
      · rw [ite_eq_right hc, ite_eq_left (by omega), BitVec.sub_zero, BitVec.ofNat_add]
  hnSz env N h21 hN := by
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (env.vars 21) (BitVec.ofNat 64 8))
      (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (env.vars 21) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h21, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    congr 1
    show N * 8 + N * 8 * 2 = 24 * N
    omega
  sz8 := by decide
  sz_w := by decide
  ko_w := by decide
  subst_ok := by decide
  cnt_ne := by decide
  hal := by decide

end

end ProverAsm.Bus.X64.Sort.QsP
