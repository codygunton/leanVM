module

public import ProverAsm.Bus.X64.Sort.QsUE.Walks
public import ProverAsm.Bus.X64.Sort.UsizeE
public import ProverAsm.Bus.X64.Sort.QsL.PivStep
public import ProverAsm.Bus.X64.Sort.Median3K.UE

/-!
# `quicksort<(usize, F192)>` as a Lomuto `quicksort`

Its element (`EE`: `UsizeEAt`, 32 bytes, the key the word at `0`) and its shape's facts (`sE_ok`): the code's addresses of the median's candidates, of the element at the left count and at the count.
-/

namespace ProverAsm.Bus.X64.Sort.QsUE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Median3K (shl_ofNat mul_ofNat)

set_option Elab.async false

@[expose] public section

/-- The element, by the `usize`. -/
def EE : QsL.Elem TE sE.sz sE.ko where
  At := UsizeEAt
  key := fun x => x.1
  moves := usizeEAt_moves
  mapped := usizeEAt_mapped
  hkey := ueKey.keyAt
  hko := by decide

/-- The order: by the `usize`. -/
abbrev Le (x y : TE) : Prop := x.1 ≤ y.1

section
variable [Host] {E : Env}

theorem ev_shl5 {a : Sym} {y : Nat} (ha : a.eval E = BitVec.ofNat 64 y) :
    (Sym.bin .shl .W64 a (.lit 5)).eval E = BitVec.ofNat 64 (32 * y) := by
  show BinOp.apply .shl .W64 (a.eval E) (BitVec.ofNat 64 5) = _
  rw [ha, shl_ofNat _ _ 32 (by decide) rfl]

end

/-- **The shape's facts.** -/
theorem sE_ok : QsL.ShapeOk sE where
  hbd _ _ _ _ _ _ h := by cases h
  hvB env v n w N hv hn hN := by
    show (Sym.bin .add .W64 v (.bin .shl .W64 (QsL.q8Of n) (.lit 7))).eval env = _
    rw [ev_add, hv]
    show w + BinOp.apply .shl .W64 ((QsL.q8Of n).eval env) (BitVec.ofNat 64 7) = _
    rw [QsL.ev_q8 hn (by omega), shl_ofNat _ _ 128 (by decide) rfl]
    congr 2
    show 128 * (N / 8) = 32 * (4 * (N / 8))
    omega
  hvC env v n w N hv hn hN := by
    show (Sym.bin .add .W64 v (.bin .mul .W64 (QsL.q8Of n) (.lit 224))).eval env = _
    rw [ev_add, hv]
    show w + BinOp.apply .mul .W64 ((QsL.q8Of n).eval env) (BitVec.ofNat 64 224) = _
    rw [QsL.ev_q8 hn (by omega), mul_ofNat]
    congr 2
    show 224 * (N / 8) = 32 * (7 * (N / 8))
    omega
  hleft env k h30 _ := by
    show (Sym.bin .add .W64 vb (.bin .shl .W64 (.var 30) (.lit 5))).eval env = _
    rw [ev_add, ev_shl5 (a := .var 30) h30, show vb.eval env = env.vars 20 + BitVec.ofNat 64 32 from ev_add _ _,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    show 32 + 32 * k = 32 * (k + 1)
    omega
  hcnt env k h30 _ := by
    show (Sym.bin .add .W64 (.var 20) (.bin .shl .W64 (.var 30) (.lit 5))).eval env = _
    rw [ev_add, ev_shl5 (a := .var 30) h30]
    rfl
  hcntOf := QsL.ev_carryCnt
  hnSz _ _ h21 _ := ev_shl5 (a := .var 21) h21
  hc34 _ := (ev_add _ _).trans (BitVec.add_comm _ _)
  hfeV env k h30 _ := by
    show (Sym.bin .add .W64 (.bin .shl .W64 (.bin .add .W64 (.var 30) (.lit 1)) (.lit 5)) (.var 20)).eval env =
      BitVec.ofNat 64 32 + (Sym.bin .add .W64 (.var 20) (.bin .shl .W64 (.var 30) (.lit 5))).eval env
    rw [ev_add, ev_shl5 (y := k + 1) (by rw [ev_add, show (Sym.var 30).eval env = _ from h30]; exact (BitVec.ofNat_add _ _).symm), ev_add,
      ev_shl5 (a := .var 30) h30, show 32 * (k + 1) = 32 + 32 * k by omega, BitVec.ofNat_add, BitVec.add_assoc,
      BitVec.add_comm (BitVec.ofNat 64 (32 * k))]
  hfeN env := by
    show env.vars 21 - (env.vars 30 + 1#64) = ~~~(env.vars 30) + env.vars 21
    rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_eq_not_add (env.vars 30)]
    bv_omega
  sz8 := by decide
  sz_w := by decide
  ko_w := by decide
  subst_ok := by decide
  cnt_ne := by decide
  hal := by decide

end

end ProverAsm.Bus.X64.Sort.QsUE
