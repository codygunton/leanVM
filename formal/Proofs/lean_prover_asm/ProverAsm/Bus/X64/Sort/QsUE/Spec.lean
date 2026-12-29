module

public import ProverAsm.Bus.X64.Sort.QsUE.Code
public import ProverAsm.Bus.X64.Sort.QsL.Loop
public import ProverAsm.Bus.X64.Sort.UsizeE
public import ProverAsm.Bus.X64.Sort.HeapK.UE
public import ProverAsm.Bus.X64.Sort.Median3K.UE
public import ProverAsm.Bus.X64.Sort.SmallE.Spec
public import ProverAsm.Heavy

/-!
# `quicksort<(usize, F192)>`'s contract

Its element (`EUE`: `UsizeEAt`, 32 bytes, the key the `usize` at `0`), its shape's facts (`sUE_ok`: the code's
addresses of the median's candidates, of the element at the left count and at the count), and `quicksort_spec`: with
the placed `small_sort_general`, `heapsort` and `median3_rec`, it meets `QuicksortSpec` for limits at most `L` with
`1664 + 96 (L + 1)` bytes of stack.
-/

namespace ProverAsm.Bus.X64.Sort.QsUE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort

set_option Elab.async false

@[expose] public section

/-- The element, by its `usize`. -/
def EUE : QsL.Elem TE sUE.sz sUE.ko where
  At := UsizeEAt
  key := fun x => x.1
  moves := usizeEAt_moves
  mapped := usizeEAt_mapped
  hkey := fun d a x h => ueKey.keyAt d a x h
  hko := by decide

/-! ## The code's arithmetic -/

/-- A shift of a small number by a literal. -/
theorem shl_ofNat {y k t : Nat} (hk : k < 64) (ht : 2 ^ k = t) (hy : t * y < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 y) (BitVec.ofNat 64 k) = BitVec.ofNat 64 (t * y) := by
  subst ht
  apply BitVec.eq_of_toNat_eq
  have hy' : y < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left y (Nat.two_pow_pos k)) hy
  have e8 : (BitVec.setWidth 8 (BitVec.ofNat 64 k)).toNat = k := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  simp only [BinOp.apply, low, ext, shiftCount, shiftMask, Width.bits, BitVec.setWidth_eq]
  rw [e8, show k &&& 63 = k from (Nat.and_two_pow_sub_one_eq_mod k 6).trans (Nat.mod_eq_of_lt hk),
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy',
    Nat.mul_comm]

section
variable [Kraken.Labels] {E : Env}

theorem ev_x32 {a : Sym} {y : Nat} (ha : a.eval E = BitVec.ofNat 64 y) (hy : 32 * y < 2 ^ 64) :
    (x32 a).eval E = BitVec.ofNat 64 (32 * y) := by
  show BinOp.apply .shl .W64 (a.eval E) (BitVec.ofNat 64 5) = _
  rw [ha]
  exact shl_ofNat (by decide) rfl hy

/-- The second candidate's address, `v[4 (n / 8)]`. -/
theorem ev_vB {v n : Sym} {w : BitVec 64} {N : Nat} (hv : v.eval E = w) (hn : n.eval E = BitVec.ofNat 64 N)
    (hN : N < 2 ^ 60) : (vBOf v n).eval E = w + BitVec.ofNat 64 (32 * (4 * (N / 8))) := by
  have hq := QsL.ev_q8 hn (by omega)
  rw [vBOf, ev_add, hv]
  show w + BinOp.apply .shl .W64 ((QsL.q8Of n).eval E) (BitVec.ofNat 64 7) = _
  rw [hq, shl_ofNat (t := 128) (by decide) rfl (by omega)]
  congr 2
  omega

/-- The third candidate's address, `v[7 (n / 8)]`. -/
theorem ev_vC {v n : Sym} {w : BitVec 64} {N : Nat} (hv : v.eval E = w) (hn : n.eval E = BitVec.ofNat 64 N)
    (hN : N < 2 ^ 60) : (vCOf v n).eval E = w + BitVec.ofNat 64 (32 * (7 * (N / 8))) := by
  have hq := QsL.ev_q8 hn (by omega)
  rw [vCOf, ev_add, hv]
  show w + BinOp.apply .mul .W64 ((QsL.q8Of n).eval E) (BitVec.ofNat 64 224) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [hq, ← BitVec.ofNat_mul]
  congr 2
  omega

end

/-- **The shape's facts.** -/
theorem sUE_ok : QsL.ShapeOk sUE where
  hbd _ _ _ _ _ _ hq := by cases hq
  hvB env v n w N hv hn hN := ev_vB hv hn hN
  hvC env v n w N hv hn hN := ev_vC hv hn hN
  hleft env k h30 hk := by
    show (Sym.bin .add .W64 vb (x32 (.var 30))).eval env = _
    rw [ev_add, ev_x32 (a := .var 30) h30 (by omega),
      show vb.eval env = env.vars 20 + BitVec.ofNat 64 32 from ev_add _ _, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    show 32 + 32 * k = 32 * (k + 1)
    omega
  hcnt env k h30 hk := by
    show (Sym.bin .add .W64 (.var 20) (x32 (.var 30))).eval env = _
    rw [ev_add, ev_x32 (a := .var 30) h30 (by omega)]
    rfl
  hcntOf := QsL.ev_carryCnt
  hnSz env N h21 hN := ev_x32 (a := .var 21) h21 (by omega)
  sz8 := by decide
  sz_w := by decide
  ko_w := by decide
  subst_ok := by decide
  cnt_ne := by decide
  hal := by decide

/-- **`quicksort<(usize, F192)>`'s contract**, its callees placed, for limits at most `L` with `1664 + 96 (L + 1)`
bytes of stack. -/
theorem quicksort_spec [Host] {rt : Runtime} {k kS kH kM : Nat}
    (hp : Placed ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure05.code k)
    (hpS : Placed ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure03.code kS)
    (hpH : Placed ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure04.code kH)
    (hpM : Placed ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure02.code kM)
    (L S : Nat) (hS : 1664 + 96 * (L + 1) ≤ S) :
    QuicksortSpec quicksortUsizeELabel rt S UsizeEAt 32 (fun x y ↦ x.1 ≤ y.1) L :=
  QsL.spec (E := EUE) CUE sUE_ok hp (hp.label (j := 0) rfl)
    (fun _ h => SmallE.small_sort_spec hpS h)
    (fun _ _ h => HeapK.UE.heapsort_spec hpH (by omega))
    (fun _ h => Median3K.UE.median3_spec hpM (by omega)) L S hS

#guard_axioms quicksort_spec

end

end ProverAsm.Bus.X64.Sort.QsUE
