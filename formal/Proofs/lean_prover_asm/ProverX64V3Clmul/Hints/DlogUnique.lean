module

public import Elf.MemMono
public import Elf.X64.Sym.Cfg.Frame
public import ProverX64V3Clmul.Hints.Contract
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.KeccakGkr.Frame

/-!
# `bounded_dlog`'s table: its state is its bytes'

`dlog_unique`: two states of `TABLE` (`DlogTableAt`) in memories that agree on `TABLE`'s bytes are
one: the `Once` word (`3` or `0`) splits `none` from `some`, and every field of `GPowHdr` is a
capacity or a pointer word in `TABLE`'s bytes (the strides' `Vec`, the two indices' `Vec`s). The
segment worker and `walk::<Segment>`'s exits use it to carry `TABLE`'s state across a call.
-/

namespace ProverX64V3Clmul.Hints
open NativeRustcX64 ProverAsm.Runtime
public section
variable [Kraken.Labels]
/-- **`TABLE`'s bytes fix its state**: two states of `bounded_dlog`'s table in memories that agree
on `TABLE`'s bytes are one. -/
theorem dlog_unique {σ1 σ2 : RtState} {d1 d2 : DataMem} {tb1 tb2 : Option GPowHdr}
    (h1 : DlogTableAt σ1 d1 tb1) (h2 : DlogTableAt σ2 d2 tb2)
    (hag : ∀ p, InRange (addrOf tableLabel) tableBytes p → d2.get? p = d1.get? p) :
    tb1 = tb2 := by
  set a := addrOf tableLabel with ha
  have W : ∀ {o v v' : Nat} {n : Nat}, o + n ≤ tableBytes →
      WordAt d1 (a + BitVec.ofNat 64 o) n v → WordAt d2 (a + BitVec.ofNat 64 o) n v' → v = v' :=
    fun ho w1 w2 ↦ (WordAt.of_agreeIn w1 ho hag).2.symm.trans w2.2
  have e : ∀ x y : Nat, a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) :=
    fun x y ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have e0 : a = a + BitVec.ofNat 64 0 := (BitVec.add_zero a).symm
  obtain ⟨-, -, -, -, hw1⟩ := h1
  obtain ⟨-, -, -, -, hw2⟩ := h2
  have bv : ∀ {x y : BitVec 64}, x.toNat = y.toNat → x = y := BitVec.eq_of_toNat_eq
  cases tb1 with
  | none =>
    cases tb2 with
    | none => rfl
    | some h => exact absurd (W (o := 656) (n := 4) (by decide) hw1 hw2.1) (by decide)
  | some x =>
    cases tb2 with
    | none => exact absurd (W (o := 656) (n := 4) (by decide) hw1.1 hw2) (by decide)
    | some y =>
      obtain ⟨xc, xs, ⟨xis, xit⟩, ⟨xcs, xct⟩⟩ := x
      obtain ⟨yc, ys, ⟨yis, yit⟩, ⟨ycs, yct⟩⟩ := y
      obtain ⟨-, ⟨hv1, -, -, hi1, hc1, -⟩, -⟩ := hw1
      obtain ⟨-, ⟨hv2, -, -, hi2, hc2, -⟩, -⟩ := hw2
      have v1 : WordAt d1 (a + BitVec.ofNat 64 0) 8 xc.toNat := by rw [← e0]; exact hv1.1
      have v2 : WordAt d2 (a + BitVec.ofNat 64 0) 8 yc.toNat := by rw [← e0]; exact hv2.1
      have p1 : WordAt d1 (a + BitVec.ofNat 64 8) 8 xs.toNat := hv1.2.1
      have p2 : WordAt d2 (a + BitVec.ofNat 64 8) 8 ys.toNat := hv2.2.1
      have s1 : WordAt d1 (a + BitVec.ofNat 64 24 + BitVec.ofNat 64 8) 8 xis.toNat := hi1.1.2.1
      have s2 : WordAt d2 (a + BitVec.ofNat 64 24 + BitVec.ofNat 64 8) 8 yis.toNat := hi2.1.2.1
      have t1 : WordAt d1 (a + BitVec.ofNat 64 24 + BitVec.ofNat 64 24 + BitVec.ofNat 64 8) 8
        xit.toNat := hi1.2.1.2.1
      have t2 : WordAt d2 (a + BitVec.ofNat 64 24 + BitVec.ofNat 64 24 + BitVec.ofNat 64 8) 8
        yit.toNat := hi2.2.1.2.1
      have u1 : WordAt d1 (a + BitVec.ofNat 64 80 + BitVec.ofNat 64 8) 8 xcs.toNat := hc1.1.2.1
      have u2 : WordAt d2 (a + BitVec.ofNat 64 80 + BitVec.ofNat 64 8) 8 ycs.toNat := hc2.1.2.1
      have w1 : WordAt d1 (a + BitVec.ofNat 64 80 + BitVec.ofNat 64 24 + BitVec.ofNat 64 8) 8
        xct.toNat := hc1.2.1.2.1
      have w2 : WordAt d2 (a + BitVec.ofNat 64 80 + BitVec.ofNat 64 24 + BitVec.ofNat 64 8) 8
        yct.toNat := hc2.2.1.2.1
      rw [e, e] at t1 t2 w1 w2
      rw [e] at s1 s2 u1 u2
      have hcap : xc = yc := bv (W (o := 0) (n := 8) (by decide) v1 v2)
      have hstr : xs = ys := bv (W (o := 8) (n := 8) (by decide) p1 p2)
      have hxis : xis = yis := bv (W (n := 8) (by decide) s1 s2)
      have hxit : xit = yit := bv (W (n := 8) (by decide) t1 t2)
      have hxcs : xcs = ycs := bv (W (n := 8) (by decide) u1 u2)
      have hxct : xct = yct := bv (W (n := 8) (by decide) w1 w2)
      subst hcap hstr hxis hxit hxcs hxct
      rfl
end
end ProverX64V3Clmul.Hints
