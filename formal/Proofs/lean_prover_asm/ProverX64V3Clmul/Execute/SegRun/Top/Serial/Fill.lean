module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Kit
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.Arith
public import ProverAsm.Runtime.LibcWitness.Pool

/-!
# `segments::run`'s serial part (x86-64): a block filled word by word

`Fill b v n d`: the first `n` words of the block at `b` are the `v`'s. `Fill.leaf`: a leaf that stores `m` words more;
`Since.word`: a word of a block that the call had at the start, read now.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Hints (GPowHdr)

/-- **The first `n` words at `b`** are the `v`'s. -/
@[expose] public def Fill (b : BitVec 64) (v : Nat → Nat) (n : Nat) (d : DataMem) : Prop :=
  ∀ i < n, WordAt d (b + BitVec.ofNat 64 (8 * i)) 8 (v i)

public section

variable {b : BitVec 64} {v : Nat → Nat} {n m N : Nat} {d : DataMem}

theorem Fill.zero : Fill b v 0 d := fun _ h ↦ absurd h (Nat.not_lt_zero _)

/-- A block that keeps its bytes keeps its words. -/
theorem Fill.keep {d' : DataMem} (h : Fill b v n d) (hk : ∀ q, InRange b (8 * n) q → d'.get? q = d.get? q) :
    Fill b v n d' := fun i hi ↦ (h i hi).of_agree fun x hx ↦ hk _ (by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ProverX64V3Clmul.Hints.inRange_off0 (by omega))

/-- An address in a block. -/
theorem off_toNat (h : NoWrap b N) {x : Nat} (hx : x < N) : (b + BitVec.ofNat 64 x).toNat = b.toNat + x :=
  toNat_add_ofNat _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _) h)

/-- **A leaf that stores `m` words**, the region `r` at the block's word `n`. -/
theorem Fill.leaf [Kraken.Labels] {E : Env} {T : SState} {md : MachineData} (hm : Match E T md) (hF : Fill b v n d)
    (hnw : NoWrap b (8 * N)) (hn : n + m ≤ N) {r s : Nat}
    (hr : E.regions[r]? = some (b + BitVec.ofNat 64 (8 * n), s)) (hs : 8 * m ≤ s)
    (hso : SameOutside d md.dmem (InLim E [(r, 0, 8 * m)]))
    (hw : ∀ j < m, ∃ u : Sym, (∀ x < 8, findWrite r (8 * j + x) T.mem = some (u, x)) ∧ (u.eval E).toNat = v (n + j)) :
    Fill b v (n + m) md.dmem := by
  intro i hi
  rcases Nat.lt_or_ge i n with h | h
  · refine (hF i h).of_agree fun x hx ↦ hso _ fun ⟨q, hq, b', s', hb, h1, h2⟩ ↦ ?_
    obtain rfl := List.mem_singleton.mp hq
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hr.symm.trans hb))
    dsimp only at h1 h2
    have hm0 : 0 < m := by omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, off_toNat hnw (by omega), off_toNat hnw (by omega)] at h1
    omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have hj : j < m := by omega
    obtain ⟨u, hu, e⟩ := hw j hj
    rw [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]
    refine LibcWitness.wordAt_of_write hm hr (o := 8 * j) (n := 8) (by omega) hu ?_
    rw [e, Nat.mod_eq_of_lt]
    exact e ▸ (u.eval E).isLt

/-- The bytes that such a leaf writes are the block's. -/
theorem Fill.lim [Kraken.Labels] {E : Env} (hnw : NoWrap b (8 * N)) (hn : n + m ≤ N) {r s : Nat}
    (hr : E.regions[r]? = some (b + BitVec.ofNat 64 (8 * n), s)) {p : BitVec 64} (hp : InLim E [(r, 0, 8 * m)] p) :
    InRange b (8 * N) p := by
  obtain ⟨q, hq, b', s', hb, h1, h2⟩ := hp
  obtain rfl := List.mem_singleton.mp hq
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hr.symm.trans hb))
  dsimp only at h1 h2
  have h0 : n < N := by
    by_contra h
    omega
  rw [off_toNat hnw (by omega)] at h1 h2
  exact (ProverX64V3Clmul.Runtime.inRange_iff hnw).2 (by omega)

variable [Host] {c : Ctx} {tb : Option GPowHdr} {lv xb : List Region} {σ0 σ : RtState} {d0 : DataMem}

/-- **A word of a block that the call had**, now. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Since.word (S : Since c tb lv σ0 d0 xb σ d) (h0 : Sofar c σ0 lv tb d0) {a : BitVec 64} {k w : Nat}
    (hw : WordAt d0 a k w) (hin : ∀ i < k, InRegions lv (a + BitVec.ofNat 64 i)) : WordAt d a k w :=
  hw.of_agree fun i hi ↦ S.eq (lv_safe h0 (hin i hi))

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
