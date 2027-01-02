module

public import ProverX64V3Clmul.KeccakGkr.Layer.Pass.Quad
import ProverAsm.Heavy

/-!
# `Round::pass`'s claim closures: a task's rows copied to the table (x86-64)

`Stream::copy`, inlined: a `memcpy` up to the first multiple of `64` in the table, non-temporal stores of `64` bytes each, a `memcpy` of the rest. `CopyM`: the memory in the copy;
`CopyM.step`: one more part of it; `CopyM.rows`: all of it is the task's rows in the table.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Pass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.SlotSlices (add_off)

@[expose] public section

/-- Where the rows of the task `t` are in the table. -/
def tOut (x : Cx) (t : Nat) : BitVec 64 := x.L.dst + BitVec.ofNat 64 (38400 * x.M.at_ t 0)

/-- The bytes before the first multiple of `64` at or after the address `d`. -/
def headN (d : Nat) : Nat := (d + 56) / 64 * 64 - d

/-- **The memory in the copy of the task `t`**, with the locals' words `l`: the task's first `c` bytes in the table. -/
structure CopyM [Kraken.Labels] (x : Cx) (l : List (Nat × BitVec 64)) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t c : Nat) (d : DataMem) : Prop where
  body : Body x a l v t d
  buf : BufRows x a t (x.M.n t) d
  cp : ∀ i < c, d.get? (tOut x t + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

end

public section

section
variable [Kraken.Labels] {x : Cx} {WInv : DataMem → Prop} {l : List (Nat × BitVec 64)} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ} {t c : Nat}

omit [Kraken.Labels] in
/-- A number below `2 ^ 64` rounded down to a multiple of `2 ^ k`. -/
theorem nat_and_low {n k j : Nat} (hk : k + j = 64) (hn : n < 2 ^ 64) : n &&& 2 ^ k * (2 ^ j - 1) = n - n % 2 ^ k := by
  rw [show n - n % 2 ^ k = 2 ^ k * (n / 2 ^ k) by have := Nat.div_add_mod n (2 ^ k); omega]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h6 : k ≤ i
  · rw [Nat.sub_add_cancel h6]
    by_cases hj : i - k < j
    · simp [h6, hj]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp
  · simp [h6]

omit [Kraken.Labels] in
theorem and64 (x : BitVec 64) : (x &&& BitVec.ofNat 64 18446744073709551552).toNat = x.toNat - x.toNat % 64 := by
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 18446744073709551552).toNat = 2 ^ 6 * (2 ^ 58 - 1) from rfl]
  exact nat_and_low rfl x.isLt

omit [Kraken.Labels] in
theorem and32 (x : BitVec 64) : (x &&& BitVec.ofNat 64 18446744073709551584).toNat = x.toNat - x.toNat % 32 := by
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 18446744073709551584).toNat = 2 ^ 5 * (2 ^ 59 - 1) from rfl]
  exact nat_and_low rfl x.isLt

theorem tn_and64 {E : Env} {y : Sym} : ((Sym.bin .and .W64 y (.lit 18446744073709551552)).eval E).toNat = (y.eval E).toNat - (y.eval E).toNat % 64 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]; exact and64 _

theorem tn_and56 {E : Env} {y : Sym} (h : (y.eval E).toNat % 8 = 0) : ((Sym.bin .and .W32 y (.lit 56)).eval E).toNat = (y.eval E).toNat % 64 := by
  simp only [Sym.eval, BinOp.apply]
  generalize y.eval E = z at h
  have hz := z.isLt
  have small : ∀ r < 64, r % 8 = 0 → r &&& 56 = r := by decide
  show ((z.setWidth 32 &&& (BitVec.ofNat 64 56).setWidth 32).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, show ((BitVec.ofNat 64 56).setWidth 32).toNat = (2 ^ 6 - 1) &&& 56 from rfl, ← Nat.and_assoc,
    Nat.and_two_pow_sub_one_eq_mod, show z.toNat % 2 ^ 32 % 2 ^ 6 = z.toNat % 64 by omega, small _ (Nat.mod_lt _ (by decide)) (by omega)]
  omega

/-- **The numbers of the copy.** -/
theorem copy_nums (hx : x.Ok WInv) (ht : t < x.c.stop) : (tOut x t).toNat = x.L.dst.toNat + 38400 * x.M.at_ t 0 ∧ (tOut x t).toNat + 38400 * x.M.n t ≤ 2 ^ 64 ∧
    (tOut x t).toNat % 8 = 0 ∧ 0 < x.M.n t ∧ x.M.n t ≤ 4 ∧ headN (tOut x t).toNat ≤ 56 ∧ headN (tOut x t).toNat % 8 = 0 ∧ ((tOut x t).toNat + headN (tOut x t).toNat) % 64 = 0 := by
  obtain ⟨-, -, -, n0, ng, -⟩ := hx.task ht
  have g := hx.inp.group.2
  have h1 : x.L.dst.toNat + 38400 * (x.M.live * x.M.segments) ≤ 2 ^ 64 := hx.inp.dstNw
  have h2 : 38400 * (x.M.at_ t 0 + x.M.n t) ≤ 38400 * (x.M.live * x.M.segments) := Nat.mul_le_mul_left _ (x.M.at_le hx.inp.group.1 hx.inp.tasks (hx.task_lt ht))
  have al := hx.inp.dstAl
  have e : (tOut x t).toNat = x.L.dst.toNat + 38400 * x.M.at_ t 0 := Sym.toNat_add_ofNat _ _ (by omega)
  have a8 : (tOut x t).toNat % 8 = 0 := by rw [e]; omega
  generalize tOut x t = D at e a8
  unfold headN
  omega

/-- The task's rows in the table, as a region. -/
theorem tabR (hx : x.Ok WInv) (ht0 : x.c.start ≤ t) (ht : t < x.c.stop) {p : Option (BitVec 64)} : Rg x p (.tab, tOut x t, 38400 * x.M.n t) := by
  obtain ⟨-, h1, -, h2, h3, -⟩ := copy_nums hx ht
  exact ⟨by show 0 < 38400 * x.M.n t; omega, h1, fun i hi ↦ ⟨t, ht0, ht, LibcWitness.inRange_ofNat hi (by show 38400 * x.M.n t ≤ _; omega)⟩⟩

theorem bufR' (hx : x.Ok WInv) (hb : Buf x bs a) (ht : t < x.c.stop) : Rg x (some a) (.buf, a, 38400 * x.M.n t) := by
  obtain ⟨-, -, -, h2, -⟩ := copy_nums hx ht
  have h := (hb.bufR hx).sub (o := 0) (m := 38400 * x.M.n t) (by omega) (by
    have : 38400 * x.M.n t ≤ 38400 * x.M.group := Nat.mul_le_mul_left _ (hx.task ht).2.2.2.2.1
    show _ ≤ 38400 * x.M.group
    omega)
  rwa [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at h

/-- Word `w` of row `j` of a task is among the task's bytes. -/
theorem row_task (hx : x.Ok WInv) {u j w i : Nat} (h2 : u < x.c.stop) (hj : j < x.M.n u) (hw : w < 4800) (hi : i < 8) :
    tOut x u + BitVec.ofNat 64 (38400 * j + 8 * w + i) = x.L.dst + BitVec.ofNat 64 (rowBytes * x.M.at_ u j + 8 * w) + BitVec.ofNat 64 i ∧
      (x.L.dst + BitVec.ofNat 64 (rowBytes * x.M.at_ u j + 8 * w) + BitVec.ofNat 64 i).toNat < (tOut x u).toNat + 38400 * x.M.n u := by
  obtain ⟨e, h1, -⟩ := copy_nums hx h2
  have e1 : x.M.at_ u j = x.M.at_ u 0 + j := rfl
  have e2 : tOut x u + BitVec.ofNat 64 (38400 * j + 8 * w + i) = x.L.dst + BitVec.ofNat 64 (rowBytes * x.M.at_ u j + 8 * w) + BitVec.ofNat 64 i := by
    unfold tOut
    rw [add_off, add_off, e1]
    refine congrArg (x.L.dst + BitVec.ofNat 64 ·) ?_
    show _ = 38400 * (x.M.at_ u 0 + j) + 8 * w + i
    omega
  have h3 : 38400 * (j + 1) ≤ 38400 * x.M.n u := Nat.mul_le_mul_left _ hj
  refine ⟨e2, ?_⟩
  rw [← e2, Sym.toNat_add_ofNat _ _ (by omega)]
  omega

/-- **One more part copied**: `e` bytes, from the buffer to the table. -/
theorem CopyM.step (hx : x.Ok WInv) (ht0 : x.c.start ≤ t) (ht : t < x.c.stop) {d d' : DataMem} (h : CopyM x l a v t c d)
    (hm : Mem x (some a) (l) d') (ho : ∀ κ, κ ≠ .tab → ∀ q, x.In (some a) κ q → d'.get? q = d.get? q) {e : Nat}
    (hr : ∀ q, x.In (some a) .tab q → ¬ InRange (tOut x t + BitVec.ofNat 64 c) e q → d'.get? q = d.get? q)
    (hn : ∀ i < e, d'.get? (tOut x t + BitVec.ofNat 64 c + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 c + BitVec.ofNat 64 i)) (hce : c + e ≤ 38400 * x.M.n t) :
    CopyM x l a v t (c + e) d' := by
  obtain ⟨t1, t2, -, t4, t5, -⟩ := copy_nums hx ht
  have ng := (hx.task ht).2.2.2.2.1
  have hbuf : ∀ i < 38400 * x.M.n t, x.In (some a) .buf (a + BitVec.ofNat 64 i) := fun i hi ↦ ⟨a, rfl, LibcWitness.inRange_ofNat (by
    have : 38400 * x.M.n t ≤ 38400 * x.M.group := Nat.mul_le_mul_left _ ng
    show _ < 38400 * x.M.group
    omega) (by have := (bufBytes_pos hx).2; omega)⟩
  have hc : (tOut x t + BitVec.ofNat 64 c).toNat = (tOut x t).toNat + c ∨ e = 0 := by
    by_cases h0 : e = 0
    · exact .inr h0
    · exact .inl (Sym.toNat_add_ofNat _ _ (by omega))
  refine ⟨⟨hm, h.body.slot.agree hx (ho .slot (by decide)), fun u h1 h2 j hj w hw ↦ (h.body.tab u h1 h2 j hj w hw).of_agree fun i hi ↦ ?_⟩,
    h.buf.agree hx ng (ho .buf (by decide)), fun i hi ↦ ?_⟩
  · refine hr _ (row_in hx h1 (Nat.lt_trans h2 ht) hj hw hi) fun hq ↦ ?_
    have hlt := (row_task hx (Nat.lt_trans h2 ht) hj hw hi).2
    have hap : 38400 * (x.M.at_ u 0 + x.M.n u) ≤ 38400 * x.M.at_ t 0 := Nat.mul_le_mul_left _ (x.M.at_apart hx.inp.group.1 hx.inp.tasks h2 (hx.task_lt ht))
    have eu := (copy_nums hx (Nat.lt_trans h2 ht)).1
    rcases hc with hc | rfl
    · rw [Sym.inRange_iff (by rw [hc]; omega), hc] at hq
      omega
    · exact absurd hq (Nat.not_lt_zero _)
  · by_cases hic : i < c
    · rw [hr _ ((tabR hx ht0 ht (p := some a)).2.2 i (by show i < 38400 * x.M.n t; omega)) fun hq ↦ ?_, ho .buf (by decide) _ (hbuf i (by omega))]
      · exact h.cp i hic
      · have hq : InRange (tOut x t + BitVec.ofNat 64 c) e (tOut x t + BitVec.ofNat 64 i) := hq
        rcases hc with hc | rfl
        · rw [Sym.inRange_iff (by rw [hc]; omega), hc, Sym.toNat_add_ofNat _ _ (by omega)] at hq
          omega
        · exact absurd hq (Nat.not_lt_zero _)
    · have := hn (i - c) (by omega)
      rw [add_off, add_off, show c + (i - c) = i by omega] at this
      rw [this, ho .buf (by decide) _ (hbuf i (by omega))]

/-- **All of the task's rows in the table.** -/
theorem CopyM.rows (hx : x.Ok WInv) (ht0 : x.c.start ≤ t) (ht : t < x.c.stop) {d : DataMem} (h : CopyM x l a v t (38400 * x.M.n t) d) : RowsUpTo x (t + 1) d :=
  fun u h1 h2 j hj w hw ↦ by
    by_cases hu : u < t
    · exact h.body.tab u h1 hu j hj w hw
    obtain rfl : u = t := by omega
    have h3 : 38400 * (j + 1) ≤ 38400 * x.M.n u := Nat.mul_le_mul_left _ hj
    have hw : w < 4800 := hw
    have hv := h.buf j hj w hw
    refine wordAt_of_digits (by rw [← hv.2]; exact wordOf_lt_pow _ _ 8) fun i hi ↦ ?_
    rw [← (row_task hx ht hj hw hi).1, h.cp _ (by omega), ← add_off]
    exact hv.get? hi

end

variable [Host] {x : Cx} {WInv : DataMem → Prop} {bs : List (BitVec 64 × Nat)}

/-- **`memcpy` of `n` bytes at the offset `o`** from the buffer to the table; `n` may be zero, at the end of both. -/
theorem memcpy_at (hx : x.Ok WInv) {p : Option (BitVec 64)} (hb : BufO x bs p) {st : MachineState} (hpc : st.pc = Kraken.label! "memcpy") (hrsp : rspOf st.data = x.B)
    (hdf : st.data.df = false) {l : List (Nat × BitVec 64)} (h : Mem x p l st.data.dmem) (hl : ∀ w ∈ l, w.1 + 8 ≤ x.F) {A S : BitVec 64} {n o N : Nat} (hR : Rg x p (.tab, A, N))
    (hS : Rg x p (.buf, S, N)) (ho : o + n = N) (hrdi : reg st.data .rdi = A + BitVec.ofNat 64 o) (hrsi : reg st.data .rsi = S + BitVec.ofNat 64 o)
    (hrdx : (reg st.data .rdx).toNat = n) :
    Eventually (x.tr bs) (fun s' ↦ Returned x p l .tab (InRange (A + BitVec.ofNat 64 o) n) st s' ∧
      ∀ i < n, s'.data.dmem.get? (A + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = st.data.dmem.get? (S + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) st := by
  by_cases h0 : n = 0
  swap
  · exact memcpy_go hx hb hpc hrsp hdf h hl (.inr (.inr rfl)) (by decide) (hR.sub (by omega) (by omega)) (hS.sub (m := n) (by omega) (by omega)) (Nat.le_refl _) (Nat.le_refl _) hrdi hrsi hrdx
  subst h0
  obtain rfl : o = N := ho
  obtain ⟨s1, s2, s3⟩ := hx.stacks (bs := bs) h hrsp
  have en : ∀ {κ : Kd} {y : BitVec 64}, κ ≠ .loc → Rg x p (κ, y, o) → (y + BitVec.ofNat 64 o).toNat ≤ x.B.toNat ∨ x.B.toNat + 8 ≤ (y + BitVec.ofNat 64 o).toNat := fun {κ y} hκ hy ↦ by
    have a1 : y.toNat + o ≤ 2 ^ 64 := hy.2.1
    have a2 : y.toNat + o ≤ x.B.toNat ∨ x.B.toNat + 8 ≤ y.toNat := hx.ret_apart hb hy hκ
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have e1 := en (by decide) hR
  have e2 := en (by decide) hS
  have hpre : MemcpyPre st.data := by
    refine ⟨s2, ?_⟩
    rw [hrdi, hrsi, hrdx, hrsp]
    exact ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun i hi ↦ absurd hi (Nat.not_lt_zero _), by unfold NoWrap; omega, by unfold NoWrap; omega, by unfold Apart; omega,
      by unfold Apart; omega⟩
  have R := X64.memcpyR_claim (Rd := x.rd bs) (Wr := x.wr bs) hx.budget st.data ⟨hpre, s1, hx.rule hrsp hdf, fun q hq ↦ by
      rw [hrdx] at hq
      exact hq.elim (fun hq ↦ absurd hq (Nat.not_lt_zero _)) fun hq ↦ (s3 q hq).1, fun q hq ↦ by
      rw [hrdx] at hq
      exact hq.elim (fun hq ↦ absurd hq (Nat.not_lt_zero _)) fun hq ↦ (s3 q hq).2⟩
  rw [← hpc] at R
  refine Eventually.monoR R fun s' ⟨r1, r2, ⟨⟨d, ⟨_, hby, hs, hsv⟩, hd⟩, hk⟩, r3⟩ ↦ ?_
  rw [hrdx] at hs
  have so : SameOutside st.data.dmem s'.data.dmem fun q ↦ False ∨ scratch st.data x.S' q := fun q hq ↦
    (hd q fun h ↦ hq (.inr h)).trans (hs q fun h ↦ absurd h (Nat.not_lt_zero _))
  obtain ⟨m1, m2⟩ := h.call hx hb hrsp (n := x.S') (by omega) hk (κ := .tab) (.inr (.inr rfl)) (fun q hq ↦ hq.elim) so hl
  exact ⟨⟨r1, by rw [r2, hrsp], hsv.1, r3, m1, m2, fun q hq _ ↦ so q fun h ↦ h.elim id (hx.kd_low hb hrsp (by omega) hq)⟩, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩

end

end ProverX64V3Clmul.KeccakGkr.Layer.Pass
