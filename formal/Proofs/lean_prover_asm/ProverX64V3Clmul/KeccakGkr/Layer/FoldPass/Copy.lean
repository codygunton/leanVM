module

public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.Weight
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure12
public meta import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.ClaimWalks
import ProverAsm.Heavy

/-!
# `Round::fold`'s pass closure: a task's rows copied to the table (x86-64)

`Stream::copy`, inlined: a `memcpy` up to the first multiple of `64` in the table, non-temporal stores of `64` bytes each, a `memcpy` of the rest. `copy_go`: from 978 to the end of the
task (57), the task's rows in the table.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.FoldPass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure12
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off ldW ld ptr0 at0)
open ProverX64V3Clmul.KeccakGkr.Value (Win Win.walk Win.byte stored)

@[expose] public section

/-- Where the rows of the task `t` are in the table. -/
def tOut (x : Cx) (t : Nat) : BitVec 64 := x.L.dst + BitVec.ofNat 64 (38400 * x.M.at_ t 0)

/-- The bytes before the first multiple of `64` at or after the address `d`. -/
def headN (d : Nat) : Nat := (d + 56) / 64 * 64 - d

/-- **The memory in the copy of the task `t`**, its first `c` bytes in the table. -/
structure CopyM [Kraken.Labels] (x : Cx) (W : FoldModel) (T : FoldEnv) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t c : Nat) (d : DataMem) : Prop where
  body : Body x a (lTask x W T a t) v t d
  buf : BufRows x a t (x.M.n t) d
  cp : ∀ i < c, d.get? (tOut x t + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

/-- **In the copy**: the registers that it keeps. -/
structure CopySt [Kraken.Labels] (x : Cx) (W : FoldModel) (T : FoldEnv) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t c t' : Nat) (m : MachineData) : Prop where
  rsp : rspOf m = x.B + 8#64
  df : m.df = false
  mem : CopyM x W T a v t c m.dmem
  r13 : reg m .r13 = BitVec.ofNat 64 x.c.stop
  r14 : reg m .r14 = BitVec.ofNat 64 (4800 * x.M.group)
  r15 : reg m .r15 = BitVec.ofNat 64 t'

/-- Between the two `memcpy`s: the first part's length in RBX, the address in RBP, the rest's length in R12. -/
structure MidSt [Kraken.Labels] (x : Cx) (W : FoldModel) (T : FoldEnv) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t c : Nat) (m : MachineData) : Prop extends CopySt x W T a v t c t m where
  rbx : reg m .rbx = BitVec.ofNat 64 (headN (tOut x t).toNat)
  rbp : reg m .rbp = tOut x t
  r12 : reg m .r12 = BitVec.ofNat 64 (38400 * x.M.n t - headN (tOut x t).toNat)

/-- At the loop's head, `i` bytes after the first part copied, of `l`. -/
structure LoopSt [Kraken.Labels] (x : Cx) (W : FoldModel) (T : FoldEnv) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t i l : Nat) (m : MachineData) : Prop extends
    MidSt x W T a v t (headN (tOut x t).toNat + i) m where
  rax : reg m .rax = BitVec.ofNat 64 l
  rcx : reg m .rcx = tOut x t + BitVec.ofNat 64 (headN (tOut x t).toNat)
  rdx : reg m .rdx = a + BitVec.ofNat 64 (headN (tOut x t).toNat)
  rsi : reg m .rsi = BitVec.ofNat 64 i

/-- The start of the copy, with `memcpy`'s GOT slot. -/
def sC : SState := fr [80, 8, 8, 8, 8] [1, 2, 3, 4, 5] [(.rbp, .ptr 1 0)] []
  [(.load 1 72 8, 2, 0), (.load 0 200 8, 3, 0), (.load 0 136 8, 4, 0), (.label "memcpy@GOTPCREL", 5, 0)]

/-- A turn of the loop: region 1 in the table, region 2 in the buffer. -/
def sL : SState := { fr [64, 64] [] [] [] [(ad (.reg .rcx) (.reg .rsi), 1, 0), (ad (.reg .rdx) (.reg .rsi), 2, 0), (ad (.lit 32) (ad (.reg .rcx) (.reg .rsi)), 1, 32)] with
  bounds := [alignFactAt 1 0 32, alignFactAt 1 32 32] }

def sT : SState := fr [8] [1] [] [] [(.label "memcpy@GOTPCREL", 1, 0)]

/-- The task's address in the table, its rows' length, and the first part's length, as the code computes them. -/
def outT : Sym := ad (.load 2 0 8) (.bin .mul .W64 (ad (.bin .mul .W64 (.reg .r12) (.load 3 0 8)) (.bin .mul .W64 (.reg .rbx) (.load 4 0 8))) (.lit 38400))
def lenT : Sym := .bin .mul .W64 (.load 0 32 8) (.lit 38400)
def headT : Sym := .bin .sub .W64 (.bin .and .W64 (ad (.lit 56) outT) (.lit 18446744073709551552)) outT
def firstT : Sym := .ite (.cmp .ult .W64 lenT headT) lenT headT

/-- The bytes that the loop copied, by the end: RAX or RBX. -/
def offT : Sym := .bin .or .W64 (.reg .rax) (.reg .rbx)

end

sym_walk w978 := run code jt cuts 978 sC
sym_walk w999 := run code jt cuts 999 frS
sym_walk w1007 := run code jt cuts 1007 sL
sym_walk w46 := run code jt cuts 46 sT

public section

section
variable [Kraken.Labels] {x : Cx} {P : PassModel} {W : FoldModel} {T : FoldEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ} {t c : Nat}

omit [Kraken.Labels] in
/-- A number below `2 ^ 64` rounded down to a multiple of `64`. -/
theorem nat_and64 {n : Nat} (hn : n < 2 ^ 64) : n &&& 2 ^ 6 * (2 ^ 58 - 1) = n - n % 64 := by
  rw [show n - n % 64 = 2 ^ 6 * (n / 2 ^ 6) by omega]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h6 : 6 ≤ i
  · rw [Nat.sub_add_cancel h6]
    by_cases hk : i - 6 < 58
    · simp [h6, hk]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp
  · simp [h6]

omit [Kraken.Labels] in
theorem and64 (x : BitVec 64) : (x &&& BitVec.ofNat 64 18446744073709551552).toNat = x.toNat - x.toNat % 64 := by
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 18446744073709551552).toNat = 2 ^ 6 * (2 ^ 58 - 1) from rfl]
  exact nat_and64 x.isLt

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

theorem tn_off {E : Env} {l n : Nat} (h1 : ((Sym.reg .rax).eval E).toNat = l) (h2 : ((Sym.reg .rbx).eval E).toNat = n) (h3 : l % 64 = 0) (h4 : n < 64) : (offT.eval E).toNat = n + l := by
  unfold offT
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at h1 h2 ⊢
  rw [BitVec.toNat_or, h1, h2]
  have := Nat.two_pow_add_eq_or_of_lt (i := 6) h4 (l / 64)
  have e : 2 ^ 6 * (l / 64) = l := by omega
  rw [e] at this
  omega

/-- **The numbers of the copy.** -/
theorem copy_nums (hx : x.Ok (FoldInv x.E T W x.R)) (ht : t < x.c.stop) : (tOut x t).toNat = x.L.dst.toNat + 38400 * x.M.at_ t 0 ∧ (tOut x t).toNat + 38400 * x.M.n t ≤ 2 ^ 64 ∧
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
theorem tabR (hx : x.Ok (FoldInv x.E T W x.R)) (ht0 : x.c.start ≤ t) (ht : t < x.c.stop) {p : Option (BitVec 64)} : Rg x p (.tab, tOut x t, 38400 * x.M.n t) := by
  obtain ⟨-, h1, -, h2, h3, -⟩ := copy_nums hx ht
  exact ⟨by show 0 < 38400 * x.M.n t; omega, h1, fun i hi ↦ ⟨t, ht0, ht, LibcWitness.inRange_ofNat hi (by show 38400 * x.M.n t ≤ _; omega)⟩⟩

theorem bufR' (hx : x.Ok (FoldInv x.E T W x.R)) (hb : Buf x bs a) (ht : t < x.c.stop) : Rg x (some a) (.buf, a, 38400 * x.M.n t) := by
  obtain ⟨-, -, -, h2, -⟩ := copy_nums hx ht
  have h := (hb.bufR hx).sub (o := 0) (m := 38400 * x.M.n t) (by omega) (by
    have : 38400 * x.M.n t ≤ 38400 * x.M.group := Nat.mul_le_mul_left _ (hx.task ht).2.2.2.2.1
    show _ ≤ 38400 * x.M.group
    omega)
  rwa [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at h

/-- Word `w` of row `j` of a task is among the task's bytes. -/
theorem row_task (hx : x.Ok (FoldInv x.E T W x.R)) {u j w i : Nat} (h2 : u < x.c.stop) (hj : j < x.M.n u) (hw : w < 4800) (hi : i < 8) :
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
theorem CopyM.step (hx : x.Ok (FoldInv x.E T W x.R)) (ht0 : x.c.start ≤ t) (ht : t < x.c.stop) {d d' : DataMem} (h : CopyM x W T a v t c d)
    (hm : Mem x (some a) (lTask x W T a t) d') (ho : ∀ κ, κ ≠ .tab → ∀ q, x.In (some a) κ q → d'.get? q = d.get? q) {e : Nat}
    (hr : ∀ q, x.In (some a) .tab q → ¬ InRange (tOut x t + BitVec.ofNat 64 c) e q → d'.get? q = d.get? q)
    (hn : ∀ i < e, d'.get? (tOut x t + BitVec.ofNat 64 c + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 c + BitVec.ofNat 64 i)) (hce : c + e ≤ 38400 * x.M.n t) :
    CopyM x W T a v t (c + e) d' := by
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
theorem CopyM.rows (hx : x.Ok (FoldInv x.E T W x.R)) (ht0 : x.c.start ≤ t) (ht : t < x.c.stop) {d : DataMem} (h : CopyM x W T a v t (38400 * x.M.n t) d) : RowsUpTo x (t + 1) d :=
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

variable [Host] {k : Nat} {x : Cx} {P : PassModel} {W : FoldModel} {T : FoldEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ} {t : Nat}

/-- **`memcpy` of `n` bytes at the offset `o`** from the buffer to the table; `n` may be zero, at the end of both. -/
theorem memcpy_at (hx : x.Ok (FoldInv x.E T W x.R)) {p : Option (BitVec 64)} (hb : BufO x bs p) {st : MachineState} (hpc : st.pc = Kraken.label! "memcpy") (hrsp : rspOf st.data = x.B)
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

/-- **The first `memcpy`.** -/
theorem first_go (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht0 : x.c.start ≤ t) (ht : t < x.c.stop) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 978)) (h : QuadSt x P W T a v t st.data) (h12 : reg st.data .r12 = BitVec.ofNat 64 (x.M.seg t))
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (t % x.M.tasks)) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 999) ∧ MidSt x W T a v t (headN (tOut x t).toNat) s.data) st := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := copy_nums hx.toOk ht
  obtain ⟨-, r0, -, -, ng, n1, n2, nl, n3⟩ := hx.toOk.task ht
  have tl := hx.toOk.task_lt ht
  have sl : x.M.seg t ≤ t := Nat.div_le_self _ _
  have tm := Nat.mod_lt t n1
  have g2 := hx.inp.group.2
  have hat : x.M.at_ t 0 = x.M.live * x.M.seg t + x.M.group * (t % x.M.tasks) := rfl
  obtain ⟨R1, e1⟩ := hx.toOk.foldR (some a)
  obtain ⟨R2, e2⟩ := hx.toOk.dstR (some a)
  obtain ⟨R3, e3⟩ := hx.toOk.liveR (some a)
  obtain ⟨R4, e4⟩ := hx.toOk.groupFR (some a)
  have gm : "memcpy" ∈ runtimeSyms := by decide
  have R5 := hx.toOk.gotR (p := some a) gm (by decide)
  obtain ⟨-, -, -, -, -, -, -, -, -, a9, -⟩ := e1 _ _ h.body.mem
  obtain ⟨b0, -⟩ := e2 _ _ h.body.mem
  obtain ⟨c0, -⟩ := e3 _ _ h.body.mem
  obtain ⟨d0, -⟩ := e4 _ _ h.body.mem
  have g0 := at0 (h.body.mem.got hx.toOk gm (by decide))
  let rs : List (BitVec 64 × Nat) := [(x.B, x.F), (x.E.fold, 80), (x.E.dstP, 8), (x.E.liveP, 8), (x.E.groupF, 8), (gotAddr "memcpy", 8)]
  have W1 : Win (x.rd bs) (x.wr bs) st.data.dmem rs [1, 2, 3, 4, 5] :=
    h.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F), (.fix, x.E.fold, 80), (.fix, x.E.dstP, 8), (.fix, x.E.liveP, 8), (.fix, x.E.groupF, 8), (.fix, gotAddr "memcpy", 8)])
      ⟨hx.toOk.locR, R1, R2, R3, R4, R5, trivial⟩ rfl
  let E := wenv st.data rs [1, 2, 3, 4, 5] (Host.addrOf (k + 999)).toBitVec
  have pt : ∀ {r o n : Nat} {b v : BitVec 64}, rs[r]? = some (b, n) → WordAt st.data.dmem (b + BitVec.ofNat 64 o) 8 v.toNat → (Sym.load r o 8).eval E = v := fun {r o n b v} hr h ↦
    ldW (env := E) (r := r) (b := b) (by show ((rs[r]?).map (·.1)).getD 0 = b; rw [hr]; rfl) h
  have lc : ∀ {o : Nat} {y : BitVec 64}, (o, y) ∈ lTask x W T a t → (Sym.load 0 o 8).eval E = y := fun h' ↦ h.body.mem.load h'
  have eL : ((Sym.load 3 0 8).eval E).toNat = x.M.live := loadN (r := 3) rfl c0
  have eG : ((Sym.load 4 0 8).eval E).toNat = x.M.group := loadN (r := 4) rfl d0
  have eS : ((Sym.reg .r12).eval E).toNat = x.M.seg t := (congrArg _ h12).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  have eB : ((Sym.reg .rbx).eval E).toNat = t % x.M.tasks := (congrArg _ hbx).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  have eN : ((Sym.load 0 32 8).eval E).toNat = x.M.n t := h.body.mem.loadN (by simp [lTask]) (by omega)
  have eO : outT.eval E = tOut x t := by
    unfold outT ad
    rw [show ∀ y z : Sym, (Sym.bin .add .W64 y z).eval E = y.eval E + z.eval E from fun _ _ ↦ by simp only [Sym.eval, BinOp.apply, low_W64, ext_W64], pt (r := 2) rfl b0]
    refine congrArg (x.L.dst + ·) (BitVec.eq_of_toNat_eq ?_)
    rw [tn_mul, tn_add, tn_mul, tn_mul, eS, eL, eB, eG, tn_lit, BitVec.toNat_ofNat, hat, Nat.mul_comm (x.M.seg t), Nat.mul_comm (t % _)]
    omega
  have eLen : (lenT.eval E).toNat = 38400 * x.M.n t := by unfold lenT; rw [tn_mul, eN, tn_lit]; omega
  have eH : (headT.eval E).toNat = headN (tOut x t).toNat := by
    unfold headT ad
    rw [tn_sub, tn_and64, tn_add, eO, tn_lit]
    unfold headN at o6 o8 ⊢
    omega
  have eF : (firstT.eval E).toNat = headN (tOut x t).toNat := by
    unfold firstT
    rw [tn_ite, cv_ult, eLen, eH, ite_eq_right (by rw [decide_eq_true_eq]; omega)]
  have num : ∀ {y : Sym} {n : Nat}, (y.eval E).toNat = n → n < 2 ^ 64 → y.eval E = BitVec.ofNat 64 n := fun h hn ↦ BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn])
  have hm : Match E sC st.data := match_ofMachine_ro ⟨hx.hF.symm, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨h.rsp, h.rbp.trans (ptr0 _).symm, trivial⟩ trivial trivial
    ⟨(pt (r := 1) rfl a9).trans (ptr0 _).symm, (lc (y := x.E.liveP) (by simp [lTask])).trans (ptr0 _).symm, (lc (y := x.E.groupF) (by simp [lTask])).trans (ptr0 _).symm, (ptr0 _).symm, trivial⟩
  refine W1.walk hx.toOk.lift hp w978 (ret := (Host.addrOf (k + 999)).toBitVec) hpc hm ⟨rfl, trivial⟩ ⟨fun s ⟨h1, _, h3⟩ ↦ ?_, trivial⟩
  have hF := hx.hF
  obtain ⟨m1, m2⟩ := h.body.walk hx.toOk hb (Nat.le_of_lt ht) (l' := lTask x W T a t) (rs := [(.fix, x.E.fold, 80), (.fix, x.E.dstP, 8), (.fix, x.E.liveP, 8), (.fix, x.E.groupF, 8),
    (.fix, gotAddr "memcpy", 8)]) ⟨hx.toOk.locR, R1, R2, R3, R4, R5, trivial⟩ W1.wf h1 (lim := [(0, 0, 8)]) (by decide +kernel) (by rw [hF]; rfl) (fun _ h ↦ h)
    (by rw [hF]; simp [lTask]) (fun κ hκ ↦ by rw [hF]; cases κ <;> first | rfl | exact absurd rfl hκ)
  have keep := stays_at h1 (L := [.r13, .r14, .r15]) (by decide +kernel)
  have hdx : reg s.data .rdx = BitVec.ofNat 64 (headN (tOut x t).toNat) := (h1.regs .rdx firstT (by decide +kernel)).trans (num eF (by omega))
  have hl : ∀ w ∈ lTask x W T a t, w.1 + 8 ≤ x.F := fun w hw ↦ by rw [hF]; revert w; simp [lTask]
  have z : ∀ y : BitVec 64, y + BitVec.ofNat 64 0 = y := BitVec.add_zero
  refine (memcpy_go hx.toOk hb.opt (h3.1.trans (by rw [pt (r := 5) rfl g0]; exact Int64.ofBitVec_toBitVec _)) ((h1.regs .rsp (.ptr 0 0) (by decide +kernel)).trans (ptr0 _)) (h1.df.trans h.df) m1.mem hl (κ := .tab) (κs := .buf)
    (.inr (.inr rfl)) (by decide) (tabR hx.toOk ht0 ht) (bufR' hx.toOk hb ht) (n := headN (tOut x t).toNat) (by omega) (by omega) ((h1.regs .rdi outT (by decide +kernel)).trans eO)
    ((h1.regs .rsi (.load 0 24 8) (by decide +kernel)).trans (lc (by simp [lTask]))) (by rw [hdx, BitVec.toNat_ofNat]; omega)).monoR fun s' ⟨r, hc⟩ ↦ ⟨r.pc.trans h3.2, ?_⟩
  have cs : ∀ g, calleeSaved g = true → reg s'.data g = reg s.data g := r.regs
  have M0 : CopyM x W T a v t 0 s.data.dmem := ⟨m1, h.buf.agree hx.toOk ng (m2 .buf (by decide)), fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  have M1 := M0.step hx.toOk ht0 ht r.mem r.other (e := headN (tOut x t).toNat) (by rw [z]; exact r.rest) (by rw [z, z]; exact hc) (by omega)
  rw [Nat.zero_add] at M1
  exact ⟨⟨r.rsp, r.df, M1, (cs _ rfl).trans ((keep _ (by simp)).trans h.r13), (cs _ rfl).trans ((keep _ (by simp)).trans h.r14), (cs _ rfl).trans ((keep _ (by simp)).trans h.r15)⟩,
    (cs _ rfl).trans ((h1.regs .rbx firstT (by decide +kernel)).trans (num eF (by omega))), (cs _ rfl).trans ((h1.regs .rbp outT (by decide +kernel)).trans eO),
    (cs _ rfl).trans ((h1.regs .r12 (.bin .sub .W64 lenT firstT) (by decide +kernel)).trans (num (by rw [tn_sub, eLen, eF]; omega) (by omega)))⟩

/-- **A turn of the loop.** -/
theorem turn_go (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht0 : x.c.start ≤ t) (ht : t < x.c.stop) {i l : Nat} (hi : i % 64 = 0) (hil : i + 64 ≤ l)
    (hl : headN (tOut x t).toNat + l ≤ 38400 * x.M.n t) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 1007)) (h : LoopSt x W T a v t i l st.data) :
    Eventually (x.tr bs) (fun s ↦ LoopSt x W T a v t (i + 64) l s.data ∧ (i + 64 < l ∧ s.pc = Host.addrOf (k + 1007) ∨ l ≤ i + 64 ∧ s.pc = Host.addrOf (k + 46))) st := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := copy_nums hx.toOk ht
  generalize hh : headN (tOut x t).toNat = h0 at *
  have TR := (tabR hx.toOk ht0 ht (p := some a)).sub (o := h0 + i) (m := 64) (by decide) (by omega)
  have BR := (bufR' hx.toOk hb ht).sub (o := h0 + i) (m := 64) (by decide) (by omega)
  have hrsp := h.rsp
  let rs : List (BitVec 64 × Nat) := [(x.B, x.F), (tOut x t + BitVec.ofNat 64 (h0 + i), 64), (a + BitVec.ofNat 64 (h0 + i), 64)]
  have W1 : Win (x.rd bs) (x.wr bs) st.data.dmem rs [] := h.mem.body.mem.win hx.toOk hb.opt
    (rs := [(.loc, x.B, x.F), (.tab, tOut x t + BitVec.ofNat 64 (h0 + i), 64), (.buf, a + BitVec.ofNat 64 (h0 + i), 64)]) ⟨hx.toOk.locR, TR, BR, trivial⟩ rfl
  let E := wenv st.data rs [] 0
  have ea : ∀ y z : Sym, (Sym.bin .add .W64 y z).eval E = y.eval E + z.eval E := fun _ _ ↦ by simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  have e1 : (ad (.reg .rcx) (.reg .rsi)).eval E = tOut x t + BitVec.ofNat 64 (h0 + i) := by
    unfold ad; rw [ea, show (Sym.reg .rcx).eval E = _ from h.rcx, show (Sym.reg .rsi).eval E = _ from h.rsi, hh, add_off]
  have e2 : (ad (.reg .rdx) (.reg .rsi)).eval E = a + BitVec.ofNat 64 (h0 + i) := by
    unfold ad; rw [ea, show (Sym.reg .rdx).eval E = _ from h.rdx, show (Sym.reg .rsi).eval E = _ from h.rsi, hh, add_off]
  have tb : (tOut x t + BitVec.ofNat 64 (h0 + i)).toNat = (tOut x t).toNat + (h0 + i) := Sym.toNat_add_ofNat _ _ (by omega)
  have al : ∀ o, o = 0 ∨ o = 32 → ((alignFactAt 1 o 32).1.eval E).toNat < (alignFactAt 1 o 32).2 := fun o ho ↦ by
    have e : (Sym.ptr 1 (o : Int)).eval E = tOut x t + BitVec.ofNat 64 (h0 + i) + BitVec.ofNat 64 o := by rcases ho with rfl | rfl <;> rfl
    exact align32 e (by rw [Sym.toNat_add_ofNat _ _ (by omega), tb]; omega)
  have hm : Match E sL st.data := match_ofMachine_ro (sregions := [1472, 64, 64]) (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [alignFactAt 1 0 32, alignFactAt 1 32 32])
    (aliases := [(ad (.reg .rcx) (.reg .rsi), 1, 0), (ad (.reg .rdx) (.reg .rsi), 2, 0), (ad (.lit 32) (ad (.reg .rcx) (.reg .rsi)), 1, 32)]) ⟨hx.hF.symm, rfl, rfl, trivial⟩ ⟨hrsp, trivial⟩ trivial ⟨al 0 (.inl rfl), al 32 (.inr rfl), trivial⟩
    ⟨e1.trans (ptr0 _).symm, e2.trans (ptr0 _).symm, by
      show (Sym.bin .add .W64 (.lit 32) (ad (.reg .rcx) (.reg .rsi))).eval E = _
      rw [ea, e1, BitVec.add_comm]; rfl, trivial⟩
  have e8 : ((Sym.reg .rax).eval E).toNat = l := (congrArg _ h.rax).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  have e9 : ((Sym.reg .rsi).eval E).toNat = i := (congrArg _ h.rsi).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  have hF := hx.hF
  have key : ∀ {s : MachineState}, Match E w1007.S0 s.data → LoopSt x W T a v t (i + 64) l s.data := fun {s} h1 ↦ by
    have lim : writesWithin w1007.S0 [(1, 0, 64)] = true := by decide +kernel
    obtain ⟨m1, m2⟩ := h.mem.body.mem.walk hx.toOk hb.opt (l' := lTask x W T a t) (rs := [(.tab, tOut x t + BitVec.ofNat 64 (h0 + i), 64), (.buf, a + BitVec.ofNat 64 (h0 + i), 64)])
      ⟨hx.toOk.locR, TR, BR, trivial⟩ W1.wf h1 lim (by rw [hF]; rfl) (fun _ h ↦ h) (by rw [hF]; simp [lTask])
    have M1 := h.mem.step hx.toOk ht0 ht m1 (fun κ hκ ↦ m2 κ (by rw [hF]; cases κ <;> first | rfl | exact absurd rfl hκ)) (e := 64) (fun q _ hq' ↦ ?_) (fun o ho ↦ ?_) (by omega)
    · have keep := stays_at h1 (L := [.r13, .r14, .r15, .rbx, .rbp, .r12, .rax, .rcx, .rdx]) (by decide +kernel)
      have k' : ∀ r ∈ [Reg64.r13, .r14, .r15, .rbx, .rbp, .r12, .rax, .rcx, .rdx], reg s.data r = reg st.data r := keep
      refine ⟨⟨⟨(h1.regs .rsp (.ptr 0 8) (by decide +kernel)).trans rfl, h1.df.trans h.df, by rw [← Nat.add_assoc, hh]; rw [hh] at M1; exact M1, (k' _ (by simp)).trans h.r13,
        (k' _ (by simp)).trans h.r14, (k' _ (by simp)).trans h.r15⟩, (k' _ (by simp)).trans h.rbx, (k' _ (by simp)).trans h.rbp, (k' _ (by simp)).trans h.r12⟩,
        (k' _ (by simp)).trans h.rax, (k' _ (by simp)).trans h.rcx, (k' _ (by simp)).trans h.rdx, ?_⟩
      refine (h1.regs .rsi (.bin .add .W64 (.lit 64) (.reg .rsi)) (by decide +kernel)).trans ((ea _ _).trans ?_)
      rw [show (Sym.reg .rsi).eval E = _ from h.rsi, BitVec.add_comm]
      exact (BitVec.ofNat_add _ _).symm
    · refine Win.byte W1.wf h1 lim fun p hp b n hg o h2 h4 e ↦ hq' ?_
      obtain rfl := List.mem_singleton.1 hp
      cases hg
      rw [e, hh]
      exact LibcWitness.inRange_ofNat h4 (by decide)
    · rw [hh]
      have w : ∀ m < 8, WordAt s.data.dmem (tOut x t + BitVec.ofNat 64 (h0 + i) + BitVec.ofNat 64 (8 * m)) 8 (wordOf st.data.dmem (a + BitVec.ofNat 64 (h0 + i) + BitVec.ofNat 64 (8 * m)) 8) ∧
          Mapped st.data.dmem (a + BitVec.ofNat 64 (h0 + i) + BitVec.ofNat 64 (8 * m)) 8 := fun m hm ↦ by
        have mp : Mapped st.data.dmem (a + BitVec.ofNat 64 (h0 + i) + BitVec.ofNat 64 (8 * m)) 8 := fun j hj ↦ by
          rw [add_off]; exact h.mem.body.mem.map _ _ (BR.2.2 _ (by show 8 * m + j < 64; omega))
        refine ⟨?_, mp⟩
        have hv := wordOf_lt_pow st.data.dmem (a + BitVec.ofNat 64 (h0 + i) + BitVec.ofNat 64 (8 * m)) 8
        have ev : (BitVec.ofNat 64 (wordOf st.data.dmem (a + BitVec.ofNat 64 (h0 + i) + BitVec.ofNat 64 (8 * m)) 8)).toNat =
            wordOf st.data.dmem (a + BitVec.ofNat 64 (h0 + i) + BitVec.ofNat 64 (8 * m)) 8 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hv
        have fw : ∀ m < 8, ∀ j < 8, findWrite 1 (8 * m + j) w1007.S0.mem = some (.load 2 (8 * m) 8, j) := by decide +kernel
        have := stored h1 (r := 1) (b := tOut x t + BitVec.ofNat 64 (h0 + i)) (n := 64) rfl (by omega) (fw m hm)
          (ldW (env := E) (r := 2) (b := a + BitVec.ofNat 64 (h0 + i)) rfl ⟨mp, ev.symm⟩)
        rwa [ev] at this
      obtain ⟨w1, w2⟩ := w (o / 8) (by omega)
      have g1 := w1.get? (i := o % 8) (by omega)
      have g2 := (show WordAt st.data.dmem (a + BitVec.ofNat 64 (h0 + i) + BitVec.ofNat 64 (8 * (o / 8))) 8 _ from ⟨w2, rfl⟩).get? (i := o % 8) (by omega)
      rw [add_off, show 8 * (o / 8) + o % 8 = o by omega] at g1 g2
      exact g1.trans g2.symm
  refine W1.walk hx.toOk.lift hp w1007 (ret := 0) hpc hm (by ats) ⟨fun s ⟨h1, cc, h3⟩ ↦ .done _ ⟨key h1, .inl ⟨?_, h3⟩⟩, fun s ⟨h1, cc, h3⟩ ↦ .done _ ⟨key h1, .inr ⟨?_, h3⟩⟩, trivial⟩
  all_goals
    replace cc : CondsOk E _ := cc
    ev [e8, e9] at cc
    omega

/-- **The loop**, from its head to its end. -/
theorem loop_go (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht0 : x.c.start ≤ t) (ht : t < x.c.stop) {l : Nat}
    (hl : headN (tOut x t).toNat + l ≤ 38400 * x.M.n t) : ∀ (n i : Nat), 64 * (n + 1) + i = l → i % 64 = 0 → ∀ {st : MachineState}, st.pc = Host.addrOf (k + 1007) → LoopSt x W T a v t i l st.data →
      Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 46) ∧ LoopSt x W T a v t l l s.data) st
  | 0, i, hn, hi, _, hpc, h => (turn_go hx hb hp ht0 ht hi (by omega) hl hpc h).monoR fun s ⟨h1, h2⟩ ↦ by
    rcases h2 with ⟨h2, -⟩ | ⟨-, h2⟩
    · omega
    · exact ⟨h2, by rwa [show i + 64 = l by omega] at h1⟩
  | n + 1, i, hn, hi, _, hpc, h => (turn_go hx hb hp ht0 ht hi (by omega) hl hpc h).bindR fun s ⟨h1, h2⟩ ↦ by
    rcases h2 with ⟨-, h2⟩ | ⟨h2, -⟩
    · exact loop_go hx hb hp ht0 ht hl n (i + 64) (by omega) (by omega) h2 h1
    · omega

/-- **From the first `memcpy`'s return to the end of the loop**: RAX has the bytes that the loop copied. -/
theorem mid_go (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht0 : x.c.start ≤ t) (ht : t < x.c.stop) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 999))
    (h : MidSt x W T a v t (headN (tOut x t).toNat) st.data) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 46) ∧ MidSt x W T a v t (headN (tOut x t).toNat + (38400 * x.M.n t - headN (tOut x t).toNat) / 64 * 64) s.data ∧
      reg s.data .rax = BitVec.ofNat 64 ((38400 * x.M.n t - headN (tOut x t).toNat) / 64 * 64)) st := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := copy_nums hx.toOk ht
  have W1 : Win (x.rd bs) (x.wr bs) st.data.dmem [(x.B, x.F)] [] := h.mem.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F)]) ⟨hx.toOk.locR, trivial⟩ rfl
  have hm : Match (wenv st.data [(x.B, x.F)] [] 0) frS st.data := frM hx h.rsp
  have e12 : ((Sym.reg .r12).eval (wenv st.data [(x.B, x.F)] [] 0)).toNat = 38400 * x.M.n t - headN (tOut x t).toNat :=
    (congrArg _ h.r12).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  have ea : ((Sym.bin .and .W64 (.reg .r12) (.lit 18446744073709551552)).eval (wenv st.data [(x.B, x.F)] [] 0)).toNat = (38400 * x.M.n t - headN (tOut x t).toNat) / 64 * 64 := by
    rw [tn_and64, e12]; omega
  have ev' : (Sym.bin .and .W64 (.reg .r12) (.lit 18446744073709551552)).eval (wenv st.data [(x.B, x.F)] [] 0) = BitVec.ofNat 64 ((38400 * x.M.n t - headN (tOut x t).toNat) / 64 * 64) :=
    BitVec.eq_of_toNat_eq (by rw [ea, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have l24 : (Sym.load 0 24 8).eval (wenv st.data [(x.B, x.F)] [] 0) = a := h.mem.body.mem.load (v := a) (by simp [lTask])
  have add : ∀ y z : Sym, (Sym.bin .add .W64 y z).eval (wenv st.data [(x.B, x.F)] [] 0) = y.eval (wenv st.data [(x.B, x.F)] [] 0) + z.eval (wenv st.data [(x.B, x.F)] [] 0) := fun _ _ ↦ by simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  refine W1.walk hx.toOk.lift hp w999 (ret := 0) hpc hm (by ats) ⟨fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_, trivial⟩
  · exfalso
    have cc : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r12) (.lit 18446744073709551552)) (.lit 0)).eval (wenv st.data [(x.B, x.F)] [] 0) = true := cc.1
    rw [cv_eq, ea, tn_lit, decide_eq_true_eq] at cc
    omega
  · have q := quiet W1.wf h1 (by decide +kernel)
    have keep := stays_at h1 (L := [.r13, .r14, .r15, .rbx, .rbp, .r12]) (by decide +kernel)
    have ng := (hx.toOk.task ht).2.2.2.2.1
    have M1 : MidSt x W T a v t (headN (tOut x t).toNat + 0) s.data := ⟨⟨(h1.regs .rsp (.ptr 0 8) (by decide +kernel)).trans rfl, h1.df.trans h.df,
      ⟨h.mem.body.same hx.toOk (Nat.le_of_lt ht) q, h.mem.buf.agree hx.toOk ng fun p _ ↦ q p, fun i hi ↦ by rw [q, q]; exact h.mem.cp i hi⟩, (keep _ (by simp)).trans h.r13,
      (keep _ (by simp)).trans h.r14, (keep _ (by simp)).trans h.r15⟩, (keep _ (by simp)).trans h.rbx, (keep _ (by simp)).trans h.rbp, (keep _ (by simp)).trans h.r12⟩
    refine (loop_go hx hb hp ht0 ht (l := (38400 * x.M.n t - headN (tOut x t).toNat) / 64 * 64) (by omega) ((38400 * x.M.n t - headN (tOut x t).toNat) / 64 - 1) 0 (by omega) rfl h3
      ⟨M1, (h1.regs .rax _ (by decide +kernel)).trans ev', ?_, ?_, h1.regs .rsi (.lit 0) (by decide +kernel)⟩).monoR fun s' ⟨p, h'⟩ ↦ ⟨p, h'.toMidSt, h'.rax⟩
    · refine (h1.regs .rcx (.bin .add .W64 (.reg .rbx) (.reg .rbp)) (by decide +kernel)).trans ((add _ _).trans ?_)
      rw [show (Sym.reg .rbx).eval (wenv st.data [(x.B, x.F)] [] 0) = _ from h.rbx, show (Sym.reg .rbp).eval (wenv st.data [(x.B, x.F)] [] 0) = _ from h.rbp, BitVec.add_comm]
    · refine (h1.regs .rdx (.bin .add .W64 (.reg .rbx) (.load 0 24 8)) (by decide +kernel)).trans ((add _ _).trans ?_)
      rw [show (Sym.reg .rbx).eval (wenv st.data [(x.B, x.F)] [] 0) = _ from h.rbx, l24, BitVec.add_comm]

/-- **The last `memcpy`**: all of the task's rows are in the table, and R15 is the next task. -/
theorem last_go (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht0 : x.c.start ≤ t) (ht : t < x.c.stop) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 46))
    (h : MidSt x W T a v t (headN (tOut x t).toNat + (38400 * x.M.n t - headN (tOut x t).toNat) / 64 * 64) st.data)
    (hax : reg st.data .rax = BitVec.ofNat 64 ((38400 * x.M.n t - headN (tOut x t).toNat) / 64 * 64)) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 57) ∧ CopySt x W T a v t (38400 * x.M.n t) (t + 1) s.data) st := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := copy_nums hx.toOk ht
  have gm : "memcpy" ∈ runtimeSyms := by decide
  have R1 := hx.toOk.gotR (p := some a) gm (by decide)
  have g0 := at0 (h.mem.body.mem.got hx.toOk gm (by decide))
  have W1 : Win (x.rd bs) (x.wr bs) st.data.dmem [(x.B, x.F), (gotAddr "memcpy", 8)] [1] :=
    h.mem.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F), (.fix, gotAddr "memcpy", 8)]) ⟨hx.toOk.locR, R1, trivial⟩ rfl
  let E := wenv st.data [(x.B, x.F), (gotAddr "memcpy", 8)] [1] (Host.addrOf (k + 57)).toBitVec
  have hm : Match E sT st.data := match_ofMachine_ro ⟨hx.hF.symm, rfl, trivial⟩ ⟨h.rsp, trivial⟩ trivial trivial ⟨(ptr0 _).symm, trivial⟩
  have rn : ∀ {r : Reg64} {n : Nat}, reg st.data r = BitVec.ofNat 64 n → n < 2 ^ 64 → ((Sym.reg r).eval E).toNat = n := fun h h' ↦
    (congrArg _ h).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt h'))
  have e12 := rn h.r12 (by omega)
  have eO := tn_off (rn hax (by omega)) (rn h.rbx (by omega)) (by omega) (by omega)
  have vO : offT.eval E = BitVec.ofNat 64 (headN (tOut x t).toNat + (38400 * x.M.n t - headN (tOut x t).toNat) / 64 * 64) :=
    BitVec.eq_of_toNat_eq (by rw [eO, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have l24 : (Sym.load 0 24 8).eval E = a := h.mem.body.mem.load (v := a) (by simp [lTask])
  have add : ∀ y z : Sym, (Sym.bin .add .W64 y z).eval E = y.eval E + z.eval E := fun _ _ ↦ by simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  refine W1.walk hx.toOk.lift hp w46 (ret := (Host.addrOf (k + 57)).toBitVec) hpc hm ⟨rfl, trivial⟩ ⟨fun s ⟨h1, _, h3⟩ ↦ ?_, trivial⟩
  have hF := hx.hF
  obtain ⟨m1, m2⟩ := h.mem.body.walk hx.toOk hb (Nat.le_of_lt ht) (l' := lTask x W T a t) (rs := [(.fix, gotAddr "memcpy", 8)]) ⟨hx.toOk.locR, R1, trivial⟩ W1.wf h1
    (lim := [(0, 0, 8)]) (by decide +kernel) (by rw [hF]; rfl) (fun _ h ↦ h) (by rw [hF]; simp [lTask]) (fun κ hκ ↦ by rw [hF]; cases κ <;> first | rfl | exact absurd rfl hκ)
  have keep := stays_at h1 (L := [.r13, .r14]) (by decide +kernel)
  have hl : ∀ w ∈ lTask x W T a t, w.1 + 8 ≤ x.F := fun w hw ↦ by rw [hF]; revert w; simp [lTask]
  have ng := (hx.toOk.task ht).2.2.2.2.1
  have g2 := hx.inp.group.2
  have M0 : CopyM x W T a v t (headN (tOut x t).toNat + (38400 * x.M.n t - headN (tOut x t).toNat) / 64 * 64) s.data.dmem :=
    ⟨m1, h.mem.buf.agree hx.toOk ng (m2 .buf (by decide)), fun i hi ↦ by
      rw [m2 .tab (by decide) _ ((tabR hx.toOk ht0 ht (p := some a)).2.2 i (by show i < 38400 * x.M.n t; omega)),
        m2 .buf (by decide) _ ((bufR' hx.toOk hb ht).2.2 i (by show i < 38400 * x.M.n t; omega))]
      exact h.mem.cp i hi⟩
  generalize hg : headN (tOut x t).toNat + (38400 * x.M.n t - headN (tOut x t).toNat) / 64 * 64 = g at *
  generalize hr : 38400 * x.M.n t - g = r
  have hr0 : (38400 * x.M.n t - headN (tOut x t).toNat) % 64 = r := by omega
  have hdx : (reg s.data .rdx).toNat = r := by
    rw [show reg s.data .rdx = _ from h1.regs .rdx (.bin .and .W32 (.reg .r12) (.lit 56)) (by decide +kernel), tn_and56 (by rw [e12]; omega), e12, hr0]
  have hdi : reg s.data .rdi = tOut x t + BitVec.ofNat 64 g := by
    refine (h1.regs .rdi (.bin .add .W64 offT (.reg .rbp)) (by decide +kernel)).trans ((add _ _).trans ?_)
    rw [vO, show (Sym.reg .rbp).eval E = _ from h.rbp, BitVec.add_comm]
  have hsi : reg s.data .rsi = a + BitVec.ofNat 64 g := by
    refine (h1.regs .rsi (.bin .add .W64 (.load 0 24 8) offT) (by decide +kernel)).trans ((add _ _).trans ?_)
    rw [vO, l24]
  have h15 : reg s.data .r15 = BitVec.ofNat 64 (t + 1) := by
    refine (h1.regs .r15 (.bin .add .W64 (.reg .r15) (.lit 1)) (by decide +kernel)).trans ((add _ _).trans ?_)
    rw [show (Sym.reg .r15).eval E = _ from h.r15]
    exact (BitVec.ofNat_add _ _).symm
  have hsp : rspOf s.data = x.B := (h1.regs .rsp (.ptr 0 0) (by decide +kernel)).trans (ptr0 _)
  have hpc' : s.pc = Kraken.label! "memcpy" := h3.1.trans (by
    rw [show (Sym.load 1 0 8).eval E = _ from ldW (env := E) (r := 1) (b := gotAddr "memcpy") rfl g0]; exact Int64.ofBitVec_toBitVec _)
  refine (memcpy_at hx.toOk hb.opt hpc' hsp (h1.df.trans h.df) m1.mem hl (tabR hx.toOk ht0 ht) (bufR' hx.toOk hb ht) (o := g) (n := r) (by omega) hdi hsi hdx).monoR
    fun s' ⟨q, hc⟩ ↦ ⟨q.pc.trans h3.2, ?_⟩
  have cs : ∀ g, calleeSaved g = true → reg s'.data g = reg s.data g := q.regs
  have M1 := M0.step hx.toOk ht0 ht q.mem q.other (e := r) q.rest hc (by omega)
  rw [show g + r = 38400 * x.M.n t by omega] at M1
  exact ⟨q.rsp, q.df, M1, (cs _ rfl).trans ((keep _ (by simp)).trans h.r13), (cs _ rfl).trans ((keep _ (by simp)).trans h.r14), (cs _ rfl).trans h15⟩

end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
