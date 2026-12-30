module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.State
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Eval
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Acc
public import Elf.X64.Sym.Div

/-!
# `rows_and_sums`' claim closures: a chunk's numbers

- `AtC`, `withP`: a machine at a cut of the claim;
- `Good.nums`: the sizes of the job and of a chunk of the claim;
- `lenS`, `prsS`, `rowS`, `cntS`: a chunk's rows, pairs and first row's address and the chunks' count, as both closures compute them, and their values;
- `div1024`: the division `n / 1024`; `n32_of`: the test for its shorter form.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE

@[expose] public section

/-- What is left of the rows from chunk `t` on, the chunk's rows, its pairs, its first row's address. -/
def restS : Sym := .bin .sub .W64 (.var 35) (.bin .mul .W64 (.lit 1024) (.var 62))
def lenS : Sym := .ite (.not (.cmp .ult .W64 restS (.lit 1024))) (.lit 1024) restS
def prsS : Sym := .bin .shr .W64 lenS (.lit 1)
def rowS : Sym := .bin .add .W64 (.var 33) (.bin .shl .W64 (.bin .add .W64 (.bin .mul .W64 (.lit 1024) (.var 62)) (.bin .mul .W64 (.bin .mul .W64 (.lit 1024) (.var 62)) (.lit 2))) (.lit 5))

/-- The chunks' count. -/
def cntS : Sym := .bin .sub .W64 (.bin .sub .W64 (.var 86) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.var 87) (.lit 1)) (.lit 1) (.lit 0))

end

public section

/-- The sizes of the job. -/
theorem Good.nums [Kraken.Labels] {x : Cx} (h : Good x) {t : Nat} (ht : t < x.c.stop) : 96 * x.n < 2 ^ 64 ∧ 1024 * t < x.n ∧ 0 < chunkLen x.n t ∧ chunkLen x.n t ≤ 1024 ∧
    1024 * t + chunkLen x.n t ≤ x.n ∧ (t + 1 < x.c.stop → chunkLen x.n t = 1024) ∧
    (chunkLen x.n t = if 1024 ≤ x.n - 1024 * t then 1024 else x.n - 1024 * t) := by
  have h1 := h.geo.rowsN
  have h2 := h.le
  have h3 := chunkLen_pos (n := x.n) (t := t) (by omega)
  unfold tasks chunkLen rowChunk at *
  refine ⟨h1, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2, fun h4 ↦ by omega, ?_⟩
  split <;> omega

/-- The masks that clear an even count's lowest bit. -/
theorem even_masks : ∀ a < 1025, a &&& 18446744073709551614 = 2 * (a / 2) ∧ a &&& 144115188075855870 = 2 * (a / 2) := by decide +kernel

section
variable [Kraken.Labels] {E : Env} {n t : Nat}

theorem lenS_ev (h35 : E.vars 35 = BitVec.ofNat 64 n) (h62 : E.vars 62 = BitVec.ofNat 64 t) (hn : 96 * n < 2 ^ 64) (ht : 1024 * t < n) :
    lenS.eval E = BitVec.ofNat 64 (chunkLen n t) := by
  have hr : restS.eval E = BitVec.ofNat 64 (n - 1024 * t) := nv_sub h35 (nv_mul' 1024 h62) (by omega)
  refine (nv_ite (nv_not (nv_lt hr (nv_lit 1024) (by omega) (by decide))) (nv_lit 1024) hr).trans (num_eq ?_)
  unfold chunkLen rowChunk
  split <;> omega

theorem prsS_ev (h35 : E.vars 35 = BitVec.ofNat 64 n) (h62 : E.vars 62 = BitVec.ofNat 64 t) (hn : 96 * n < 2 ^ 64) (ht : 1024 * t < n) :
    prsS.eval E = BitVec.ofNat 64 (chunkLen n t / 2) :=
  nv_shr (lenS_ev h35 h62 hn ht) (by unfold chunkLen rowChunk; omega) (by decide)

theorem rowS_ev {B : BitVec 64} (h33 : E.vars 33 = B) (h62 : E.vars 62 = BitVec.ofNat 64 t) :
    rowS.eval E = B + BitVec.ofNat 64 (96 * (1024 * t)) :=
  have h62 : (Sym.var 62).eval E = BitVec.ofNat 64 t := h62
  (pv_add (pv_zero (a := .var 33) h33) (nv_shl (nv_add (nv_mul' 1024 h62) (nv_mul (nv_mul' 1024 h62) 2)) (by decide))).trans
    (congrArg _ (num_eq (by omega)))

theorem cntS_ev (h86 : E.vars 86 = BitVec.ofNat 64 (n / 1024)) (h87 : E.vars 87 = BitVec.ofNat 64 (n % 1024)) (hn : 96 * n < 2 ^ 64) (h0 : 0 < n) :
    cntS.eval E = BitVec.ofNat 64 (tasks n) := by
  have e1 : (Sym.bin .sub .W64 (.var 86) (.lit 18446744073709551615)).eval E = BitVec.ofNat 64 (n / 1024 + 1) := by
    show BinOp.apply .sub .W64 (E.vars 86) (BitVec.ofNat 64 18446744073709551615) = _
    simp only [BinOp.apply, low_W64, ext_W64, h86]
    show BitVec.ofNat 64 (n / 1024) - BitVec.ofNat 64 18446744073709551615 = _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine (nv_sub e1 (nv_ite (nv_lt (a := .var 87) h87 (nv_lit 1) (by omega) (by decide)) (nv_lit 1) (nv_lit 0)) (by split <;> omega)).trans (num_eq ?_)
  unfold tasks rowChunk
  split <;> omega

end

/-- The code's test for the division of `32` bits. -/
theorem n32_of [Kraken.Labels] {E : Env} {n : Nat} (h35 : E.vars 35 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    (hc : (SBool.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.var 35) (.lit 1024)) (.lit 32)) (.lit 0)).eval E = true) : n < 2 ^ 32 := by
  have hn' : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  have hc' : BinOp.apply .shr .W64 (BinOp.apply .or .W64 (E.vars 35) (BitVec.ofNat 64 1024)) (BitVec.ofNat 64 32) = BitVec.ofNat 64 0 :=
    of_decide_eq_true ((ProverAsm.Bus.X64.Sort.ev_eq _ _).symm.trans hc)
  rw [h35] at hc'
  have e := congrArg BitVec.toNat hc'
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 32) = 32 by decide,
    show ∀ (a : BitVec 64) n, a.ushiftRight n = a >>> n from fun _ _ ↦ rfl, BitVec.toNat_ushiftRight, BitVec.toNat_or, hn',
    Nat.shiftRight_eq_div_pow] at e
  have hle : n ≤ n ||| (BitVec.ofNat 64 1024).toNat := Nat.left_le_or
  have : (n ||| (BitVec.ofNat 64 1024).toNat) / 2 ^ 32 = 0 := e
  omega

/-- The claim's first chunk, in RSI at the entry. -/
theorem Good.start_eq [Kraken.Labels] {x : Cx} (h : Good x) {g : Nat → BitVec 64} (hf : Fixed x.m0 x.fsz g) : g 4 = BitVec.ofNat 64 x.c.start := by
  refine (show g 4 = x.m0.regs.get64 .rsi from hf.regs .rsi).trans ?_
  rw [← h.rsi]
  exact (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (reg x.m0 .rsi).isLt])).symm

variable [Host] {x : Cx} {k : Nat}

/-- At a cut of the claim. -/
@[expose] def AtC (k : Nat) (x : Cx) (B : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (st : MachineState) : Prop :=
  ∃ g, At2 k x.m0 x.fsz x.Out noH B P g st

/-- A cut with other facts. -/
theorem withP {B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 x.fsz x.Out noH B P g st) (hP : P' g st.data) : At2 k x.m0 x.fsz x.Out noH B P' g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hP⟩

/-- A cut's register at the machine. -/
theorem reg_at {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 x.fsz x.Out noH B P g st) {r : Reg64} {v : Sym} (hr : B.S.reg r = some v) : st.data.regs.get64 r = v.eval (B.envAt k g st.data) :=
  hA.m.regs r v hr

/-- **The division** `n / 1024` at `A'`: the quotient and the remainder are the ghosts `86` and `87`, and the next directive runs. -/
theorem div1024 {tr : MachineState → (MachineState → Prop) → Prop} (hl : ProverX64V3Clmul.KeccakGkr.FoldGroup.Lift tr x.Rd x.Wr)
    {P : (Nat → BitVec 64) → MachineData → Prop} {Q : MachineState → Prop} {g : Nat → BitVec 64} {st : MachineState} {A' B : Cut2}
    (hA : At2 k x.m0 x.fsz x.Out noH A' P g st) (hi : B.i = A'.i + 1) (hrs : A'.rs.all (fun p ↦ decide (p.1 < 86)) = true)
    (f1 : stFree (some 86) A'.S = true) (f2 : stFree (some 87) A'.S = true) {w : Width} (hw : w = .W32 ∨ w = .W64)
    (hin : [divDir w .rdi].IsInfixAt Host.prog (k + A'.i)) (hdx : low w (st.data.regs.get64 .rdx) = 0)
    (hax : (low w (st.data.regs.get64 .rax)).toNat = x.n) (hdi : (low w (st.data.regs.get64 .rdi)).toNat = 1024)
    (hset : ∀ {g : Nat → BitVec 64} {d : MachineData} {j : Nat} {v : BitVec 64}, j = 86 ∨ j = 87 → P g d → P (setG g j v) d)
    (hnext : ∀ {g' : Nat → BitVec 64} {st1 : MachineState}, At2 k x.m0 x.fsz x.Out noH A' P g' st → g' 86 = BitVec.ofNat 64 (x.n / 1024) →
      g' 87 = BitVec.ofNat 64 (x.n % 1024) → Match (A'.envAt k g' st.data) (afterDiv 86 87 A'.S) st1.data → st1.pc = Host.addrOf (k + B.i) → Q st1) :
    Eventually tr Q st := by
  have hr : ∀ j, 86 ≤ j → ∀ p ∈ A'.rs, p.1 ≠ j := fun j hj p hp ↦ by
    have := of_decide_eq_true (List.all_eq_true.mp hrs p hp)
    omega
  have h1 := hA.update (P := P) (j := 86) (x := BitVec.ofNat 64 (x.n / 1024)) (by decide) (hr 86 (by decide)) f1 (fun _ ↦ Iff.rfl)
    (hset (.inl rfl) hA.p)
  have h2 := h1.update (P := P) (j := 87) (x := BitVec.ofNat 64 (x.n % 1024)) (by decide) (hr 87 (by decide)) f2 (fun _ ↦ Iff.rfl)
    (hset (.inr rfl) h1.p)
  have g86 : setG (setG g 86 (BitVec.ofNat 64 (x.n / 1024))) 87 (BitVec.ofNat 64 (x.n % 1024)) 86 = BitVec.ofNat 64 (x.n / 1024) :=
    (setG_ne (show (86 : Nat) ≠ 87 by decide)).trans setG_eq
  have g87 : setG (setG g 86 (BitVec.ofNat 64 (x.n / 1024))) 87 (BitVec.ofNat 64 (x.n % 1024)) 87 = BitVec.ofNat 64 (x.n % 1024) := setG_eq
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (k + A'.i) := hA.pc
  subst hpc
  refine Eventually.thenR hl (step_divAcc (i := 86) (j := 87) hw hin h2.m hdx (fun e ↦ by rw [e] at hdi; simp at hdi) ?_ ?_)
    fun st1 ⟨hpc1, hm1⟩ ↦ ?_
  · rw [udivW, hax, hdi]
    exact g86
  · rw [umodW, hax, hdi]
    exact g87
  · exact .done _ (hnext h2 g86 g87 hm1 (by rw [hpc1, hi, Nat.add_assoc]))

end

end ProverX64V3Clmul.KeccakGkr.RowsSums
