module

public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.TaskStart
public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.RowLoop
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure12
public meta import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.ClaimWalks
import ProverAsm.Heavy

/-!
# `Round::fold`'s pass closure: from a task's head to its rows in the buffer (x86-64)

`rows0_go`: after the task's division to the first row's head, the task's rows' count and the write's environment in the registers and the locals. `write_go`: from the task's
head (61) to where the code picks the quad's rows (838), all rows of the task in the slot's buffer.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.FoldPass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure12
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off ldW ld ptr0 at0)
open ProverX64V3Clmul.KeccakGkr.Value (Win Win.walk Win.byte stored)

@[expose] public section

/-- The rows' count of a task as the code computes it, and the end of its rows in the buffer: the count times `4800`, divided by `4800`, times `38400`. -/
def nT : Sym := .ite (.cmp .ult .W64 (.load 3 0 8) (.bin .sub .W64 (.load 2 0 8) (.bin .mul .W64 (.load 3 0 8) (.reg .rsi)))) (.load 3 0 8)
  (.bin .sub .W64 (.load 2 0 8) (.bin .mul .W64 (.load 3 0 8) (.reg .rsi)))
def endT : Sym := .bin .mul .W64 (.bin .shr .W64 (.bin .mulhi .W64 (.lit 7870610804782742023) (.bin .mul .W64 nT (.lit 4800))) (.lit 11)) (.lit 38400)

/-- **Where the quad's rows are picked** (838): the task `t`'s rows in the buffer. -/
structure QuadSt [Kraken.Labels] (x : Cx) (P : PassModel) (W : FoldModel) (T : FoldEnv) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t : Nat) (m : MachineData) : Prop where
  rsp : rspOf m = x.B + 8#64
  df : m.df = false
  body : Body x a (lTask x W T a t) v t m.dmem
  buf : BufRows x a t (x.M.n t) m.dmem
  rbp : reg m .rbp = x.E.fold
  r13 : reg m .r13 = BitVec.ofNat 64 x.c.stop
  r14 : reg m .r14 = BitVec.ofNat 64 (4800 * x.M.group)
  r15 : reg m .r15 = BitVec.ofNat 64 t

end

sym_walk w81 := run code jt cuts 81 s81
sym_walk w829 := run code jt cuts 829 s829

public section

variable [Host] {k : Nat} {x : Cx} {P : PassModel} {W : FoldModel} {T : FoldEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ} {t : Nat}

omit [Host] in
theorem end_val [Kraken.Labels] {E : Env} {n : Nat} (h : (nT.eval E).toNat = n) (h0 : 0 < n) (h4 : n ≤ 4) : endT.eval E = BitVec.ofNat 64 (38400 * n) := by
  have e : nT.eval E = BitVec.ofNat 64 n := BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  show BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (BinOp.apply .mulhi .W64 (BitVec.ofNat 64 7870610804782742023) (BinOp.apply .mul .W64 (nT.eval E) (BitVec.ofNat 64 4800)))
    (BitVec.ofNat 64 11)) (BitVec.ofNat 64 38400) = _
  rw [e]
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl | rfl <;> decide +kernel

omit [Host] in
/-- A row or more has at least `4800` words. -/
theorem few_not {n : Nat} (h0 : 0 < n) (h4 : n ≤ 4) : ¬ n * (4800 % 18446744073709551616) % 18446744073709551616 < 4800 % 18446744073709551616 := by
  rw [show 4800 % 18446744073709551616 = 4800 from rfl, Nat.mod_eq_of_lt (by omega)]; omega

/-- The write's environment: its closure, and the two layouts. -/
theorem FOk.writeR (hx : FOk x P W T slots dst) : FixR x x.E.write 64 [(0, T.toP.toNat), (8, T.eqV.toNat), (16, T.fromP.toNat), (24, T.src.toNat), (32, W.nSrc),
    (40, x.E.pads.toNat), (48, x.E.nPads), (56, x.R.fp.toNat)] ∧ FixR x T.toP 8 [(0, W.toM)] ∧ FixR x T.fromP 16 [(0, W.fromM), (8, W.fromLive)] ∧
    FixR x T.eqV 24 [(8, T.eqs.toNat), (16, W.nE)] := by
  obtain ⟨i1, i2, i3, i4, i5, i6, -, -, -, -, i11, i12, i13, i14, -⟩ := hx.inv
  exact ⟨hx.toOk.fixR (by decide) i11 (fun _ h ↦ hx.wr_rd (.inl h)) (by simp) ⟨i1 0 (by decide), i1 1 (by decide), i1 2 (by decide), i1 3 (by decide), i1 4 (by decide),
    i1 5 (by decide), i1 6 (by decide), i1 7 (by decide), trivial⟩, hx.toOk.fixR (by decide) i12 (fun _ h ↦ hx.wr_rd (.inr (.inl h))) (by simp) ⟨at0 i2, trivial⟩,
    hx.toOk.fixR (by decide) i14 (fun _ h ↦ hx.wr_rd (.inr (.inr (.inr (.inl h))))) (by simp) ⟨at0 i3, i4, trivial⟩,
    hx.toOk.fixR (by decide) i13 (fun _ h ↦ hx.wr_rd (.inr (.inr (.inl h)))) (by simp) ⟨i5, i6, trivial⟩⟩

/-- **From the task's division to the first row's head.** -/
theorem rows0_go (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht : t < x.c.stop) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 81))
    (h : TaskDiv x a v t st.data) : Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 137) ∧ RowSt x P W T a v t 0 s.data) st := by
  obtain ⟨-, r1, r2, n0, ng, n1, n2, nl, n3⟩ := hx.toOk.task ht
  obtain ⟨g1, g2⟩ := hx.inp.group
  have hE := hx.inv.2.2.2.2.2.2.1
  obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := hx.bound ht n0 (b := 0) (by omega)
  obtain ⟨wr, tr, fr, er⟩ := hx.writeR
  obtain ⟨R1, e1⟩ := hx.toOk.foldR (some a)
  obtain ⟨R2, e2⟩ := hx.toOk.liveR (some a)
  obtain ⟨R3, e3⟩ := hx.toOk.groupFR (some a)
  obtain ⟨R4, e4⟩ := wr (some a)
  obtain ⟨R5, e5⟩ := fr (some a)
  obtain ⟨R6, e6⟩ := er (some a)
  obtain ⟨R7, e7⟩ := tr (some a)
  obtain ⟨a0, a1, a2, a3, a4, a5, -⟩ := e1 _ _ h.body.mem
  obtain ⟨a6, -⟩ := e2 _ _ h.body.mem
  obtain ⟨a7, -⟩ := e3 _ _ h.body.mem
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, -⟩ := e4 _ _ h.body.mem
  obtain ⟨d0, d1, -⟩ := e5 _ _ h.body.mem
  obtain ⟨-, d3, -⟩ := e6 _ _ h.body.mem
  obtain ⟨d4, -⟩ := e7 _ _ h.body.mem
  let rs : List (BitVec 64 × Nat) := [(x.B, x.F), (x.E.fold, 80), (x.E.liveP, 8), (x.E.groupF, 8), (x.E.write, 64), (T.fromP, 16), (T.eqV, 24), (T.toP, 8)]
  have W1 : Win (x.rd bs) (x.wr bs) st.data.dmem rs [1, 2, 3, 4, 5, 6, 7] :=
    h.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F), (.fix, x.E.fold, 80), (.fix, x.E.liveP, 8), (.fix, x.E.groupF, 8), (.fix, x.E.write, 64), (.fix, T.fromP, 16),
      (.fix, T.eqV, 24), (.fix, T.toP, 8)]) ⟨hx.toOk.locR, R1, R2, R3, R4, R5, R6, R7, trivial⟩ rfl
  let E := wenv st.data rs [1, 2, 3, 4, 5, 6, 7] 0
  have pt : ∀ {r o n : Nat} {b v : BitVec 64}, rs[r]? = some (b, n) → WordAt st.data.dmem (b + BitVec.ofNat 64 o) 8 v.toNat → (Sym.load r o 8).eval E = v + BitVec.ofInt 64 0 :=
    fun {r o n b v} hr h ↦ (ldW (env := E) (r := r) (b := b) (by show ((rs[r]?).map (·.1)).getD 0 = b; rw [hr]; rfl) h).trans (ptr0 _).symm
  have hm : Match E s81 st.data := match_ofMachine_ro ⟨hx.hF.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨h.rsp, h.rbp.trans (ptr0 _).symm, trivial⟩ trivial trivial
    ⟨pt (r := 1) rfl a1, pt (r := 1) rfl a2, pt (r := 1) rfl a3, pt (r := 4) rfl c2, pt (r := 4) rfl c1, pt (r := 4) rfl c0, trivial⟩
  -- the numbers
  have eL : ((Sym.load 2 0 8).eval E).toNat = x.M.live := loadN (r := 2) rfl a6
  have eG : ((Sym.load 3 0 8).eval E).toNat = x.M.group := loadN (r := 3) rfl a7
  have eM : ((Sym.load 5 0 8).eval E).toNat = W.fromM := loadN (r := 5) rfl d0
  have tl : t % x.M.tasks < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mod_lt _ n1) (by omega)
  have sl : x.M.seg t < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by have := hx.toOk.task_lt ht; omega)
  have eS : ((Sym.reg .rsi).eval E).toNat = t % x.M.tasks := (congrArg _ h.rsi).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt tl))
  have eA : ((Sym.reg .rax).eval E).toNat = x.M.seg t := (congrArg _ h.rax).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt sl))
  have e14 : ((Sym.reg .r14).eval E).toNat = 4800 * x.M.group := (congrArg _ h.r14).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  have er0 : x.M.group * (t % x.M.tasks) = x.M.r0 t := rfl
  have eR : ((Sym.bin .mul .W64 (.load 3 0 8) (.reg .rsi)).eval E).toNat = x.M.r0 t := by rw [tn_mul, eG, eS, er0]; omega
  have en : (nT.eval E).toNat = x.M.n t := by
    unfold nT
    rw [tn_ite, cv_ult, tn_sub, eR, eG, eL]
    have : x.M.n t = min (x.M.live - x.M.r0 t) x.M.group := rfl
    simp only [decide_eq_true_eq]
    split <;> omega
  have vn : nT.eval E = BitVec.ofNat 64 (x.M.n t) := BitVec.eq_of_toNat_eq (by rw [en, BitVec.toNat_ofNat]; omega)
  have eN := end_val en n0 (by omega)
  have r64 : x.M.r0 t < 2 ^ 64 := by omega
  refine W1.walk hx.toOk.lift hp w81 (ret := 0) hpc hm (by ats) ⟨fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ .done _ ⟨h3, ?_⟩, trivial⟩
  · replace cc : CondsOk E _ := cc
    ev [eL, eG, eS, er0, e14] at cc
    split_ifs at cc <;> omega
  · have cc : (SBool.cmp .ult .W64 (.bin .mul .W64 nT (.lit 4800)) (.lit 4800)).eval E = true := cc.1
    rw [cv_ult, tn_mul, en, tn_lit, decide_eq_true_eq] at cc
    have n4 : x.M.n t ≤ 4 := by omega
    exact absurd cc (few_not n0 n4)
  · replace cc : CondsOk E _ := cc
    ev [eL, eG, eS, er0, e14, eM] at cc
    omega
  -- at the first row's head
  have hF := hx.hF
  have sav : ∀ {o : Nat} {y : Sym} {v : BitVec 64}, o + 8 ≤ 1472 → wrote8 w81.S3 0 o = true → wroteS w81.S3 0 o = y → y.eval E = v →
      WordAt s.data.dmem (x.B + BitVec.ofNat 64 o) 8 v.toNat := fun ho hw hy hv ↦
    stored h1 (r := 0) (b := x.B) (n := x.F) rfl (by omega) (wrote8_at hw) (by rw [hy]; exact hv)
  have num : ∀ {y : Sym} {n : Nat}, (y.eval E).toNat = n → n < 2 ^ 64 → y.eval E = BitVec.ofNat 64 n := fun h hn ↦ BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn])
  have wd : ∀ {r o n : Nat} {b v : BitVec 64}, rs[r]? = some (b, n) → WordAt st.data.dmem (b + BitVec.ofNat 64 o) 8 v.toNat → (Sym.load r o 8).eval E = v := fun hr h ↦ (pt hr h).trans (ptr0 _)
  obtain ⟨m1, m2⟩ := h.body.walk hx.toOk hb (Nat.le_of_lt ht) (l' := lLoop x a) (rs := [(.fix, x.E.fold, 80), (.fix, x.E.liveP, 8), (.fix, x.E.groupF, 8), (.fix, x.E.write, 64),
    (.fix, T.fromP, 16), (.fix, T.eqV, 24), (.fix, T.toP, 8)]) ⟨hx.toOk.locR, R1, R2, R3, R4, R5, R6, R7, trivial⟩ W1.wf h1
    (lim := [(0, 8, 24), (0, 32, 56), (0, 136, 152), (0, 168, 184), (0, 200, 216)]) (by decide +kernel) (by rw [hF]; rfl) (fun _ h ↦ h)
    (by rw [hF]; simp [lLoop]) (fun κ hκ ↦ by rw [hF]; cases κ <;> first | rfl | exact absurd rfl hκ)
  have B1 : Mem x (some a) (lTask x W T a t) s.data.dmem := by
    have w0 := m1.mem.words
    refine { m1.mem with words := fun w hw ↦ ?_ }
    simp only [lTask, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sav (o := 8) (y := .load 4 48 8) (by decide) (by decide +kernel) (by decide +kernel) (num (loadN (r := 4) rfl c6) b6)
    · exact sav (o := 16) (y := .load 4 32 8) (by decide) (by decide +kernel) (by decide +kernel) (num (loadN (r := 4) rfl c4) b5)
    · exact w0 (24, a) (by simp [lLoop])
    · exact sav (o := 32) (y := nT) (by decide) (by decide +kernel) (by decide +kernel) vn
    · exact sav (o := 40) (y := .load 4 40 8) (by decide) (by decide +kernel) (by decide +kernel) (wd (r := 4) rfl c5)
    · exact sav (o := 48) (y := .load 4 24 8) (by decide) (by decide +kernel) (by decide +kernel) (wd (r := 4) rfl c3)
    · exact w0 (128, x.E.fold) (by simp [lLoop])
    · exact sav (o := 136) (y := .load 1 16 8) (by decide) (by decide +kernel) (by decide +kernel) (wd (r := 1) rfl a2)
    · exact sav (o := 144) (y := .load 4 8 8) (by decide) (by decide +kernel) (by decide +kernel) (wd (r := 4) rfl c1)
    · exact w0 (152, _) (by simp [lLoop])
    · exact w0 (160, _) (by simp [lLoop])
    · exact sav (o := 168) (y := .reg .rax) (by decide) (by decide +kernel) (by decide +kernel) h.rax
    · exact sav (o := 176) (y := .reg .r15) (by decide) (by decide +kernel) (by decide +kernel) h.r15
    · exact w0 (184, _) (by simp [lLoop])
    · exact w0 (192, _) (by simp [lLoop])
    · exact sav (o := 200) (y := .load 1 8 8) (by decide) (by decide +kernel) (by decide +kernel) (wd (r := 1) rfl a1)
    · exact sav (o := 208) (y := .reg .rsi) (by decide) (by decide +kernel) (by decide +kernel) h.rsi
  have la : (Sym.load 0 24 8).eval E = a := h.body.mem.load (v := a) (by simp [lLoop])
  refine ⟨(h1.regs .rsp (.ptr 0 8) (by decide +kernel)).trans rfl, h1.df.trans h.df, ⟨B1, m1.slot, m1.tab⟩, fun i hi ↦ absurd hi (by omega),
    (h1.regs .r14 (.load 4 56 8) (by decide +kernel)).trans (wd (r := 4) rfl c7), (h1.regs .rsi (.load 6 16 8) (by decide +kernel)).trans (ld (b := T.eqV) rfl d3),
    (h1.regs .rcx (.load 5 0 8) (by decide +kernel)).trans (ld (b := T.fromP) rfl d0), (h1.regs .r13 (.load 5 8 8) (by decide +kernel)).trans (ld (b := T.fromP) rfl d1), ?_,
    (h1.regs .r11 (.load 0 24 8) (by decide +kernel)).trans (la.trans (BitVec.add_zero _).symm), ?_⟩
  · -- the row's number in the layout `to`
    have e1 : x.M.seg t = P.seg t := by rw [hx.hM]; rfl
    have e2 : x.M.r0 t = P.r0 t := by rw [hx.hM]; rfl
    have eT : ((Sym.load 7 0 8).eval E).toNat = W.toM := loadN (r := 7) rfl d4
    have hv : rowV W P t 0 = W.toM * x.M.seg t + x.M.r0 t := by rw [e1, e2]; rfl
    have hlt : rowV W P t 0 < 2 ^ 64 := by
      have : rowU W P t 0 0 = W.nE * rowV W P t 0 := rfl
      have := Nat.le_mul_of_pos_left (rowV W P t 0) (show 0 < W.nE by omega)
      omega
    have hmul : ((Sym.bin .mul .W64 (.load 7 0 8) (.reg .rax)).eval E).toNat = W.toM * x.M.seg t := by rw [tn_mul, eT, eA]; exact Nat.mod_eq_of_lt (by omega)
    refine (h1.regs .r15 (.bin .add .W64 (.bin .mul .W64 (.load 3 0 8) (.reg .rsi)) (.bin .mul .W64 (.load 7 0 8) (.reg .rax))) (by decide +kernel)).trans (num ?_ hlt)
    rw [tn_add, hmul, eR, hv, Nat.add_comm]
    exact Nat.mod_eq_of_lt (by omega)
  · refine (h1.regs .rbp (.bin .add .W64 (.load 0 24 8) endT) (by decide +kernel)).trans ?_
    show (Sym.bin .add .W64 (.load 0 24 8) endT).eval E = _
    rw [show ∀ y z : Sym, (Sym.bin .add .W64 y z).eval E = y.eval E + z.eval E from fun _ _ ↦ by simp only [Sym.eval, BinOp.apply, low_W64, ext_W64], la, eN]

/-- **After the last row**: the task's registers from the locals. -/
theorem after_go (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht : t < x.c.stop) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 829))
    (h : RowSt x P W T a v t (x.M.n t) st.data) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 838) ∧ QuadSt x P W T a v t s.data ∧ reg s.data .rax = BitVec.ofNat 64 (x.M.seg t) ∧
      reg s.data .rcx = BitVec.ofNat 64 x.M.group) st := by
  obtain ⟨R1, e1⟩ := hx.toOk.groupFR (some a)
  obtain ⟨a1, -⟩ := e1 _ _ h.body.mem
  have W1 : Win (x.rd bs) (x.wr bs) st.data.dmem [(x.B, x.F), (x.E.groupF, 8)] [1] :=
    h.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F), (.fix, x.E.groupF, 8)]) ⟨hx.toOk.locR, R1, trivial⟩ rfl
  have hm : Match (wenv st.data [(x.B, x.F), (x.E.groupF, 8)] [1] 0) s829 st.data := match_ofMachine_ro ⟨hx.hF.symm, rfl, trivial⟩ ⟨h.rsp, trivial⟩ trivial trivial
    ⟨(h.body.mem.load (v := x.E.groupF) (by simp [lTask])).trans (ptr0 _).symm, trivial⟩
  have l : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ lTask x W T a t → (Sym.load 0 o 8).eval (wenv st.data [(x.B, x.F), (x.E.groupF, 8)] [1] 0) = v := fun h' ↦ h.body.mem.load h'
  refine W1.walk hx.toOk.lift hp w829 (ret := 0) hpc hm (by ats) ⟨fun s ⟨h1, _, h3⟩ ↦ .done _ ⟨h3, ?_, (h1.regs .rax (.load 0 168 8) (by decide +kernel)).trans (l (by simp [lTask])),
    (h1.regs .rcx (.load 1 0 8) (by decide +kernel)).trans (ld (b := x.E.groupF) rfl a1)⟩, trivial⟩
  have q := quiet W1.wf h1 (by decide +kernel)
  exact ⟨(h1.regs .rsp (.ptr 0 8) (by decide +kernel)).trans rfl, h1.df.trans h.df, h.body.same hx.toOk (Nat.le_of_lt ht) q, h.buf.agree hx.toOk (hx.toOk.task ht).2.2.2.2.1 fun p _ ↦ q p,
    (h1.regs .rbp (.load 0 128 8) (by decide +kernel)).trans (l (by simp [lTask])), (h1.regs .r13 (.load 0 160 8) (by decide +kernel)).trans (l (by simp [lTask])),
    (h1.regs .r14 (.load 0 152 8) (by decide +kernel)).trans (l (by simp [lTask])), (h1.regs .r15 (.load 0 176 8) (by decide +kernel)).trans (l (by simp [lTask]))⟩

/-- **From the task's head to its rows in the buffer.** -/
theorem write_go (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht : t < x.c.stop) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 61))
    (h : TaskSt x a v t st.data) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 838) ∧ QuadSt x P W T a v t s.data ∧ reg s.data .rax = BitVec.ofNat 64 (x.M.seg t) ∧
      reg s.data .rcx = BitVec.ofNat 64 x.M.group) st :=
  (tdiv_go hx hb hp ht hpc h).bindR fun _ ⟨p1, h1⟩ ↦ (rows0_go hx hb hp ht p1 h1).bindR fun _ ⟨p2, h2⟩ ↦
    (rows_go hx hb hp ht (x.M.n t) 0 rfl (hx.toOk.task ht).2.2.2.1 p2 h2).bindR fun _ ⟨p3, h3⟩ ↦ after_go hx hb hp ht p3 h3

end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
