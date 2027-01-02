module

public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.PickGo
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure12
public meta import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.ClaimWalks
import ProverAsm.Heavy

/-!
# `Round::fold`'s pass closure: a task's rows (x86-64)

`rowJob`: row `j` of the task as a job of `fold_row`. `row_go`: from `fold_row`'s start to the next row's head, or past the last row; `rows_go`: all rows of the task, so the
slot's buffer has them (`BufRows`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.FoldPass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure12
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off ldW ld ptr0)
open ProverX64V3Clmul.KeccakGkr.Value (Win Win.walk Win.byte)

@[expose] public section

/-- Row `j` of the task `t`, as `fold_row`'s job. -/
def rowJob (x : Cx) (P : PassModel) (W : FoldModel) (T : FoldEnv) (a : BitVec 64) (t j : Nat) : RowFold where
  N := W.nE - 1
  B := x.B
  lo := rowPtr x W T (rowU W P t j 0)
  D := a + BitVec.ofNat 64 (38400 * j)
  rw b := rowPtr x W T (rowU W P t j (b + 1))
  F := P.F
  L := W.rowAt P.pads (rowU W P t j 0)
  R b := W.rowAt P.pads (rowU W P t j (b + 1))
  E b := W.eqw (b + 1)

end

sym_walk w132 := run code jt cuts 132 frS

public section

variable [Host] {k : Nat} {x : Cx} {P : PassModel} {W : FoldModel} {T : FoldEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ} {t j : Nat}

/-- The row that `fold_row` writes is the model's. -/
theorem rowJob_out (hx : FOk x P W T slots dst) (w : Nat) : (rowJob x P W T a t j).out w = x.M.row t j w := by
  rw [hx.hM]; rfl

/-- What `fold_row` reads of the claim's memory besides the rows: the field and the weights. -/
theorem FOk.const (hx : FOk x P W T slots dst) {p : Option (BitVec 64)} {l : List (Nat × BitVec 64)} {d : DataMem} (h : Mem x p l d) :
    (rowJob x P W T a t j).Const x.R.fp T.eqs d ∧ Rg x p (.fix, x.R.fp, 96) ∧ Rg x p (.fix, T.eqs, 24 * W.nE) := by
  obtain ⟨-, -, -, -, -, -, i7, -, i9, -, -, -, -, -, i15, -⟩ := hx.inv
  obtain ⟨-, -, -, -, -, -, -, ⟨-, -, g3, g4, -⟩, -⟩ := hx.inp.round
  have hM : x.M.F = P.F := by rw [hx.hM]; rfl
  have fm : (x.R.fp, 96) ∈ x.R.reads := List.mem_append_right _ (by simp)
  have fw : NoWrap x.R.fp 96 := hx.inp.noWrap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ fm
  have fr : ∀ i < 96, PassRd x.E x.R x.WRd (x.R.fp + BitVec.ofNat 64 i) := fun i hi ↦ reads_rd fm (LibcWitness.inRange_ofNat hi (show 96 ≤ 2 ^ 64 by decide))
  have er : ∀ i < 24 * W.nE, PassRd x.E x.R x.WRd (T.eqs + BitVec.ofNat 64 i) := fun i hi ↦
    hx.wr_rd (.inr (.inr (.inr (.inr (.inl (LibcWitness.inRange_ofNat hi (by omega)))))))
  refine ⟨⟨?_, fun k hk ↦ ?_, fun b hb m hm ↦ ?_⟩, rdR (by decide) fw fr, rdR (by omega) i15 er⟩
  · have := h.rd hx.toOk g4 fun i hi ↦ by rw [show (88#64 : BitVec 64) = BitVec.ofNat 64 88 from rfl, add_off]; exact fr _ (by omega)
    rw [hM] at this
    exact this
  · have := h.rd hx.toOk (g3.2 k hk) fun i hi ↦ by rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, add_off, add_off]; exact fr _ (by omega)
    rw [hM, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, add_off] at this
    exact this
  · have hb : b < W.nE - 1 := hb
    have := h.rd hx.toOk (i9 (b + 1) (by omega) m hm) fun i hi ↦ by rw [add_off]; exact er _ (by omega)
    rw [show 24 * (b + 1) + 8 * m = 24 * b + 24 + 8 * m by omega] at this
    exact this

/-- **The row folded.** -/
theorem fold_at (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht : t < x.c.stop) (hj : j < x.M.n t) {st : MachineState} (h : AtFold x P W T a v k t j st) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 132) ∧ (rowJob x P W T a t j).Left st.data s.data) st := by
  obtain ⟨hR, hbx, hN⟩ := h
  have hg := (hx.toOk.task ht).2.2.2.2.1
  have hE := hx.inv.2.2.2.2.2.2.1
  have hbuf := (bufBytes_pos hx.toOk).2
  have bufR := hb.bufR hx.toOk
  have hjb : 38400 * j + 38400 ≤ bufBytes x.M := by
    have : 38400 * (j + 1) ≤ 38400 * x.M.group := Nat.mul_le_mul_left _ (by omega)
    show _ ≤ 38400 * x.M.group
    omega
  have dR : Rg x (some a) (.buf, a + BitVec.ofNat 64 (38400 * j), 38400) := bufR.sub (by decide) hjb
  have z : ∀ y : BitVec 64, y + BitVec.ofNat 64 0 = y := BitVec.add_zero
  have rowR : ∀ b < W.nE, Rg x (some a) (.fix, rowPtr x W T (rowU W P t j b) + BitVec.ofNat 64 0, 38400) := fun b hb' ↦ by rw [z]; exact (hx.row ht hj hb').1
  have dR0 : Rg x (some a) (.buf, a + BitVec.ofNat 64 (38400 * j) + BitVec.ofNat 64 0, 38400) := by rw [z]; exact dR
  have locR : Rg x (some a) (.loc, x.B, 1472) := by have := hx.toOk.locR (p := some a); rwa [hx.hF] at this
  obtain ⟨cC, fR, eR⟩ := hx.const (a := a) (t := t) (j := j) hR.body.mem
  have hB : x.B.toNat % 16 = 8 := hx.bAl
  have S0 : Start (rowJob x P W T a t j) st.data := ⟨hR.rsp, hbx, hR.r11, ⟨fun w hw ↦ (hx.row ht hj (by omega)).2 hR.body.mem w hw,
    fun b hb' w hw ↦ (hx.row ht hj (by show b + 1 < _; have : b < W.nE - 1 := hb'; omega)).2 hR.body.mem w hw⟩⟩
  rcases hN with ⟨h2, hpc, hax⟩ | ⟨h4, hpc, h8, h10, hax, h12⟩
  · have hN : (rowJob x P W T a t j).N = 1 := by show W.nE - 1 = 1; omega
    have er : (rowJob x P W T a t j).regs 0 38400 = [(x.B, 1472), (rowPtr x W T (rowU W P t j 0) + BitVec.ofNat 64 0, 38400),
        (rowPtr x W T (rowU W P t j 1) + BitVec.ofNat 64 0, 38400), (a + BitVec.ofNat 64 (38400 * j) + BitVec.ofNat 64 0, 38400)] := by rw [RowFold.regs, hN]; rfl
    obtain ⟨vR, vW⟩ := hx.eqV (p := some a)
    have eR : Rg x (some a) (.fix, T.eqs, 48) := by rw [h2] at eR; exact eR
    have W0 := hR.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, 1472), (.fix, rowPtr x W T (rowU W P t j 0) + BitVec.ofNat 64 0, 38400),
      (.fix, rowPtr x W T (rowU W P t j 1) + BitVec.ofNat 64 0, 38400), (.buf, a + BitVec.ofNat 64 (38400 * j) + BitVec.ofNat 64 0, 38400)]) (ro := [1, 2])
      ⟨locR, rowR 0 (by omega), rowR 1 (by omega), dR0, trivial⟩ rfl
    have W1 := hR.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, 1472), (.fix, T.eqV + BitVec.ofNat 64 8, 8), (.fix, T.eqs, 48), (.fix, x.R.fp, 96)]) (ro := [1, 2, 3])
      ⟨locR, vR.sub (by decide) (by decide), eR, fR, trivial⟩ rfl
    exact fold1_go (J := rowJob x P W T a t j) hp hx.toOk.lift hN hpc (by rw [er, hN]; exact W0) (vp := T.eqV) W1 S0 hB hR.r14 hax cC
      (hR.body.mem.words (144, T.eqV) (by simp [lTask])) (vW hR.body.mem)
  · have hN : (rowJob x P W T a t j).N = 3 := by show W.nE - 1 = 3; omega
    have er : (rowJob x P W T a t j).regs 0 38400 = [(x.B, 1472), (rowPtr x W T (rowU W P t j 0) + BitVec.ofNat 64 0, 38400),
        (rowPtr x W T (rowU W P t j 1) + BitVec.ofNat 64 0, 38400), (rowPtr x W T (rowU W P t j 2) + BitVec.ofNat 64 0, 38400),
        (rowPtr x W T (rowU W P t j 3) + BitVec.ofNat 64 0, 38400), (a + BitVec.ofNat 64 (38400 * j) + BitVec.ofNat 64 0, 38400)] := by rw [RowFold.regs, hN]; rfl
    have eR : Rg x (some a) (.fix, T.eqs, 96) := by rw [h4] at eR; exact eR
    have W0 := hR.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, 1472), (.fix, rowPtr x W T (rowU W P t j 0) + BitVec.ofNat 64 0, 38400),
      (.fix, rowPtr x W T (rowU W P t j 1) + BitVec.ofNat 64 0, 38400), (.fix, rowPtr x W T (rowU W P t j 2) + BitVec.ofNat 64 0, 38400),
      (.fix, rowPtr x W T (rowU W P t j 3) + BitVec.ofNat 64 0, 38400), (.buf, a + BitVec.ofNat 64 (38400 * j) + BitVec.ofNat 64 0, 38400)]) (ro := [1, 2, 3, 4])
      ⟨locR, rowR 0 (by omega), rowR 1 (by omega), rowR 2 (by omega), rowR 3 (by omega), dR0, trivial⟩ rfl
    have W1 := hR.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, 1472), (.fix, T.eqs, 96), (.fix, x.R.fp, 96)]) (ro := [1, 2]) ⟨locR, eR, fR, trivial⟩ rfl
    exact fold3_go (J := rowJob x P W T a t j) hp hx.toOk.lift hN hpc (by rw [er, hN]; exact W0) W1 S0 hB hR.r14 h12 h8 h10 hax cC

/-- **What the fold of row `j` leaves**: the body, and one more row in the buffer. -/
theorem left_row (hx : FOk x P W T slots dst) (hb : Buf x bs a) (ht : t < x.c.stop) (hj : j < x.M.n t) {m m' : MachineData} (hR : RowSt x P W T a v t j m)
    (L1 : (rowJob x P W T a t j).Left m m') : Body x a (lTask x W T a t) v t m'.dmem ∧ BufRows x a t (j + 1) m'.dmem := by
  have hg := (hx.toOk.task ht).2.2.2.2.1
  have hbuf := (bufBytes_pos hx.toOk).2
  have hjb : 38400 * j + 38400 ≤ bufBytes x.M := by
    have : 38400 * (j + 1) ≤ 38400 * x.M.group := Nat.mul_le_mul_left _ (by omega)
    show _ ≤ 38400 * x.M.group
    omega
  have dR : Rg x (some a) (.buf, a + BitVec.ofNat 64 (38400 * j), 38400) := (hb.bufR hx.toOk).sub (by decide) hjb
  have locR : Rg x (some a) (.loc, x.B, 1472) := by have := hx.toOk.locR (p := some a); rwa [hx.hF] at this
  have nl := hx.toOk.loc_nw
  rw [hx.hF] at nl
  have kind : ∀ κ, κ ≠ .loc → κ ≠ .buf → ∀ q, x.In (some a) κ q → m'.dmem.get? q = m.dmem.get? q := fun κ h1 h2 q hq ↦ L1.same q fun hw ↦ by
    rcases hw with hw | ⟨i, hi, rfl⟩
    · exact h2 (hx.toOk.one hb.opt hq (dR.in hw))
    · exact h1 (hx.toOk.one hb.opt hq (locR.2.2 i (by show i < 1472; omega)))
  have loc : ∀ o, o + 8 ≤ 56 ∨ 80 ≤ o ∧ o + 8 ≤ 216 → ∀ i < 8, m'.dmem.get? (x.B + BitVec.ofNat 64 (o + i)) = m.dmem.get? (x.B + BitVec.ofNat 64 (o + i)) := fun o ho i hi ↦
    L1.same _ fun hw ↦ by
      rcases hw with hw | ⟨i', hi', e⟩
      · have := hx.toOk.one hb.opt (dR.in hw) (locR.2.2 (o + i) (by show o + i < 1472; omega)); cases this
      · have e := congrArg BitVec.toNat e
        unfold NoWrap at nl
        have e : (x.B + BitVec.ofNat 64 (o + i)).toNat = (x.B + BitVec.ofNat 64 i').toNat := e
        rw [Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at e
        omega
  have hmem : Mem x (some a) (lTask x W T a t) m'.dmem := hR.body.mem.step L1.kept (fun κ hκ ↦ kind κ (by rcases hκ with rfl | rfl <;> decide) (by rcases hκ with rfl | rfl <;> decide))
    (fun _ h ↦ h) fun w hw i hi ↦ loc w.1 (by
      have : ∀ o ∈ (lTask x W T a t).map (·.1), o + 8 ≤ 56 ∨ 80 ≤ o ∧ o + 8 ≤ 216 := by show ∀ o ∈ [8, 16, 24, 32, 40, 48, 128, 136, 144, 152, 160, 168, 176, 184, 192, 200, 208], _; decide
      exact this _ (List.mem_map_of_mem hw)) i hi
  have hbody : Body x a (lTask x W T a t) v t m'.dmem := ⟨hmem, hR.body.slot.agree hx.toOk (kind .slot (by decide) (by decide)),
    hR.body.tab.agree hx.toOk (Nat.le_of_lt ht) (kind .tab (by decide) (by decide))⟩
  have hrows : BufRows x a t (j + 1) m'.dmem := fun i hi w hw ↦ by
    have na : a.toNat + bufBytes x.M ≤ 2 ^ 64 := hb.noWrap
    by_cases hij : i = j
    · subst hij
      have := L1.out w hw
      rw [rowJob_out hx] at this
      rw [← add_off]
      exact this
    · refine (hR.buf i (by omega) w hw).of_agree fun o ho ↦ L1.same _ fun hq ↦ ?_
      rcases hq with hq | ⟨i', hi', e⟩
      · have hq := (Sym.inRange_iff dR.2.1).1 hq
        have hq : (a + BitVec.ofNat 64 (38400 * j)).toNat ≤ _ ∧ _ := hq
        rw [add_off, Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at hq
        omega
      · have h1 := buf_in hx.toOk (a := a) (i := i) (w := w) (o := o) (by omega) hw ho
        rw [e] at h1
        have := hx.toOk.one hb.opt h1 (locR.2.2 i' (by show i' < 1472; omega)); cases this
  exact ⟨hbody, hrows⟩

omit [Host] in
/-- Two places of a buffer are the same only at the same offset. -/
theorem off_eq {p q : Nat} (hp : p ≤ 153600) (hq : q ≤ 153600) : (a + BitVec.ofNat 64 p).toNat = (a + BitVec.ofNat 64 q).toNat ↔ p = q :=
  ⟨fun h ↦ SlotSlices.ofNat_inj (by omega) (by omega) ((BitVec.add_right_inj a).1 (BitVec.eq_of_toNat_eq h)), fun h ↦ by rw [h]⟩

/-- **From `fold_row`'s start to the next row's head**, or past the last row. -/
theorem row_go (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht : t < x.c.stop) (hj : j < x.M.n t) {st : MachineState} (h : AtFold x P W T a v k t j st) :
    Eventually (x.tr bs) (fun s ↦ RowSt x P W T a v t (j + 1) s.data ∧ (j + 1 < x.M.n t ∧ s.pc = Host.addrOf (k + 137) ∨ j + 1 = x.M.n t ∧ s.pc = Host.addrOf (k + 829))) st := by
  obtain ⟨hR, -⟩ := id h
  refine (fold_at hx hb hp ht hj h).bindR fun s1 ⟨p1, L1⟩ ↦ ?_
  obtain ⟨hbody, hrows⟩ := left_row hx hb ht hj hR L1
  have hmem := hbody.mem
  have hg := (hx.toOk.task ht).2.2.2.2.1
  have hbuf := (bufBytes_pos hx.toOk).2
  have rg : ∀ r, r ∉ foldRegs → reg s1.data r = reg st.data r := L1.regs
  have hrsp : rspOf s1.data = x.B + 8#64 := (rg .rsp (by simp [foldRegs])).trans hR.rsp
  -- the loop's counters
  have W1 : Win (x.rd bs) (x.wr bs) s1.data.dmem [(x.B, x.F)] [] := hmem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F)]) ⟨hx.toOk.locR, trivial⟩ rfl
  have hm : Match (wenv s1.data [(x.B, x.F)] [] 0) frS s1.data := frM hx hrsp
  have hbuf' : 38400 * x.M.n t ≤ 153600 := by
    have : 38400 * x.M.n t ≤ 38400 * x.M.group := Nat.mul_le_mul_left _ hg
    have : 38400 * x.M.group ≤ 153600 := hbuf
    omega
  have e11 : (Sym.bin .add .W64 (.lit 38400) (.reg .r11)).eval (wenv s1.data [(x.B, x.F)] [] 0) = a + BitVec.ofNat 64 (38400 * (j + 1)) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show BitVec.ofNat 64 38400 + reg s1.data .r11 = _
    rw [rg .r11 (by simp [foldRegs]), hR.r11, BitVec.add_comm, add_off, Nat.mul_succ]
  have c : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 38400) (.reg .r11)) (.reg .rbp)).eval (wenv s1.data [(x.B, x.F)] [] 0) = decide (j + 1 = x.M.n t) := by
    rw [cv_eq, e11, show (Sym.reg .rbp).eval (wenv s1.data [(x.B, x.F)] [] 0) = _ from (rg .rbp (by simp [foldRegs])).trans hR.rbp]
    have h1 : 38400 * (j + 1) ≤ 38400 * x.M.n t := Nat.mul_le_mul_left _ hj
    exact decide_eq_decide.2 ((off_eq (Nat.le_trans h1 hbuf') hbuf').trans (Nat.mul_right_inj (by decide)))
  have fin : ∀ {s : MachineState}, Match (wenv s1.data [(x.B, x.F)] [] 0) w132.S0 s.data → RowSt x P W T a v t (j + 1) s.data := fun {s} h1 ↦ by
    have q := quiet W1.wf h1 (by decide +kernel)
    have st' := stays_at h1 (L := [.r14, .rsi, .rcx, .r13, .rbp]) (by decide +kernel)
    have e : ∀ r ∈ [Reg64.r14, .rsi, .rcx, .r13, .rbp], reg s.data r = reg st.data r := fun r hr ↦ (st' r hr).trans (rg r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [foldRegs]))
    refine ⟨(h1.regs .rsp (.ptr 0 8) (by decide +kernel)).trans rfl, h1.df.trans (L1.df.trans hR.df), hbody.same hx.toOk (Nat.le_of_lt ht) q, hrows.agree hx.toOk (by omega) fun p _ ↦ q p,
      (e _ (by simp)).trans hR.r14, (e _ (by simp)).trans hR.rsi, (e _ (by simp)).trans hR.rcx, (e _ (by simp)).trans hR.r13, ?_,
      (h1.regs .r11 _ (by decide +kernel)).trans e11, (e _ (by simp)).trans hR.rbp⟩
    refine (h1.regs .r15 (.bin .add .W64 (.reg .r15) (.lit 1)) (by decide +kernel)).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show reg s1.data .r15 + BitVec.ofNat 64 1 = _
    rw [rg .r15 (by simp [foldRegs]), hR.r15, ← BitVec.ofNat_add, show rowV W P t j + 1 = rowV W P t (j + 1) from rfl]
  refine W1.walk hx.toOk.lift hp w132 (ret := 0) p1 hm (by ats) ⟨fun s ⟨h1, c1, h3⟩ ↦ .done _ ⟨fin h1, .inr ⟨of_decide_eq_true (c.symm.trans c1.1), h3⟩⟩,
    fun s ⟨h1, c1, h3⟩ ↦ .done _ ⟨fin h1, .inl ⟨?_, h3⟩⟩, trivial⟩
  have := of_decide_eq_false (c.symm.trans c1.1)
  omega

/-- **All rows of the task**: from the first row's head past the last row. -/
theorem rows_go (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht : t < x.c.stop) : ∀ (i j : Nat), i + j = x.M.n t → 0 < i → ∀ {st : MachineState},
    st.pc = Host.addrOf (k + 137) → RowSt x P W T a v t j st.data → Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 829) ∧ RowSt x P W T a v t (x.M.n t) s.data) st
  | 0, _, _, h0 => absurd h0 (by omega)
  | i + 1, j, hij, _ => fun hpc h ↦ (pick_go hx hb hp ht (by omega) hpc h).bindR fun _ h1 ↦ (row_go hx hb hp ht (by omega) h1).bindR fun s2 ⟨h2, p2⟩ ↦ by
    rcases p2 with ⟨hlt, p2⟩ | ⟨he, p2⟩
    · exact rows_go hx hb hp ht i (j + 1) (by omega) (by omega) p2 h2
    · exact .done _ ⟨p2, he ▸ h2⟩

end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
