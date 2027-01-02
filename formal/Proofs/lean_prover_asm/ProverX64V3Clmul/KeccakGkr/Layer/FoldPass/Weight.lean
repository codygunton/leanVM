module

public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.Quad
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure12
public meta import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.ClaimWalks
import ProverAsm.Heavy

/-!
# `Round::fold`'s pass closure: a task's quad added into the worker's sums (x86-64)

`weight_go`: from 948 to the return of `Round::add` (978). The call gets the four rows' slices and the task's weight on the stack; the slot then holds the sums with the task's quad
(`taskSums`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.FoldPass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure12
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverAsm.FieldE (F192)
open ProverX64V3Clmul.Field.Powers (F192At)
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (roundAddLabel AddSpecIn)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off ldW ld ptr0 at0)
open ProverX64V3Clmul.KeccakGkr.Value (Win Win.walk Win.byte stored)

@[expose] public section

/-- **After the task's quad is added** (978): the sums `v` with it, the task's segment in R12, its number there in RBX. -/
structure Added [Kraken.Labels] (x : Cx) (P : PassModel) (W : FoldModel) (T : FoldEnv) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t : Nat) (m : MachineData) : Prop extends
    QuadSt x P W T a v t m where
  r12 : reg m .r12 = BitVec.ofNat 64 (x.M.seg t)
  rbx : reg m .rbx = BitVec.ofNat 64 (t % x.M.tasks)

/-- Word `k` of an element. -/
def eltW (e : F192) (k : Nat) : BitVec 64 := [e.c0, e.c1, e.c2].getD k 0

end

sym_walk w948 := run code jt cuts 948 s948

public section

section
variable [Kraken.Labels] {x : Cx} {P : PassModel} {W : FoldModel} {T : FoldEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ} {t : Nat}

omit [Kraken.Labels] in
theorem keccakWord_iff {d : DataMem} {a w : BitVec 64} : KeccakF.WordAt d a w ↔ WordAt d a 8 w.toNat := by
  refine ⟨fun h ↦ wordAt_of_digits (by have := w.isLt; norm_num; exact this) fun i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · refine (h i (by simpa using hi)).trans ?_
    simp [Sym.byteOf, Nat.pow_mul]
  · have hi' : i < 8 := by simpa using hi
    refine (h.get? hi').trans ?_
    simp [Sym.byteOf, Nat.pow_mul]

omit [Kraken.Labels] in
/-- An element as three words. -/
theorem f192_iff {d : DataMem} {a : BitVec 64} {e : F192} : F192At d a e ↔ ∀ k < 3, WordAt d (a + BitVec.ofNat 64 (8 * k)) 8 (eltW e k).toNat := by
  have z : a + BitVec.ofNat 64 (8 * 0) = a := BitVec.add_zero a
  unfold F192At
  rw [keccakWord_iff, keccakWord_iff, keccakWord_iff]
  refine ⟨fun ⟨h0, h1, h2⟩ k hk ↦ ?_, fun h ↦ ⟨by have := h 0 (by decide); rwa [z] at this, h 1 (by decide), h 2 (by decide)⟩⟩
  interval_cases k
  · rw [z]; exact h0
  · exact h1
  · exact h2

/-- An address that is a multiple of `16` meets a walk's alignment fact. -/
theorem align16 {E : Env} {r o : Nat} {y : BitVec 64} (e : (Sym.ptr r (o : Int)).eval E = y) (h : y.toNat % 16 = 0) : ((alignFactAt r o 16).1.eval E).toNat < (alignFactAt r o 16).2 := by
  simp only [alignFactAt, Sym.eval, BinOp.apply] at e ⊢
  rw [e]
  simp [ext, low, Width.bits]
  rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem align32 {E : Env} {r o : Nat} {y : BitVec 64} (e : (Sym.ptr r (o : Int)).eval E = y) (h : y.toNat % 32 = 0) : ((alignFactAt r o 32).1.eval E).toNat < (alignFactAt r o 32).2 := by
  simp only [alignFactAt, Sym.eval, BinOp.apply] at e ⊢
  rw [e]
  simp [ext, low, Width.bits]
  rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **A row of the quad in memory**, of one kind that the claim does not write at the call. -/
theorem quad_row (hx : FOk x P W T slots dst) (hb : Buf x bs a) (ht : t < x.c.stop) {d : DataMem} {l : List (Nat × BitVec 64)} (hm : Mem x (some a) l d) (hB : BufRows x a t (x.M.n t) d)
    (i : Fin 4) : (∃ κ, (κ = .fix ∨ κ = .buf) ∧ Rg x (some a) (κ, qPtr x a t i, 38400)) ∧
      ∀ j < 4800, WordAt d (qPtr x a t i + BitVec.ofNat 64 (8 * j)) 8 (quadRow x.M t i j) := by
  obtain ⟨g1, g2⟩ := hx.inp.group
  have hp := hx.pad ht
  have m1 := Nat.mod_lt i.val g1
  unfold qPtr quadRow
  by_cases h : i.val % x.M.group < x.M.n t
  · rw [ite_eq_left h]
    refine ⟨⟨.buf, .inr rfl, (hb.bufR hx.toOk).sub (by decide) ?_⟩, fun j hj ↦ ?_⟩
    · have : 38400 * (i.val % x.M.group + 1) ≤ 38400 * x.M.group := Nat.mul_le_mul_left _ m1
      show _ ≤ 38400 * x.M.group
      omega
    · simp only [ite_eq_left h]
      rw [add_off, show 8 * (4800 * (i.val % x.M.group)) + 8 * j = 38400 * (i.val % x.M.group) + 8 * j by omega]
      exact hB _ h j hj
  · rw [ite_eq_right h]
    have nP : NoWrap x.E.pads (8 * x.E.nPads) := hx.inp.noWrap.2.2.2.2.2.2.2.2.2.2.2.2.1
    unfold NoWrap at nP
    have rd : ∀ i < 38400, PassRd x.E x.R x.WRd (x.E.pads + BitVec.ofNat 64 (8 * (4800 * x.M.seg t) + i)) := fun i hi ↦
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (LibcWitness.inRange_ofNat (by omega) (by omega))))))))))))))
    refine ⟨⟨.fix, .inl rfl, rdR (by decide) (by unfold NoWrap; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega) fun i hi ↦ by rw [add_off]; exact rd i hi⟩, fun j hj ↦ ?_⟩
    simp only [ite_eq_right h]
    have := hm.rd (n := 8) hx.toOk (hx.inp.pads (x.M.seg t * 4800 + j) (by omega)) fun i hi ↦ by
      rw [add_off, show 8 * (x.M.seg t * 4800 + j) + i = 8 * (4800 * x.M.seg t) + (8 * j + i) by omega]
      exact rd _ (by omega)
    rw [add_off, show 8 * (4800 * x.M.seg t) + 8 * j = 8 * (x.M.seg t * 4800 + j) by omega]
    exact this

/-- **The slot after its sums are written.** -/
theorem slot_sums {v' : Fin 8 → ℕ → ℕ} (hx : x.Ok (FoldInv x.E T W x.R)) {d d' : DataMem} (h : SlotAt x a v d) {p : Option (BitVec 64)}
    (hd : ∀ q, x.In p .slot q → ¬ InRange (sumsAddr x.L x.c.worker) 576 q → d'.get? q = d.get? q)
    (hn : ∀ n < 72, WordAt d' (sumsAddr x.L x.c.worker + BitVec.ofNat 64 (8 * n)) 8 (v' ⟨n / 9 % 8, Nat.mod_lt _ (by decide)⟩ (n % 9))) : SlotAt x a v' d' := by
  have hr := hx.rows
  have nw := (hx.slotR (p := none)).2.1
  have nw : x.sl.toNat + 640 ≤ 2 ^ 64 := nw
  have ln : ∀ {o : Nat}, o + 8 ≤ x.L.rowsOff + 24 → ∀ i < 8, d'.get? (slotAt x.L x.c.worker o + BitVec.ofNat 64 i) = d.get? (slotAt x.L x.c.worker o + BitVec.ofNat 64 i) := fun {o} ho i hi ↦
    hd _ (slotAt_line (by omega)) fun hq ↦ by
      have e1 : (x.sl + BitVec.ofNat 64 (o + i)).toNat = x.sl.toNat + (o + i) := Sym.toNat_add_ofNat _ _ (by omega)
      have e2 : (x.sl + BitVec.ofNat 64 (x.L.rowsOff + 24)).toNat = x.sl.toNat + (x.L.rowsOff + 24) := Sym.toNat_add_ofNat _ _ (by omega)
      have hq : InRange (x.sl + BitVec.ofNat 64 (x.L.rowsOff + 24)) 576 (x.sl + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := hq
      rw [add_off, Sym.inRange_iff (by rw [e2]; omega), e1, e2] at hq
      omega
  have z : slotAt x.L x.c.worker 0 = x.sl := BitVec.add_zero _
  obtain ⟨h1, h2, h3, h4⟩ := h.holds
  have hp : 8 * (preWords x.L).length ≤ x.L.rowsOff := by unfold preWords; rcases hr with hr | hr <;> simp [hr]
  refine ⟨?_, ?_, fun j hj ↦ (h1 j hj).of_agree (ln (by omega)), h2.of_agree (ln (by omega)), h3.of_agree (ln (by omega)), hn⟩
  · rw [← z, wordOf_congr (ln (by omega)), z]; exact h.full
  · rw [← h.ptr]
    unfold slotBuf Skip.wordAt
    rw [wordOf_congr (ln (by omega))]

/-- **The index of the task's weight.** -/
theorem weight_lt (hx : x.Ok (FoldInv x.E T W x.R)) (ht : t < x.c.stop) : x.M.groups * x.M.seg t + t % x.M.tasks < x.E.nEq ∧ 24 * x.E.nEq ≤ 2 ^ 64 ∧
    x.M.groups * x.M.seg t < 2 ^ 64 ∧ x.M.groups < 2 ^ 64 := by
  obtain ⟨s, -, -, -, -, n1, -⟩ := hx.task ht
  obtain ⟨-, l2, l3⟩ := hx.inp.lens
  have m := Nat.mod_lt t n1
  have h : x.M.groups * (x.M.seg t + 1) ≤ x.M.groups * x.M.segments := Nat.mul_le_mul_left _ s
  rw [Nat.mul_add, Nat.mul_one] at h
  have nw : NoWrap x.E.eqs (24 * x.E.nEq) := hx.inp.noWrap.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold NoWrap at nw
  omega

end

variable [Host] {k : Nat} {x : Cx} {P : PassModel} {W : FoldModel} {T : FoldEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ} {t : Nat}

/-- **The task's weight and quad, and the call of `Round::add`.** -/
theorem weight_go (hx : FOk x P W T slots dst) {v' : Fin 8 → ℕ → ℕ} (hv : v' = taskSums x.M v t) (hadd : AddSpecIn x.S') (hb : Buf x bs a) (hp : Placed code k) (ht : t < x.c.stop) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 948)) (h : Quad x P W T a v t st.data) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 978) ∧ Added x P W T a v' t s.data) st := by
  obtain ⟨s1, -, -, n0, ng, n1, n2, -, n3⟩ := hx.toOk.task ht
  obtain ⟨i1, i2, i3, i4⟩ := weight_lt hx.toOk ht
  have tm := Nat.mod_lt t n1
  have tl := hx.toOk.task_lt ht
  have sl : x.M.seg t ≤ t := Nat.div_le_self _ _
  generalize hi : x.M.groups * x.M.seg t + t % x.M.tasks = idx at i1
  have nwE : x.E.eqs.toNat + 24 * x.E.nEq ≤ 2 ^ 64 := hx.inp.noWrap.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨R1, e1⟩ := hx.toOk.foldR (some a)
  obtain ⟨R2, e2⟩ := hx.toOk.eqVR (some a)
  obtain ⟨R3, e3⟩ := hx.toOk.groupsR (some a)
  have erd : ∀ i < 24, PassRd x.E x.R x.WRd (x.E.eqs + BitVec.ofNat 64 (24 * idx + i)) := fun i hi ↦
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (LibcWitness.inRange_ofNat (by omega) (by omega)))))))))))))))
  have R4 : Rg x (some a) (.fix, x.E.eqs + BitVec.ofNat 64 (24 * idx), 24) :=
    rdR (by decide) (by unfold NoWrap; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega) fun i hi ↦ by rw [add_off]; exact erd i hi
  obtain ⟨-, -, -, -, -, -, -, a7, a8, -⟩ := e1 _ _ h.body.mem
  obtain ⟨b1, b2, -⟩ := e2 _ _ h.body.mem
  obtain ⟨c0, -⟩ := e3 _ _ h.body.mem
  have ew : ∀ k < 3, WordAt st.data.dmem (x.E.eqs + BitVec.ofNat 64 (24 * idx) + BitVec.ofNat 64 (8 * k)) 8 (eltW (x.M.eqs idx) k).toNat := fun k hk ↦
    h.body.mem.rd hx.toOk (f192_iff.1 (hx.inp.eqs idx i1) k hk) fun i hi ↦ by rw [add_off, add_off]; exact erd _ (by omega)
  let rs : List (BitVec 64 × Nat) := [(x.B, x.F), (x.E.fold, 80), (x.E.eqV, 24), (x.E.groupsP, 8), (x.E.eqs + BitVec.ofNat 64 (24 * idx), 24)]
  have W1 : Win (x.rd bs) (x.wr bs) st.data.dmem rs [1, 2, 3, 4] :=
    h.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F), (.fix, x.E.fold, 80), (.fix, x.E.eqV, 24), (.fix, x.E.groupsP, 8), (.fix, x.E.eqs + BitVec.ofNat 64 (24 * idx), 24)])
      ⟨hx.toOk.locR, R1, R2, R3, R4, trivial⟩ rfl
  let E := wenv st.data rs [1, 2, 3, 4] (Host.addrOf (k + 978)).toBitVec
  have pt : ∀ {r o n : Nat} {b v : BitVec 64}, rs[r]? = some (b, n) → WordAt st.data.dmem (b + BitVec.ofNat 64 o) 8 v.toNat → (Sym.load r o 8).eval E = v := fun {r o n b v} hr h ↦
    ldW (env := E) (r := r) (b := b) (by show ((rs[r]?).map (·.1)).getD 0 = b; rw [hr]; rfl) h
  have eT : ((Sym.load 0 208 8).eval E).toNat = t % x.M.tasks := h.body.mem.loadN (by simp [lTask]) (by omega)
  have eG : ((Sym.load 3 0 8).eval E).toNat = x.M.groups := loadN (r := 3) rfl c0
  have eN : ((Sym.load 2 16 8).eval E).toNat = x.E.nEq := loadN (r := 2) rfl b2
  have eB : ((Sym.reg .rbx).eval E).toNat = x.M.seg t := (congrArg _ h.rbx).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  have eI : ((ad (.load 0 208 8) (.bin .mul .W64 (.load 3 0 8) (.reg .rbx))).eval E).toNat = idx := by
    unfold ad; rw [tn_add, tn_mul, eT, eG, eB]; omega
  have eA : (ad (.load 2 8 8) eqIx).eval E = x.E.eqs + BitVec.ofNat 64 (24 * idx) + BitVec.ofInt 64 0 := by
    rw [ptr0]
    unfold eqIx ad
    rw [show ∀ y z : Sym, (Sym.bin .add .W64 y z).eval E = y.eval E + z.eval E from fun _ _ ↦ by simp only [Sym.eval, BinOp.apply, low_W64, ext_W64], pt (r := 2) rfl b1]
    refine congrArg (x.E.eqs + ·) (BitVec.eq_of_toNat_eq ?_)
    have eI' := eI
    unfold ad at eI'
    rw [tn_mul, tn_add, tn_mul, eI', tn_lit, tn_lit, BitVec.toNat_ofNat]
    omega
  have hm : Match E s948 st.data := match_ofMachine_ro ⟨hx.hF.symm, rfl, rfl, rfl, rfl, trivial⟩ ⟨h.rsp, h.rbp.trans (ptr0 _).symm, trivial⟩ trivial
    ⟨align16 (E := E) (r := 0) (o := 600) rfl (by
      have hB := hx.bAl
      have nl := hx.toOk.loc_nw
      unfold NoWrap at nl
      rw [hx.hF] at nl
      show (x.B + BitVec.ofNat 64 600).toNat % 16 = 0
      rw [Sym.toNat_add_ofNat _ _ (by omega)]
      omega), trivial⟩
    ⟨(pt (r := 1) rfl a7).trans (ptr0 _).symm, (pt (r := 1) rfl a8).trans (ptr0 _).symm, eA, trivial⟩
  refine W1.walk hx.toOk.lift hp w948 (ret := (Host.addrOf (k + 978)).toBitVec) hpc hm ⟨trivial, rfl, trivial⟩ ⟨fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_, trivial⟩
  · have cc : (SBool.not (.cmp .ult .W64 (ad (.load 0 208 8) (.bin .mul .W64 (.load 3 0 8) (.reg .rbx))) (.load 2 16 8))).eval E = true := cc.1
    rw [cv_not, Bool.not_eq_true', cv_ult, eI, eN, decide_eq_false_iff_not] at cc
    exact absurd i1 cc
  have hF := hx.hF
  have sav : ∀ {o : Nat} {y : Sym} {v : BitVec 64}, o + 8 ≤ 1472 → wrote8 w948.S1 0 o = true → wroteS w948.S1 0 o = y → y.eval E = v →
      WordAt s.data.dmem (x.B + BitVec.ofNat 64 o) 8 v.toNat := fun ho hw hy hv ↦
    stored h1 (r := 0) (b := x.B) (n := x.F) rfl (by omega) (wrote8_at hw) (by rw [hy]; exact hv)
  obtain ⟨m1, m2⟩ := h.body.walk hx.toOk hb (Nat.le_of_lt ht) (l' := lTask x W T a t) (rs := [(.fix, x.E.fold, 80), (.fix, x.E.eqV, 24), (.fix, x.E.groupsP, 8),
    (.fix, x.E.eqs + BitVec.ofNat 64 (24 * idx), 24)]) ⟨hx.toOk.locR, R1, R2, R3, R4, trivial⟩ W1.wf h1
    (lim := [(0, 0, 8), (0, 56, 120), (0, 600, 624)]) (by decide +kernel) (by rw [hF]; rfl) (fun _ h ↦ h)
    (by rw [hF]; simp [lTask]) (fun κ hκ ↦ by rw [hF]; cases κ <;> first | rfl | exact absurd rfl hκ)
  have hrsp : rspOf s.data = x.B := (h1.regs .rsp (.ptr 0 0) (by decide +kernel)).trans (ptr0 _)
  have hB := h.buf.agree hx.toOk ng (m2 .buf (by decide))
  have rows : ∀ i : Fin 4, WordAt s.data.dmem (x.B + BitVec.ofNat 64 (56 + 16 * i.val)) 8 (qPtr x a t i).toNat ∧
      WordAt s.data.dmem (x.B + BitVec.ofNat 64 (56 + 16 * i.val + 8)) 8 4800 := fun i ↦ by
    have c : ∀ {o : Nat}, o + 8 ≤ 1472 → wrote8 w948.S1 0 o = true → wroteS w948.S1 0 o = .lit 4800 → WordAt s.data.dmem (x.B + BitVec.ofNat 64 o) 8 4800 := fun ho hw hy ↦
      sav (v := BitVec.ofNat 64 4800) ho hw hy rfl
    fin_cases i
    · exact ⟨sav (o := 56) (y := .reg .r9) (by decide) (by decide +kernel) (by decide +kernel) h.r9, c (o := 64) (by decide) (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨sav (o := 72) (y := .reg .r10) (by decide) (by decide +kernel) (by decide +kernel) h.r10, c (o := 80) (by decide) (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨sav (o := 88) (y := .reg .r11) (by decide) (by decide +kernel) (by decide +kernel) h.r11, c (o := 96) (by decide) (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨sav (o := 104) (y := .reg .rax) (by decide) (by decide +kernel) (by decide +kernel) h.rax, c (o := 112) (by decide) (by decide +kernel) (by decide +kernel)⟩
  have weight : F192At s.data.dmem (x.B + BitVec.ofNat 64 600) (x.M.eqs idx) := f192_iff.2 fun k hk ↦ by
    rw [add_off]
    have w0 := ew k hk
    interval_cases k
    · exact sav (o := 600) (y := .load 4 0 8) (by decide) (by decide +kernel) (by decide +kernel) (pt (r := 4) rfl w0)
    · exact sav (o := 608) (y := .load 4 8 8) (by decide) (by decide +kernel) (by decide +kernel) (pt (r := 4) rfl w0)
    · exact sav (o := 616) (y := .load 4 16 8) (by decide) (by decide +kernel) (by decide +kernel) (pt (r := 4) rfl w0)
  have keep := stays_at h1 (L := [.rdi, .r13, .r14, .r15]) (by decide +kernel)
  have ebp : reg s.data .rbp = x.E.fold := (h1.regs .rbp (.ptr 1 0) (by decide +kernel)).trans (ptr0 _)
  have l184 : (Sym.load 0 184 8).eval E = sumsAddr x.L x.c.worker := h.body.mem.load (by simp [lTask])
  refine (add_go hx.toOk hb.opt hadd h3.1 hrsp (h1.df.trans h.df) m1.mem (fun w hw ↦ by rw [hF]; revert w; simp [lTask]) (o := 56) (oe := 600) (by rw [hF]; decide) (by rw [hF]; decide)
    (tp := fun i ↦ qPtr x a t i) (t := quadRow x.M t) (sums := v) ((keep _ (by simp)).trans h.rdi) ((h1.regs .rsi (.load 0 184 8) (by decide +kernel)).trans l184)
    (h1.regs .rdx (.ptr 0 56) (by decide +kernel)) (h1.regs .rcx (.ptr 0 600) (by decide +kernel))
    (fun i ↦ ⟨(rows i).1, (rows i).2, quad_row hx hb ht m1.mem hB i⟩) weight m1.slot.holds.2.2.2).monoR fun s' ⟨r, hs⟩ ↦ ⟨r.pc.trans h3.2, ?_⟩
  have cs : ∀ g, calleeSaved g = true → reg s'.data g = reg s.data g := r.regs
  have ev : taskSums x.M v t = RoundAdd.addQuadWords x.M.F x.M.tb x.M.a x.M.c (quadRow x.M t) v (x.M.eqs idx) := by unfold taskSums eqOf; rw [hi]
  exact ⟨⟨r.rsp, r.df, ⟨r.mem, by rw [hv, ev]; exact slot_sums hx.toOk m1.slot r.rest hs, m1.tab.agree hx.toOk (Nat.le_of_lt ht) (r.other .tab (by decide))⟩,
    hB.agree hx.toOk ng (r.other .buf (by decide)), (cs _ rfl).trans ebp, (cs _ rfl).trans ((keep _ (by simp)).trans h.r13),
    (cs _ rfl).trans ((keep _ (by simp)).trans h.r14), (cs _ rfl).trans ((keep _ (by simp)).trans h.r15)⟩,
    (cs _ rfl).trans ((h1.regs .r12 (.reg .rbx) (by decide +kernel)).trans h.rbx),
    (cs _ rfl).trans ((h1.regs .rbx (.load 0 208 8) (by decide +kernel)).trans (h.body.mem.load (by simp [lTask])))⟩

end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
