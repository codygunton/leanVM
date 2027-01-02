module

public import ProverX64V3Clmul.KeccakGkr.Layer.Pass.Body
public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.ClaimWalks
public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.RowGo
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure12
public meta import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.ClaimWalks
import ProverAsm.Heavy

/-!
# `Round::fold`'s pass closure: the rows that a row folds from (x86-64)

Row `j` of a task is row `v` of the layout `to`; it folds the rows `nE v + b` of the layout `from`. For each the code divides by `from.m` (32 bits wide if both numbers fit),
and takes the row of the source table, or the segment's padding row (`rowPtr`).

- `FOk`: a claim of this closure. `RowSt`: the task's rows below `j` in the buffer, the loop's registers.
- `first_go`, `two_go`, `four_go`: from the head of row `j` to where `fold_row` starts, all addresses in the registers; no slice check's panic is reached.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.FoldPass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure12
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off ldW ld ptr0)
open ProverX64V3Clmul.KeccakGkr.Value (Win Win.walk Win.byte)

@[expose] public section

/-- **A claim of this closure**: the claim with this write, its frame, and the bounds of the rows that its tasks fold from. -/
structure FOk [Kraken.Labels] (x : Cx) (P : PassModel) (W : FoldModel) (T : FoldEnv) (slots dst : BitVec 64) : Prop extends x.Ok (FoldInv x.E T W x.R) where
  hL : x.L = foldLay slots dst
  hM : x.M = W.pass P
  hR : x.WRd = FoldRd x.E T W
  hF : x.F = 1472
  hB : x.B = rspOf x.m0 - BitVec.ofNat 64 1520
  rowsIn : ∀ t < P.nTasks, ∀ j < P.n t, ∀ b < W.nE, let u := W.nE * (W.toM * P.seg t + P.r0 t + j) + b
    u < 2 ^ 64 ∧ if u % W.fromM < W.fromLive then (W.fromLive * (u / W.fromM) + u % W.fromM + 1) * rowWords ≤ W.nSrc else (u / W.fromM + 1) * rowWords ≤ x.E.nPads

/-- Row `j` of the task `t`, as a row of the layout `to`, and the row `b` of the layout `from` that it folds from. -/
def rowV (W : FoldModel) (P : PassModel) (t j : Nat) : Nat := W.toM * P.seg t + P.r0 t + j
def rowU (W : FoldModel) (P : PassModel) (t j b : Nat) : Nat := W.nE * rowV W P t j + b

/-- The address of row `u` of the layout `from`. -/
def rowPtr (x : Cx) (W : FoldModel) (T : FoldEnv) (u : Nat) : BitVec 64 :=
  if u % W.fromM < W.fromLive then T.src + BitVec.ofNat 64 (8 * (4800 * (u % W.fromM + u / W.fromM * W.fromLive))) else x.E.pads + BitVec.ofNat 64 (8 * (4800 * (u / W.fromM)))

/-- The locals' words in a task's rows loop. -/
def lTask (x : Cx) (W : FoldModel) (T : FoldEnv) (a : BitVec 64) (t : Nat) : List (Nat × BitVec 64) :=
  [(8, BitVec.ofNat 64 x.E.nPads), (16, BitVec.ofNat 64 W.nSrc), (24, a), (32, BitVec.ofNat 64 (x.M.n t)), (40, x.E.pads), (48, T.src), (128, x.E.fold), (136, x.E.groupF),
    (144, T.eqV), (152, BitVec.ofNat 64 (4800 * x.M.group)), (160, BitVec.ofNat 64 x.c.stop), (168, BitVec.ofNat 64 (x.M.seg t)), (176, BitVec.ofNat 64 t),
    (184, sumsAddr x.L x.c.worker), (192, x.E.tasksP), (200, x.E.liveP), (208, BitVec.ofNat 64 (t % x.M.tasks))]

/-- **The rows loop of the task `t`**, the rows below `j` in the buffer. -/
structure RowSt [Kraken.Labels] (x : Cx) (P : PassModel) (W : FoldModel) (T : FoldEnv) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t j : Nat) (m : MachineData) : Prop where
  rsp : rspOf m = x.B + 8#64
  df : m.df = false
  body : Body x a (lTask x W T a t) v t m.dmem
  buf : BufRows x a t j m.dmem
  r14 : reg m .r14 = x.R.fp
  rsi : reg m .rsi = BitVec.ofNat 64 W.nE
  rcx : reg m .rcx = BitVec.ofNat 64 W.fromM
  r13 : reg m .r13 = BitVec.ofNat 64 W.fromLive
  r15 : reg m .r15 = BitVec.ofNat 64 (rowV W P t j)
  r11 : reg m .r11 = a + BitVec.ofNat 64 (38400 * j)
  rbp : reg m .rbp = a + BitVec.ofNat 64 (38400 * x.M.n t)

/-- The registers of `RowSt`. -/
def rowRegs : List Reg64 := [.r14, .rsi, .rcx, .r13, .r15, .r11, .rbp]

/-- **Before a division** of `u`: at the 64-bit one (`i`), or at the 32-bit one (`i'`) if both numbers fit. -/
structure AtDiv [Host] (x : Cx) (P : PassModel) (W : FoldModel) (T : FoldEnv) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t j k i i' u : Nat) (X : MachineData → Prop)
    (st : MachineState) : Prop where
  row : RowSt x P W T a v t j st.data
  pc : st.pc = Host.addrOf (k + i) ∨ st.pc = Host.addrOf (k + i') ∧ u < 2 ^ 32 ∧ W.fromM < 2 ^ 32
  rax : reg st.data .rax = BitVec.ofNat 64 u
  rdx : reg st.data .rdx = 0
  more : X st.data

/-- After it. -/
structure DivSt [Host] (x : Cx) (P : PassModel) (W : FoldModel) (T : FoldEnv) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t j u : Nat) (X : MachineData → Prop)
    (m : MachineData) : Prop where
  row : RowSt x P W T a v t j m
  rax : reg m .rax = BitVec.ofNat 64 (u / W.fromM)
  rdx : reg m .rdx = BitVec.ofNat 64 (u % W.fromM)
  more : X m

end

sym_walk w137 := run code jt cuts 137 frS

public section

section
variable [Kraken.Labels] {x : Cx} {P : PassModel} {W : FoldModel} {T : FoldEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ} {t j : Nat}

theorem RowSt.keep (hx : x.Ok (FoldInv x.E T W x.R)) (ht : t < x.c.stop) (hj : j ≤ x.M.group) {m m' : MachineData} (h : RowSt x P W T a v t j m) (h1 : rspOf m' = rspOf m)
    (h2 : m'.df = m.df) (h3 : ∀ q, m'.dmem.get? q = m.dmem.get? q) (h4 : ∀ r ∈ rowRegs, reg m' r = reg m r) : RowSt x P W T a v t j m' :=
  ⟨h1.trans h.rsp, h2.trans h.df, h.body.same hx (Nat.le_of_lt ht) h3, h.buf.agree hx hj fun q _ ↦ h3 q, (h4 _ (by simp [rowRegs])).trans h.r14,
    (h4 _ (by simp [rowRegs])).trans h.rsi, (h4 _ (by simp [rowRegs])).trans h.rcx, (h4 _ (by simp [rowRegs])).trans h.r13, (h4 _ (by simp [rowRegs])).trans h.r15,
    (h4 _ (by simp [rowRegs])).trans h.r11, (h4 _ (by simp [rowRegs])).trans h.rbp⟩

/-- **The write's invariant in the body's memory**: its words. -/
theorem FOk.inv (hx : FOk x P W T slots dst) : FoldInv x.E T W x.R x.e := hx.inp.write

theorem FOk.wr_rd (hx : FOk x P W T slots dst) {q : BitVec 64} (h : FoldRd x.E T W q) : PassRd x.E x.R x.WRd q := by
  rw [hx.hR]
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))))))))))

/-- **The bounds of a row that the task folds from**, and its numbers. -/
theorem FOk.bound (hx : FOk x P W T slots dst) (ht : t < x.c.stop) (hj : j < x.M.n t) {b : Nat} (hb : b < W.nE) : rowU W P t j b < 2 ^ 64 ∧ 0 < W.fromM ∧ W.fromM < 2 ^ 64 ∧
    W.fromLive < 2 ^ 64 ∧ W.nSrc < 2 ^ 64 ∧ x.E.nPads < 2 ^ 64 ∧
    (rowU W P t j b % W.fromM < W.fromLive → (rowU W P t j b % W.fromM + rowU W P t j b / W.fromM * W.fromLive + 1) * 4800 ≤ W.nSrc) ∧
    (¬ rowU W P t j b % W.fromM < W.fromLive → (rowU W P t j b / W.fromM + 1) * 4800 ≤ x.E.nPads) := by
  have h2 := hx.task_lt ht
  have hM := hx.hM
  have e1 : x.M.nTasks = P.nTasks := by rw [hM]; rfl
  have e2 : x.M.n t = P.n t := by rw [hM]; rfl
  obtain ⟨r1, r2⟩ := hx.rowsIn t (by omega) j (by omega) b hb
  obtain ⟨i1, -, i3, i4, -, -, -, i8, -⟩ := hx.inv
  have lt : ∀ {a : BitVec 64} {n : Nat}, WordAt x.e a 8 n → n < 2 ^ 64 := fun h ↦ by rw [← h.2]; exact wordOf_lt_pow _ _ 8
  refine ⟨r1, i8, lt i3, lt i4, lt (i1 4 (by decide)), lt (i1 6 (by decide)), fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [Nat.add_comm (rowU W P t j b % _), Nat.mul_comm (rowU W P t j b / _)]
    exact cast (ite_eq_left h) r2
  · exact cast (ite_eq_right h) r2

/-- **The row in memory**: a region that the claim only reads, with the model's words. -/
theorem FOk.row (hx : FOk x P W T slots dst) (ht : t < x.c.stop) (hj : j < x.M.n t) {b : Nat} (hb : b < W.nE) {p : Option (BitVec 64)} :
    Rg x p (.fix, rowPtr x W T (rowU W P t j b), 38400) ∧ ∀ {l : List (Nat × BitVec 64)} {d : DataMem}, Mem x p l d →
      ∀ w < 4800, WordAt d (rowPtr x W T (rowU W P t j b) + BitVec.ofNat 64 (8 * w)) 8 (W.rowAt P.pads (rowU W P t j b) w) := by
  obtain ⟨-, -, -, -, -, -, b1, b2⟩ := hx.bound ht hj hb
  generalize rowU W P t j b = u at b1 b2
  obtain ⟨-, -, -, -, -, -, -, -, -, i10, -, -, -, -, -, i16, -⟩ := hx.inv
  have nP : NoWrap x.E.pads (8 * x.E.nPads) := hx.inp.noWrap.2.2.2.2.2.2.2.2.2.2.2.2.1
  have pad : ∀ i, x.M.pads i = P.pads i := fun i ↦ by rw [hx.hM]; rfl
  unfold rowPtr FoldModel.rowAt
  by_cases h : u % W.fromM < W.fromLive
  · rw [ite_eq_left h]
    have b1 := b1 h
    have rd : ∀ i < 38400, PassRd x.E x.R x.WRd (T.src + BitVec.ofNat 64 (8 * (4800 * (u % W.fromM + u / W.fromM * W.fromLive)) + i)) := fun i hi ↦
      hx.wr_rd (.inr (.inr (.inr (.inr (.inr (LibcWitness.inRange_ofNat (by omega) (by unfold NoWrap at i16; omega)))))))
    refine ⟨rdR (by decide) (by unfold NoWrap at i16 ⊢; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega) fun i hi ↦ by rw [add_off]; exact rd i hi, fun hm w hw ↦ ?_⟩
    have := hm.rd (n := 8) hx.toOk (i10 ((u % W.fromM + u / W.fromM * W.fromLive) * 4800 + w) (by omega)) fun i hi ↦ by
      rw [add_off, show 8 * ((u % W.fromM + u / W.fromM * W.fromLive) * 4800 + w) + i = 8 * (4800 * (u % W.fromM + u / W.fromM * W.fromLive)) + (8 * w + i) by omega]
      exact rd _ (by omega)
    rw [add_off, show 8 * (4800 * (u % W.fromM + u / W.fromM * W.fromLive)) + 8 * w = 8 * ((u % W.fromM + u / W.fromM * W.fromLive) * 4800 + w) by omega]
    simp only [ite_eq_left h]
    rw [Nat.add_comm (W.fromLive * _), Nat.mul_comm W.fromLive]
    exact this
  · rw [ite_eq_right h]
    have b2 := b2 h
    have rd : ∀ i < 38400, PassRd x.E x.R x.WRd (x.E.pads + BitVec.ofNat 64 (8 * (4800 * (u / W.fromM)) + i)) := fun i hi ↦
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (LibcWitness.inRange_ofNat (by omega) (by unfold NoWrap at nP; omega))))))))))))))
    refine ⟨rdR (by decide) (by unfold NoWrap at nP ⊢; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega) fun i hi ↦ by rw [add_off]; exact rd i hi, fun hm w hw ↦ ?_⟩
    have := hm.rd (n := 8) hx.toOk (hx.inp.pads (u / W.fromM * 4800 + w) (by omega)) fun i hi ↦ by
      rw [add_off, show 8 * (u / W.fromM * 4800 + w) + i = 8 * (4800 * (u / W.fromM)) + (8 * w + i) by omega]
      exact rd _ (by omega)
    rw [add_off, show 8 * (4800 * (u / W.fromM)) + 8 * w = 8 * (u / W.fromM * 4800 + w) by omega]
    simp only [ite_eq_right h]
    rw [← pad]
    exact this

/-- An address that the code computes as a base and a row's number. -/
theorem ptr_eq {env : Env} {b : Sym} {s : BitVec 64} {y : Sym} {n : Nat} (hb : b.eval env = s) (hy : (y.eval env).toNat = 8 * (4800 * n) % 18446744073709551616) :
    (Sym.bin .add .W64 b y).eval env = s + BitVec.ofNat 64 (8 * (4800 * n)) := by
  apply BitVec.eq_of_toNat_eq
  rw [tn_add, hb, hy, BitVec.toNat_add, BitVec.toNat_ofNat]

end

section
variable [Host] {k : Nat} {x : Cx} {P : PassModel} {W : FoldModel} {T : FoldEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ} {t j : Nat}

/-- **The division**, either width. -/
theorem div_both (hx : FOk x P W T slots dst) (hp : Placed code k) (ht : t < x.c.stop) (hj : j ≤ x.M.group) {i i' u : Nat} (c1 : ProverSumsClosure12.code[i]? = some (divDir .W64 .rcx))
    (c2 : ProverSumsClosure12.code[i']? = some (divDir .W32 .rcx)) (hu : u < 2 ^ 64) (hm : 0 < W.fromM ∧ W.fromM < 2 ^ 64) {X : MachineData → Prop}
    (hX : ∀ m m' : MachineData, (∀ r, r ≠ .rax → r ≠ .rdx → reg m' r = reg m r) → X m → X m') {st : MachineState} (h : AtDiv x P W T a v t j k i i' u X st) :
    Eventually (x.tr bs) (fun s ↦ (s.pc = Host.addrOf (k + (i + 1)) ∨ s.pc = Host.addrOf (k + (i' + 1))) ∧ DivSt x P W T a v t j u X s.data) st := by
  have fin : ∀ {s : MachineState}, reg s.data .rax = BitVec.ofNat 64 (u / W.fromM) → reg s.data .rdx = BitVec.ofNat 64 (u % W.fromM) →
      (∀ r, r ≠ .rax → r ≠ .rdx → reg s.data r = reg st.data r) → (∀ q, s.data.dmem.get? q = st.data.dmem.get? q) → s.data.df = st.data.df → DivSt x P W T a v t j u X s.data :=
    fun e1 e2 e3 e4 e5 ↦ ⟨h.row.keep hx.toOk ht hj (e3 .rsp (by decide) (by decide)) e5 e4 fun r hr ↦ e3 r (by rintro rfl; simp [rowRegs] at hr) (by rintro rfl; simp [rowRegs] at hr),
      e1, e2, hX _ _ e3 h.more⟩
  rcases h.pc with hpc | ⟨hpc, h1, h2⟩
  · exact (div_go hp (.inr rfl) c1 hpc h.rax h.row.rcx h.rdx hu hm.2 hm.1 fun h ↦ absurd h (by decide)).monoR fun s ⟨p, e1, e2, e3, e4, e5⟩ ↦ ⟨.inl p, fin e1 e2 e3 e4 e5⟩
  · exact (div_go hp (.inl rfl) c2 hpc h.rax h.row.rcx h.rdx hu hm.2 hm.1 fun _ ↦ ⟨h1, h2⟩).monoR fun s ⟨p, e1, e2, e3, e4, e5⟩ ↦ ⟨.inr p, fin e1 e2 e3 e4 e5⟩

/-- The locals' window, for the walks that read only the locals. -/
theorem RowSt.win (hx : FOk x P W T slots dst) (hb : Buf x bs a) {m : MachineData} (h : RowSt x P W T a v t j m) :
    Win (x.rd bs) (x.wr bs) m.dmem [(x.B, x.F)] [] :=
  h.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F)]) ⟨hx.toOk.locR, trivial⟩ rfl

theorem frM {m : MachineData} (hx : FOk x P W T slots dst) (h : rspOf m = x.B + 8#64) {ret : BitVec 64} : Match (wenv m [(x.B, x.F)] [] ret) frS m :=
  match_ofMachine_ro (ro := []) ⟨hx.hF.symm, trivial⟩ ⟨h, trivial⟩ trivial trivial trivial

/-- **From the head of row `j` to the first division.** -/
theorem head_go (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht : t < x.c.stop) (hj : j < x.M.n t) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 137))
    (h : RowSt x P W T a v t j st.data) :
    Eventually (x.tr bs) (AtDiv x P W T a v t j k 146 187 (rowU W P t j 0) fun m ↦ reg m .r9 = BitVec.ofNat 64 (rowU W P t j 0) ∧
      ((reg m .r8).toNat = 0 ↔ rowU W P t j 0 < 2 ^ 32 ∧ W.fromM < 2 ^ 32)) st := by
  have hg := (hx.toOk.task ht).2.2.2.2.1
  have hE : 0 < W.nE := by have := hx.inv.2.2.2.2.2.2.1; omega
  obtain ⟨b1, b2, b3, -⟩ := hx.bound ht hj hE
  have W1 := h.win hx hb
  have hm : Match (wenv st.data [(x.B, x.F)] [] 0) frS st.data := frM hx h.rsp
  have e15 : ((Sym.reg .r15).eval (wenv st.data [(x.B, x.F)] [] 0)).toNat = rowV W P t j % 18446744073709551616 := (congrArg _ h.r15).trans (BitVec.toNat_ofNat _ _)
  have esi : ((Sym.reg .rsi).eval (wenv st.data [(x.B, x.F)] [] 0)).toNat = W.nE % 18446744073709551616 := (congrArg _ h.rsi).trans (BitVec.toNat_ofNat _ _)
  have ecx : ((Sym.reg .rcx).eval (wenv st.data [(x.B, x.F)] [] 0)).toNat = W.fromM := (congrArg _ h.rcx).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt b3))
  have eu : ((Sym.bin .mul .W64 (.reg .r15) (.reg .rsi)).eval (wenv st.data [(x.B, x.F)] [] 0)).toNat = rowU W P t j 0 := by
    rw [tn_mul, e15, esi, ← Nat.mul_mod, Nat.mul_comm]
    exact Nat.mod_eq_of_lt b1
  have ev' : (Sym.bin .mul .W64 (.reg .r15) (.reg .rsi)).eval (wenv st.data [(x.B, x.F)] [] 0) = BitVec.ofNat 64 (rowU W P t j 0) :=
    BitVec.eq_of_toNat_eq (by rw [eu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt b1])
  have key : ∀ {S : SState} {s : MachineState}, Match (wenv st.data [(x.B, x.F)] [] 0) S s.data → writesWithin S [] = true → stays S rowRegs = true → S.reg .rsp = some (.ptr 0 8) →
      S.reg .r9 = some (.bin .mul .W64 (.reg .r15) (.reg .rsi)) → S.reg .r8 = some (.bin .shr .W64 (.bin .or .W64 (.bin .mul .W64 (.reg .r15) (.reg .rsi)) (.reg .rcx)) (.lit 32)) →
      RowSt x P W T a v t j s.data ∧ reg s.data .r9 = BitVec.ofNat 64 (rowU W P t j 0) ∧ ((reg s.data .r8).toNat = 0 ↔ rowU W P t j 0 < 2 ^ 32 ∧ W.fromM < 2 ^ 32) :=
    fun h1 hw hs hsp h9 h8 ↦ ⟨h.keep hx.toOk ht (by omega) ((h1.regs .rsp _ hsp).trans h.rsp.symm) h1.df (quiet W1.wf h1 hw) (stays_at h1 hs), (h1.regs .r9 _ h9).trans ev', by
      rw [show reg _ .r8 = _ from h1.regs .r8 _ h8, tn_fit, eu, ecx]; exact Iff.rfl⟩
  refine W1.walk hx.toOk.lift hp w137 (ret := 0) hpc hm ⟨trivial, trivial, trivial⟩ ⟨fun s ⟨h1, c1, h3⟩ ↦ .done _ ?_, fun s ⟨h1, c1, h3⟩ ↦ .done _ ?_, trivial⟩
  · obtain ⟨k1, k2⟩ := key h1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ev [eu, ecx] at c1
    have c1 : rowU W P t j 0 < 2 ^ 32 ∧ W.fromM < 2 ^ 32 := c1
    refine ⟨k1, .inr ⟨h3, c1⟩, ?_, h1.regs .rdx (.lit 0) (by decide +kernel), k2⟩
    refine (h1.regs .rax (.un .trunc .W32 (.bin .mul .W64 (.reg .r15) (.reg .rsi))) (by decide +kernel)).trans (BitVec.eq_of_toNat_eq ?_)
    rw [tn_trunc, eu, BitVec.toNat_ofNat]
    omega
  · obtain ⟨k1, k2⟩ := key h1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact ⟨k1, .inl h3, (h1.regs .rax _ (by decide +kernel)).trans ev', h1.regs .rdx (.lit 0) (by decide +kernel), k2⟩

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
