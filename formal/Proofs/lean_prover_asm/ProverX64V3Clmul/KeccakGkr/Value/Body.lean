module

public import ProverX64V3Clmul.KeccakGkr.Value.Ctx
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Eval
public import ProverAsm.FieldE.Equiv
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenAtInstanceClosure1
public meta import ProverX64V3Clmul.KeccakGkr.Value.Walks
import ProverAsm.Heavy

/-!
# `AtInstance::value`'s claim closure: the loops

- `qOf_mul`: the six words of a product `mulUnreduced a b`, as the code computes them.
- `Bd`: the body between two walks, the accumulator `u` in the registers and in memory; `AtTask`, `AtStep`, `AtEnd`, `AtExit`: a task's head, a
  step's head, a task's end, the epilogue.
- `task_go`, `step_go`, `end_go`: the walks from there; `tasks_go`: the claim's tasks. No walk reaches a bounds check's panic: a task's steps have their
  entries in both tables (`VInv.steps`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Value

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.OpenAtInstanceClosure1
open ProverX64V3Clmul.KeccakGkr.Prove
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off ldW ld ptr0)
open ProverX64V3Clmul.KeccakGkr.RowsSums (nv_lit nv_add nv_lt nv_eq nv_not nv_sub nv_mul)
open ProverAsm.FieldE (F192 F192Unreduced mulUnreduced mulUnreduced_eq pair pair_lanes)

@[expose] public section

/-! ## The product's words -/

/-- The low and the high word of a carry-less product. -/
def lo (a b : BitVec 64) : BitVec 64 := (BitVec.clmul a b).setWidth 64
def hi (a b : BitVec 64) : BitVec 64 := (BitVec.clmul a b >>> 64).setWidth 64

def xS (a b : Sym) : Sym := .bin .xor .W64 a b
def clS (a b : Sym) : Sym := .bin .clmul .W64 a b
def chS (a b : Sym) : Sym := .bin .clmulhi .W64 a b

/-- The words of `eq[t]` and of `sums[t][0]`. -/
def eA (j : Nat) : Sym := .load 2 (8 * j) 8
def sA (j : Nat) : Sym := .load 3 (8 * j) 8

/-- The accumulator's six words after a step. -/
def acc0S : Sym :=
  xS (.reg .r12) (xS (clS (eA 2) (sA 2)) (xS (clS (eA 1) (sA 1)) (xS (clS (eA 0) (sA 0)) (clS (xS (eA 1) (eA 2)) (xS (sA 2) (sA 1))))))
def acc1S : Sym :=
  xS (.reg .r10) (xS (chS (eA 2) (sA 2)) (xS (chS (eA 1) (sA 1)) (xS (chS (eA 0) (sA 0)) (chS (xS (eA 1) (eA 2)) (xS (sA 2) (sA 1))))))
def acc2S : Sym :=
  xS (xS (clS (xS (eA 0) (eA 1)) (xS (sA 1) (sA 0))) (xS (clS (eA 0) (sA 0)) (clS (xS (eA 1) (eA 2)) (xS (sA 2) (sA 1))))) (.vreg .mm0 0)
def acc3S : Sym :=
  xS (xS (chS (xS (eA 0) (eA 1)) (xS (sA 1) (sA 0))) (xS (chS (eA 0) (sA 0)) (chS (xS (eA 1) (eA 2)) (xS (sA 2) (sA 1))))) (.vreg .mm0 1)
def acc4S : Sym := xS (xS (xS (clS (eA 0) (sA 0)) (clS (eA 1) (sA 1))) (clS (xS (eA 0) (eA 2)) (xS (sA 2) (sA 0)))) (.vreg .mm0 2)
def acc5S : Sym := xS (xS (xS (chS (eA 0) (sA 0)) (chS (eA 1) (sA 1))) (chS (xS (eA 0) (eA 2)) (xS (sA 2) (sA 0)))) (.vreg .mm0 3)

def accL : List Sym := [acc0S, acc1S, acc2S, acc3S, acc4S, acc5S]

/-! ## The body -/

/-- The frame's words of the loops: the accumulator's value, and a task's bytes in `eq`. -/
def lB (x : Cx) : List (Nat × BitVec 64) := [(8, x.sl + 8#64), (24, BitVec.ofNat 64 (24 * x.M.chunk))]

/-- **The body with the accumulator `u`**, at directive `i`. -/
structure Bd [Host] (x : Cx) (k i : Nat) (u : F192Unreduced) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  rsp : rspOf st.data = x.B + 8#64
  df : st.data.df = false
  mem : Me x (lB x) st.data.dmem
  slot : SlotIs x st.data.dmem u
  rcx : reg st.data .rcx = x.sl
  r8 : reg st.data .r8 = x.E.fold
  rdx : reg st.data .rdx = BitVec.ofNat 64 x.M.chunk
  r10 : reg st.data .r10 = qOf u 1
  v : ∀ j < 4, lane64 (st.data.zmms.get512 .mm0) j = qOf u (j + 2)

/-- At the head of task `i`. -/
structure AtTask [Host] (x : Cx) (k i : Nat) (st : MachineState) : Prop extends Bd x k 60 (x.accT i) st where
  i1 : x.c.start ≤ i
  i2 : i < x.c.stop
  r14 : reg st.data .r14 = BitVec.ofNat 64 i
  r11 : reg st.data .r11 = BitVec.ofNat 64 (24 * x.M.chunk * i)

/-- At the end of task `i`. -/
structure AtEnd [Host] (x : Cx) (k i : Nat) (st : MachineState) : Prop extends Bd x k 56 (x.accT (i + 1)) st where
  i1 : x.c.start ≤ i
  i2 : i < x.c.stop
  r14 : reg st.data .r14 = BitVec.ofNat 64 (i + 1)
  r11 : reg st.data .r11 = BitVec.ofNat 64 (24 * x.M.chunk * i)

/-- At step `t` of task `i`. -/
structure AtStep [Host] (x : Cx) (k i t : Nat) (st : MachineState) : Prop extends Bd x k 76 (x.accS i t) st where
  i1 : x.c.start ≤ i
  i2 : i < x.c.stop
  t1 : i * x.M.chunk ≤ t
  t2 : t < (i + 1) * x.M.chunk
  r14 : reg st.data .r14 = BitVec.ofNat 64 (i + 1)
  r11 : reg st.data .r11 = BitVec.ofNat 64 (24 * x.M.chunk * i)
  rdi : reg st.data .rdi = BitVec.ofNat 64 t
  r9 : reg st.data .r9 = BitVec.ofNat 64 ((i + 1) * x.M.chunk - t)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (24 * t)
  r13 : reg st.data .r13 = x.E.eq
  rsi : reg st.data .rsi = BitVec.ofNat 64 x.M.eqLen
  rbp : reg st.data .rbp = x.E.ai
  r12 : reg st.data .r12 = qOf (x.accS i t) 0

/-- At the epilogue, the accumulator `u`. -/
structure AtExit [Host] (x : Cx) (k : Nat) (u : F192Unreduced) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 125)
  rsp : rspOf st.data = x.B + 8#64
  df : st.data.df = false
  mem : Me x [] st.data.dmem
  slot : SlotIs x st.data.dmem u

end

sym_walk w60 := run code (jumpTable code) cuts 60 s60
sym_walk w56 := run code (jumpTable code) cuts 56 s56
sym_walk w76 := run code (jumpTable code) cuts 76 s76

public section

/-! ## The product's words -/

theorem lane_xor (a b : BitVec 128) (i : Nat) : (a ^^^ b).lane 64 i = a.lane 64 i ^^^ b.lane 64 i := by
  simp only [BitVec.lane, BitVec.extractLsb'_xor]

theorem lane_clmul (a b : BitVec 64) : (BitVec.clmul a b).lane 64 0 = lo a b ∧ (BitVec.clmul a b).lane 64 1 = hi a b := by
  constructor <;> ext i h <;> simp [lo, hi, BitVec.lane, BitVec.getElem_extractLsb', BitVec.getElem_setWidth]

/-- **The six words of a product.** -/
theorem qOf_mul (a b : F192) : qOf (mulUnreduced a b) 0 = lo a.c0 b.c0 ^^^ lo (a.c1 ^^^ a.c2) (b.c1 ^^^ b.c2) ^^^ lo a.c1 b.c1 ^^^ lo a.c2 b.c2 ∧
    qOf (mulUnreduced a b) 1 = hi a.c0 b.c0 ^^^ hi (a.c1 ^^^ a.c2) (b.c1 ^^^ b.c2) ^^^ hi a.c1 b.c1 ^^^ hi a.c2 b.c2 ∧
    qOf (mulUnreduced a b) 2 = lo a.c0 b.c0 ^^^ lo (a.c1 ^^^ a.c2) (b.c1 ^^^ b.c2) ^^^ lo (a.c0 ^^^ a.c1) (b.c0 ^^^ b.c1) ∧
    qOf (mulUnreduced a b) 3 = hi a.c0 b.c0 ^^^ hi (a.c1 ^^^ a.c2) (b.c1 ^^^ b.c2) ^^^ hi (a.c0 ^^^ a.c1) (b.c0 ^^^ b.c1) ∧
    qOf (mulUnreduced a b) 4 = lo a.c0 b.c0 ^^^ lo a.c1 b.c1 ^^^ lo (a.c0 ^^^ a.c2) (b.c0 ^^^ b.c2) ∧
    qOf (mulUnreduced a b) 5 = hi a.c0 b.c0 ^^^ hi a.c1 b.c1 ^^^ hi (a.c0 ^^^ a.c2) (b.c0 ^^^ b.c2) := by
  simp only [qOf, List.getD_cons_zero, List.getD_cons_succ, mulUnreduced_eq, lane_xor, (lane_clmul _ _).1, (lane_clmul _ _).2, and_self]

section
variable [Kraken.Labels] {E : Env}

theorem ev_x (a b : Sym) : (xS a b).eval E = a.eval E ^^^ b.eval E := by simp [xS, Sym.eval, BinOp.apply]
theorem ev_cl (a b : Sym) : (clS a b).eval E = lo (a.eval E) (b.eval E) := by simp [clS, Sym.eval, BinOp.apply, lo]
theorem ev_ch (a b : Sym) : (chS a b).eval E = hi (a.eval E) (b.eval E) := by simp [chS, Sym.eval, BinOp.apply, hi]

/-- **The accumulator's words after a step**: the product added. -/
theorem acc_eval {u : F192Unreduced} {a b : F192} (h12 : E.regs .r12 = qOf u 0) (h10 : E.regs .r10 = qOf u 1)
    (hv : ∀ j < 4, lane64 (E.zmms .mm0) j = qOf u (j + 2)) (ha : ∀ j < 3, E.load 2 (8 * j) 8 = [a.c0, a.c1, a.c2].getD j 0)
    (hb : ∀ j < 3, E.load 3 (8 * j) 8 = [b.c0, b.c1, b.c2].getD j 0) : ∀ j < 6, (accL.getD j (.lit 0)).eval E = qOf (uxor u (mulUnreduced a b)) j := by
  have a0 : (eA 0).eval E = a.c0 := ha 0 (by decide)
  have a1 : (eA 1).eval E = a.c1 := ha 1 (by decide)
  have a2 : (eA 2).eval E = a.c2 := ha 2 (by decide)
  have b0 : (sA 0).eval E = b.c0 := hb 0 (by decide)
  have b1 : (sA 1).eval E = b.c1 := hb 1 (by decide)
  have b2 : (sA 2).eval E = b.c2 := hb 2 (by decide)
  have e12 : (Sym.reg .r12).eval E = qOf u 0 := h12
  have e10 : (Sym.reg .r10).eval E = qOf u 1 := h10
  have v0 : (Sym.vreg .mm0 0).eval E = qOf u 2 := hv 0 (by decide)
  have v1 : (Sym.vreg .mm0 1).eval E = qOf u 3 := hv 1 (by decide)
  have v2 : (Sym.vreg .mm0 2).eval E = qOf u 4 := hv 2 (by decide)
  have v3 : (Sym.vreg .mm0 3).eval E = qOf u 5 := hv 3 (by decide)
  obtain ⟨q0, q1, q2, q3, q4, q5⟩ := qOf_mul a b
  intro j hj
  rw [qOf_uxor _ _ hj]
  interval_cases j <;>
    simp only [accL, List.getD_cons_zero, List.getD_cons_succ, acc0S, acc1S, acc2S, acc3S, acc4S, acc5S, ev_x, ev_cl, ev_ch, a0, a1, a2, b0, b1, b2, e12, e10,
      v0, v1, v2, v3, q0, q1, q2, q3, q4, q5, BitVec.xor_comm b.c2 b.c1, BitVec.xor_comm b.c1 b.c0, BitVec.xor_comm b.c2 b.c0] <;> ac_rfl

/-- A product of two registers. -/
theorem nv_mm {a b : Sym} {y z : Nat} (ha : a.eval E = BitVec.ofNat 64 y) (hb : b.eval E = BitVec.ofNat 64 z) :
    (Sym.bin .mul .W64 a b).eval E = BitVec.ofNat 64 (y * z) := by
  show BinOp.apply .mul .W64 (a.eval E) (b.eval E) = _
  simp only [BinOp.apply, low_W64, ext_W64, ha, hb, BitVec.ofNat_mul]

end

/-! ## The regions that the body reads -/

section
variable [Kraken.Labels] {x : Cx} (hx : x.Ok)
include hx

/-- The numbers of a claim's tasks. -/
theorem Cx.Ok.nums {i : Nat} (hi : i < x.c.stop) : (i + 1) * x.M.chunk ≤ x.M.eqLen ∧ (i + 1) * x.M.chunk ≤ x.M.sumsLen ∧ 24 * x.M.eqLen < 2 ^ 64 + 1 ∧
    48 * x.M.sumsLen < 2 ^ 64 + 1 ∧ x.M.chunk < 2 ^ 64 ∧ x.c.stop < 2 ^ 64 := by
  have h1 : (i + 1) * x.M.chunk ≤ x.M.tasks * x.M.chunk := Nat.mul_le_mul_right _ (by have := hx.le; omega)
  obtain ⟨h2, h3⟩ := hx.inv.steps
  obtain ⟨-, -, -, -, -, -, -, -, h4, h5, -⟩ := hx.inv.noWrap
  unfold NoWrap at h4 h5
  have h6 : x.c.stop < 2 ^ 64 := by rw [← hx.rdx]; exact BitVec.isLt _
  exact ⟨by omega, by omega, by omega, by omega, LibcWitness.WordAt.lt64 hx.inv.chunk, h6⟩

omit hx [Kraken.Labels] in
/-- `n` words are data memory. -/
theorem map_words {d : DataMem} {a : BitVec 64} {n : Nat} {f : Nat → BitVec 64} (h : WordsAt d a n f) : Mapped d a (8 * n) := fun i hi ↦ by
  have := (h (i / 8) (by omega)).1 (i % 8) (Nat.mod_lt _ (by decide))
  rwa [add_off, Nat.div_add_mod] at this

omit hx in
/-- A region of the job's bytes. -/
theorem rg {a : BitVec 64} {n : Nat} (h0 : 0 < n) (hw : NoWrap a n) (hm : Mapped x.m0.dmem a n) (hr : ∀ q, InRange a n q → VRd x.E x.M q) :
    Rg x (a, n) :=
  ⟨h0, hw, fun i hi ↦ ⟨.inl (hr _ (inRange_ofNat hi (by unfold NoWrap at hw; have : i < n := hi; omega))), hm i hi⟩⟩

theorem Cx.Ok.foldR : Rg x (x.E.fold, 32) :=
  rg (by decide) hx.inv.noWrap.2.2.2.2.1 (map_words hx.inv.fold) fun _ h ↦ .inr (.inr (.inr (.inr (.inl h))))

theorem Cx.Ok.aiR : Rg x (x.E.ai, 24) :=
  rg (by decide) hx.inv.noWrap.2.2.2.2.2.2.1 hx.inv.ai.2.2 fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))

omit hx [Kraken.Labels] in
/-- An entry of a table is a region of the table. -/
theorem entry_sub {a : BitVec 64} {n o m : Nat} (h : NoWrap a n) (ho : o + m ≤ n) (h0 : 0 < m) :
    NoWrap (a + BitVec.ofNat 64 o) m ∧ ∀ q, InRange (a + BitVec.ofNat 64 o) m q → InRange a n q := by
  unfold NoWrap at h ⊢
  have e : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := Sym.toNat_add_ofNat _ _ (by omega)
  refine ⟨by omega, fun q hq ↦ ?_⟩
  rw [Sym.inRange_iff (by omega), e] at hq
  rw [Sym.inRange_iff h]
  omega

/-- `eq[t]`. -/
theorem Cx.Ok.eqR {t : Nat} (ht : t < x.M.eqLen) : Rg x (x.E.eq + BitVec.ofNat 64 (24 * t), 24) := by
  obtain ⟨h1, h2⟩ := entry_sub (o := 24 * t) (m := 24) hx.inv.noWrap.2.2.2.2.2.2.2.2.1 (by omega) (by decide)
  exact rg (by decide) h1 (map_words (hx.inv.eq t ht)) fun q h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (h2 q h)))))))))

/-- `sums[t][0]`. -/
theorem Cx.Ok.sumR {t : Nat} (ht : t < x.M.sumsLen) : Rg x (x.E.sums + BitVec.ofNat 64 (48 * t), 24) := by
  obtain ⟨h1, h2⟩ := entry_sub (o := 48 * t) (m := 24) hx.inv.noWrap.2.2.2.2.2.2.2.2.2.1 (by omega) (by decide)
  exact rg (by decide) h1 (map_words (hx.inv.sums t ht)) fun q h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (h2 q h)))))))))

end

/-! ## The walks -/

section
variable [Host] {k i t : Nat} {x : Cx} {st : MachineState}

omit [Host] in
/-- Four lanes are in a register. -/
theorem hv (j : Nat) (hj : j < 4) : 64 * j < AvxWidth.W512.bits := by
  show 64 * j < 512
  omega

/-- The steps of a walk are the claim's. -/
theorem tr_acc : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → x.tr s P := fun _ _ h ↦ .inl (step1Acc_iff.mp h)

/-- **From a task's head**: its first step, or its end if it has no step. -/
theorem task_go (hx : x.Ok) (hp : Placed code k) (h : AtTask x k i st) :
    Eventually x.tr (fun s ↦ AtStep x k i (i * x.M.chunk) s ∨ AtEnd x k i s) st := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hx.nums h.i2
  have i1 := h.i1; have i2 := h.i2
  have hsm : (i + 1) * x.M.chunk = i * x.M.chunk + x.M.chunk := Nat.succ_mul ..
  have hR := hx.foldR
  have W := h.mem.win hx (rds := [(x.E.fold, 32)]) (by simpa using hR)
  let E := wenv st.data [(x.B, 88), (x.E.fold, 32), (x.sl, 56)] [1] 0
  have e14 : (Sym.reg .r14).eval E = BitVec.ofNat 64 i := h.r14
  have edx : (Sym.reg .rdx).eval E = BitVec.ofNat 64 x.M.chunk := h.rdx
  have e1 : (Sym.bin .add .W64 (.reg .r14) (.lit 1)).eval E = BitVec.ofNat 64 (i + 1) := nv_add e14 (nv_lit 1)
  have m1 : (Sym.bin .mul .W64 (.reg .r14) (.reg .rdx)).eval E = BitVec.ofNat 64 (i * x.M.chunk) := nv_mm e14 edx
  have m2 : (Sym.bin .mul .W64 (.bin .add .W64 (.reg .r14) (.lit 1)) (.reg .rdx)).eval E = BitVec.ofNat 64 ((i + 1) * x.M.chunk) := nv_mm e1 edx
  have L : ∀ j < 4, E.load 1 (8 * j) 8 = [x.E.chunkP, x.E.eq, BitVec.ofNat 64 x.M.eqLen, x.E.ai].getD j 0 := fun j hj ↦
    ldW (b := x.E.fold) rfl (h.mem.rd hR (by omega) (hx.inv.fold j hj))
  have hm0 : Match E b60 st.data := match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩
    ⟨frame_known h.rsp, h.r8.trans (ptr0 _).symm, h.rcx.trans (ptr0 _).symm, trivial⟩ trivial trivial
    ⟨h.mem.load (o := 8) (v := x.sl + 8#64) (by simp [lB]), trivial⟩
  have hm : Match E s60 st.data := hm0.withVReg .mm0 (vecOk_vreg .mm0)
  have hc := nv_lt (E := E) m1 m2 (by omega) (by omega)
  -- what both leaves show
  have bd : ∀ {S : SState} {s : MachineState} {p : Nat}, Match E S s.data → writesWithin S [] = true → S.reg .rsp = some (.ptr 0 8) →
      S.reg .rcx = some (.ptr 2 0) → S.reg .r8 = some (.ptr 1 0) → S.reg .rdx = some (.reg .rdx) → S.reg .r10 = some (.reg .r10) →
      S.vreg .mm0 = some x0L → s.pc = Host.addrOf (k + p) → Bd x k p (x.accT i) s := fun {S s p} h1 hl r1 r2 r3 r4 r5 r6 hpc ↦
    { pc := hpc, rsp := h1.regs .rsp _ r1, df := h1.df.trans h.df, mem := h.mem.walk hx W.wf h1 hl (fun _ h ↦ h) rfl
      slot := h.slot.agree fun q hq ↦ slot_kept hx W.wf h1 hl rfl hq
      rcx := (h1.regs .rcx _ r2).trans (ptr0 _), r8 := (h1.regs .r8 _ r3).trans (ptr0 _), rdx := (h1.regs .rdx _ r4).trans h.rdx
      r10 := (h1.regs .r10 _ r5).trans h.r10
      v := fun j hj ↦ ((h1.vregs .mm0 _ r6 j (hv j hj)).trans (by interval_cases j <;> rfl)).trans (h.v j hj) }
  refine W.walk tr_acc hp w60 (ret := 0) h.pc hm ⟨trivial, trivial, trivial⟩ ⟨fun s ⟨h1, c1, h3⟩ ↦ .done _ (.inr ?_), fun s ⟨h1, c1, h3⟩ ↦ .done _ (.inl ?_),
    trivial⟩
  · have c := c1.1.symm.trans (nv_not hc)
    have hz : x.M.chunk = 0 := by
      have := of_decide_eq_true c.symm
      omega
    have e : x.accT (i + 1) = x.accT i := by rw [← accS_end i1, ← accS_start (i := i), hsm, hz, Nat.add_zero]
    exact { toBd := e ▸ bd h1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
              (by decide +kernel) h3, i1, i2
            r14 := (h1.regs .r14 _ (by decide +kernel)).trans e1, r11 := (h1.regs .r11 (.reg .r11) (by decide +kernel)).trans h.r11 }
  · have c := c1.1.symm.trans (nv_not hc)
    have hlt : i * x.M.chunk < (i + 1) * x.M.chunk := by
      have := of_decide_eq_false c.symm
      omega
    exact { toBd := accS_start (x := x) (i := i) ▸ bd h1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
              (by decide +kernel) (by decide +kernel) h3, i1, i2, t1 := Nat.le_refl _, t2 := hlt
            r14 := (h1.regs .r14 _ (by decide +kernel)).trans e1, r11 := (h1.regs .r11 (.reg .r11) (by decide +kernel)).trans h.r11
            rdi := (h1.regs .rdi _ (by decide +kernel)).trans m1
            r9 := ((h1.regs .r9 (.reg .rdx) (by decide +kernel)).trans edx).trans (by rw [show (i + 1) * x.M.chunk - i * x.M.chunk = x.M.chunk by omega])
            r15 := ((h1.regs .r15 (.reg .r11) (by decide +kernel)).trans h.r11).trans (by rw [Nat.mul_assoc, Nat.mul_comm x.M.chunk i])
            r13 := (h1.regs .r13 (.load 1 8 8) (by decide +kernel)).trans (L 1 (by decide))
            rsi := (h1.regs .rsi (.load 1 16 8) (by decide +kernel)).trans (L 2 (by decide))
            rbp := (h1.regs .rbp (.load 1 24 8) (by decide +kernel)).trans (L 3 (by decide))
            r12 := (h1.regs .r12 (.load 2 8 8) (by decide +kernel)).trans ((ldW (b := x.sl) rfl (h.slot.2 0 (by decide))).trans (by rw [accS_start])) }

/-- **From a task's end**: the next task, or the epilogue. -/
theorem end_go (hx : x.Ok) (hp : Placed code k) (h : AtEnd x k i st) :
    Eventually x.tr (fun s ↦ i + 1 = x.c.stop ∧ AtExit x k (x.accT x.c.stop) s ∨ AtTask x k (i + 1) s) st := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hx.nums h.i2
  have i1 := h.i1; have i2 := h.i2
  have W := h.mem.win hx (rds := []) (by simp)
  let E := wenv st.data [(x.B, 88), (x.sl, 56)] [] 0
  have e14 : (Sym.reg .r14).eval E = BitVec.ofNat 64 (i + 1) := h.r14
  have e16 : (Sym.load 0 16 8).eval E = BitVec.ofNat 64 x.c.stop := h.mem.load (by simp [Cx.base])
  have e24 : (Sym.load 0 24 8).eval E = BitVec.ofNat 64 (24 * x.M.chunk) := h.mem.load (by simp [lB])
  have hc := nv_eq (E := E) e14 e16 (by omega) n6
  have hm0 : Match E b56 st.data := match_ofMachine_ro (ro := []) ⟨rfl, rfl, trivial⟩ ⟨frame_known h.rsp, trivial⟩ trivial trivial trivial
  have hm : Match E s56 st.data := hm0.withVReg .mm0 (vecOk_vreg .mm0)
  refine W.walk tr_acc hp w56 (ret := 0) h.pc hm ⟨trivial, trivial, trivial⟩ ⟨fun s ⟨h1, c1, h3⟩ ↦ .done _ (.inl ?_), fun s ⟨h1, c1, h3⟩ ↦ .done _ (.inr ?_),
    trivial⟩
  · have e : i + 1 = x.c.stop := of_decide_eq_true (hc.symm.trans c1.1)
    exact ⟨e, h3, h1.regs .rsp (.ptr 0 8) (by decide +kernel), h1.df.trans h.df,
      h.mem.walk hx W.wf h1 (lim := []) (by decide +kernel) (fun _ h ↦ absurd h List.not_mem_nil) rfl,
      e ▸ h.slot.agree fun q hq ↦ slot_kept hx W.wf h1 (lim := []) (by decide +kernel) rfl hq⟩
  · have e : i + 1 ≠ x.c.stop := of_decide_eq_false (hc.symm.trans c1.1)
    exact
      { pc := h3, rsp := h1.regs .rsp (.ptr 0 8) (by decide +kernel), df := h1.df.trans h.df
        mem := h.mem.walk hx W.wf h1 (lim := []) (by decide +kernel) (fun _ h ↦ h) rfl
        slot := h.slot.agree fun q hq ↦ slot_kept hx W.wf h1 (lim := []) (by decide +kernel) rfl hq
        rcx := (h1.regs .rcx (.reg .rcx) (by decide +kernel)).trans h.rcx, r8 := (h1.regs .r8 (.reg .r8) (by decide +kernel)).trans h.r8
        rdx := (h1.regs .rdx (.reg .rdx) (by decide +kernel)).trans h.rdx, r10 := (h1.regs .r10 (.reg .r10) (by decide +kernel)).trans h.r10
        v := fun j hj ↦ ((h1.vregs .mm0 x0L (by decide +kernel) j (hv j hj)).trans (by interval_cases j <;> rfl)).trans (h.v j hj)
        i1 := by omega, i2 := by omega
        r14 := (h1.regs .r14 (.reg .r14) (by decide +kernel)).trans h.r14
        r11 := (h1.regs .r11 (.bin .add .W64 (.load 0 24 8) (.reg .r11)) (by decide +kernel)).trans
          ((nv_add e24 (show (Sym.reg .r11).eval E = _ from h.r11)).trans (by congr 1; ring)) }

/-- **A step**: the product of its two entries is added. It reaches no bounds check's panic. -/
theorem step_go (hx : x.Ok) (hp : Placed code k) (h : AtStep x k i t st) :
    Eventually x.tr (fun s ↦ t + 1 < (i + 1) * x.M.chunk ∧ AtStep x k i (t + 1) s ∨ AtEnd x k i s) st := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hx.nums h.i2
  have i1 := h.i1; have i2 := h.i2; have t1 := h.t1; have t2 := h.t2
  have r1 := hx.aiR
  have r2 := hx.eqR (t := t) (by omega)
  have r3 := hx.sumR (t := t) (by omega)
  have W := h.mem.win hx (rds := [(x.E.ai, 24), (x.E.eq + BitVec.ofNat 64 (24 * t), 24), (x.E.sums + BitVec.ofNat 64 (48 * t), 24)]) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact r1
    · exact r2
    · exact r3)
  let E := wenv st.data [(x.B, 88), (x.E.ai, 24), (x.E.eq + BitVec.ofNat 64 (24 * t), 24), (x.E.sums + BitVec.ofNat 64 (48 * t), 24), (x.sl, 56)] [1, 2, 3] 0
  have a8 : E.load 1 8 8 = x.E.sums := ldW (b := x.E.ai) rfl (h.mem.rd r1 (by decide) hx.inv.ai.1)
  have a16 : (Sym.load 1 16 8).eval E = BitVec.ofNat 64 x.M.sumsLen := ld (b := x.E.ai) rfl (h.mem.rd r1 (by decide) hx.inv.ai.2.1)
  have edi : (Sym.reg .rdi).eval E = BitVec.ofNat 64 t := h.rdi
  have esi : (Sym.reg .rsi).eval E = BitVec.ofNat 64 x.M.eqLen := h.rsi
  have e15 : (Sym.reg .r15).eval E = BitVec.ofNat 64 (24 * t) := h.r15
  have e9 : (Sym.bin .sub .W64 (.reg .r9) (.lit 1)).eval E = BitVec.ofNat 64 ((i + 1) * x.M.chunk - t - 1) :=
    nv_sub (show (Sym.reg .r9).eval E = _ from h.r9) (nv_lit 1) (by omega)
  have cE := nv_not (nv_lt (E := E) edi esi (by omega) (by omega))
  have cS := nv_not (nv_lt (E := E) edi a16 (by omega) (by omega))
  have cM := nv_not (nv_eq (E := E) e9 (nv_lit 0) (by omega) (by decide))
  have al1 : eqT.eval E = x.E.eq + BitVec.ofNat 64 (24 * t) + BitVec.ofInt 64 0 := by
    rw [eqT, eval_mkAdd64]
    show reg st.data .r13 + reg st.data .r15 = _
    rw [h.r13, h.r15]
    exact (ptr0 _).symm
  have al2 : sumsT.eval E = x.E.sums + BitVec.ofNat 64 (48 * t) + BitVec.ofInt 64 0 := by
    rw [sumsT, eval_mkAdd64, eval_mkBin]
    show E.load 1 8 8 + (Sym.bin .mul .W64 (.reg .r15) (.lit 2)).eval E = _
    rw [a8, nv_mul e15 2, show 24 * t * 2 = 48 * t by omega]
    exact (ptr0 _).symm
  have hm0 : Match E b76 st.data := match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
    ⟨frame_known h.rsp, h.rbp.trans (ptr0 _).symm, h.rcx.trans (ptr0 _).symm, trivial⟩ trivial trivial ⟨al1, al2, trivial⟩
  have hm : Match E s76 st.data := hm0.withVReg .mm0 (vecOk_vreg .mm0)
  have A := acc_eval (E := E) (u := x.accS i t) (a := x.M.eqv t) (b := x.M.sumv t) h.r12 h.r10 h.v
    (fun j hj ↦ ldW (b := x.E.eq + BitVec.ofNat 64 (24 * t)) rfl (h.mem.rd r2 (by omega) (hx.inv.eq t (by omega) j hj)))
    fun j hj ↦ ldW (b := x.E.sums + BitVec.ofNat 64 (48 * t)) rfl (h.mem.rd r3 (by omega) (hx.inv.sums t (by omega) j hj))
  rw [← accS_succ t1] at A
  have hsl : ([(x.B, 88), (x.E.ai, 24), (x.E.eq + BitVec.ofNat 64 (24 * t), 24), (x.E.sums + BitVec.ofNat 64 (48 * t), 24), (x.sl, 56)] :
    List (BitVec 64 × Nat))[4]? = some (x.sl, 56) := rfl
  -- what the two leaves without a panic show
  have bd : ∀ {s : MachineState} {p : Nat}, Match E w76.S2 s.data → s.pc = Host.addrOf (k + p) → Bd x k p (x.accS i (t + 1)) s := fun {s p} h1 hpc ↦
    { pc := hpc, rsp := h1.regs .rsp (.ptr 0 8) (by decide +kernel), df := h1.df.trans h.df
      mem := h.mem.walk hx W.wf h1 (lim := [(4, 8, 56)]) (by decide +kernel) (fun _ h ↦ h) rfl
      slot := by
        refine ⟨h.slot.1.of_agree fun o ho ↦ Win.byte W.wf h1 (lim := [(4, 8, 56)]) (by decide +kernel) fun p hp b n hg o' h2 h3 e ↦ ?_, fun j hj ↦ ?_⟩
        · cases List.mem_singleton.1 hp
          cases hg
          have h2 : 8 ≤ o' := h2
          have h3 : o' < 56 := h3
          have hn := hx.sl_nw
          unfold NoWrap at hn
          have := congrArg BitVec.toNat e
          rw [add_off, Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at this
          omega
        · refine stored h1 hsl (v := accL.getD j (.lit 0)) (by omega) (fun o ho ↦ ?_) (A j hj)
          have : ∀ j < 6, ∀ o < 8, findWrite 4 (8 + 8 * j + o) w76.S2.mem = some (accL.getD j (.lit 0), o) := by decide +kernel
          exact this j hj o ho
      rcx := (h1.regs .rcx (.ptr 4 0) (by decide +kernel)).trans (ptr0 _), r8 := (h1.regs .r8 (.reg .r8) (by decide +kernel)).trans h.r8
      rdx := (h1.regs .rdx (.reg .rdx) (by decide +kernel)).trans h.rdx, r10 := (h1.regs .r10 acc1S (by decide +kernel)).trans (A 1 (by decide))
      v := fun j hj ↦ (h1.vregs .mm0 [acc2S, acc3S, acc4S, acc5S] (by decide +kernel) j (hv j hj)).trans (by
        have := A (j + 2) (by omega)
        interval_cases j <;> exact this) }
  refine W.walk tr_acc hp w76 (ret := 0) h.pc hm ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨h1, c1, h3⟩ ↦ ?_, fun s ⟨h1, c1, h3⟩ ↦ ?_, fun s ⟨h1, c1, h3⟩ ↦ .done _ (.inl ?_), fun s ⟨h1, c1, h3⟩ ↦ .done _ (.inr ?_), trivial⟩
  · exact absurd (of_decide_eq_true (cE.symm.trans c1.1)) (by omega)
  · exact absurd (of_decide_eq_true (cS.symm.trans c1.1)) (by omega)
  · have hlt : t + 1 < (i + 1) * x.M.chunk := by
      have := of_decide_eq_true (cM.symm.trans c1.1)
      omega
    exact ⟨hlt, { toBd := bd h1 h3, i1, i2, t1 := by omega, t2 := hlt
                  r14 := (h1.regs .r14 (.reg .r14) (by decide +kernel)).trans h.r14, r11 := (h1.regs .r11 (.reg .r11) (by decide +kernel)).trans h.r11
                  rdi := (h1.regs .rdi _ (by decide +kernel)).trans (nv_add edi (nv_lit 1))
                  r9 := ((h1.regs .r9 _ (by decide +kernel)).trans e9).trans (by rw [Nat.sub_sub])
                  r15 := ((h1.regs .r15 (.bin .add .W64 (.lit 24) (.reg .r15)) (by decide +kernel)).trans (nv_add (nv_lit 24) e15)).trans (by congr 1; omega)
                  r13 := (h1.regs .r13 (.reg .r13) (by decide +kernel)).trans h.r13, rsi := (h1.regs .rsi (.reg .rsi) (by decide +kernel)).trans h.rsi
                  rbp := (h1.regs .rbp (.ptr 1 0) (by decide +kernel)).trans (ptr0 _)
                  r12 := (h1.regs .r12 acc0S (by decide +kernel)).trans (A 0 (by decide)) }⟩
  · have he : t + 1 = (i + 1) * x.M.chunk := by
      have := of_decide_eq_false (cM.symm.trans c1.1)
      omega
    exact { toBd := by rw [← accS_end i1, ← he]; exact bd h1 h3, i1, i2
            r14 := (h1.regs .r14 (.reg .r14) (by decide +kernel)).trans h.r14, r11 := (h1.regs .r11 (.reg .r11) (by decide +kernel)).trans h.r11 }

/-! ## The loops -/

/-- A task's steps. -/
theorem steps_go (hx : x.Ok) (hp : Placed code k) : ∀ (n t : Nat) (st : MachineState), (i + 1) * x.M.chunk - t ≤ n → AtStep x k i t st →
    Eventually x.tr (AtEnd x k i) st := by
  intro n
  induction n with
  | zero => exact fun t st hn h ↦ absurd h.t2 (by omega)
  | succ n ih =>
    exact fun t st hn h ↦ Eventually.bindR (step_go hx hp h) fun s h1 ↦ h1.elim (fun h1 ↦ ih (t + 1) s (by omega) h1.2) fun h1 ↦ .done _ h1

/-- **The claim's tasks.** -/
theorem tasks_go (hx : x.Ok) (hp : Placed code k) : ∀ (n i : Nat) (st : MachineState), x.c.stop - i ≤ n → AtTask x k i st →
    Eventually x.tr (AtExit x k (x.accT x.c.stop)) st := by
  intro n
  induction n with
  | zero => exact fun i st hn h ↦ absurd h.i2 (by omega)
  | succ n ih =>
    intro i st hn h
    have fin : ∀ s, AtEnd x k i s → Eventually x.tr (AtExit x k (x.accT x.c.stop)) s := fun s h1 ↦ Eventually.bindR (end_go hx hp h1) fun s' h2 ↦
      h2.elim (fun h2 ↦ .done _ h2.2) fun h2 ↦ ih (i + 1) s' (by omega) h2
    exact Eventually.bindR (task_go hx hp h) fun s h1 ↦ h1.elim (fun h1 ↦ Eventually.bindR (steps_go hx hp _ _ s (Nat.le_refl _) h1) fin) (fin s)

end

end

end ProverX64V3Clmul.KeccakGkr.Value
