module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueInlWalks
public import ProverAsm.Runtime.LibcWitness.Confine
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueInlWalks

/-!
# `AtInstance::value`'s dispatch where `Witness::prove` runs the claim itself: the loops (x86-64)

- `IW`, `IMem`: what the path writes, and the memory along it; `Site`: the dispatch's head, from which it runs;
- `AtTask`, `AtStep`, `AtEnd`: at a task's head, a step's head, a task's end, the accumulator's value in the registers and in memory;
- `task_go`, `step_go`, `end_go`: the walks; `tasks_go`: all tasks, to the path's end (`Fin`); `entry_go`: the accumulator taken and zeroed;
- `value_inl`: the path, to the dispatch's end as the pool's path leaves it (`ValueEnd`).

No walk reaches a bounds check's panic: a task's steps have their entries in both tables.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.ValueInl

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessProve
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off apart_of_off ldW ld ptr0)
open ProverX64V3Clmul.KeccakGkr.RowsSums (nv_lit nv_add nv_lt nv_eq nv_not nv_sub nv_mul)
open ProverX64V3Clmul.KeccakGkr.Value (Win xS clS chS lo hi qOf_mul ev_x ev_cl ev_ch nv_mm stored x0L accS_start accS_succ accS_end)
open ProverAsm.FieldE (F192 F192Unreduced mulUnreduced)

set_option Elab.async false

sym_walk wA := run code jt (cuts ++ stopSites) 1558 sA
sym_walk wT := run code jt (cuts ++ stopSites) 1847 sT
sym_walk wS := run code jt (cuts ++ stopSites) 1863 sS
sym_walk wE := run code jt (cuts ++ stopSites) 1843 sE

@[expose] public section

/-! ## The step's words -/

def eA (j : Nat) : Sym := .load 1 (8 * j) 8
def sA' (j : Nat) : Sym := .load 2 (8 * j) 8

/-- The accumulator's six words after a step. -/
def acc0S : Sym :=
  xS (.reg .r15) (xS (clS (eA 2) (sA' 2)) (xS (clS (eA 1) (sA' 1)) (xS (clS (eA 0) (sA' 0)) (clS (xS (eA 1) (eA 2)) (xS (sA' 2) (sA' 1))))))
def acc1S : Sym :=
  xS (.reg .r8) (xS (chS (eA 2) (sA' 2)) (xS (chS (eA 1) (sA' 1)) (xS (chS (eA 0) (sA' 0)) (chS (xS (eA 1) (eA 2)) (xS (sA' 2) (sA' 1))))))
def acc2S : Sym :=
  xS (xS (clS (xS (eA 0) (eA 1)) (xS (sA' 1) (sA' 0))) (xS (clS (eA 0) (sA' 0)) (clS (xS (eA 1) (eA 2)) (xS (sA' 2) (sA' 1))))) (.vreg .mm0 0)
def acc3S : Sym :=
  xS (xS (chS (xS (eA 0) (eA 1)) (xS (sA' 1) (sA' 0))) (xS (chS (eA 0) (sA' 0)) (chS (xS (eA 1) (eA 2)) (xS (sA' 2) (sA' 1))))) (.vreg .mm0 1)
def acc4S : Sym := xS (xS (xS (clS (eA 0) (sA' 0)) (clS (eA 1) (sA' 1))) (clS (xS (eA 0) (eA 2)) (xS (sA' 2) (sA' 0)))) (.vreg .mm0 2)
def acc5S : Sym := xS (xS (xS (chS (eA 0) (sA' 0)) (chS (eA 1) (sA' 1))) (chS (xS (eA 0) (eA 2)) (xS (sA' 2) (sA' 0)))) (.vreg .mm0 3)

/-- The tasks' workers left for the claim: at most one. -/
def leftS : Sym :=
  .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.load 0 1064 8) (.bin .mul .W64 (.load 1 0 8) (.load 0 1056 8))) (.load 0 1056 8)))
    (.load 0 1056 8) (.bin .sub .W64 (.load 0 1064 8) (.bin .mul .W64 (.load 1 0 8) (.load 0 1056 8)))

def accL : List Sym := [acc0S, acc1S, acc2S, acc3S, acc4S, acc5S]

/-! ## The path's memory -/

/-- What the path writes besides `IN_TASK`: the frame's lowest bytes and the callees' stack (the head's), four words of the frame, worker `0`'s accumulator. -/
def IW (c : Call) (g : Nat → BitVec 64) (q : BitVec 64) : Prop :=
  InRange c.base 16 q ∨ InRange c.lo (c.S - 8) q ∨ (∃ o ∈ [32, 40, 72, 88], InRange (c.base + BitVec.ofNat 64 o) 8 q) ∨ InRange (g 131) 56 q

/-- **The memory along the path**, from the head's `d0`: changed only at `IN_TASK`, which is set, and in `IW`; `TOPOLOGY`'s count in its slot. -/
structure IMem [Host] (c : Call) (g : Nat → BitVec 64) (d0 d : DataMem) : Prop where
  kept : Kept d0 d
  same : SameOutside d0 d fun q ↦ q = c.X.it ∨ IW c g q
  it : d.get? c.X.it = some 1
  cnt : WordAt d (c.base + BitVec.ofNat 64 72) 8 (g 128).toNat

/-- **Worker `0`'s accumulator holds `u`.** -/
def Cell (g : Nat → BitVec 64) (d : DataMem) (u : F192Unreduced) : Prop :=
  WordAt d (g 131) 8 1 ∧ ∀ j < 6, WordAt d (g 131 + BitVec.ofNat 64 (8 + 8 * j)) 8 (qOf u j).toNat

variable [Host]

/-- The whole job as one claim of worker `0`. -/
def cx (c : Call) (g : Nat → BitVec 64) (st0 : MachineState) : Value.Cx where
  E := valE c g
  M := valM c
  rt := c.rt
  S := 0
  S' := 0
  m0 := st0.data
  tb := 0
  c := ⟨0, tasksM c, 0⟩

/-- **The dispatch's head**, from which the path runs. -/
structure Site (k : Nat) (c : Call) (g : Nat → BitVec 64) (st0 : MachineState) (lines : Nat → BitVec 64 × Nat) (σc : RtState) : Prop where
  he : Entry c
  hI : WorkerIdx c
  hA : At2 k c.m0 2008 (Out c) NoH c1406 (P1394 c) g st0 (rtRel (RelC c))
  hr : RunAt c lines (valBl c g) (sp1 c) σc st0.data

/-- A region that the path only reads. -/
def Rg (c : Call) (g : Nat → BitVec 64) (d0 : DataMem) (r : BitVec 64 × Nat) : Prop :=
  0 < r.2 ∧ NoWrap r.1 r.2 ∧ ∀ i < r.2, ¬ scratchRet c.m0 c.n (r.1 + BitVec.ofNat 64 i) ∧ ¬ InRange (g 131) (128 * c.X.T) (r.1 + BitVec.ofNat 64 i) ∧
    r.1 + BitVec.ofNat 64 i ≠ c.X.it ∧ (d0.get? (r.1 + BitVec.ofNat 64 i)).isSome

/-! ## The loops' states -/

/-- **Between two walks**, at directive `p`, the accumulator `u`. -/
structure Bd (k : Nat) (c : Call) (g : Nat → BitVec 64) (d0 : DataMem) (p : Nat) (u : F192Unreduced) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + p)
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  mem : IMem c g d0 st.data.dmem
  stride : WordAt st.data.dmem (c.base + BitVec.ofNat 64 32) 8 12288
  val : WordAt st.data.dmem (c.base + BitVec.ofNat 64 40) 8 (g 131 + 8#64).toNat
  cell : Cell g st.data.dmem u
  rax : reg st.data .rax = g 131
  r9 : reg st.data .r9 = c.base + 592#64
  rdx : reg st.data .rdx = BitVec.ofNat 64 512
  r8 : reg st.data .r8 = qOf u 1
  v : ∀ j < 4, lane64 (st.data.zmms.get512 .mm0) j = qOf u (j + 2)

/-- At the head of task `i`. -/
structure AtTask (k : Nat) (c : Call) (g : Nat → BitVec 64) (st0 : MachineState) (i : Nat) (st : MachineState) : Prop
    extends Bd k c g st0.data.dmem 1847 ((cx c g st0).accT i) st where
  lt : i < tasksM c
  rbp : reg st.data .rbp = BitVec.ofNat 64 i
  r14 : reg st.data .r14 = BitVec.ofNat 64 (12288 * i)

/-- At the end of task `i`. -/
structure AtEnd (k : Nat) (c : Call) (g : Nat → BitVec 64) (st0 : MachineState) (i : Nat) (st : MachineState) : Prop
    extends Bd k c g st0.data.dmem 1843 ((cx c g st0).accT (i + 1)) st where
  lt : i < tasksM c
  rbp : reg st.data .rbp = BitVec.ofNat 64 (i + 1)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (12288 * i)

/-- At step `t` of task `i`. -/
structure AtStep (k : Nat) (c : Call) (g : Nat → BitVec 64) (st0 : MachineState) (i t : Nat) (st : MachineState) : Prop
    extends Bd k c g st0.data.dmem 1863 ((cx c g st0).accS i t) st where
  lt : i < tasksM c
  t1 : i * 512 ≤ t
  t2 : t < (i + 1) * 512
  rbp : reg st.data .rbp = BitVec.ofNat 64 (i + 1)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (12288 * i)
  rdi : reg st.data .rdi = BitVec.ofNat 64 t
  r10 : reg st.data .r10 = BitVec.ofNat 64 ((i + 1) * 512 - t)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (24 * t)
  rbx : reg st.data .rbx = g 52
  rsi : reg st.data .rsi = BitVec.ofNat 64 (nM c)
  rcx : reg st.data .rcx = c.base + 360#64
  r15 : reg st.data .r15 = qOf ((cx c g st0).accS i t) 0

/-- **The path's end**: `IN_TASK` clear again, the accumulator `u`. -/
structure Fin (k : Nat) (c : Call) (g : Nat → BitVec 64) (d0 : DataMem) (u : F192Unreduced) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1529)
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  kept : Kept d0 st.data.dmem
  same : SameOutside d0 st.data.dmem (IW c g)
  cnt : WordAt st.data.dmem (c.base + BitVec.ofNat 64 72) 8 (g 128).toNat
  cell : Cell g st.data.dmem u

end

public section

section
variable [Host] {E : Env}

/-- **The accumulator's words after a step**: the product added. -/
theorem acc_eval {u : F192Unreduced} {a b : F192} (h15 : E.regs .r15 = qOf u 0) (h8 : E.regs .r8 = qOf u 1)
    (hv : ∀ j < 4, lane64 (E.zmms .mm0) j = qOf u (j + 2)) (ha : ∀ j < 3, E.load 1 (8 * j) 8 = [a.c0, a.c1, a.c2].getD j 0)
    (hb : ∀ j < 3, E.load 2 (8 * j) 8 = [b.c0, b.c1, b.c2].getD j 0) : ∀ j < 6, (accL.getD j (.lit 0)).eval E = qOf (uxor u (mulUnreduced a b)) j := by
  have a0 : (eA 0).eval E = a.c0 := ha 0 (by decide)
  have a1 : (eA 1).eval E = a.c1 := ha 1 (by decide)
  have a2 : (eA 2).eval E = a.c2 := ha 2 (by decide)
  have b0 : (sA' 0).eval E = b.c0 := hb 0 (by decide)
  have b1 : (sA' 1).eval E = b.c1 := hb 1 (by decide)
  have b2 : (sA' 2).eval E = b.c2 := hb 2 (by decide)
  have e15 : (Sym.reg .r15).eval E = qOf u 0 := h15
  have e8 : (Sym.reg .r8).eval E = qOf u 1 := h8
  have v0 : (Sym.vreg .mm0 0).eval E = qOf u 2 := hv 0 (by decide)
  have v1 : (Sym.vreg .mm0 1).eval E = qOf u 3 := hv 1 (by decide)
  have v2 : (Sym.vreg .mm0 2).eval E = qOf u 4 := hv 2 (by decide)
  have v3 : (Sym.vreg .mm0 3).eval E = qOf u 5 := hv 3 (by decide)
  obtain ⟨q0, q1, q2, q3, q4, q5⟩ := qOf_mul a b
  intro j hj
  rw [qOf_uxor _ _ hj]
  interval_cases j <;>
    simp only [accL, List.getD_cons_zero, List.getD_cons_succ, acc0S, acc1S, acc2S, acc3S, acc4S, acc5S, ev_x, ev_cl, ev_ch, a0, a1, a2, b0, b1, b2, e15, e8,
      v0, v1, v2, v3, q0, q1, q2, q3, q4, q5, BitVec.xor_comm b.c2 b.c1, BitVec.xor_comm b.c1 b.c0, BitVec.xor_comm b.c2 b.c0] <;> ac_rfl

end

variable [Host] {k : Nat} {c : Call} {g : Nat → BitVec 64} {st0 : MachineState} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {i t : Nat}

namespace Site
variable (h : Site k c g st0 lines σc)
include h

theorem hB : PBuf c g st0.data := h.hA.p.1

theorem fr_at {i : Nat} (hi : i < 2016) : (c.base + BitVec.ofNat 64 i).toNat = c.base.toNat + i ∧ c.base.toNat + 2016 ≤ 2 ^ 64 := by
  obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := h.he.rsp_toNat
  exact ⟨toNat_add_ofNat _ _ (by omega), by omega⟩

theorem slotB {q : BitVec 64} (hq : InRange (g 131) 56 q) : InRange (g 131) (128 * c.X.T) q := by
  have := h.hB.T1
  unfold InRange at hq ⊢
  omega

theorem slot_nw : NoWrap (g 131) 56 := by
  have h1 := h.hB.nw
  have := h.hB.T1
  unfold NoWrap
  omega

/-- The accumulators are none of the stack. -/
theorem acc_stk {q : BitVec 64} (hq : InRange (g 131) (128 * c.X.T) q) : ¬ scratchRet c.m0 c.n q := h.he.block_not_stack h.hr List.mem_cons_self hq

omit h in
theorem itShared : c.X.Shared lines st0.data.dmem c.X.it := .inr (.inl (.inr (.inl (ProverX64V3Clmul.Mle.FillTab.inRange_self _))))

/-- `IN_TASK` is none of the stack and of the accumulators. -/
theorem it_off : ¬ scratchRet c.m0 c.n c.X.it ∧ ¬ InRange (g 131) (128 * c.X.T) c.X.it :=
  ⟨fun hs ↦ h.hr.stackX _ (.inl hs) itShared, fun hb ↦ (h.hr.blOff _ List.mem_cons_self _ hb).1 itShared⟩

/-- What the path writes is on the stack or in the accumulators. -/
theorem iw {q : BitVec 64} (hq : IW c g q) : scratchRet c.m0 c.n q ∨ InRange (g 131) (128 * c.X.T) q := by
  rcases hq with hq | hq | ⟨o, ho, hq⟩ | hq
  · exact .inl (frame_scratch h.he (by unfold InRange at hq ⊢; omega))
  · exact .inl (h.he.out_stack hq).1
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    have ho : o ≤ 88 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega
    rw [add_add_ofNat]
    exact .inl (h.he.frame_stack (by omega))
  · exact .inr (h.slotB hq)

/-- A byte that the path only reads is as at the head. -/
theorem ro {d : DataMem} (hm : IMem c g st0.data.dmem d) {r : BitVec 64 × Nat} (hr : Rg c g st0.data.dmem r) {i : Nat} (hi : i < r.2) :
    d.get? (r.1 + BitVec.ofNat 64 i) = st0.data.dmem.get? (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3, -⟩ := hr.2.2 i hi
  exact hm.same _ fun hq ↦ hq.elim h3 fun hq ↦ (h.iw hq).elim h1 h2

/-- A word of the head's frame that the path does not write. -/
theorem word {d : DataMem} (hm : IMem c g st0.data.dmem d) {o : Nat} {v : Sym} (hw : (⟨0, o, 8, v⟩ : Write) ∈ c1406.words)
    (ho : 16 ≤ o ∧ o + 8 ≤ 2016 ∧ ∀ s ∈ [32, 40, 72, 88], o + 8 ≤ s ∨ s + 8 ≤ o) :
    WordAt d (c.base + BitVec.ofNat 64 o) 8 (v.eval (c1406.envAt k g st0.data)).toNat := by
  have hb0 : (c1406.envAt k g st0.data).regions[0]? = some (c.base, 2016) := region0 h.hA rfl
  refine (At2.wordAt0 h.hA hb0 hw).of_agree fun i hi ↦ ?_
  rw [add_add_ofNat]
  obtain ⟨e, hn⟩ := h.fr_at (i := o + i) (by omega)
  have hst := h.he.frame_stack (i := o + i) (by omega)
  obtain ⟨b1, b2, b3, b4, hnn, hS0⟩ := h.he.rsp_toNat
  refine hm.same _ fun hq ↦ ?_
  rcases hq with hq | hq | hq | ⟨s, hs, hq⟩ | hq
  · exact h.it_off.1 (hq ▸ hst)
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e] at hq; omega
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e] at hq; omega
  · have h1 := ho.2.2 s hs
    have hs8 : s ≤ 88 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; omega
    have e' := (h.fr_at (i := s) (by omega)).1
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e, e'] at hq
    omega
  · exact h.acc_stk (h.slotB hq) hst

/-- **The windows of a walk of the loops**: the frame, regions that are only read, the accumulator. -/
theorem win {d : DataMem} (hm : IMem c g st0.data.dmem d) {rds : List (BitVec 64 × Nat)} (hr : ∀ r ∈ rds, Rg c g st0.data.dmem r) :
    Win (fun _ ↦ True) (fun _ ↦ True) d ((c.base, 2016) :: (rds ++ [(g 131, 56)])) (List.range' 1 rds.length) := by
  have hfn : NoWrap c.base 2016 := (h.fr_at (i := 0) (by decide)).2
  have fstk : ∀ {q}, InRange c.base 2016 q → scratchRet c.m0 c.n q := fun hq ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact h.he.frame_stack hj
  have slb : ∀ i < 56, InRange (g 131) 56 (g 131 + BitVec.ofNat 64 i) := fun i hi ↦ inRange_of_lt _ hi
  have a1 : ∀ r ∈ rds, Apart c.base 2016 r.1 r.2 := fun r h' ↦
    (apart_of_off (hr r h').1 (by decide) (fun i hi hf ↦ ((hr r h').2.2 i hi).1 (fstk hf)) hfn).symm
  have a2 : Apart c.base 2016 (g 131) 56 :=
    apart_of_off (by decide) (by decide) (fun i hi hs ↦ h.acc_stk (h.slotB hs) (h.he.frame_stack hi)) h.slot_nw
  have a3 : ∀ r ∈ rds, Apart (g 131) 56 r.1 r.2 := fun r h' ↦
    (apart_of_off (hr r h').1 (by decide) (fun i hi hs ↦ ((hr r h').2.2 i hi).2.1 (h.slotB hs)) h.slot_nw).symm
  refine ⟨fun r h' ↦ ?_, fun i r hi ↦ ?_⟩
  · rcases List.mem_cons.1 h' with rfl | h'
    · exact ⟨fun i hi ↦ hm.kept _ (h.hr.stackMapped h.he (h.he.frame_stack hi)), hfn, fun _ _ ↦ trivial⟩
    · rcases List.mem_append.1 h' with h' | h'
      · exact ⟨fun i hi ↦ hm.kept _ ((hr r h').2.2 i hi).2.2.2, (hr r h').2.1, fun _ _ ↦ trivial⟩
      · cases List.mem_singleton.1 h'
        exact ⟨fun i hi ↦ hm.kept _ (h.hr.block_off List.mem_cons_self (h.slotB (slb i hi))).2, h.slot_nw, fun _ _ ↦ trivial⟩
  · have tail : ∀ {j : Nat} {r' : BitVec 64 × Nat}, (rds ++ [(g 131, 56)])[j]? = some r' → (j < rds.length ∧ r' ∈ rds) ∨ (j = rds.length ∧ r' = (g 131, 56)) :=
      fun {j r'} hj ↦ by
        rcases Nat.lt_or_ge j rds.length with h | h
        · rw [List.getElem?_append_left h] at hj
          exact .inl ⟨h, List.mem_of_getElem? hj⟩
        · rw [List.getElem?_append_right h] at hj
          have h0 : j - rds.length = 0 := by
            have := (List.getElem?_eq_some_iff.mp hj).1
            simpa using this
          rw [h0] at hj
          cases hj
          exact .inr ⟨by omega, rfl⟩
    cases i with
    | zero =>
      cases hi
      refine .inr ⟨fun _ _ ↦ trivial, fun j r' hj hr' ↦ ?_⟩
      cases j with
      | zero => exact absurd rfl hj
      | succ j => exact (tail hr').elim (fun h ↦ a1 _ h.2) fun h ↦ h.2 ▸ a2
    | succ i =>
      rcases tail hi with ⟨h, -⟩ | ⟨rfl, rfl⟩
      · exact .inl (by simp only [List.mem_range'_1]; omega)
      · refine .inr ⟨fun _ _ ↦ trivial, fun j r' hj hr' ↦ ?_⟩
        cases j with
        | zero => cases hr'; exact a2.symm
        | succ j => exact (tail hr').elim (fun h ↦ a3 _ h.2) fun h ↦ absurd (congrArg (· + 1) h.1) hj

omit h in
/-- **What a walk of the loops keeps**: a byte off its words of the frame (`32`, `40`, `88`) and the accumulator's bytes that it writes. -/
theorem byte {m m' : MachineData} {rds : List (BitVec 64 × Nat)} {ro : List Nat} (hwf : (wenv m ((c.base, 2016) :: (rds ++ [(g 131, 56)])) ro 0).WFRo)
    {S : SState} (hm : Match (wenv m ((c.base, 2016) :: (rds ++ [(g 131, 56)])) ro 0) S m') {fl : List Nat} {a : Nat}
    (hl : writesWithin S (fl.map (fun o ↦ (0, o, o + 8)) ++ [(rds.length + 1, a, 56)]) = true) {q : BitVec 64}
    (h1 : ∀ o ∈ fl, ¬ InRange (c.base + BitVec.ofNat 64 o) 8 q) (h2 : ∀ i, a ≤ i → i < 56 → q ≠ g 131 + BitVec.ofNat 64 i) :
    m'.dmem.get? q = m.dmem.get? q := by
  refine Win.byte hwf hm hl fun p hp b n hg i hi1 hi2 e ↦ ?_
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hp
    cases hg
    refine h1 o ho ?_
    have hi1 : o ≤ i := hi1
    have hi2 : i < o + 8 := hi2
    rw [e, show i = o + (i - o) by omega, ← add_add_ofNat]
    exact inRange_of_lt _ (by omega)
  · cases List.mem_singleton.1 hp
    rw [show ((c.base, 2016) :: (rds ++ [(g 131, 56)]))[rds.length + 1]? = some (g 131, 56) by simp] at hg
    cases hg
    exact h2 i hi1 hi2 e

/-- **The path's memory after a walk.** -/
theorem walkMem {m m' : MachineData} {rds : List (BitVec 64 × Nat)} {ro : List Nat} (hwf : (wenv m ((c.base, 2016) :: (rds ++ [(g 131, 56)])) ro 0).WFRo)
    (hM : IMem c g st0.data.dmem m.dmem) {S : SState} (hm : Match (wenv m ((c.base, 2016) :: (rds ++ [(g 131, 56)])) ro 0) S m') {fl : List Nat} {a : Nat}
    (hl : writesWithin S (fl.map (fun o ↦ (0, o, o + 8)) ++ [(rds.length + 1, a, 56)]) = true) (hfl : ∀ o ∈ fl, o ∈ [32, 40, 88]) :
    IMem c g st0.data.dmem m'.dmem := by
  have hfr : ∀ {i : Nat}, i < 2016 → (∀ o ∈ fl, i < o ∨ o + 8 ≤ i) → m'.dmem.get? (c.base + BitVec.ofNat 64 i) = m.dmem.get? (c.base + BitVec.ofNat 64 i) :=
    fun {i} hi ho ↦ byte hwf hm hl (fun o ho' hin ↦ by
      have h1 := ho o ho'
      have h2 : o ≤ 88 := by have := hfl o ho'; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
      obtain ⟨e1, e2⟩ := h.fr_at hi
      have e3 := (h.fr_at (i := o) (by omega)).1
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e1, e3] at hin
      omega) fun j _ hj e ↦ h.acc_stk (h.slotB (e ▸ inRange_of_lt _ hj)) (h.he.frame_stack hi)
  refine ⟨fun q hq ↦ hm.kept_ro hwf q (hM.kept q hq), fun q hq ↦ ?_, ?_, hM.cnt.of_agree fun i hi ↦ ?_⟩
  · refine (byte hwf hm hl (fun o ho hin ↦ hq (.inr (.inr (.inr (.inl ⟨o, ?_, hin⟩))))) fun j _ hj e ↦
      hq (.inr (.inr (.inr (.inr (e ▸ inRange_of_lt _ hj)))))).trans (hM.same q hq)
    have := hfl o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    omega
  · refine (byte hwf hm hl (fun o ho hin ↦ h.it_off.1 ?_) fun j _ hj e ↦ h.it_off.2 (h.slotB (by rw [e]; exact inRange_of_lt _ hj))).trans hM.it
    obtain ⟨j, hj, e⟩ := eq_add_of_inRange hin
    have h2 : o ≤ 88 := by have := hfl o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
    rw [e, add_add_ofNat]
    exact h.he.frame_stack (by omega)
  · rw [add_add_ofNat]
    refine hfr (by omega) fun o ho ↦ ?_
    have := hfl o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    omega

/-- The entries of the job's tables. -/
theorem entryR {b : Region} (hb : b ∈ blk1239 c g) {a : BitVec 64} {o n : Nat} (ha : a = b.1 + BitVec.ofNat 64 o) (h0 : 0 < n) (hn : o + n ≤ b.2) :
    Rg c g st0.data.dmem (a, n) := by
  subst ha
  have hb' : b ∈ valBl c g := List.mem_cons_of_mem _ hb
  have hnw := h.hr.blockNw hb'
  unfold NoWrap at hnw
  refine ⟨h0, ?_, fun i hi ↦ ?_⟩
  · show (b.1 + BitVec.ofNat 64 o).toNat + n ≤ 2 ^ 64
    rw [toNat_add_ofNat _ _ (by omega)]; omega
  · have hi : i < n := hi
    have hin : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by rw [add_add_ofNat]; exact inRange_of_lt _ (by omega)
    exact ⟨h.he.block_not_stack h.hr hb' hin, ProverX64V3Clmul.Runtime.not_inRange_of_apart ((List.pairwise_cons.mp h.hB.run.2.2).1 b hb) h.hB.nw (h.hr.blockNw hb') hin,
      fun e ↦ (h.hr.blOff b hb' _ hin).1 (e ▸ itShared), (h.hr.block_off hb' hin).2⟩

theorem eqR (ht : t < nM c) : Rg c g st0.data.dmem (g 52 + BitVec.ofNat 64 (24 * t), 24) := by
  have h1 := h.hB.k.eqLen.2.1
  rw [eqM_size h.he] at h1
  exact h.entryR (b := (g 52, 24 * (g 51).toNat)) (by simp [blk1239, keptBl]) rfl (by decide) (by dsimp only; omega)

theorem sumR (ht : t < nM c) : Rg c g st0.data.dmem (g 82 + BitVec.ofNat 64 (48 * t), 24) := by
  have h1 := h.hB.ai.sumsLen.2.2
  have hm : (g 82, 48 * (g 81).toNat) ∈ blk1239 c g := by
    have h0 : g 81 ≠ 0 := by intro e; rw [e] at h1; simp at h1; omega
    unfold blk1239 capBl
    rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  exact h.entryR hm rfl (by decide) (by dsimp only; omega)

end Site

/-- The steps of a walk are the machine's. -/
theorem tr1 : ∀ s P, step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe s P → Eventually (step1 Host.exe) P s := fun _ _ h ↦ .one (LibcWitness.allIn_all (step1Acc_iff.mp h))

omit [Host] in
theorem hv4 (j : Nat) (hj : j < 4) : 64 * j < AvxWidth.W512.bits := by show 64 * j < 512; omega

omit [Host] in
/-- An accumulator whose bytes stay. -/
theorem Cell.agree {d d' : DataMem} {u : F192Unreduced} (h : Cell g d u) (hs : ∀ i < 56, d'.get? (g 131 + BitVec.ofNat 64 i) = d.get? (g 131 + BitVec.ofNat 64 i)) :
    Cell g d' u :=
  ⟨h.1.of_agree fun i hi ↦ hs i (by omega), fun j hj ↦ (h.2 j hj).of_agree fun i hi ↦ by rw [add_off]; exact hs _ (by omega)⟩

/-- **After a walk of the loops that writes no word of the frame**, its registers as the leaf's. -/
theorem Bd.next (h : Site k c g st0 lines σc) {p p' : Nat} {u u' : F192Unreduced} {st s : MachineState} (hb : Bd k c g st0.data.dmem p u st)
    {rds : List (BitVec 64 × Nat)} {ro : List Nat} (hwf : (wenv st.data ((c.base, 2016) :: (rds ++ [(g 131, 56)])) ro 0).WFRo) {S : SState}
    (hm : Match (wenv st.data ((c.base, 2016) :: (rds ++ [(g 131, 56)])) ro 0) S s.data) {a : Nat}
    (hl : writesWithin S [(rds.length + 1, a, 56)] = true) (hpc : s.pc = Host.addrOf (k + p')) (hsp : S.reg .rsp = some (.ptr 0 16)) (hdx : S.reg .rdx = some (.reg .rdx))
    (hax : reg s.data .rax = g 131) (h9 : reg s.data .r9 = c.base + 592#64) (h8 : reg s.data .r8 = qOf u' 1)
    (hv : ∀ j < 4, lane64 (s.data.zmms.get512 .mm0) j = qOf u' (j + 2)) (hc : Cell g s.data.dmem u') : Bd k c g st0.data.dmem p' u' s := by
  have hl' : writesWithin S (([] : List Nat).map (fun o ↦ (0, o, o + 8)) ++ [(rds.length + 1, a, 56)]) = true := hl
  have hfr : ∀ {o : Nat}, o + 8 ≤ 2016 → ∀ i < 8, s.data.dmem.get? (c.base + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      st.data.dmem.get? (c.base + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun ho i hi ↦ Site.byte hwf hm hl' (fun _ h ↦ absurd h List.not_mem_nil) fun j _ hj e ↦ by
    refine h.acc_stk (h.slotB (q := c.base + BitVec.ofNat 64 _ + BitVec.ofNat 64 i) (e ▸ inRange_of_lt _ hj)) ?_
    rw [add_add_ofNat]
    exact h.he.frame_stack (by omega)
  exact {
    pc := hpc, rsp := hm.regs .rsp _ hsp, df := hm.df.trans hb.df
    mem := h.walkMem hwf hb.mem hm hl' fun _ h ↦ absurd h List.not_mem_nil
    stride := hb.stride.of_agree (hfr (o := 32) (by omega)), val := hb.val.of_agree (hfr (o := 40) (by omega))
    cell := hc, rax := hax, r9 := h9, rdx := (hm.regs .rdx _ hdx).trans hb.rdx, r8 := h8, v := hv }

/-- The numbers of a task. -/
theorem nums (he : Entry c) (hi : i < tasksM c) : (i + 1) * 512 ≤ nM c ∧ nM c < 2 ^ 59 := by
  have h1 := tasksM_eq he
  have h2 := Nat.div_mul_le_self (nM c) 512
  refine ⟨?_, nM_lt he⟩
  have : (i + 1) * 512 ≤ nM c / 512 * 512 := Nat.mul_le_mul_right _ (by omega)
  exact this.trans h2

/-- **From a task's head** to its first step. -/
theorem task_go (h : Site k c g st0 lines σc) (hp : Placed code k) {st : MachineState} (hb : AtTask k c g st0 i st) :
    Eventually (step1 Host.exe) (AtStep k c g st0 i (i * 512)) st := by
  obtain ⟨n1, n2⟩ := nums h.he hb.lt
  have W := h.win hb.mem (rds := []) (by simp)
  let E := wenv st.data [(c.base, 2016), (g 131, 56)] [] 0
  have ebp : (Sym.reg .rbp).eval E = BitVec.ofNat 64 i := hb.rbp
  have edx : (Sym.reg .rdx).eval E = BitVec.ofNat 64 512 := hb.rdx
  have e1 : (Sym.bin .add .W64 (.reg .rbp) (.lit 1)).eval E = BitVec.ofNat 64 (i + 1) := nv_add ebp (nv_lit 1)
  have m1 : (Sym.bin .mul .W64 (.reg .rbp) (.reg .rdx)).eval E = BitVec.ofNat 64 (i * 512) := nv_mm ebp edx
  have m2 := nv_mm e1 edx
  have hc := nv_not (nv_lt (E := E) m1 m2 (by omega) (by omega))
  have hm0 : Match E bT st.data := match_ofMachine_ro (ro := []) ⟨rfl, rfl, trivial⟩ ⟨hb.rsp, hb.r9, hb.rax.trans (ptr0 _).symm, trivial⟩ trivial trivial
    ⟨ldW (b := c.base) rfl hb.val, trivial⟩
  have hm : Match E sT st.data := hm0.withVReg .mm0 (vecOk_vreg .mm0)
  have hb0 : (c1406.envAt k g st0.data).regions[0]? = some (c.base, 2016) := region0 h.hA rfl
  have lw := fun {o : Nat} {v : Sym} (hw : (⟨0, o, 8, v⟩ : Write) ∈ c1406.words) ho ↦ ldW (env := E) (r := 0) (b := c.base) rfl (h.word hb.mem hw ho)
  refine W.walk tr1 hp wT (ret := 0) hb.pc hm ⟨trivial, trivial, trivial⟩ ⟨fun s ⟨_, c1, _⟩ ↦ ?_, fun s ⟨h1, _, h3⟩ ↦ .done _ ?_, trivial⟩
  · exact absurd (of_decide_eq_true (hc.symm.trans c1.1)) (by omega)
  have hkc : Cell g s.data.dmem ((cx c g st0).accT i) := hb.cell.agree fun j hj ↦ Site.byte (rds := []) (fl := []) (a := 56) W.wf h1 (by decide +kernel)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ h1 h2 ↦ absurd h1 (by omega)
  have hS := accS_start (x := cx c g st0) (i := i)
  rw [show (cx c g st0).M.chunk = 512 from rfl] at hS
  exact {
    toBd := hS ▸ hb.toBd.next h (rds := []) (a := 56) W.wf h1 (by decide +kernel) h3 (by decide +kernel) (by decide +kernel)
      ((h1.regs .rax (.ptr 1 0) (by decide +kernel)).trans (ptr0 _)) (h1.regs .r9 (.ptr 0 592) (by decide +kernel))
      ((h1.regs .r8 (.reg .r8) (by decide +kernel)).trans hb.r8)
      (fun j hj ↦ ((h1.vregs .mm0 x0L (by decide +kernel) j (hv4 j hj)).trans (by interval_cases j <;> rfl)).trans (hb.v j hj)) hkc
    lt := hb.lt, t1 := Nat.le_refl _, t2 := by omega
    rbp := (h1.regs .rbp _ (by decide +kernel)).trans e1, r14 := (h1.regs .r14 (.reg .r14) (by decide +kernel)).trans hb.r14
    rdi := (h1.regs .rdi _ (by decide +kernel)).trans m1
    r10 := ((h1.regs .r10 (.reg .rdx) (by decide +kernel)).trans edx).trans (by rw [show (i + 1) * 512 - i * 512 = 512 by omega])
    r13 := ((h1.regs .r13 (.reg .r14) (by decide +kernel)).trans hb.r14).trans (by congr 1; omega)
    rbx := (h1.regs .rbx (.load 0 600 8) (by decide +kernel)).trans (lw (v := .var 52) (by decide) (by decide))
    rsi := ((h1.regs .rsi (.load 0 608 8) (by decide +kernel)).trans (lw (v := .var 53) (by decide) (by decide))).trans (by
      show g 53 = _; rw [h.hB.k.eqLen.1, eqM_size h.he])
    rcx := ((h1.regs .rcx (.load 0 616 8) (by decide +kernel)).trans (lw (v := .ptr 0 360) (by decide) (by decide))).trans (by
      show (c1406.envAt k g st0.data).base 0 + BitVec.ofInt 64 360 = _; rw [Env.base_eq hb0]; rfl)
    r15 := (h1.regs .r15 (.load 1 8 8) (by decide +kernel)).trans ((ldW (b := g 131) rfl (hb.cell.2 0 (by decide))).trans (by rw [hS])) }

/-- **A step**: the product of its two entries is added. It reaches no bounds check's panic. -/
theorem step_go (h : Site k c g st0 lines σc) (hp : Placed code k) {st : MachineState} (hb : AtStep k c g st0 i t st) :
    Eventually (step1 Host.exe) (fun s ↦ t + 1 < (i + 1) * 512 ∧ AtStep k c g st0 i (t + 1) s ∨ AtEnd k c g st0 i s) st := by
  obtain ⟨n1, n2⟩ := nums h.he hb.lt
  have t1 := hb.t1; have t2 := hb.t2
  have r2 := h.eqR (t := t) (by omega)
  have r3 := h.sumR (t := t) (by omega)
  have W := h.win hb.mem (rds := [(g 52 + BitVec.ofNat 64 (24 * t), 24), (g 82 + BitVec.ofNat 64 (48 * t), 24)]) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact r2
    · exact r3)
  let E := wenv st.data [(c.base, 2016), (g 52 + BitVec.ofNat 64 (24 * t), 24), (g 82 + BitVec.ofNat 64 (48 * t), 24), (g 131, 56)] [1, 2] 0
  have lw := fun {o : Nat} {v : Sym} (hw : (⟨0, o, 8, v⟩ : Write) ∈ c1406.words) ho ↦ ldW (env := E) (r := 0) (b := c.base) rfl (h.word hb.mem hw ho)
  have a8 : E.load 0 368 8 = g 82 := lw (v := .var 82) (by decide) (by decide)
  have a16 : (Sym.load 0 376 8).eval E = BitVec.ofNat 64 (nM c) := (lw (v := .var 83) (by decide) (by decide)).trans h.hB.ai.sumsLen.2.1
  have edi : (Sym.reg .rdi).eval E = BitVec.ofNat 64 t := hb.rdi
  have esi : (Sym.reg .rsi).eval E = BitVec.ofNat 64 (nM c) := hb.rsi
  have e13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (24 * t) := hb.r13
  have e10 : (Sym.bin .sub .W64 (.reg .r10) (.lit 1)).eval E = BitVec.ofNat 64 ((i + 1) * 512 - t - 1) :=
    nv_sub (show (Sym.reg .r10).eval E = _ from hb.r10) (nv_lit 1) (by omega)
  have cE := nv_not (nv_lt (E := E) edi esi (by omega) (by omega))
  have cS := nv_not (nv_lt (E := E) edi a16 (by omega) (by omega))
  have cM := nv_not (nv_eq (E := E) e10 (nv_lit 0) (by omega) (by decide))
  have al1 : eqT.eval E = g 52 + BitVec.ofNat 64 (24 * t) + BitVec.ofInt 64 0 := by
    rw [eqT, eval_mkAdd64]
    show reg st.data .rbx + reg st.data .r13 = _
    rw [hb.rbx, hb.r13]
    exact (ptr0 _).symm
  have al2 : sumsT.eval E = g 82 + BitVec.ofNat 64 (48 * t) + BitVec.ofInt 64 0 := by
    rw [sumsT, eval_mkAdd64, eval_mkBin]
    show E.load 0 368 8 + (Sym.bin .mul .W64 (.reg .r13) (.lit 2)).eval E = _
    rw [a8, nv_mul e13 2, show 24 * t * 2 = 48 * t by omega]
    exact (ptr0 _).symm
  have hm0 : Match E bS st.data := match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩
    ⟨hb.rsp, hb.rcx, hb.rax.trans (ptr0 _).symm, trivial⟩ trivial trivial ⟨al1, al2, trivial⟩
  have hm : Match E sS st.data := hm0.withVReg .mm0 (vecOk_vreg .mm0)
  have hinv := value_inv h.he h.hI h.hA
  have wd : ∀ {r : BitVec 64 × Nat}, Rg c g st0.data.dmem r → ∀ {o v : Nat}, o + 8 ≤ r.2 → WordAt st0.data.dmem (r.1 + BitVec.ofNat 64 o) 8 v →
      WordAt st.data.dmem (r.1 + BitVec.ofNat 64 o) 8 v := fun hr o v ho hw ↦ hw.of_agree fun j hj ↦ by
    rw [add_off]; exact h.ro hb.mem hr (by omega)
  have A := acc_eval (E := E) (u := (cx c g st0).accS i t) (a := (valM c).eqv t) (b := (valM c).sumv t) hb.r15 hb.r8 hb.v
    (fun j hj ↦ ldW (b := g 52 + BitVec.ofNat 64 (24 * t)) rfl (wd r2 (by dsimp only; omega) (hinv.eq t (show t < nM c by omega) j hj)))
    fun j hj ↦ ldW (b := g 82 + BitVec.ofNat 64 (48 * t)) rfl (wd r3 (by dsimp only; omega) (hinv.sums t (show t < nM c by omega) j hj))
  have hsucc := accS_succ (x := cx c g st0) (i := i) (t := t) t1
  rw [show (cx c g st0).M = valM c from rfl] at hsucc
  rw [← hsucc] at A
  have hsl : ([(c.base, 2016), (g 52 + BitVec.ofNat 64 (24 * t), 24), (g 82 + BitVec.ofNat 64 (48 * t), 24), (g 131, 56)] : List (BitVec 64 × Nat))[3]? =
    some (g 131, 56) := rfl
  have bd : ∀ {s : MachineState} {p : Nat}, Match E wS.S2 s.data → s.pc = Host.addrOf (k + p) →
      Bd k c g st0.data.dmem p ((cx c g st0).accS i (t + 1)) s := fun {s p} h1 hpc ↦ by
    refine hb.toBd.next h (rds := [(g 52 + BitVec.ofNat 64 (24 * t), 24), (g 82 + BitVec.ofNat 64 (48 * t), 24)]) (a := 8) W.wf h1 (show writesWithin wS.S2 [(3, 8, 56)] = true by decide +kernel) hpc
      (by decide +kernel) (by decide +kernel) ((h1.regs .rax (.ptr 3 0) (by decide +kernel)).trans (ptr0 _))
      ((h1.regs .r9 (.reg .r9) (by decide +kernel)).trans hb.r9) ((h1.regs .r8 acc1S (by decide +kernel)).trans (A 1 (by decide)))
      (fun j hj ↦ (h1.vregs .mm0 [acc2S, acc3S, acc4S, acc5S] (by decide +kernel) j (hv4 j hj)).trans (by
        have := A (j + 2) (by omega)
        interval_cases j <;> exact this)) ⟨hb.cell.1.of_agree fun o ho ↦ ?_, fun j hj ↦ ?_⟩
    · refine Site.byte (rds := [(g 52 + BitVec.ofNat 64 (24 * t), 24), (g 82 + BitVec.ofNat 64 (48 * t), 24)]) (fl := []) (a := 8) W.wf h1
        (show writesWithin wS.S2 [(3, 8, 56)] = true by decide +kernel)
        (fun _ h ↦ absurd h List.not_mem_nil) fun o' h2 h3 e ↦ ?_
      have hn := h.slot_nw
      unfold NoWrap at hn
      have := congrArg BitVec.toNat e
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
      omega
    · refine stored h1 hsl (v := accL.getD j (.lit 0)) (by omega) (fun o ho ↦ ?_) (A j hj)
      have : ∀ j < 6, ∀ o < 8, findWrite 3 (8 + 8 * j + o) wS.S2.mem = some (accL.getD j (.lit 0), o) := by decide +kernel
      exact this j hj o ho
  refine W.walk tr1 hp wS (ret := 0) hb.pc hm ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨h1, c1, h3⟩ ↦ ?_, fun s ⟨h1, c1, h3⟩ ↦ ?_, fun s ⟨h1, c1, h3⟩ ↦ .done _ (.inl ?_), fun s ⟨h1, c1, h3⟩ ↦ .done _ (.inr ?_), trivial⟩
  · exact absurd (of_decide_eq_true (cE.symm.trans c1.1)) (by omega)
  · exact absurd (of_decide_eq_true (cS.symm.trans c1.1)) (by omega)
  · have hlt : t + 1 < (i + 1) * 512 := by
      have := of_decide_eq_true (cM.symm.trans c1.1)
      omega
    exact ⟨hlt, {
      toBd := bd h1 h3, lt := hb.lt, t1 := Nat.le_succ_of_le t1, t2 := hlt
      rbp := (h1.regs .rbp (.reg .rbp) (by decide +kernel)).trans hb.rbp, r14 := (h1.regs .r14 (.reg .r14) (by decide +kernel)).trans hb.r14
      rdi := (h1.regs .rdi _ (by decide +kernel)).trans (nv_add edi (nv_lit 1))
      r10 := ((h1.regs .r10 _ (by decide +kernel)).trans e10).trans (by rw [Nat.sub_sub])
      r13 := ((h1.regs .r13 (.bin .add .W64 (.lit 24) (.reg .r13)) (by decide +kernel)).trans (nv_add (nv_lit 24) e13)).trans (by congr 1; omega)
      rbx := (h1.regs .rbx (.reg .rbx) (by decide +kernel)).trans hb.rbx, rsi := (h1.regs .rsi (.reg .rsi) (by decide +kernel)).trans hb.rsi
      rcx := h1.regs .rcx (.ptr 0 360) (by decide +kernel), r15 := (h1.regs .r15 acc0S (by decide +kernel)).trans (A 0 (by decide)) }⟩
  · have he : t + 1 = (i + 1) * 512 := by
      have := of_decide_eq_false (cM.symm.trans c1.1)
      omega
    have hE := accS_end (x := cx c g st0) (i := i) (Nat.zero_le _)
    rw [show (cx c g st0).M.chunk = 512 from rfl, ← he] at hE
    exact { toBd := hE ▸ bd h1 h3, lt := hb.lt
            rbp := (h1.regs .rbp (.reg .rbp) (by decide +kernel)).trans hb.rbp, r14 := (h1.regs .r14 (.reg .r14) (by decide +kernel)).trans hb.r14 }

/-- A task's steps. -/
theorem steps_go (h : Site k c g st0 lines σc) (hp : Placed code k) : ∀ (n t : Nat) (st : MachineState), (i + 1) * 512 - t ≤ n → AtStep k c g st0 i t st →
    Eventually (step1 Host.exe) (AtEnd k c g st0 i) st := by
  intro n
  induction n with
  | zero => exact fun t st hn hb ↦ absurd hb.t2 (by omega)
  | succ n ih =>
    exact fun t st hn hb ↦ (step_go h hp hb).bind fun s h1 ↦ h1.elim (fun h1 ↦ ih (t + 1) s (by omega) h1.2) fun h1 ↦ .done _ h1

/-- **From a task's end**: the next task, or `IN_TASK` cleared after the last. -/
theorem end_go (h : Site k c g st0 lines σc) (hp : Placed code k) {st : MachineState} (hb : AtEnd k c g st0 i st) :
    Eventually (step1 Host.exe) (fun s ↦ i + 1 = tasksM c ∧ Fin k c g st0.data.dmem ((cx c g st0).accT (i + 1)) s ∨ AtTask k c g st0 (i + 1) s) st := by
  obtain ⟨n1, n2⟩ := nums h.he hb.lt
  have hfn : NoWrap c.base 2016 := (h.fr_at (i := 0) (by decide)).2
  have W : Win (fun _ ↦ True) (fun _ ↦ True) st.data.dmem [(c.base, 2016), (c.X.it, 1)] [] := by
    have hap : Apart c.X.it 1 c.base 2016 := apart_of_off (by decide) (by decide) (fun i hi hf ↦ h.it_off.1 (by
      obtain rfl : i = 0 := by omega
      obtain ⟨j, hj, e⟩ := eq_add_of_inRange hf
      rw [show c.X.it + BitVec.ofNat 64 0 = c.X.it from BitVec.add_zero _] at e
      rw [e]
      exact h.he.frame_stack hj)) hfn
    refine ⟨fun r hr ↦ ?_, fun i r hi ↦ .inr ⟨fun _ _ ↦ trivial, fun j r' hj hr' ↦ ?_⟩⟩
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact ⟨fun i hi ↦ hb.mem.kept _ (h.hr.stackMapped h.he (h.he.frame_stack hi)), hfn, fun _ _ ↦ trivial⟩
      · cases List.mem_singleton.1 hr
        refine ⟨fun i hi ↦ ?_, ?_, fun _ _ ↦ trivial⟩
        · have hi : i < 1 := hi
          obtain rfl : i = 0 := by omega
          rw [show c.X.it + BitVec.ofNat 64 0 = c.X.it from BitVec.add_zero _, hb.mem.it]; rfl
        · show c.X.it.toNat + 1 ≤ 2 ^ 64
          exact c.X.it.isLt
    · match i, j, hi, hr' with
      | 0, 0, _, _ => exact absurd rfl hj
      | 0, 1, hi, hr' => cases hi; cases hr'; exact hap.symm
      | 1, 0, hi, hr' => cases hi; cases hr'; exact hap
      | 1, 1, _, _ => exact absurd rfl hj
      | 0, j + 2, _, hr' => simp at hr'
      | i + 2, _, hi, _ => simp at hi
      | 1, j + 2, _, hr' => simp at hr'
  let E := wenv st.data [(c.base, 2016), (c.X.it, 1)] [] 0
  have lw := fun {o : Nat} {v : Sym} (hw : (⟨0, o, 8, v⟩ : Write) ∈ c1406.words) ho ↦ ldW (env := E) (r := 0) (b := c.base) rfl (h.word hb.mem hw ho)
  have ebp : (Sym.reg .rbp).eval E = BitVec.ofNat 64 (i + 1) := hb.rbp
  have en : (Sym.load 0 144 8).eval E = BitVec.ofNat 64 (tasksM c) := (lw (v := .var 123) (by decide) (by decide)).trans h.hB.tasks
  have hn := tasksM_lt h.he
  have hlt := hb.lt
  have hc := nv_eq (E := E) ebp en (by omega) hn
  have hm0 : Match E bE st.data := match_ofMachine_ro (ro := []) ⟨rfl, rfl, trivial⟩ ⟨hb.rsp, trivial⟩ trivial trivial
    ⟨((lw (v := .var 112) (by decide) (by decide)).trans h.hB.tls.1).trans (ptr0 _).symm, trivial⟩
  have hm : Match E sE st.data := hm0.withVReg .mm0 (vecOk_vreg .mm0)
  refine W.walk tr1 hp wE (ret := 0) hb.pc hm ⟨trivial, trivial, trivial⟩ ⟨fun s ⟨h1, c1, h3⟩ ↦ .done _ (.inl ?_), fun s ⟨h1, c1, h3⟩ ↦ .done _ (.inr ?_), trivial⟩
  · have e : i + 1 = tasksM c := of_decide_eq_true (hc.symm.trans c1.1)
    have hoff : ∀ q, q ≠ c.X.it → s.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
      Win.byte W.wf h1 (lim := [(1, 0, 1)]) (by decide +kernel) fun p hp b n hg i' _ h2 e' ↦ by
        cases List.mem_singleton.1 hp
        cases hg
        have h2 : i' < 1 := h2
        obtain rfl : i' = 0 := by omega
        exact hq (e'.trans (BitVec.add_zero _))
    have hit : s.data.dmem.get? c.X.it = some 0 := by
      have hw : WordAt s.data.dmem (c.X.it + BitVec.ofNat 64 0) 1 0 := LibcWitness.wordAt_of_write h1 (r := 1) (b := c.X.it) (sz := 1) rfl (by decide)
        (v := .lit 0) (by decide +kernel) rfl
      have := (ProverX64V3Clmul.Runtime.wordAt_zero_iff.mp hw) 0 (by decide)
      rwa [BitVec.add_zero, BitVec.add_zero] at this
    have hit0 : st0.data.dmem.get? c.X.it = some 0 := by
      have := (ProverX64V3Clmul.Runtime.wordAt_zero_iff.mp h.hr.disp.pub.inTask) 0 (by decide)
      rwa [BitVec.add_zero] at this
    have hfr : ∀ {j : Nat}, j < 2016 → s.data.dmem.get? (c.base + BitVec.ofNat 64 j) = st.data.dmem.get? (c.base + BitVec.ofNat 64 j) := fun hj ↦
      hoff _ fun e' ↦ h.it_off.1 (e' ▸ h.he.frame_stack hj)
    refine ⟨e, h3, h1.regs .rsp (.ptr 0 16) (by decide +kernel), h1.df.trans hb.df, fun q hq ↦ h1.kept_ro W.wf q (hb.mem.kept q hq), fun q hq ↦ ?_,
      hb.mem.cnt.of_agree fun j hj ↦ by rw [add_add_ofNat]; exact hfr (by omega), hb.cell.agree fun j hj ↦ hoff _ fun e' ↦
        h.it_off.2 (h.slotB (e' ▸ inRange_of_lt _ hj))⟩
    by_cases hqi : q = c.X.it
    · rw [hqi, hit, hit0]
    · exact (hoff q hqi).trans (hb.mem.same q fun h' ↦ h'.elim hqi hq)
  · have e : i + 1 ≠ tasksM c := of_decide_eq_false (hc.symm.trans c1.1)
    have hall : ∀ q, s.data.dmem.get? q = st.data.dmem.get? q := fun q ↦
      Win.byte W.wf h1 (lim := []) (by decide +kernel) fun p hp ↦ absurd hp List.not_mem_nil
    exact {
      pc := h3, rsp := h1.regs .rsp (.ptr 0 16) (by decide +kernel), df := h1.df.trans hb.df
      mem := ⟨fun q hq ↦ by rw [hall]; exact hb.mem.kept q hq, fun q hq ↦ (hall q).trans (hb.mem.same q hq), (hall _).trans hb.mem.it,
        hb.mem.cnt.of_agree fun _ _ ↦ hall _⟩
      stride := hb.stride.of_agree fun _ _ ↦ hall _, val := hb.val.of_agree fun _ _ ↦ hall _, cell := hb.cell.agree fun _ _ ↦ hall _
      rax := (h1.regs .rax (.reg .rax) (by decide +kernel)).trans hb.rax, r9 := (h1.regs .r9 (.reg .r9) (by decide +kernel)).trans hb.r9
      rdx := (h1.regs .rdx (.reg .rdx) (by decide +kernel)).trans hb.rdx, r8 := (h1.regs .r8 (.reg .r8) (by decide +kernel)).trans hb.r8
      v := fun j hj ↦ ((h1.vregs .mm0 x0L (by decide +kernel) j (hv4 j hj)).trans (by interval_cases j <;> rfl)).trans (hb.v j hj)
      lt := by omega, rbp := (h1.regs .rbp (.reg .rbp) (by decide +kernel)).trans hb.rbp
      r14 := (h1.regs .r14 (.bin .add .W64 (.load 0 32 8) (.reg .r14)) (by decide +kernel)).trans
        ((nv_add (show (Sym.load 0 32 8).eval E = BitVec.ofNat 64 12288 from ld (b := c.base) rfl hb.stride)
          (show (Sym.reg .r14).eval E = _ from hb.r14)).trans (by congr 1; ring)) }

/-- **All tasks**, to the dispatch's end. -/
theorem tasks_go (h : Site k c g st0 lines σc) (hp : Placed code k) : ∀ (n i : Nat) (st : MachineState), tasksM c - i ≤ n → AtTask k c g st0 i st →
    Eventually (step1 Host.exe) (Fin k c g st0.data.dmem ((cx c g st0).accT (tasksM c))) st := by
  intro n
  induction n with
  | zero => exact fun i st hn hb ↦ absurd hb.lt (by omega)
  | succ n ih =>
    intro i st hn hb
    exact (task_go h hp hb).bind fun s h1 ↦ (steps_go h hp _ _ s (Nat.le_refl _) h1).bind fun s' h2 ↦ (end_go h hp h2).bind fun s2 h3 ↦
      h3.elim (fun ⟨e, h3⟩ ↦ .done _ (e ▸ h3)) fun h3 ↦ ih (i + 1) s2 (by omega) h3

/-- At the inline path's head, the path's memory. -/
theorem inl_mem (h : Site k c g st0 lines σc) {st1 : MachineState}
    (h1 : ProverX64V3Clmul.DispKit.AtInl kitK3.kit k c kitRs3 st0.data st1) : IMem c g st0.data.dmem st1.data.dmem := by
  have hcnt := h1.keep.slots (72, 8, .kept .rbx) (by simp [kitK3])
  refine ⟨h1.keep.kept, fun q hq ↦ ?_, h1.keep.it, ?_⟩
  · by_cases hpl : 2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T st0.data.dmem q
    · exact h1.pool q hpl.1 hpl.2
    by_cases hfr : InRange c.base 2016 q
    · refine h1.keep.frame q (fun hd ↦ ?_) hfr
      rcases hd with hd | hd | ⟨s, hs, hd⟩ | hd | hd
      · exact hq (.inl hd)
      · exact hq (.inr (.inl hd))
      · have e : s = (32, 8, .lock) ∨ s = (72, 8, .kept .rbx) := by simpa [kitK3] using hs
        rcases e with rfl | rfl
        · exact hq (.inr (.inr (.inr (.inl ⟨32, by simp, hd⟩))))
        · exact hq (.inr (.inr (.inr (.inl ⟨72, by simp, hd⟩))))
      · exact hpl hd
      · exact hq (.inr (.inr (.inl hd)))
    · refine h1.keep.same q fun hd ↦ ?_
      rcases hd with hd | hd | hd | hd
      · exact hq (.inl hd)
      · exact hfr hd
      · exact hpl hd
      · exact hq (.inr (.inr (.inl hd)))
  · have e : reg st0.data .rbx = g 128 := h.hA.m.regs .rbx (.var 128) rfl
    rw [← e]
    exact hcnt

/-- The worker's accumulator is free at the head. -/
theorem a0_eq (h : Site k c g st0 lines σc) : (cx c g st0).a0 = uzero := by
  have hT := h.hB.T1
  have h0 := ProverX64V3Clmul.Runtime.wordAt_zero_iff.mp (h.hA.p.2 0 (by omega))
  have h4 : wordOf st0.data.dmem (cx c g st0).sl 4 = 0 :=
    (ProverX64V3Clmul.Runtime.wordAt_zero_iff.mpr fun j hj ↦ h0 j (Nat.lt_of_lt_of_le hj (by decide))).2
  have hn : ¬ (cx c g st0).Full := fun hf ↦ by
    have hf : wordOf st0.data.dmem (cx c g st0).sl 4 = 1 := hf
    omega
  unfold Value.Cx.a0
  exact ite_eq_right hn

/-- The accumulators' value before the first task. -/
theorem accT_zero (h : Site k c g st0 lines σc) : (cx c g st0).accT 0 = uzero := by
  unfold Value.Cx.accT
  rw [a0_eq h, Nat.zero_sub, List.range'_zero, List.map_nil]
  simp only [fold, List.foldl_nil]

/-- The accumulators' value after the last task. -/
theorem accT_end (h : Site k c g st0 lines σc) : (cx c g st0).accT (tasksM c) = accM c := by
  have hs : (cx c g st0).c.start = 0 := rfl
  have hM : (cx c g st0).M = valM c := rfl
  have ht : (valM c).tasks = tasksM c := rfl
  rw [← valM_acc h.he, ht]
  unfold Value.Cx.accT
  rw [a0_eq h, hs, hM, Nat.sub_zero, List.range_eq_range']

/-- **The path's entry**: the worker's accumulator taken and zeroed, to the first task's head. -/
theorem entry_go (h : Site k c g st0 lines σc) (hp : Placed code k) {st1 : MachineState}
    (h1 : ProverX64V3Clmul.DispKit.AtInl kitK3.kit k c kitRs3 st0.data st1) : Eventually (step1 Host.exe) (AtTask k c g st0 0) st1 := by
  have hM := inl_mem h h1
  have hdisp := h.hr.disp
  have hB := h.hB
  have hT1 := hB.T1
  have hT64 : c.X.T < 2 ^ 64 := by have := hB.T57; omega
  have hcS : ∀ {q}, InRange c.X.cell 8 q → c.X.Shared lines st0.data.dmem q := fun hq ↦ .inr (.inl (.inr (.inr hq)))
  have hcW : WordAt st0.data.dmem c.X.cell 8 0 := by have := hdisp.pub.cellW; rwa [hdisp.w0E] at this
  have hRc : Rg c g st0.data.dmem (c.X.cell, 8) := by
    refine ⟨Nat.succ_pos 7, h.hI.cellNw, fun i hi ↦ ?_⟩
    · have hin := inRange_of_lt c.X.cell hi
      exact ⟨fun hs ↦ h.hr.stackX _ (.inl hs) (hcS hin), fun hb ↦ (h.hr.blOff _ List.mem_cons_self _ hb).1 (hcS hin),
        fun e ↦ hdisp.pub.itCell (e ▸ hin), hcW.1 i hi⟩
  have W := h.win hM (rds := [(c.X.cell, 8)]) (by intro r hr; cases List.mem_singleton.1 hr; exact hRc)
  let E := wenv st1.data [(c.base, 2016), (c.X.cell, 8), (g 131, 56)] [1] 0
  have hb0 : (c1406.envAt k g st0.data).regions[0]? = some (c.base, 2016) := region0 h.hA rfl
  have lw := fun {o : Nat} {v : Sym} (hw : (⟨0, o, 8, v⟩ : Write) ∈ c1406.words) ho ↦ ldW (env := E) (r := 0) (b := c.base) rfl (h.word hM hw ho)
  have lp := fun {o p : Nat} (hw : (⟨0, o, 8, .ptr 0 p⟩ : Write) ∈ c1406.words) ho ↦ (lw hw ho).trans (show
    (c1406.envAt k g st0.data).base 0 + BitVec.ofInt 64 p = c.base + BitVec.ofInt 64 p by rw [Env.base_eq hb0])
  have e1048 : (Sym.load 0 1048 8).eval E = g 131 := lw (v := .var 131) (by decide) (by decide)
  have e1056 : (Sym.load 0 1056 8).eval E = BitVec.ofNat 64 1 := lw (v := .lit 1) (by decide) (by decide)
  have e1064 : (Sym.load 0 1064 8).eval E = BitVec.ofNat 64 c.X.T := (lw (v := .var 127) (by decide) (by decide)).trans hB.T
  have e184 : (Sym.load 0 184 8).eval E = BitVec.ofNat 64 512 := (lw (v := .var 122) (by decide) (by decide)).trans hB.chunk
  have e0 : (Sym.load 1 0 8).eval E = BitVec.ofNat 64 0 := by
    refine ld (env := E) (r := 1) (b := c.X.cell) rfl ?_
    rw [show c.X.cell + BitVec.ofNat 64 0 = c.X.cell from BitVec.add_zero _]
    exact hcW.of_agree fun i hi ↦ h.ro hM hRc hi
  have e88 : (Sym.load 0 88 8).eval E = c.X.tb + BitVec.ofNat 64 c.X.dtp := by
    refine (ldW (env := E) (r := 0) (b := c.base) (v := g 113) rfl ((At2.wordAt0 h.hA hb0 (o := 88) (v := .var 113) (by decide)).of_agree fun i hi ↦ ?_)).trans
      hB.tls.2
    rw [add_add_ofNat]
    obtain ⟨e, hn⟩ := h.fr_at (i := 88 + i) (by omega)
    obtain ⟨b1, b2, b3, b4, hnn, hS0⟩ := h.he.rsp_toNat
    have hst := h.he.frame_stack (i := 88 + i) (by omega)
    refine h1.keep.frame _ (fun hd ↦ off_disp (K := kitK3) h.hr (h.hr.stackX _ (.inl hst))
      (KeccakGkr.Frame.not_own h.he.rt h.hr.frame (fun _ hp ↦ (h.he.oldLine_off hp).1) hst) (h.hr.stackMapped h.he hst)
      (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e]; omega) (fun s hs ↦ ?_)
      (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e]; omega) (.inl hd)) (show InRange c.base 2016 _ from inRange_of_lt _ (by omega))
    have e' : s = (32, 8, .lock) ∨ s = (72, 8, .kept .rbx) := by simpa [kitK3] using hs
    rcases e' with rfl | rfl
    · change ¬ InRange (c.base + BitVec.ofNat 64 32) 8 _
      have := (h.fr_at (i := 32) (by decide)).1
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), this, e]; omega
    · change ¬ InRange (c.base + BitVec.ofNat 64 72) 8 _
      have := (h.fr_at (i := 72) (by decide)).1
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), this, e]; omega
  have eM : (Sym.bin .mul .W64 (.load 1 0 8) (.load 0 1056 8)).eval E = BitVec.ofNat 64 0 := nv_mm e0 e1056
  have eSl : slotT.eval E = g 131 := by
    show BinOp.apply .add .W64 ((Sym.load 0 1048 8).eval E) (BinOp.apply .shl .W64 ((Sym.bin .mul .W64 (.load 1 0 8) (.load 0 1056 8)).eval E) _) = _
    rw [e1048, eM]
    simp [BinOp.apply]
  have hm0 : Match E sA st1.data := match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨h1.rsp, trivial⟩ trivial trivial
    ⟨lp (o := 208) (p := 1048) (by decide) (by decide), lp (o := 216) (p := 256) (by decide) (by decide), lp (o := 272) (p := 192) (by decide) (by decide),
      lp (o := 192) (p := 592) (by decide) (by decide), lp (o := 592) (p := 184) (by decide) (by decide), by
        show BinOp.apply .add .W64 ((Sym.load 0 88 8).eval E) (addrOf workerIdDtpoff) = c.X.cell + BitVec.ofInt 64 0
        rw [e88, ptr0, h.hI.cell]
        simp [BinOp.apply], eSl.trans (ptr0 _).symm, trivial⟩
  -- a worker is left for the claim, and its accumulator is free
  have eS := nv_sub (E := E) e1064 eM (Nat.zero_le _)
  have cU := nv_not (nv_lt (E := E) eS e1056 (by omega) (by decide))
  have eX : leftS.eval E = BitVec.ofNat 64 1 := by
    have : (SBool.not (.cmp .ult .W64 (.bin .sub .W64 (.load 0 1064 8) (.bin .mul .W64 (.load 1 0 8) (.load 0 1056 8))) (.load 0 1056 8))).eval E = true :=
      cU.trans (decide_eq_true (by omega))
    unfold leftS
    simp only [Sym.eval] at this ⊢
    simp only [this, ite_true]
    exact e1056
  have eA : (Sym.bin .and .W64 leftS leftS).eval E = BitVec.ofNat 64 1 := by
    show BinOp.apply .and .W64 (leftS.eval E) (leftS.eval E) = _
    rw [eX]
    decide
  have h4 : (Sym.load 2 0 4).eval E = BitVec.ofNat 64 0 := by
    have h0 := ProverX64V3Clmul.Runtime.wordAt_zero_iff.mp (h.hA.p.2 0 (by omega))
    refine ProverX64V3Clmul.Trace.eval_load (ProverX64V3Clmul.Runtime.wordAt_zero_iff.mpr fun j hj ↦ ?_)
    show st1.data.dmem.get? (g 131 + BitVec.ofNat 64 0 + BitVec.ofNat 64 j) = _
    rw [← h0 j (by omega)]
    have hin : InRange (g 131) 56 (g 131 + BitVec.ofNat 64 0 + BitVec.ofNat 64 j) := by rw [add_add_ofNat]; exact inRange_of_lt _ (by omega)
    have hst := h.acc_stk (h.slotB hin)
    -- the head wrote no accumulator
    have hjb := jobByte_block (K := kitK3) h.he slotsIn3 h.hr List.mem_cons_self (h.slotB hin)
    exact pub_job ((valueHeadK h.he h.hA h.hr).kit h.he (valueVt_kit h.he)).inv h1.keep (l := "malloc") (by simp [runtimeSyms]) (.inl hjb)
  refine W.walk tr1 hp wA (ret := 0) h1.pc hm0 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun s ⟨_, c1, _⟩ ↦ ?_, fun s ⟨m1, _, h3⟩ ↦ .done _ ?_, fun s ⟨_, c1, _⟩ ↦ ?_, trivial⟩
  · exact absurd (of_decide_eq_true ((nv_eq (E := E) eA (nv_lit 0) (by decide) (by decide)).symm.trans c1.1)) (by decide)
  · have hsl : ([(c.base, 2016), (c.X.cell, 8), (g 131, 56)] : List (BitVec 64 × Nat))[2]? = some (g 131, 56) := rfl
    have hfr0 : ([(c.base, 2016), (c.X.cell, 8), (g 131, 56)] : List (BitVec 64 × Nat))[0]? = some (c.base, 2016) := rfl
    have e24 : (Sym.bin .add .W64 (.bin .mul .W64 (.load 0 184 8) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.load 0 184 8) (.lit 8)) (.lit 2))).eval E =
      BitVec.ofNat 64 12288 := nv_add (nv_mul e184 8) (nv_mul (nv_mul e184 8) 2)
    have e40 : (Sym.bin .add .W64 slotT (.lit 8)).eval E = g 131 + 8#64 := by
      show BinOp.apply .add .W64 (slotT.eval E) 8#64 = _
      rw [eSl]; simp [BinOp.apply]
    have hu := accT_zero h
    exact {
      pc := h3, rsp := m1.regs .rsp (.ptr 0 16) (by decide +kernel), df := m1.df.trans h1.df
      mem := h.walkMem (rds := [(c.X.cell, 8)]) W.wf hM m1 (fl := [32, 40, 88]) (a := 0)
        (show writesWithin wA.S1 [(0, 32, 40), (0, 40, 48), (0, 88, 96), (2, 0, 56)] = true by decide +kernel) (by decide)
      stride := stored m1 hfr0 (a := BitVec.ofNat 64 12288) (by decide) (by decide +kernel) e24
      val := stored m1 hfr0 (v := .bin .add .W64 slotT (.lit 8)) (by decide) (by decide +kernel) e40
      cell := by
        rw [hu]
        refine ⟨?_, fun j hj ↦ ?_⟩
        · have := stored m1 hsl (o := 0) (v := .lit 1) (a := 1#64) (by decide) (by decide +kernel) rfl
          rwa [show g 131 + BitVec.ofNat 64 0 = g 131 from BitVec.add_zero _] at this
        · rw [qOf_uzero]
          refine stored m1 hsl (v := .lit 0) (a := 0) (by omega) (fun o ho ↦ ?_) rfl
          have : ∀ j < 6, ∀ o < 8, findWrite 2 (8 + 8 * j + o) wA.S1.mem = some (.lit 0, o) := by decide +kernel
          exact this j hj o ho
      rax := (m1.regs .rax slotT (by decide +kernel)).trans eSl
      r9 := (m1.regs .r9 (.load 0 192 8) (by decide +kernel)).trans (lp (o := 192) (p := 592) (by decide) (by decide))
      rdx := (m1.regs .rdx (.load 0 184 8) (by decide +kernel)).trans e184
      r8 := (m1.regs .r8 (.lit 0) (by decide +kernel)).trans (by rw [hu, qOf_uzero]; rfl)
      v := fun j hj ↦ (m1.vregs .mm0 [.lit 0, .lit 0] (by decide +kernel) j (hv4 j hj)).trans (by rw [hu, qOf_uzero]; interval_cases j <;> rfl)
      lt := by have := tasksM_eq h.he; have := nM_ge h.he; omega
      rbp := (m1.regs .rbp (.lit 0) (by decide +kernel)).trans rfl
      r14 := (m1.regs .r14 (.lit 0) (by decide +kernel)).trans rfl }
  · have hc : (SBool.not (.cmp .eq .W32 (.load 2 0 4) (.lit 1))).eval E = true := by
      show (!CmpOp.apply .eq .W32 ((Sym.load 2 0 4).eval E) (BitVec.ofNat 64 1)) = true
      rw [h4]
      decide
    exact absurd (hc.symm.trans c1.1) (by decide)

/-- **The dispatch where `Witness::prove` runs the claim itself**: from the inline path's head to the dispatch's end. -/
theorem value_inl (h : Site k c g st0 lines σc) (hp : Placed code k) {st1 : MachineState}
    (h1 : ProverX64V3Clmul.DispKit.AtInl kitK3.kit k c kitRs3 st0.data st1) : Eventually (step1 Host.exe) (ValueEnd k c g st0 lines σc lines σc) st1 := by
  refine ((entry_go h hp h1).bind fun s h2 ↦ tasks_go h hp _ _ s (Nat.le_refl _) h2).mono fun s F ↦ ?_
  have hT1 := h.hB.T1
  have hnw := h.hB.nw
  have hh := valueHeadK h.he h.hA h.hr
  refine ⟨F.pc, F.rsp, fun q _ hq ↦ F.kept q hq, fun q hq ↦ F.same q fun hx ↦ hq ?_, F.cnt, ?_, ?_⟩
  · rcases hx with hx | hx | ⟨o, ho, hx⟩ | hx
    · exact .inl (.inr (.inl hx))
    · exact .inl (.inr (.inr (.inr (.inr hx))))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl
      · exact .inl (.inr (.inr (.inl ⟨(32, 8, .lock), by simp [kitK3], hx⟩)))
      · exact .inr (.inr (.inr (.inr (.inl hx))))
      · exact .inl (.inr (.inr (.inl ⟨(72, 8, .kept .rbx), by simp [kitK3], hx⟩)))
      · exact .inr (.inr (.inr (.inr (.inr hx))))
    · exact .inr (.inl (h.slotB hx))
  · refine hh.away.step (R := fun _ ↦ False) (fun q _ hq ↦ F.kept q hq) (fun _ h ↦ h.elim) F.same (W' := InRange c.base 2008) (fun q hq ↦ ?_)
      (fun q hq ↦ .inl hq) (h.hr.write h.he F.kept F.same fun q hq ↦ (h.iw hq).imp_right fun hq ↦ ⟨_, List.mem_cons_self, hq⟩) F.df
    rcases hq with hq | hq | ⟨o, ho, hq⟩ | hq
    · exact .inl (by unfold InRange at hq ⊢; omega)
    · exact .inr (.inl (.inr (.inl hq)))
    · refine .inl ?_
      have ho : o ≤ 88 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
      rw [add_add_ofNat]
      exact inRange_of_lt _ (by omega)
    · exact .inr (h.hr.block_out List.mem_cons_self (h.slotB hq))
  · have hw0 : ∀ w' < c.X.T, w' ≠ 0 → slotTag s.data.dmem (slotA (g 131) w') = 0 := fun w hw h0 ↦ by
      refine ((h.hA.p.2 w hw).of_agree fun j hj ↦ F.same _ fun hx ↦ ?_).2
      have hin : InRange (g 131) (128 * c.X.T) (g 131 + BitVec.ofNat 64 (128 * w) + BitVec.ofNat 64 j) := by
        rw [add_add_ofNat]; exact inRange_of_lt _ (by omega)
      have hst := h.acc_stk hin
      rcases hx with hx | hx | ⟨o, ho, hx⟩ | hx
      · exact hst (frame_scratch h.he (by unfold InRange at hx ⊢; omega))
      · exact hst (h.he.out_stack hx).1
      · obtain ⟨j', hj', e⟩ := eq_add_of_inRange hx
        have ho : o ≤ 88 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega
        rw [e, add_add_ofNat] at hst
        exact hst (h.he.frame_stack (by omega))
      · obtain ⟨j', hj', e⟩ := eq_add_of_inRange hx
        have := congrArg BitVec.toNat e
        rw [add_add_ofNat, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
        omega
    rw [combine_one (w := 0) (by omega) hw0]
    have e0 : slotA (g 131) 0 = g 131 := BitVec.add_zero _
    have hd : decT (g 131) c.X.T s.data.dmem 0 = (cx c g st0).accT (tasksM c) := by
      unfold decT slotDec
      rw [ite_eq_left (by omega : 0 < c.X.T), e0, ite_eq_left (show slotTag s.data.dmem (g 131) = 1 from F.cell.1.2), ← ofQ_qOf ((cx c g st0).accT (tasksM c))]
      refine ofQ_congr fun j hj ↦ ?_
      unfold slotQ
      rw [(F.cell.2 j hj).2]
      exact toNat_ofNat_eq _
    exact hd.trans (accT_end h)

end

#guard_axioms value_inl

end ProverX64V3Clmul.KeccakGkr.Prove.ValueInl
