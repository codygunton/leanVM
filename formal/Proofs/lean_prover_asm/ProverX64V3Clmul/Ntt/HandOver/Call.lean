module

public import ProverX64V3Clmul.Ntt.HandOver.Env
public import ProverX64V3Clmul.Calib.Run

/-!
# `hand_over`'s task loop: a task's call of the sink

`call_step`: from the sink's call through its vtable (a division's walk's leaf, `HoCode.divOk`), the
sink's call on block `t` (`SinkSpecR`), then the walk after it (`HoCode.retOk`) to the next task's
head or, after the last, the loop's exit (`Exit`). The call's precondition: the rows are the
window's (`ksAt_rows`), the sink's invariant, the block's readiness from the calls' effects
(`ReadyE`) moved to memory (`SinkSeq.transfer`), the stack and the regions apart; its return gives
one more call to the claim's run (`acc_call`) and keeps what the loop keeps (`safe_call`).
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters

@[expose] public section

/-- **After the claim's last task**: the calls' effects up to `Same` but for the bytes `Acc` leaves
unstated, RSP the frame's `8`, RBP, R12, R13 and the frame's bytes from `8` kept, the kept bytes the
start's, memory changed only in `Wr`, the direction flag clear. -/
structure Exit [Kraken.Labels] (x : Ctx) (m : MachineData) : Prop where
  acc : ∃ G σ, Acc x.rt x.Stk x.σ0 x.T x.lines x.lines x.m0 x.j x.J x.H G σ m.dmem (x.E x.c.stop)
  rsp : reg m .rsp = x.F + 8#64
  saved : x.Saved3 m
  frame : x.FrameAt m.dmem
  keep : ∀ p, x.Keep p → m.dmem.get? p = x.m0.dmem.get? p
  wr : SameOutside x.m0.dmem m.dmem x.Wr
  df : m.df = false

/-- What task `t` leads to: a stop entry, the next task's head, or the loop's exit. -/
def Out [Host] (x : Ctx) (k t : Nat) (st : MachineState) : Prop :=
  AtStop st ∨ (st.pc = Host.addrOf (k + x.L.head) ∧ ∃ G σ, Head x G σ (t + 1) st.data) ∨
    (st.pc = Host.addrOf (k + x.L.exit) ∧ Exit x st.data)

/-- A leaf's one condition, true: `c` taken, or `c.not` not. -/
theorem cond_true [Kraken.Labels] {env : Env} {c : SBool} {cs : List (SBool × Bool)} (hc : CondsOk env cs)
    (h : (cs == [(c, true)]) = true ∨ (cs == [(c.not, false)]) = true) : c.eval env = true := by
  simp only [beq_iff_eq] at h
  rcases h with rfl | rfl
  · exact hc.1
  · have h1 : c.not.eval env = false := hc.1
    simpa [SBool.eval] using h1

/-- A leaf's one condition, false: `c` not taken, or `c.not` taken. -/
theorem cond_false [Kraken.Labels] {env : Env} {c : SBool} {cs : List (SBool × Bool)} (hc : CondsOk env cs)
    (h : (cs == [(c, false)]) = true ∨ (cs == [(c.not, true)]) = true) : c.eval env = false := by
  simp only [beq_iff_eq] at h
  rcases h with rfl | rfl
  · exact hc.1
  · have h1 : c.not.eval env = true := hc.1
    simpa [SBool.eval] using h1

end

/-! ## Arithmetic -/

public section

theorem add_ofNat (a b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]

theorem mul_ofNat (a b : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, Nat.mul_mod]

theorem shiftCount_ofNat {c : Nat} (hc : c ≤ 63) : shiftCount .W64 (BitVec.ofNat 64 c) = c := by
  unfold shiftCount shiftMask
  rw [toNat_low, BitVec.toNat_ofNat]
  simp only [Width.bits]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  show c &&& (2 ^ 6 - 1) = c
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

theorem shl_ofNat (a : Nat) {c : Nat} (hc : c ≤ 63) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 c) = BitVec.ofNat 64 (a * 2 ^ c) := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_ofNat hc]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

theorem sub_ofNat {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega)]
  simp only [Width.bits]
  omega

theorem eval_zext8' [Kraken.Labels] {env : Env} {r o v : Nat} (h : env.load r o 1 = BitVec.ofNat 64 v) (hv : v < 256) :
    (Sym.un (.zext .W8) .W32 (.load r o 1)).eval env = BitVec.ofNat 64 v := by
  simp only [Sym.eval, h, UnOp.apply]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ext, BitVec.toNat_setWidth, toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

/-- The return address at `a`, read as the environment's load. -/
theorem ret_load [Kraken.Labels] {env : Env} {r o : Nat} {m : MachineData}
    (ha : env.base r + BitVec.ofNat 64 o = rspOf m)
    (hget : ∀ j < 8, env.mem0.get? (rspOf m + BitVec.ofNat 64 j) = m.dmem.get? (rspOf m + BitVec.ofNat 64 j))
    (hmap : Mapped m.dmem (rspOf m) 8) :
    Int64.ofBitVec (env.load r o 8) = retOf m := by
  have hget' : ∀ j < 8, m.dmem.get? (rspOf m + BitVec.ofNat 64 j) =
      some ((m.dmem.get? (rspOf m + BitVec.ofNat 64 j)).getD 0) := fun j hj ↦ by
    have := hmap j hj
    revert this
    cases m.dmem.get? (rspOf m + BitVec.ofNat 64 j) <;> simp
  rw [retOf, loadInt_of_get? _ _ 8 _ hget', Option.getD_some]
  unfold Env.load
  congr 3
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  rw [← Sym.addr_add, ha, hget j hj]

/-- The `n` bytes below RSP and the return address, as an interval. -/
theorem scratchRet_iff' {m : MachineData} {n : Nat} (h1 : n ≤ (rspOf m).toNat) (h2 : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    {p : BitVec 64} : scratchRet m n p ↔ (rspOf m).toNat - n ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + 8 := by
  have hb : (rspOf m - BitVec.ofNat 64 n).toNat = (rspOf m).toNat - n := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]; omega
  unfold scratchRet
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb]
  omega

theorem scratch_iff' {m : MachineData} {n : Nat} (h1 : n ≤ (rspOf m).toNat) (h2 : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    {p : BitVec 64} : scratch m n p ↔ (rspOf m).toNat - n ≤ p.toNat ∧ p.toNat < (rspOf m).toNat := by
  have hb : (rspOf m - BitVec.ofNat 64 n).toNat = (rspOf m).toNat - n := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]; omega
  unfold scratch
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb]
  omega

end

public section
variable [Host] {x : Ctx}

namespace Ctx.Ok
variable (h : x.Ok)
include h

theorem len_lt : x.len < 2 ^ 64 := h.inv.1.2.2.2.2.2.2.1
theorem chunk_lt : x.chunk < 2 ^ 64 := h.inv.1.2.2.2.2.2.1.1

theorem len_eq : x.len = x.held / 2 ^ x.lr * x.chunk := by
  obtain ⟨q, hq⟩ := h.dvdHeld
  rw [HoArgs.len, HoArgs.chunk, hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  rw [Nat.mul_comm (2 ^ x.lr) q, Nat.mul_assoc, Nat.mul_comm (2 ^ x.lr) x.numNtts]

theorem mul_lt_held {t : Nat} (ht : t < x.held / 2 ^ x.lr) : t * 2 ^ x.lr < x.held := by
  obtain ⟨q, hq⟩ := h.dvdHeld
  rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)] at ht
  rw [hq, Nat.mul_comm (2 ^ x.lr) q]
  exact Nat.mul_lt_mul_of_pos_right ht (Nat.two_pow_pos _)

theorem chunk_le {t : Nat} (ht : t < x.held / 2 ^ x.lr) : t * x.chunk + x.chunk ≤ x.len := by
  rw [h.len_eq]
  have := Nat.mul_le_mul_right x.chunk (show t + 1 ≤ x.held / 2 ^ x.lr by omega)
  rw [Nat.succ_mul] at this
  exact this

theorem div_eq (hc : x.chunk ≠ 0) : x.len / x.chunk = x.held / 2 ^ x.lr := by
  rw [h.len_eq, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hc)]

theorem mod_eq : x.len % x.chunk = 0 := by
  rw [h.len_eq, Nat.mul_mod_left]

/-- The sink's stack and its return address's slot, from the frame's base, are `Stk`'s. -/
theorem sink_stk {m : MachineData} (hr : rspOf m = x.F) {p : BitVec 64} (hp : scratchRet m x.Ss p) :
    x.Stk p := by
  have := h.frNw; have := h.fsz8; have := h.ssF
  rw [scratchRet_iff' (by rw [hr]; omega) (by rw [hr]; omega), hr] at hp
  by_cases hlt : p.toNat < x.F.toNat
  · exact h.sinkStk p (by omega) hlt
  · have hs := h.slotStk (p.toNat - x.F.toNat) (by omega)
    rwa [show x.F + BitVec.ofNat 64 (p.toNat - x.F.toNat) = p by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at hs

/-- The sink's scratch stack is below the frame. -/
theorem sink_scratch_lt {m : MachineData} (hr : rspOf m = x.F) {p : BitVec 64} (hp : scratch m x.Ss p) :
    p.toNat < x.F.toNat := by
  have := h.frNw; have := h.fsz8; have := h.ssF
  rw [scratch_iff' (by rw [hr]; omega) (by rw [hr]; omega), hr] at hp
  exact hp.2

theorem sink_scratch {m : MachineData} (hr : rspOf m = x.F) {p : BitVec 64} (hp : scratch m x.Ss p) :
    x.Stk p := by
  have := h.frNw; have := h.fsz8; have := h.ssF
  rw [scratch_iff' (by rw [hr]; omega) (by rw [hr]; omega), hr] at hp
  exact h.sinkStk p hp.1 hp.2

/-- The return address's slot of the sink's call, at the frame's base, is `Stk`'s. -/
theorem slot_stk {p : BitVec 64} (hp : InRange x.F 8 p) : x.Stk p := by
  obtain ⟨e, hi⟩ := inRange_base hp
  rw [← e]
  exact h.slotStk _ hi

omit [Host] h in
/-- **A byte the loop may not change** (off `Wr`) is `Safe` and off `Stk`. -/
theorem safe_of_not_wr {p : BitVec 64} (hp : ¬ x.Wr p) : Safe x.σ0 x.T x.lines x.m0 x.J x.H p ∧ ¬ x.Stk p := by
  refine ⟨⟨fun h1 ↦ hp (.inr (.inl h1)), fun h1 ↦ hp (.inr (.inr (.inr (.inl h1)))), ?_,
    fun b hb hin ↦ hp (.inr (.inr (.inl ⟨b, hb, hin⟩))),
    fun i hi hin ↦ hp (.inr (.inr (.inr (.inr (.inr ⟨i, hi, hin⟩)))))⟩, fun h1 ↦ hp (.inl h1)⟩
  cases hg : x.m0.dmem.get? p
  · exact absurd (by rw [hg]; rfl) fun h1 ↦ hp (.inr (.inr (.inr (.inr (.inl h1)))))
  · rfl

/-- The sink's bytes are not the runtime's and are data memory, at the claim's start. -/
theorem j_ok {p : BitVec 64} (hp : x.J p) : ¬ x.σ0.own p ∧ (x.m0.dmem.get? p).isSome :=
  ⟨(h.offRt p (.inr hp)).1, h.seq.mapped _ p h.inv.2.2.2.2.2.2.1 hp⟩

/-- The sink's bytes are none of the memory the runtime could change at the claim's start. -/
theorem j_rtMem {p : BitVec 64} (hp : x.J p) : ¬ RtMem x.σ0 x.T x.lines x.m0.dmem p := by
  rintro (h1 | h1 | ⟨i, hi, h1⟩)
  · exact (h.j_ok hp).1 h1
  · exact some_none (h.j_ok hp).2 h1
  · exact (h.offRt p (.inr hp)).2.2 i hi (.inr h1)

/-- Block `t`'s rows' bytes are the window's. -/
theorem row_rs {t : Nat} (ht : t < x.held / 2 ^ x.lr) {i : Nat} (hi : i < 8 * (2 ^ x.lr * x.numNtts)) :
    InRegions x.rs (x.w + BitVec.ofNat 64 (8 * (t * (x.numNtts * 2 ^ x.lr))) + BitVec.ofNat 64 i) := by
  refine ⟨winRegion x.w x.numNtts x.held, by simp [HoArgs.rs], ?_⟩
  rw [Sym.addr_add]
  have := h.rowIdx_lt ht (y := 2 ^ x.lr * x.numNtts - 1)
  have hc : 0 < 2 ^ x.lr * x.numNtts := by omega
  have := this (by omega)
  exact inRange_add' (by show _ < 8 * (x.held * x.numNtts); omega)

end Ctx.Ok

end

public section
variable [Host] {x : Ctx} {code : List Directive} {k : Nat}

omit [Host] in
/-- The loop's registers are callee-saved. -/
theorem HoCode.saved' {L : HoSite} (C : HoCode code L) :
    calleeSaved L.cR = true ∧ calleeSaved L.bR = true ∧ calleeSaved L.eR = true := by
  have := C.okS
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at this
  exact ⟨this.1, this.2.1, this.2.2⟩

end

end ProverX64V3Clmul.Ntt.HandOver
