module

public import ProverX64V3Clmul.Hints.Extend.Room

/-!
# `GPow::extend`: a stride with room for it, run

`room_step`: from the loop's head with room for the stride, `b7`, `b8`, `b5` to `insert`'s call
(`atIns_of`), then `insert_step`.
-/

namespace ProverX64V3Clmul.Hints.ExtendProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters
open ProverX64V3Clmul.Execute.GPowExtend ProverAsm.FieldE

@[expose] public section

/-- `r12`'s stride, unfolded. -/
theorem lastJ_eq (c : Call) (i : Nat) : lastJ c i = c.len0 - 1 + i := rfl

end

public section

theorem ult_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x < y) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy]

theorem eq_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x = y) := by
  simp only [CmpOp.apply, low_W64]
  exact ofNat_lt_inj hx hy

theorem mul8_ofNat (j : Nat) : BitVec.ofNat 64 j * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * j) := by
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

theorem lt_of_wordAt8 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v < 2 ^ 64 := by
  rw [← h.2]
  unfold wordOf
  have : ∀ n, ((List.range n).map fun i ↦ ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat * 256 ^ i).sum
      < 256 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have hb := ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat_lt
      have : ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat * 256 ^ n ≤ 255 * 256 ^ n :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.pow_succ]
      omega
  exact this 8

variable [Host]

theorem eltA_eval {env : Env} (x : Sym) :
    (eltA x).eval env = (Sym.load 1 8 8).eval env + x.eval env * BitVec.ofNat 64 8 := by
  simp [eltA, Sym.eval, BinOp.apply]

theorem trunc32_toNat {env : Env} {r : Reg64} {v : Nat} (hr : env.regs r = BitVec.ofNat 64 v)
    (hv : v < 2 ^ 32) : (((Sym.un .trunc .W32 (.reg r)).eval env).setWidth 32).toNat = v := by
  simp only [Sym.eval, UnOp.apply, ext, low, hr, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Width.bits]
  omega

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **A stride with room for it**: `b7`, `b8`, `b5`, then `insert` and `b6`. -/
theorem room_step (hp : Placed code k) (C : Ctx c)
    (hins : InsertIn c.run c.Stp c.Si)
    (hU : c.U < 2 ^ 24) {i : Nat} {st : MachineState} (H : Head k c i st) {σ : RtState}
    {h : GPowHdr} (cr : Carry c σ h (c.ext i) st.data) (hroom : c.len0 + i < h.cap.toNat) :
    Eventually c.run.tr (fun st' ↦ Fin c st' ∨ Head k c (i + 1) st') st := by
  have hL : 0 < c.len0 := C.inv0.strides_pos
  have hmore := H.more
  have hl0 : c.len0 = c.t0.strides.size := rfl
  obtain ⟨-, hsz⟩ := ext_inv C.inv0 i (by omega)
  change (c.ext i).strides.size = c.len0 + i at hsz
  have G := cr.geo C
  set env := envA c h i st.data (Host.addrOf (k + b5Offset + b5.length)).toBitVec with henv
  have hwf := envA_wf C cr hroom hL (Host.addrOf (k + b5Offset + b5.length)).toBitVec
  have hcap := lt_of_wordAt8 cr.gp.1.1
  -- The words the walk loads.
  have e_cap : (Sym.load 1 0 8).eval env = BitVec.ofNat 64 h.cap.toNat :=
    load_word (by
      show WordAt st.data.dmem (c.a + BitVec.ofNat 64 0) 8 _
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact cr.gp.1.1)
  have e_ptr : (Sym.load 1 8 8).eval env = h.strides := by
    rw [load_word (v := h.strides.toNat) cr.gp.1.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e_len : (Sym.load 1 16 8).eval env = BitVec.ofNat 64 (c.len0 + i) := by
    rw [load_word (v := (c.ext i).strides.size) cr.gp.1.2.2.1, hsz]
  have e_r12 : (Sym.reg .r12).eval env = BitVec.ofNat 64 (lastJ c i) := by
    rw [lastJ_eq]; exact H.regs.r12
  -- The walk's start.
  have hm0 : Match env roomS st.data := by
    refine match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
      ⟨H.rsp.trans (by simp [Sym.eval, Env.base_ofMachine_eq]),
        H.regs.r14.trans (by simp [Sym.eval, Env.base_ofMachine_eq]), trivial⟩
      ⟨rfl, trivial⟩ ?_ ⟨?_, ?_, trivial⟩
    · simp only [frameBounds, List.cons_append, List.nil_append, AllOf]
      exact ⟨alignAt_eval (C.base_align (by decide) (by decide)),
        alignAt_eval (C.base_align (by decide) (by decide)),
        alignAt_eval (C.base_align (by decide) (by decide)), align_eval C.lookup.2.1, trivial⟩
    · show (eltA (.reg .r12)).eval env = env.base 2 + BitVec.ofInt 64 0
      rw [eltA_eval, e_ptr, e_r12, mul8_ofNat]
      simp [env, Env.base_ofMachine_eq, eltAt]
    · show (eltA (.load 1 16 8)).eval env = env.base 3 + BitVec.ofInt 64 0
      rw [eltA_eval, e_ptr, e_len, mul8_ofNat, ← lastJ_succ hL]
      simp [env, Env.base_ofMachine_eq, eltAt]
  have hIn : c.run.HasAll st.data.dmem [4] env.regions :=
    .cons C.frIn (.cons C.aIn (.cons (cr.eltIn C (by rw [lastJ_eq]; omega)) (.cons (cr.eltIn C (by rw [lastJ_eq]; omega)) (.cons (C.lkIn (by decide)) .nil))))
  -- `b7`: the bounds check passes.
  refine run_blkRo C.ok.toOk [4] (b7_in_code.trans hp.1 (List.cons_ne_nil _ _)) a7_ro hwf rfl hIn
    (fun _ h ↦ by rw [a7_exit] at h; cases h) H.pc hm0 fun st1 hm1 hpc1 hdf1 ↦ ?_
  rw [a7_exit] at hpc1
  have hc1 : (SBool.cmp .ult .W64 (.reg .r12) (.load 1 16 8)).not.eval env = false := by
    simp only [SBool.eval]
    rw [e_r12, e_len, ult_ofNat (by rw [lastJ_eq]; omega) (by omega)]
    simp only [show lastJ c i < c.len0 + i by rw [lastJ_eq]; omega, decide_true, Bool.not_true]
  simp only [PcOk] at hpc1
  rw [hc1] at hpc1
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc1
  -- `b8`: room.
  refine run_blkRo C.ok.toOk [4] (b8_in_code.trans hp.1 (List.cons_ne_nil _ _)) a8_ro hwf rfl (by rw [hm1.dmem_eq hwf a7_mem]; exact hIn)
    (fun _ h ↦ by rw [a8_exit] at h; cases h) (by rw [hpc1, Nat.add_assoc, b7_next]) hm1
    fun st2 hm2 hpc2 hdf2 ↦ ?_
  rw [a8_exit] at hpc2
  have hc2 : (SBool.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8)).not.eval env = true := by
    simp only [SBool.eval]
    rw [e_len, e_cap, eq_ofNat (by omega) hcap]
    simp only [show c.len0 + i ≠ h.cap.toNat by omega, decide_false, Bool.not_false]
  simp only [PcOk] at hpc2
  rw [hc2] at hpc2
  simp only [↓reduceIte] at hpc2
  -- `b5`: the product, its store, the length, `insert`'s call.
  refine run_blkRo C.ok.toOk [4] (b5_in_code.trans hp.1 (List.cons_ne_nil _ _)) a5_ro hwf rfl (by rw [hm2.dmem_eq hwf a8_mem]; exact hIn)
    (fun _ _ ↦ rfl) (by rw [hpc2, hp.label label_6_at, label_6_eq]) hm2
    fun st3 hm3 hpc3 hdf3 ↦ ?_
  rw [a5_exit, Nat.add_assoc, b5_next] at hpc3
  obtain ⟨hrsp, hrdi, hrsi, hrdx, hr14, hkr⟩ := a5_regs
  have ereg : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r15], reg st3.data r = reg st.data r :=
    fun r hr ↦ hm3.regs _ _ (hkr r hr)
  have hlk := cr.lookup C
  have hx : (Sym.load 2 0 8).eval env = BitVec.ofNat 64 ((c.ext i).strides[lastJ c i]!).lane.toNat :=
    load_word (by
      show WordAt st.data.dmem (eltAt h (lastJ c i) + BitVec.ofNat 64 0) 8 _
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact stride_word cr (by rw [lastJ_eq]; omega))
  have hstep : (Sym.load 0 24 8).eval env = stepV := by
    rw [load_word H.consts.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h27 : (Sym.load 0 40 8).eval env = BitVec.ofNat 64 27 := load_word H.consts.2
  have hprod : prodA.eval env = mul64 ((Sym.load 2 0 8).eval env) stepV := by
    rw [prodA, eval_mulTG env (vecOk_spill env (r := 4) hlk) _ _ _ h27, hstep]
  refine insert_step hp C hins hU hpc3 (atIns_of C hU cr hroom hmore H.consts hwf rfl rfl rfl
    (r := 3) (by simp [lastJ_succ hL]) (by decide) (by decide) hm3 a5_mem
    (by simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]; rw [show env.load 1 16 8 = _ from e_len,
      ← BitVec.ofNat_add]) (x := (Sym.load 2 0 8).eval env)
    (by rw [hx, kOf_stride]; rfl) hprod
    ((hm3.regs _ _ hrsp).trans (by simp [Sym.eval, Env.base_ofMachine_eq]))
    ⟨(ereg .rbx (by simp)).trans H.regs.rbx, (ereg .r12 (by simp)).trans H.regs.r12,
      (ereg .r13 (by simp)).trans H.regs.r13,
      (hm3.regs _ _ hr14).trans (by simp [Sym.eval, Env.base_ofMachine_eq]),
      (ereg .r15 (by simp)).trans H.regs.r15⟩
    ((hm3.regs _ _ hrdi).trans H.regs.r13) (hm3.regs _ _ hrsi)
    (by rw [show reg st3.data .rdx = _ from hm3.regs _ _ hrdx]
        exact trunc32_toNat H.regs.r15 (by omega))
    (hdf3.trans (hdf2.trans (hdf1.trans H.df))))

end

end ProverX64V3Clmul.Hints.ExtendProof
