module

public import ProverX64V3Clmul.Hints.Extend.Step

/-!
# `GPow::extend`: `insert`'s call and the loop's tail

`insert_step`: from `insert`'s call (`AtIns`), `insert` on `coarse` by its contract, then `b6`:
the next head (`Head`, one stride more), or the return (`Fin`) when the strides cover `upto`.
-/

namespace ProverX64V3Clmul.Hints.ExtendProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters
open ProverX64V3Clmul.Execute.GPowExtend

public section

variable [Host] {k : Nat} {c : Call}

/-- The table indexed, the model's next step. -/
theorem ext_succ_eq (C : Ctx c) {i : Nat} (hi : c.len0 + i < 2 ^ 24) :
    ({ withStride (c.ext i) (strideK (c.len0 + i)) with
        coarse := (c.ext i).coarse.insert (strideK (c.len0 + i)) ((c.len0 + i) * stride) } : GPow) =
      c.ext (i + 1) := by
  have hl0 : c.len0 = c.t0.strides.size := rfl
  obtain ⟨h1, h2⟩ := ext_inv C.inv0 i (by omega)
  obtain ⟨hp, -⟩ := inv_push h1 (by omega)
  show _ = GPow.extendLoop (g ^ 64) (i + 1) c.t0
  rw [extendLoop_succ, pushStride_eq, hp, h2, ← hl0]

omit [Host] in
/-- The table at the loop's end is `extend`'s. -/
theorem ext_end {i : Nat} (he : c.U = c.len0 + i) :
    c.ext (i + 1) = c.t0.extend (reg c.m0 .rsi).toNat := by
  rw [GPow.extend, stride_eq, Call.ext]
  congr 1
  simp only [Call.U, Call.len0] at he
  omega

/-- **`insert`'s call, then `b6`**: the next head, or the return. -/
theorem insert_step (hp : Placed code k) (C : Ctx c)
    (hins : InsertIn c.run c.Stp c.Si) (hU : c.U < 2 ^ 24) {i : Nat} {σ : RtState} {h : GPowHdr}
    {env : Env} {st : MachineState}
    (hpc : PcOk env (.call insertSym) (Host.addrOf (k + b6Offset)) st)
    (A : AtIns c i σ h st.data) :
    Eventually c.run.tr (fun st' ↦ Fin c st' ∨ Head k c (i + 1) st') st := by
  have hLi : c.len0 + i < 2 ^ 24 := by have := A.more; omega
  have hl0 : c.len0 = c.t0.strides.size := rfl
  obtain ⟨hinv, hsz⟩ := ext_inv C.inv0 i (by omega)
  change (c.ext i).Inv at hinv
  change (c.ext i).strides.size = c.len0 + i at hsz
  obtain ⟨-, -, hnew, -⟩ := inv_push hinv (by omega)
  rw [hsz] at hnew
  have hk : (⟨UInt64.ofBitVec (reg st.data .rsi)⟩ : K) = strideK (c.len0 + i) := A.key
  have hpre := A.carry.insertPre C A.rsp A.rdi A.df (by rw [hk]; exact ProverAsm.Model.Hints.gpow_ne_zero _)
    (by rw [hk]; exact hnew)
  have e : c.Si + insertFrame = c.S := C.hS.symm
  have h58 : (withStride (c.ext i) (strideK (c.len0 + i))).coarse.slots.size < 2 ^ 58 :=
    Nat.lt_of_le_of_lt hinv.coarse_size (by decide)
  refine fnS_then hpc (hins σ h.coarse _ h58)
    ⟨hpre, fun q hq ↦ C.self q (coarse_sub (A.rdi ▸ hq))⟩ (e ▸ C.onStk A.rsp) (fun st' hpc' hrsp' hpost ↦ ?_)
    fun st' hs ↦ .done _ (.inl (.inr hs))
  have hsv : ∀ r, calleeSaved r = true → reg st'.data r = reg st.data r := by
    unfold InsertPost at hpost
    obtain ⟨-, σ', h', hrt, -⟩ := hpost
    exact hrt.1.1
  have hkeep : ∀ q, scratchRet c.m0 c.N q → (stackBelow c.m0 extendFrame).toNat ≤ q.toNat →
      st'.data.dmem.get? q = st.data.dmem.get? q := by
    have hp' := hpost
    unfold InsertPost at hp'
    obtain ⟨-, σ', h', hrt, -⟩ := hp'
    rw [A.rdi, e] at hrt
    exact fun q hq hq' ↦ A.carry.keep_above C A.rsp hrt (fun q hq ↦ hq.elim
      (fun hq ↦ .inl (coarse_sub hq)) fun hq ↦ A.carry.blk_gg (by
        obtain ⟨b, hb, hq⟩ := hq
        exact ⟨b, by rw [Carry.coarse_suffix]; simp [hb], hq⟩)) hq hq'
  have E : ({ withStride (c.ext i) (strideK (c.len0 + i)) with
      coarse := (withStride (c.ext i) (strideK (c.len0 + i))).coarse.insert (keyOf st.data)
        (expOf st.data) } : GPow) = c.ext (i + 1) := by
    rw [A.key, A.exp]; exact ext_succ_eq C hLi
  obtain ⟨hdf', σ', hc, cr'⟩ := A.carry.insert C A.rsp A.rdi hpost (by
    rw [E]; exact (ext_inv C.inv0 (i + 1) (by omega)).1)
  rw [E] at cr'
  -- `b6`.
  have hr6 : rspOf st'.data = stackBelow c.m0 extendFrame + 8#64 := by rw [hrsp', A.rsp]
  have hwf := frEnv_wf C cr'
  have hb6 : st'.pc = Host.addrOf (k + b6Offset) := hpc'
  refine run_blk C.ok.toOk (b6_in_code.trans hp.1 (List.cons_ne_nil _ _)) q6.run hwf (.cons C.frIn .nil)
    (fun _ h ↦ by rw [q6_exit] at h; cases h) hb6 (frEnv_match hr6) fun st'' hm hpc'' hdf'' ↦ ?_
  rw [q6_exit] at hpc''
  simp only [PcOk] at hpc''
  obtain ⟨hrsp6, hr12, hr15, hkr⟩ := q6_regs
  have hd : st''.data.dmem = st'.data.dmem := hm.dmem_eq hwf q6_mem
  have hR := A.regs
  have hL := C.inv0.strides_pos
  -- The registers, through `insert` and `b6`.
  have ereg : ∀ r, calleeSaved r = true → (frEnv c st'.data).regs r = reg st.data r := fun r hr ↦
    hsv r hr
  have hrbx : reg st''.data .rbx = BitVec.ofNat 64 c.U := by
    show st''.data.regs.get64 .rbx = _
    rw [hm.regs _ _ (hkr .rbx (by simp))]; exact (ereg .rbx rfl).trans hR.rbx
  have hcond : (SBool.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.reg .r12) (.lit 1))).eval
      (frEnv c st'.data) = decide (c.U = c.len0 + i) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64]
    rw [show (frEnv c st'.data).regs .rbx = _ from ereg .rbx rfl, hR.rbx,
      show (frEnv c st'.data).regs .r12 = _ from ereg .r12 rfl, hR.r12, ← BitVec.ofNat_add,
      ofNat_lt_inj (by omega) (by omega)]
    simp only [Call.len0] at hL ⊢
    congr 1
    apply propext
    omega
  rw [hcond] at hpc''
  have consts' : Consts c st''.data.dmem := by
    rw [hd]
    obtain ⟨h1, h2⟩ := A.consts
    refine ⟨h1.of_agree fun j hj ↦ ?_, h2.of_agree fun j hj ↦ ?_⟩
    · obtain ⟨f1, f2⟩ := frame_word C (show 24 + j < 120 by omega)
      exact hkeep _ f1 f2
    · obtain ⟨f1, f2⟩ := frame_word C (show 40 + j < 120 by omega)
      exact hkeep _ f1 f2
  by_cases hend : c.U = c.len0 + i
  · simp only [hend, decide_true, ↓reduceIte] at hpc''
    have hb2 : st''.pc = Host.addrOf (k + b2Offset) := by
      rw [hpc'', hp.label label_7_at, label_7_eq]
    rw [ext_end hend] at cr'
    exact (ret_step hp C (cr'.congr hd) hb2
      (by show st''.data.regs.get64 .rsp = _; rw [hm.regs _ _ hrsp6, frEnv_ptr8])
      (hdf''.trans hdf')).monoR fun _ h ↦ .inl h
  · simp only [hend, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc''
    refine .done _ (.inr ⟨by rw [hpc'', Nat.add_assoc, b6_next], ?_, ⟨hrbx, ?_, ?_, ?_, ?_⟩,
      hdf''.trans hdf', by have := A.more; omega, consts', σ', _, cr'.congr hd⟩)
    · show st''.data.regs.get64 .rsp = _; rw [hm.regs _ _ hrsp6, frEnv_ptr8]
    · show st''.data.regs.get64 .r12 = _
      rw [hm.regs _ _ hr12, add1_eval, show (frEnv c st'.data).regs .r12 = _ from ereg .r12 rfl,
        hR.r12, ← BitVec.ofNat_add, Nat.add_assoc]
    · show st''.data.regs.get64 .r13 = _
      rw [hm.regs _ _ (hkr .r13 (by simp))]; exact (ereg .r13 rfl).trans hR.r13
    · show st''.data.regs.get64 .r14 = _
      rw [hm.regs _ _ (hkr .r14 (by simp))]; exact (ereg .r14 rfl).trans hR.r14
    · show st''.data.regs.get64 .r15 = _
      rw [hm.regs _ _ hr15, add32_eval (ereg .r15 rfl |>.trans hR.r15) (by omega),
        show 64 * (c.len0 + i) + 64 = 64 * (c.len0 + (i + 1)) by ring]

end

end ProverX64V3Clmul.Hints.ExtendProof
