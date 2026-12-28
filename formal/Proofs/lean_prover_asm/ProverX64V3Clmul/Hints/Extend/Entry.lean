module

public import ProverX64V3Clmul.Hints.Extend.FullStep

/-!
# `GPow::extend`'s entry

- `carry_entry`: after the entry's writes to its frame (the pushes, the locals), what the run keeps,
  the table untouched.
- `entry_step`: `b0` (the pushes, the assertion `upto < MAX_INDEX`), `b1` (nothing to do: the
  return), `b3` (the step `g^64`, the loop's registers): the loop's head with no stride pushed.
- `entry_stop`: `upto` at or past `MAX_INDEX` ends at the panic.
-/

namespace ProverX64V3Clmul.Hints.ExtendProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters
open ProverX64V3Clmul.Execute.GPowExtend ProverAsm.FieldE

public section

theorem shl6_eval [Host] {env : Env} {X : Sym} {v : Nat}
    (hX : X.eval env = BitVec.ofNat 64 v) (hv : v < 2 ^ 24) :
    (Sym.bin .shl .W32 X (.lit 6)).eval env = BitVec.ofNat 64 (64 * v) := by
  have h6 : shiftCount .W32 (BitVec.ofNat 64 6) = 6 := rfl
  simp only [Sym.eval, BinOp.apply, h6, hX, ext, low]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem pred_mod {v M : Nat} (hv : 0 < v) (hM : v ≤ M) : (v + (M - 1)) % M = v - 1 := by
  rw [show v + (M - 1) = (v - 1) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem addm1_eval [Host] {env : Env} {X : Sym} {v : Nat}
    (hX : X.eval env = BitVec.ofNat 64 v) (hv : 0 < v) (hv' : v < 2 ^ 64) :
    (Sym.bin .add .W64 X (.lit 18446744073709551615)).eval env = BitVec.ofNat 64 (v - 1) := by
  simp only [Sym.eval, BinOp.apply, hX, ext_W64, low_W64]
  have hl : (18446744073709551615#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 1) := rfl
  rw [hl, ← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, pred_mod hv hv'.le, Nat.mod_eq_of_lt (by omega)]

theorem shr6_eval [Host] {env : Env} {r : Reg64} :
    (Sym.bin .shr .W64 (.reg r) (.lit 6)).eval env = BitVec.ofNat 64 ((env.regs r).toNat / 64) := by
  have h6 : shiftCount .W64 (BitVec.ofNat 64 6) = 6 := rfl
  simp only [Sym.eval, BinOp.apply, h6, ext_W64, low_W64]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

variable [Host] {c : Call}

/-- **After the entry's writes to its frame**: what the run keeps, the table untouched. -/
theorem carry_entry (C : Ctx c) {d : MachineData} (hk : Kept c.m0.dmem d.dmem)
    (hso : SameOutside c.m0.dmem d.dmem (InRange (stackBelow c.m0 extendFrame) 112))
    (hsv : SavesAt c d.dmem) : Carry c c.σ0 c.h0 c.t0 d := by
  have hb := C.base_toNat
  have hT := C.T; have hN := C.N_ge; have htop := C.top
  have hin : ∀ q, InRange (stackBelow c.m0 extendFrame) 112 q → scratch c.m0 c.N q := fun q hq ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb] at hq
    rw [scratch_iff hT]
    omega
  have hfr := (Frame.of_writes C.rtpre hk hso fun q hq ↦ scratchRet_of_scratch (hin q hq)).mono
    (W' := Ww c) (G' := Gg c) (fun q hq ↦ .inl (hin q hq)) fun _ h ↦ h.elim
  have hdisj := C.disj0
  have hnf : ∀ q, (InRange c.a gpowBytes q ∨ InRegions c.old q) →
      ¬ InRange (stackBelow c.m0 extendFrame) 112 q := fun q hq h1 ↦ by
    have hs : InRange (stackRegion c.m0 c.N).1 (stackRegion c.m0 c.N).2 q :=
      scratchRet_of_scratch (hin q h1)
    rcases hq with hq | ⟨b, hb', hq⟩
    · exact not_inRange_of_apart C.stk_noWrap C.a_noWrap C.stk_a hs hq
    · exact not_inRange_of_apart C.stk_noWrap (hdisj.1 b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb')))
        (C.stk_old hb') hs hq
  refine
    { fr := hfr
      saves := hsv
      ret := fun j hj ↦ hso _ (by
        rw [ret_off, ProverX64V3Clmul.Runtime.inRange_iff (by omega), toNat_add_of_lt (by omega)]
        omega)
      gp := GPowAt.of_agree C.gp0 fun q hq ↦ hso q (hnf q hq)
      inv := C.inv0
      live := fun b hb' ↦ ⟨(C.heap.1 b hb').1, fun i hi ↦ hk _ ((C.heap.1 b hb').2.1 i hi),
        (C.heap.1 b hb').2.2⟩
      disj := hdisj
      own := C.heap.2.2.2.1
      map := C.heap.2.1.of_kept hk
      swap := fun b ↦ ⟨fun hb' ↦ by_cases (fun h : b ∈ c.old ↦ .inr h) fun h ↦ .inl ⟨hb', h⟩,
        fun hb' ↦ hb'.elim (·.1) fun h ↦ (C.heap.1 b h).1⟩
      fresh := fun b hb' i hi ↦ .inr (.inr ⟨b, hb', inRange_off0 hi⟩)
      hole := holeKept_of_writes C.rtpre hso fun q hq ↦ scratchRet_of_scratch (hin q hq) }

/-- **The walk's writes to the frame below `B`**: memory changes only there. -/
theorem same_of_frame (C : Ctx c) {B : Nat} (hB : B ≤ 120) {env : Env} {S : SState}
    {d : MachineData} (hm : Match env S d) (hwf : env.WF)
    (hb0 : env.regions[0]? = some (stackBelow c.m0 extendFrame, 120))
    (hmem : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ B) :
    SameOutside env.mem0 d.dmem (InRange (stackBelow c.m0 extendFrame) B) := by
  intro q hq
  refine hm.get?_mem0 hwf fun ⟨w, hw, b, sz, hbw, h1, h2⟩ ↦ hq ?_
  obtain ⟨hr, hn⟩ := hmem w hw
  rw [hr, hb0] at hbw
  cases hbw
  have hb := C.base_toNat
  have := C.T; have := C.N_ge; have := C.top
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
  omega

/-- The pushed registers, from the walk's writes. -/
theorem saves_of {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    (hb0 : env.regions[0]? = some (stackBelow c.m0 extendFrame, 120))
    (hregs : ∀ r, env.regs r = reg c.m0 r)
    (hw : ∀ x ∈ saved, ∀ i < 8, findWrite 0 (x.1 + i) S.mem = some (.reg x.2, i)) : SavesAt c d.dmem :=
  fun x hx ↦ by
    have hx' : x.1 + 8 ≤ 120 := by
      simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have := wordAt_write hm hb0 hx' (hw x hx)
    simpa only [Sym.eval, hregs] using this

/-- The entry's environment. -/
abbrev env0 (c : Call) (ret : BitVec 64) : Env :=
  Env.ofMachine c.m0 [(stackBelow c.m0 extendFrame, 120), (c.a, gpowBytes), (addrOf lookupLabel, 16)]
    (fun _ ↦ 0) ret

theorem env0_wf (C : Ctx c) (ret : BitVec 64) : (env0 c ret).WF := by
  have hs := ProverX64V3Clmul.Runtime.StackOk.mono C.rtpre.1 (S' := extendFrame)
    (by have := C.N_ge; simp only [extendFrame]; omega)
  have hb := C.base_toNat
  have hsk := C.stk_toNat
  have hsa := C.stk_a
  obtain ⟨hlk, -, hlnw, hlst, -⟩ := C.lookup
  have hla := C.lk lookupLabel lookup_mem _ List.mem_cons_self
  have hT := C.T; have hN := C.N_ge; have htop := C.top
  refine Env.wf_of ⟨⟨fun i hi ↦ hs.2.2 i hi, frame_noWrap hs⟩, ⟨C.heap.2.1, C.a_noWrap⟩,
    ⟨fun j hj ↦ by
      show (c.m0.dmem.get? (addrOf lookupLabel + BitVec.ofNat 64 j)).isSome = true
      rw [hlk j (by simpa [Field.Inv.spillBytes] using hj)]; rfl, hlnw⟩, trivial⟩ ?_
  simp only [stackRegion] at hsk hsa
  unfold Apart at hsa hlst hla
  rw [hsk] at hsa
  rw [toNat_sub_of_le hT] at hlst
  simp only [env0, Env.ofMachine_regions, List.pairwise_cons, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, Apart,
    hb, IsEmpty.forall_iff, implies_true]
  have hg : gpowBytes = 648 := rfl
  simp only [hg] at *
  omega

end

/-! ## The entry's walk -/

theorem panicFmt_stop : panicFmt ∈ stopEntries := by simp [stopEntries, panicFmt]

public section

variable [Host] {k : Nat} {c : Call}

/-- **The entry**, `upto` below `MAX_INDEX` or the assertion's panic: `b0`, then the return (`b1`, `b2`)
when the strides cover `upto` already, or the loop's head (`b1`, `b3`); or the panic. -/
theorem entry_cases (hp : Placed code k) (C : Ctx c) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b0Offset)) (hst : st.data = c.m0) :
    Eventually c.run.tr (fun st' ↦
      ((reg c.m0 .rsi).toNat < 1073741824 ∧ (Fin c st' ∨ (c.U < 2 ^ 24 ∧ Head k c 0 st'))) ∨
        (1073741824 ≤ (reg c.m0 .rsi).toNat ∧ AtStop st')) st := by
  have hL : 0 < c.len0 := C.inv0.strides_pos
  have hl0 : c.len0 = c.t0.strides.size := rfl
  have hLe : c.len0 ≤ 2 ^ 24 := C.inv0.strides_le
  set env := env0 c (Host.addrOf (k + b11Offset + b11.length)).toBitVec with henv
  have hwf := env0_wf C (Host.addrOf (k + b11Offset + b11.length)).toBitVec
  have hregs : ∀ r, env.regs r = reg c.m0 r := fun _ ↦ rfl
  have e_len : (Sym.load 1 16 8).eval env = BitVec.ofNat 64 c.len0 := load_word C.gp0.1.2.2.1
  have hm0 : Match env entS st.data := by
    rw [hst]
    refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨by
          show rspOf c.m0 = stackBelow c.m0 extendFrame + BitVec.ofInt 64 ((112 : Nat) : Int)
          rw [BitVec.ofInt_natCast, show extendFrame = 112 from rfl,
            show (BitVec.ofNat 64 112 : BitVec 64) = BitVec.ofNat 64 (112 + 0) from rfl, frame_add,
            show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero],
        by simp [Sym.eval, Env.base_ofMachine_eq], trivial⟩ ⟨rfl, trivial⟩ ?_ trivial
    simp only [frameBounds, List.cons_append, List.nil_append, AllOf]
    exact ⟨alignAt_eval (C.base_align (by decide) (by decide)),
      alignAt_eval (C.base_align (by decide) (by decide)),
      alignAt_eval (C.base_align (by decide) (by decide)), align_eval C.lookup.2.1, trivial⟩
  refine run_blkRo C.ok.toOk [2] (b0_in_code.trans hp.1 (List.cons_ne_nil _ _)) q0_ro hwf rfl (.cons C.frIn (.cons C.aIn (.cons (C.lkIn (by decide)) .nil)))
    (fun _ h ↦ by rw [q0_exit] at h; cases h) hpc hm0 fun st1 hm1 hpc1 hdf1 ↦ ?_
  rw [q0_exit] at hpc1
  simp only [PcOk] at hpc1
  by_cases hmax : (reg c.m0 .rsi).toNat < 1073741824
  · have hc : (SBool.cmp .ult .W64 (.reg .rsi) (.lit 1073741824)).not.eval env = false := by
      simp [SBool.eval, CmpOp.apply, BitVec.ult, Sym.eval]
      exact hmax
    rw [hc] at hpc1
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc1
    have hU : c.U < 2 ^ 24 := by simp only [Call.U]; omega
    -- `b1`: the strides' length against `upto / 64`.
    refine run_blkRo C.ok.toOk [2] (b1_in_code.trans hp.1 (List.cons_ne_nil _ _)) q1_ro hwf rfl (.cons C.frIn (.cons C.aIn (.cons (C.lkIn (by decide)) .nil)))
      (fun _ h ↦ by rw [q1_exit] at h; cases h) (by rw [hpc1, Nat.add_assoc, b0_next]) hm1
      fun st2 hm2 hpc2 hdf2 ↦ ?_
    rw [q1_exit] at hpc2
    simp only [PcOk] at hpc2
    have hc2 : ((SBool.cmp .ult .W64 (.load 1 16 8) (.bin .shr .W64 (.reg .rsi) (.lit 6))).or
        (SBool.cmp .eq .W64 (.load 1 16 8) (.bin .shr .W64 (.reg .rsi) (.lit 6)))).eval env =
        decide (c.len0 ≤ c.U) := by
      simp only [SBool.eval]
      rw [e_len, shr6_eval, ult_ofNat (by omega) (by omega), eq_ofNat (by omega) (by omega)]
      simp only [hregs, Call.U]
      by_cases h1 : c.len0 ≤ (reg c.m0 .rsi).toNat / 64
      · rcases Nat.lt_or_eq_of_le h1 with h2 | h2 <;> simp [h1, h2]
      · simp only [h1, decide_false]
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        omega
    rw [hc2] at hpc2
    have hk2 : Kept c.m0.dmem st2.data.dmem := hm2.kept hwf
    have hso2 := same_of_frame C (B := 112) (by decide) hm2 hwf rfl (fun w hw ↦ by
      rw [q1_mem] at hw; exact q1_where w (by rw [q1_mem]; exact hw))
    have cr2 := carry_entry C hk2 hso2 (saves_of hm2 rfl hregs q1_saves)
    have hr2 : rspOf st2.data = stackBelow c.m0 extendFrame + 8#64 :=
      (hm2.regs _ _ q1_rsp).trans (by simp [Sym.eval, Env.base_ofMachine_eq])
    by_cases hmore : c.len0 ≤ c.U
    · simp only [hmore, decide_true, ↓reduceIte] at hpc2
      -- `b3`: the step, the loop's registers.
      refine run_blkRo C.ok.toOk [2] (b3_in_code.trans hp.1 (List.cons_ne_nil _ _)) q3_ro hwf rfl (.cons C.frIn (.cons C.aIn (.cons (C.lkIn (by decide)) .nil)))
        (fun _ h ↦ by rw [q3_exit] at h; cases h) (by rw [hpc2, hp.label label_2_at, label_2_eq])
        hm2 fun st3 hm3 hpc3 hdf3 ↦ ?_
      rw [q3_exit] at hpc3
      obtain ⟨hrsp3, hr14, hr13, hr12, hr15, hrbx⟩ := q3_regs
      have hk3 : Kept c.m0.dmem st3.data.dmem := hm3.kept hwf
      have hso3 := same_of_frame C (B := 112) (by decide) hm3 hwf rfl q3_where'
      have cr3 := carry_entry C hk3 hso3 (saves_of hm3 rfl hregs q3_w.2.2)
      have he : c.ext 0 = c.t0 := extendLoop_zero _ _
      have hlk : BytesAt env.mem0 (env.base 2) Field.Inv.spillBytes := C.lookup.1
      have hstep : stepT.eval env = stepV :=
        eval_mulTG env (vecOk_spill env (r := 2) hlk) _ _ _ rfl
      refine .done _ (.inl ⟨hmax, .inr ⟨hU, by rw [hpc3, hp.label label_3_at, label_3_eq],
        (hm3.regs _ _ hrsp3).trans (by simp [Sym.eval, Env.base_ofMachine_eq]), ⟨?_, ?_, ?_, ?_, ?_⟩,
        hdf3.trans (hdf2.trans (hdf1.trans (hst ▸ C.df0))), by omega, ⟨?_, ?_⟩, c.σ0, c.h0,
        he ▸ cr3⟩⟩)
      · exact (hm3.regs _ _ hrbx).trans shr6_eval
      · rw [show reg st3.data .r12 = _ from hm3.regs _ _ hr12, addm1_eval e_len hL (by omega)]
        rfl
      · exact (hm3.regs _ _ hr13).trans (by simp [Sym.eval, Env.base_ofMachine_eq, coarseOff])
      · exact (hm3.regs _ _ hr14).trans (by simp [Sym.eval, Env.base_ofMachine_eq])
      · rw [show reg st3.data .r15 = _ from hm3.regs _ _ hr15, shl6_eval e_len (by omega)]
        rfl
      · have := wordAt_write hm3 (r := 0) (o := 24) rfl (by decide) q3_w.1
        rwa [hstep] at this
      · exact wordAt_write hm3 (r := 0) (o := 40) rfl (by decide) q3_w.2.1
    · simp only [hmore, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc2
      have he : c.t0.extend (reg c.m0 .rsi).toNat = c.t0 := by
        rw [GPow.extend, stride_eq, show (reg c.m0 .rsi).toNat / 64 + 1 - c.t0.strides.size = 0 by
          simp only [Call.U] at hmore; omega, extendLoop_zero]
      rw [← he] at cr2
      exact (ret_step hp C cr2 (by rw [hpc2, Nat.add_assoc, b1_next]) hr2
        (hdf2.trans (hdf1.trans (hst ▸ C.df0)))).monoR fun _ h ↦ .inl ⟨hmax, .inl h⟩
  · have hc : (SBool.cmp .ult .W64 (.reg .rsi) (.lit 1073741824)).not.eval env = true := by
      simp [SBool.eval, CmpOp.apply, BitVec.ult, Sym.eval]
      exact Nat.le_of_not_lt hmax
    rw [hc] at hpc1
    simp only [↓reduceIte] at hpc1
    refine run_blkRo C.ok.toOk [2] (b11_in_code.trans hp.1 (List.cons_ne_nil _ _)) q11_ro hwf rfl (.cons C.frIn (.cons C.aIn (.cons (C.lkIn (by decide)) .nil)))
      (fun _ _ ↦ rfl) (by rw [hpc1, hp.label label_9_at, label_9_eq]) hm1
      fun st2 hm2 hpc2 hdf2 ↦ ?_
    rw [q11_exit] at hpc2
    exact .done _ (.inr ⟨Nat.le_of_not_lt hmax, panicFmt, panicFmt_stop, hpc2.1⟩)

/-- **The entry**: the return, or the loop's head with `upto` below `MAX_INDEX`, or the panic. -/
theorem entry_step (hp : Placed code k) (C : Ctx c) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b0Offset)) (hst : st.data = c.m0)
    (hpan : 2 ^ 30 ≤ (reg c.m0 .rsi).toNat → ∀ st', AtStop st' → c.Stp st') :
    Eventually c.run.tr (fun st' ↦ Fin c st' ∨ (c.U < 2 ^ 24 ∧ Head k c 0 st')) st :=
  (entry_cases hp C hpc hst).monoR fun _ h ↦ h.elim And.right fun h ↦ .inl (.inr (hpan h.1 _ h.2))

/-- **`upto` at or past `MAX_INDEX`**: the assertion's panic. -/
theorem entry_stop (hp : Placed code k) (C : Ctx c) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b0Offset)) (hst : st.data = c.m0)
    (hmax : 1073741824 ≤ (reg c.m0 .rsi).toNat) : Eventually c.run.tr AtStop st :=
  (entry_cases hp C hpc hst).monoR fun _ h ↦ h.elim (fun h ↦ absurd h.1 (Nat.not_lt.mpr hmax)) And.right

end

end ProverX64V3Clmul.Hints.ExtendProof
