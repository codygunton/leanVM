import ProverAsm.Wave0.Ext.Local
import ProverAsm.Wave0.Ext.Table
import ProverX64V3Clmul.BitFold.Drop

/-!
# Pilot, an ordinary call that returns: the drop of a `BitFold` over the new step (a held proposal, untrusted)

`core::ptr::drop_glue::<BitFold>`, checked code of the prover: it calls `free` for the first buffer (a `callq` that
returns), then for the second (a tail call). The proof is `BitFold/Drop.lean`'s: its facts on states are used as they
are, and its six theorems on runs are stated again over any step that the function's own code lifts to. Two instances:
the present step (`drop_present`) and the new one (`drop_stepX`), and from this the deployed process (`drop_deployed`).
-/

namespace ProverX64V3Clmul.BitFold.Drop

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Field.BitFoldBitFoldBitFold ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.DropSkipBlock (VecBuf calleeSaved_other
  inRange_of_add ptr8 slot_iff scratch_mp scratchRet_mp slot_scratchRet slot_scratch ret_scratchRet
  ret_not_slot ret_not_scratch_mp stackBelow_add_8 mem_freed freed_zero pair_ne)
open Wave0.External (stepL stepXA stepX Own exec_soundAccL RuntimeTable Clear Halt own_block)

namespace Ext

/-! ## The four rules that the proof uses, over any step -/

/-- The function's own code, placed at `k`, steps in `tr` as it steps now. -/
def Lifts [Host] (tr : MachineState → (MachineState → Prop) → Prop) (k : Nat) : Prop :=
  ∀ s P, stepL (Own k code.length) (fun _ ↦ True) (fun _ ↦ True) s P → tr s P

/-- `FreeSpec` over `tr`. -/
def FreeExt [Host] (tr : MachineState → (MachineState → Prop) → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ n, SpecR tr (Kraken.label! "free") (fun m ↦ FreePre rt S σ n m ∧ m.df = false)
    (fun m m' ↦ FreePost rt S σ n m m' ∧ m'.df = false)

/-- `Calib.exec_at` over `tr`. -/
theorem exec_atX [Host] {tr : MachineState → (MachineState → Prop) → Prop} {k : Nat} (hlift : Lifts tr k) {env : Env}
    {ds : List Directive} {kb : Nat} (hK : ∀ j < ds.length, Own k code.length (kb + j)) {S S' : SState} {x : Exit}
    {st : MachineState} {R : MachineState → Prop} (hk : ds.IsInfixAt Host.prog kb) (hx : exec ds S = some (S', x))
    (hwf : env.WF) (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (kb + ds.length)).toBitVec)
    (hpc : st.pc = Host.addrOf kb) (hm : Match env S st.data)
    (cont : ∀ st', Match env S' st'.data → PcOk env x (Host.addrOf (kb + ds.length)) st' → Eventually tr R st') :
    Eventually tr R st := by
  obtain ⟨m, pc⟩ := st
  cases hpc
  exact Eventually.thenR hlift (exec_soundAccL hK hk hx hwf.toWFRo hret hm (fun _ _ _ _ _ _ ↦ trivial)
    fun _ _ _ _ _ _ _ ↦ trivial) fun st h ↦ cont st h.1 h.2

/-- `df_then` over `tr`, for a block of the function's own code: its two symbolic states give the flag. -/
theorem df_thenX {tr : MachineState → (MachineState → Prop) → Prop} [Kraken.Labels] {env : Env} {S S' : SState}
    {s : MachineState} (hm : Match env S s.data) {Q R : MachineState → Prop}
    (h : Eventually tr (fun st ↦ Match env S' st.data ∧ Q st) s)
    (cont : ∀ st, Match env S' st.data ∧ Q st → st.data.df = s.data.df → Eventually tr R st) : Eventually tr R s :=
  h.bindR fun st h ↦ cont st h (h.1.df.trans hm.df.symm)

/-- `free_call` over `tr`. -/
theorem free_callX [Host] {tr : MachineState → (MachineState → Prop) → Prop} {rt : Runtime} {σ : RtState} {S n : Nat}
    (hfree : FreeExt tr rt S) {st : MachineState} {R : MachineState → Prop} (hpc : st.pc = Kraken.label! "free")
    (hpre : RtPre rt S σ st.data) (hdf : st.data.df = false) (hlive : (reg st.data .rdi, n) ∈ σ.live)
    (cont : ∀ st' σ', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 → Saved st.data st'.data →
      st'.data.df = false → Frame rt σ σ' (scratch st.data S) (InRange (reg st.data .rdi) n) st.data st'.data →
      σ'.live = σ.live.erase (reg st.data .rdi, n) → HoleKept st.data st'.data → Eventually tr R st') :
    Eventually tr R st := by
  obtain ⟨m, pc⟩ := st
  obtain ⟨hbm, hbw, hb0⟩ := hpre.2.2.1.2.2 _ hlive
  obtain rfl : pc = _ := hpc
  refine (hfree σ n m ⟨⟨hpre, .inr ⟨hlive, hbm, hbw⟩⟩, hdf⟩).bindR fun st' ⟨h1, h2, ⟨σ', hp⟩, h4⟩ ↦ ?_
  rcases hp with ⟨⟨h0, -⟩ | ⟨-, hpost, hl⟩, hhk⟩
  · exact absurd h0 hb0.1
  · exact cont st' σ' h1 h2 hpost.1 h4 (Frame.of_post hpost) hl hhk

/-! ## The six theorems on runs -/

variable {m0 mp : MachineData} {S : Nat} {rt : Runtime} {σ0 : RtState} [Host]
  {tr : MachineState → (MachineState → Prop) → Prop} {k : Nat}

section
variable {G : BitVec 64 → Prop} {live : List (BitVec 64 × Nat)} {st : MachineState}

/-- `Drop.test_step` under a step that the function's own code lifts to. -/
theorem test_step (C : Ctx rt S σ0 m0) (P : Pushed rt S σ0 m0 mp) (hlift : Lifts tr k)
    {bt : List Directive} {kt : Nat} (hK : ∀ j < bt.length, Own k code.length (kt + j)) {S' : SState} {o : Nat} {l : Label} {v : VecBuf}
    (hk : bt.IsInfixAt Host.prog kt) (hx : exec bt midS = some (S', .cond (capZero o) l))
    (hmem : S'.mem = []) (hrsp : S'.reg .rsp = some (.ptr 0 8)) (hkeep : keeps midS S' = true)
    (ho : o + 8 ≤ 48) (hw : KeccakF.WordAt m0.dmem (hdrOf m0 + BitVec.ofNat 64 o) v.cap)
    (hpc : st.pc = Host.addrOf kt) (M : Mid rt S σ0 m0 mp G live st)
    (hG : ∀ a, G a → Off m0 S a) :
    Eventually tr (fun st' ↦ ((v.cap = 0 ∧ st'.pc = Kraken.label! l) ∨
      (v.cap ≠ 0 ∧ st'.pc = Host.addrOf (kt + bt.length))) ∧ Mid rt S σ0 m0 mp G live st') st := by
  have hm := M.match C P hG 0
  have hwf := Mid.wf C (M.kept P) 0
  refine df_thenX hm (exec_atX hlift hK (R := fun st' ↦ Match (midEnv m0 st.data 0) S' st'.data ∧
      PcOk (midEnv m0 st.data 0) (.cond (capZero o) l) (Host.addrOf (kt + bt.length)) st') hk hx hwf
    (fun _ h ↦ by cases h) hpc hm fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st' ⟨hm', hpc'⟩ hdf ↦ .done _ ?_
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
  have hsv := hm.saved hm' hwf rfl hkeep
  have hcap : (capZero o).eval (midEnv m0 st.data 0) = (v.cap == 0) := by
    simp only [capZero, SBool.eval, Sym.eval, CmpOp.apply, low_W64, M.load C P hG 0 ho hw]
    rfl
  simp only [PcOk, hcap] at hpc'
  refine ⟨?_, ⟨?_, ?_, ?_, fun r hr hne ↦ ?_, ?_⟩⟩
  · by_cases hc : v.cap = 0
    · simp only [hc, beq_self_eq_true, ↓reduceIte] at hpc'
      exact .inl ⟨hc, hpc'⟩
    · simp only [beq_iff_eq, hc, ↓reduceIte] at hpc'
      exact .inr ⟨hc, hpc'⟩
  · show st'.data.regs.get64 .rsp = _
    rw [hm'.regs .rsp _ hrsp]
    exact ptr8
  · show st'.data.regs.get64 .rbx = _
    rw [hsv.1 .rbx rfl]
    exact M.rbx
  · rw [hdf]; exact M.df
  · rw [hsv.1 r hr]; exact M.regs r hr hne
  · obtain ⟨σ', hf, hl⟩ := M.frame
    exact ⟨σ', hf.congr hd, hl⟩

/-- `Drop.call_step` under a step that the function's own code lifts to. -/
theorem call_step (C : Ctx rt S σ0 m0) (P : Pushed rt S σ0 m0 mp) (hlift : Lifts tr k)
    (hfree : FreeExt tr rt S) {bc : List Directive} {kc : Nat} (hK : ∀ j < bc.length, Own k code.length (kc + j)) {S' : SState} {o : Nat} {v : VecBuf}
    (hk : bc.IsInfixAt Host.prog kc) (hx : exec bc midS = some (S', .call "free"))
    (hmem : S'.mem = [⟨0, 0, 8, .retAddr⟩]) (hrsp : S'.reg .rsp = some (.ptr 0 0))
    (hrdi : S'.reg .rdi = some (.load 1 (o + 8) 8)) (hkeep : keeps midS S' = true)
    (ho : o + 16 ≤ 48) (hw : KeccakF.WordAt m0.dmem (hdrOf m0 + BitVec.ofNat 64 (o + 8)) v.buf)
    (hc : v.cap ≠ 0) (hl : (v.buf, v.n) ∈ live)
    (hpc : st.pc = Host.addrOf kc) (M : Mid rt S σ0 m0 mp G live st)
    (hG : ∀ a, G a → Off m0 S a) :
    Eventually tr (fun st' ↦ st'.pc = Host.addrOf (kc + bc.length) ∧
      Mid rt S σ0 m0 mp (fun a ↦ G a ∨ v.Blk a) (v.freed live) st') st := by
  let ret := (Host.addrOf (kc + bc.length)).toBitVec
  have hm := M.match C P hG ret
  have hwf := Mid.wf C (M.kept P) ret
  have hT := C.T
  have htop := C.top
  obtain ⟨σ', hf, hlive⟩ := M.frame
  refine df_thenX hm (exec_atX hlift hK (R := fun st' ↦ Match (midEnv m0 st.data ret) S' st'.data ∧
      PcOk (midEnv m0 st.data ret) (.call "free") (Host.addrOf (kc + bc.length)) st') hk hx hwf
    (fun _ _ ↦ rfl) hpc hm fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ ?_
  have hsv := hm.saved hm2 hwf rfl hkeep
  have hrsp2 : rspOf st2.data = rspOf st.data - 8#64 := by
    show st2.data.regs.get64 .rsp = _
    rw [hm2.regs .rsp _ hrsp, M.rsp]
    show stackBelow m0 16 + BitVec.ofInt 64 0 = _
    unfold stackBelow
    rw [show BitVec.ofInt 64 0 = 0#64 by decide]
    bv_omega
  have hrdi2 : reg st2.data .rdi = v.buf := by
    show st2.data.regs.get64 .rdi = _
    rw [hm2.regs .rdi _ hrdi]
    exact M.load C P hG ret (by omega) hw
  -- The call's return address, the only write.
  have hso : SameOutside st.data.dmem st2.data.dmem (InRange (rspOf st.data - 8#64) 8) := by
    intro q hq
    refine hm2.get?_mem0 hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [hmem, List.mem_singleton] at hw'
    subst hw'
    have hb : b = stackBelow m0 16 := by
      simp only [midEnv, Env.ofMachine_regions, regsOf, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hbs
      exact hbs.1.symm
    subst hb
    rw [M.rsp]
    unfold InRange stackBelow at *
    simp only at h1 h2
    generalize rspOf m0 = r at *
    bv_omega
  -- The runtime's precondition at the test, then at `free`'s entry.
  have hGmp : ∀ p, G p → ¬ scratchRet mp (S + 8) p := fun p h h' ↦
    (hG p h).1 (scratchRet_mp P.rsp hT htop h')
  have hpre1 : RtPre rt (S + 8) σ' st.data :=
    RtPre.of_frame P.pre hf (M.rsp.trans P.rsp.symm) le_rfl hGmp
  have hpre2 : RtPre rt S σ' st2.data := RtPre.of_push (j := 8) hpre1 hrsp2 hsv.2 hso
  have hf1 : Frame rt σ' σ' (InRange (rspOf st.data - 8#64) 8) (fun _ ↦ False) st.data st2.data :=
    Frame.of_writes hpre1 hsv.2 hso fun q hq ↦ by
      have h1 := hpre1.1.1
      have h2 := hpre1.1.2.1
      rw [inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega)] at hq
      rw [scratchRet_iff h1 h2]
      omega
  have hdf2' : st2.data.df = false := hdf2.trans M.df
  refine free_callX (n := v.n) hfree hpc2.1 hpre2 hdf2' (by rw [hrdi2, hlive]; exact hl)
    fun st3 σ'' hpc3 hrsp3 hsv3 hdf3 hf3 hl3 _ ↦ .done _ ⟨?_, ?_, ?_, hdf3, fun r hr hne ↦ ?_, ?_⟩
  · rw [hpc3, hpc2.2]
  · rw [hrsp3, hrsp2, M.rsp]
    bv_omega
  · show st3.data.regs.get64 .rbx = _
    rw [hsv3.1 .rbx rfl, hsv.1 .rbx rfl]
    exact M.rbx
  · rw [hsv3.1 r hr, hsv.1 r hr]
    exact M.regs r hr hne
  · refine ⟨σ'', ((hf.trans hf1).trans hf3).mono (fun q hq ↦ ?_) (fun q hq ↦ ?_), ?_⟩
    · rcases hq with (hq | hq) | hq
      · exact hq
      · have ep : (rspOf mp).toNat = (rspOf m0).toNat - 8 := by
          rw [P.rsp, KeccakGkr.toNat_sub_of_le (by omega)]
        rw [M.rsp, ← P.rsp, inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega), ep] at hq
        rw [scratch_iff (by omega), ep]
        omega
      · have e2 : (rspOf st2.data).toNat = (rspOf m0).toNat - 16 := by
          rw [hrsp2, M.rsp, KeccakGkr.toNat_sub_of_le (by rw [KeccakGkr.toNat_sub_of_le (by omega)]; omega),
            KeccakGkr.toNat_sub_of_le (by omega)]
          omega
        have ep : (rspOf mp).toNat = (rspOf m0).toNat - 8 := by
          rw [P.rsp, KeccakGkr.toNat_sub_of_le (by omega)]
        rw [scratch_iff (by omega), e2] at hq
        rw [scratch_iff (by omega), ep]
        omega
    · rcases hq with (hq | hq) | hq
      · exact .inl hq
      · exact hq.elim
      · rw [hrdi2] at hq
        exact .inr ⟨hc, hq⟩
    · rw [hl3, hrdi2, hlive]
      unfold KeccakGkr.DropSkipBlock.VecBuf.freed
      split
      · exact absurd ‹_› hc
      · rfl

/-- `Drop.tail_free` under a step that the function's own code lifts to. -/
theorem tail_free (C : Ctx rt S σ0 m0) (hfree : FreeExt tr rt S) {G : BitVec 64 → Prop} {σ' : RtState}
    {st5 : MachineState} (hpc : st5.pc = Kraken.label! "free") (ersp : rspOf st5.data = rspOf m0)
    (hsv : ∀ r, calleeSaved r = true → st5.data.regs.get64 r = m0.regs.get64 r)
    (hdf : st5.data.df = false) (hf : Frame rt σ0 σ' (scratch m0 (S + 16)) G m0 st5.data)
    (hG : ∀ a, G a → ¬ scratchRet m0 (S + 16) a) (hret : retOf st5.data = retOf m0) {n : Nat}
    (hl : (reg st5.data .rdi, n) ∈ σ'.live) :
    Eventually tr (fun st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      ∃ σ'', RtPost rt (S + 16) σ0 σ'' (fun a ↦ G a ∨ InRange (reg st5.data .rdi) n a) m0 st.data ∧
        σ''.live = σ'.live.erase (reg st5.data .rdi, n) ∧ st.data.df = false) st5 := by
  have hT := C.T
  have hpre : RtPre rt S σ' st5.data := RtPre.of_frame C.pre hf ersp (by omega) hG
  refine free_callX hfree hpc hpre hdf hl
    fun st6 σ'' hpc6 hrsp6 hsv6 hdf6 hf6 hl6 _ ↦ .done _ ⟨by rw [hpc6, hret], by rw [hrsp6, ersp], σ'',
      RtPost.of_frame (fun r hr ↦ (hsv6.1 r hr).trans (hsv r hr))
        ((hf.trans hf6).mono (fun q hq ↦ ?_) fun _ h ↦ h) fun _ h ↦ h, hl6, hdf6⟩
  rcases hq with hq | hq
  · exact hq
  · rw [scratch_iff (by rw [ersp]; omega), ersp] at hq
    rw [scratch_iff hT]
    omega

end

section
variable {v1 v2 : VecBuf}

/-- `Drop.phase2` under a step that the function's own code lifts to. -/
theorem phase2 (hp : Placed code k) (hlift : Lifts tr k) (hfree : FreeExt tr rt S) (C : Ctx rt S σ0 m0)
    (P : Pushed rt S σ0 m0 mp) (hv2 : VecOk σ0 m0 S v2 24) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b2Offset))
    (M : Mid rt S σ0 m0 mp (Gall v1 v2) (v1.freed σ0.live) st)
    (hG : ∀ a, Gall v1 v2 a → Off m0 S a)
    (hl2 : v2.cap ≠ 0 → (v2.buf, v2.n) ∈ v1.freed σ0.live) :
    Eventually tr (Done rt S σ0 v1 v2 m0) st := by
  have hT := C.T
  have htop := C.top
  have hk2 : b2.IsInfixAt Host.prog (k + b2Offset) := b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine Eventually.bindR (test_step C P hlift (own_block (by decide +kernel)) hk2 (p2_exit ▸ p2.run) p2_mem p2_rsp p2_keeps (by decide)
    hv2.1 hpc M hG) fun st2 ⟨hbr, M2⟩ ↦ ?_
  have hst16 : StackOk m0 16 := StackOk.mono C.pre.1 (by omega)
  have hm := M2.match C P hG 0
  have hwf := Mid.wf C (M2.kept P) (st := st2) 0
  obtain ⟨σ', hf, hl⟩ := M2.frame0 C P
  rcases hbr with ⟨hc, hpc2⟩ | ⟨hc, hpc2⟩
  · -- No second buffer: return.
    rw [hp.label label_3_at, label_3_eq] at hpc2
    have hk4 : b4.IsInfixAt Host.prog (k + b4Offset) := b4_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine df_thenX hm (exec_atX hlift (own_block (by decide +kernel)) (R := fun st' ↦ Match (midEnv m0 st2.data 0) p4.out st'.data ∧
        PcOk (midEnv m0 st2.data 0) p4.exit (Host.addrOf (k + b4Offset + b4.length)) st') hk4 p4.run
      hwf (fun _ h ↦ by rw [p4_exit] at h; cases h) hpc2 hm fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩)
      fun st' ⟨hm', hpc'⟩ hdf4 ↦ .done _ ?_
    rw [p4_exit] at hpc'
    obtain ⟨hrsp4, hrbx4, hkr4⟩ := p4_regs
    have hd : st'.data.dmem = st2.data.dmem := hm'.dmem_eq hwf p4_mem
    refine ⟨?_, ?_, σ', RtPost.of_frame (fun r hr ↦ ?_) (hf.congr hd) fun _ h ↦ h, ?_, ?_⟩
    · simp only [PcOk] at hpc'
      rw [hpc']
      exact load_ret (rest := [(hdrOf m0, 48), (gotAddr "free", 8)]) hst16 fun j hj ↦ M2.ret C P hG hj
    · show st'.data.regs.get64 .rsp = _
      rw [hm'.regs .rsp _ hrsp4]
      exact frame_rsp (rest := [(hdrOf m0, 48), (gotAddr "free", 8)]) 16 8
    · by_cases hrb : r = .rbx
      · subst hrb
        rw [hm'.regs .rbx _ hrbx4]
        exact rbx_restored C P M2 hG
      · rw [hm'.regs r _ (hkr4 r (calleeSaved_other hr hrb))]
        exact M2.regs r hr hrb
    · rw [hl, freed_zero hc]
    · exact hdf4.trans M2.df
  · -- The tail call of `free` on the second buffer.
    rw [Nat.add_assoc, b2_next] at hpc2
    have hk3 : b3.IsInfixAt Host.prog (k + b3Offset) := b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine df_thenX hm (exec_atX hlift (own_block (by decide +kernel)) (R := fun st' ↦ Match (midEnv m0 st2.data 0) p3.out st'.data ∧
        PcOk (midEnv m0 st2.data 0) p3.exit (Host.addrOf (k + b3Offset + b3.length)) st') hk3 p3.run
      hwf (fun _ h ↦ by rw [p3_exit] at h; cases h) hpc2 hm fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩)
      fun st3 ⟨hm3, hpc3⟩ hdf3 ↦ ?_
    rw [p3_exit] at hpc3
    obtain ⟨hrsp3, hrdi3, hrbx3, hkr3⟩ := p3_regs
    have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf p3_mem
    have ersp : rspOf st3.data = rspOf m0 := by
      show st3.data.regs.get64 .rsp = _
      rw [hm3.regs .rsp _ hrsp3]
      exact (frame_rsp (rest := [(hdrOf m0, 48), (gotAddr "free", 8)]) 16 0).trans (BitVec.add_zero _)
    have erdi : reg st3.data .rdi = v2.buf := by
      show st3.data.regs.get64 .rdi = _
      rw [hm3.regs .rdi _ hrdi3]
      exact M2.load C P hG 0 (by decide) hv2.2.1
    have hsv3 : ∀ r, calleeSaved r = true → st3.data.regs.get64 r = m0.regs.get64 r := by
      intro r hr
      by_cases hrb : r = .rbx
      · subst hrb
        rw [hm3.regs .rbx _ hrbx3]
        exact rbx_restored C P M2 hG
      · rw [hm3.regs r _ (hkr3 r (calleeSaved_other hr hrb))]
        exact M2.regs r hr hrb
    refine Eventually.monoR (tail_free C hfree hpc3 ersp hsv3 (hdf3.trans M2.df) (hf.congr hd3)
      (fun p h ↦ (hG p h).1) (retOf_congr ersp fun j hj ↦ by rw [hd3]; exact M2.ret C P hG hj)
      (n := v2.n) (by rw [erdi, hl]; exact hl2 hc)) fun st4 ⟨h1, h2, σ'', hpost, hl4, hdf4⟩ ↦
      ⟨h1, h2, σ'', ?_, ?_, hdf4⟩
    · rw [erdi] at hpost
      exact KeccakGkr.DropSkipBlock.RtPost.mono_gift hpost fun _ h ↦ h.elim id fun h ↦ .inr ⟨hc, h⟩
    · rw [hl4, erdi, hl]
      unfold KeccakGkr.DropSkipBlock.VecBuf.freed
      simp only [hc, ↓reduceIte]

/-- `Drop.phase1` under a step that the function's own code lifts to. -/
theorem phase1 (hp : Placed code k) (hlift : Lifts tr k) (hfree : FreeExt tr rt S) (C : Ctx rt S σ0 m0)
    (P : Pushed rt S σ0 m0 mp) (hv1 : VecOk σ0 m0 S v1 0) (hv2 : VecOk σ0 m0 S v2 24)
    (hc : v1.cap ≠ 0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b1Offset)) (M : Mid rt S σ0 m0 mp (Gall v1 v2) σ0.live st)
    (hG : ∀ a, Gall v1 v2 a → Off m0 S a)
    (hl2 : v2.cap ≠ 0 → (v2.buf, v2.n) ∈ v1.freed σ0.live) :
    Eventually tr (Done rt S σ0 v1 v2 m0) st := by
  have hk1 : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine Eventually.bindR (call_step C P hlift hfree (own_block (by decide +kernel)) hk1 (p1_exit ▸ p1.run) p1_mem p1_regs.1
    p1_regs.2 p1_keeps (by decide) hv1.2.1 hc (hv1.2.2 hc).1 hpc M hG) fun st1 ⟨hpc1, M1⟩ ↦ ?_
  rw [Nat.add_assoc, b1_next] at hpc1
  exact phase2 hp hlift hfree C P hv2 hpc1 (M1.weaken (fun _ h ↦ h.elim id .inl) rfl) hG hl2

/-- `Drop.drop_spec` under a step that the function's own code lifts to. -/
theorem drop_ext (hp : Placed code k) (hlift : Lifts tr k) (hfree : FreeExt tr rt S) (σ : RtState) :
    SpecR tr (Kraken.label! entryLabel) (DropPre rt S σ v1 v2) (DropPost rt S σ v1 v2) := by
  intro m0 ⟨hpre, hdf, hm, hnw, hap, hown, hgot, hv1, hv2, h12⟩
  have C : Ctx rt S σ m0 := ⟨hpre, hm, hnw, hap, hown, hgot⟩
  have hG : ∀ a, Gall v1 v2 a → Off m0 S a := fun a h ↦ h.elim (vec_off C hv1) (vec_off C hv2)
  have hl2 : v2.cap ≠ 0 → (v2.buf, v2.n) ∈ v1.freed σ.live := fun hc ↦
    mem_freed (hv2.2.2 hc).1 fun hc1 ↦ pair_ne (h12 hc1 hc).symm
  rw [hp.label entry_at, entry_eq]
  have hwf := Mid.wf C (st := ⟨m0, Host.addrOf k⟩) (fun _ h ↦ h) 0
  have hk0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine df_thenX (match_entry C) (exec_atX hlift (own_block (o := b0Offset) (by decide +kernel)) (R := fun st ↦ Match (midEnv m0 m0 0) p0.out st.data ∧
      PcOk (midEnv m0 m0 0) p0.exit (Host.addrOf (k + b0Offset + b0.length)) st) hk0 p0.run hwf
    (fun _ h ↦ by rw [p0_exit] at h; cases h) rfl (match_entry C) fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  rw [p0_exit] at hpc1
  obtain ⟨hrsp0, hrbx0, hkr0⟩ := p0_regs
  obtain ⟨P, M⟩ := pushed_of (G := Gall v1 v2) C hwf hm1 p0_mem hrsp0 hrbx0 hkr0 (hdf1.trans hdf)
  have hcap : (capZero 0).eval (midEnv m0 m0 0) = (v1.cap == 0) := by
    simp only [capZero, SBool.eval, Sym.eval, CmpOp.apply, low_W64,
      KeccakF.load_of_wordAt (env := midEnv m0 m0 0) (r := 1) (off := 0) hv1.1]
    rfl
  simp only [PcOk, hcap] at hpc1
  by_cases hc : v1.cap = 0
  · simp only [hc, beq_self_eq_true, ↓reduceIte] at hpc1
    rw [hp.label label_2_at, label_2_eq] at hpc1
    exact phase2 hp hlift hfree C P hv2 hpc1 (M.weaken (fun _ h ↦ h) (freed_zero hc _)) hG hl2
  · simp only [beq_iff_eq, hc, ↓reduceIte] at hpc1
    rw [Nat.add_assoc, b0_next] at hpc1
    exact phase1 hp hlift hfree C P hv1 hv2 hc hpc1 M hG hl2

/-! ## The instances -/

/-- The present theorem, for its present step, from the same proof. The flag needs no `DfKept`. -/
theorem drop_present (hp : Placed code k) (hfree : FreeSpec rt S) (σ : RtState) :
    Spec (Kraken.label! entryLabel) (DropPre rt S σ v1 v2) (DropPost rt S σ v1 v2) :=
  drop_ext (tr := step1 Host.exe) hp (fun _ _ h ↦ Kraken.Effects.AllAcc.all h.2) hfree σ

/-- **`free`'s contract over the new step**, from the table. It has no end but the return, so any `H` does. -/
theorem free_stepX {S0 : Nat} (hS : S0 ≤ S) {e tb : BitVec 64} {H : Halt → Prop}
    (hl : (Kraken.Labels.label? "free").isSome) : FreeExt (stepX (RuntimeTable rt S0 e) tb H) rt S := by
  intro σ n m hm
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hl
  rw [Kraken.Labels.label!_of_label? ha]
  exact .step _ _ (.inr (.inl ⟨_, ⟨_, .free S hS σ n, ha⟩, hm, fun st h ↦ h, fun _ h ↦ (h : False).elim⟩))
    fun st h ↦ .done _ h

/-- **The drop over the new step**: it returns, and has no other end (`fun _ ↦ False`). -/
theorem drop_stepX (hp : Placed code k) {S0 : Nat} (hS : S0 ≤ S) {e tb : BitVec 64}
    (hE : Clear (RuntimeTable rt S0 e) k code.length) (hl : (Kraken.Labels.label? "free").isSome) (σ : RtState) :
    SpecR (stepX (RuntimeTable rt S0 e) tb fun _ ↦ False) (Kraken.label! entryLabel) (DropPre rt S σ v1 v2)
      (DropPost rt S σ v1 v2) :=
  drop_ext hp (fun s P h ↦ Wave0.External.stepX_of_stepXA s P
    (Wave0.External.lift_ext hp (by decide +kernel) hE tb _ s P h)) (free_stepX hS hl) σ

open Wave0.External in
/-- **The drop in the deployed process**, under the named premises: from a state of the process whose view meets the
precondition at the function's entry, there is an admitted execution, and EVERY one comes to a state whose view is the
return with the postcondition. -/
theorem drop_deployed (hp : Placed code k) {S0 : Nat} (hS : S0 ≤ S) {e tb : BitVec 64}
    (hE : Clear (RuntimeTable rt S0 e) k code.length) (σ : RtState) {Y : System} {Good : Y.State → Prop}
    {run : Wave0.Host.LoadedRun} (hB : Bound run (RuntimeTable rt S0 e)) (hQ : Quiet Y Good)
    (hI : ImageRuns Y Good (RuntimeTable rt S0 e)) (hT : SitesRun Y Good (RuntimeTable rt S0 e) tb)
    (hlen : ∀ pc next, Site pc next → next = pc + 12) (hL : LibTotal Y Good run (RuntimeTable rt S0 e))
    (hR : SomeRun Y Good) {p : Y.State} (hg : Good p) (hpc : (Y.view p).pc = Kraken.label! entryLabel)
    (hm : DropPre rt S σ v1 v2 (Y.view p).data) :
    Y.Sure p fun ρ n ↦ Good (ρ n) ∧ (Y.view (ρ n)).pc = retOf (Y.view p).data ∧
      rspOf (Y.view (ρ n)).data = rspOf (Y.view p).data + 8#64 ∧
      DropPost rt S σ v1 v2 (Y.view p).data (Y.view (ρ n)).data := by
  have hl : (Kraken.Labels.label? "free").isSome := by
    obtain ⟨b, hb, e'⟩ := hB.some _ _ (RuntimeTable.free S hS σ 0)
    rw [← e', hB.addr b hb ⟨_, e' ▸ RuntimeTable.free S hS σ 0⟩]
    rfl
  obtain ⟨h1, h2⟩ := deployed hB hQ hI hT hlen hL hR (drop_stepX hp hS hE hl σ _ hm) hg (by rw [← hpc])
  refine ⟨h1, fun ρ α hA h0 ↦ ?_⟩
  obtain ⟨n, h | ⟨_, _, _, -, -, -, -, -, hh, -⟩⟩ := h2 ρ α hA h0
  · exact ⟨n, h⟩
  · exact hh.elim

#print axioms drop_present
#print axioms drop_stepX
#print axioms drop_deployed

end

end Ext

end ProverX64V3Clmul.BitFold.Drop
