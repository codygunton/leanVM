module

import ProverX64V3Clmul.Runtime.DfRun
public import ProverX64V3Clmul.Execute.ExecOnce.MemDrop.Kit

/-!
# `drop_glue::<Mem>` (x86-64): a call of `free` from a block that steps a callee-saved register

`Shim.Drop.Tail.call` takes a block that keeps the callee-saved registers (`keeps`). The pages'
loop body (`b2`) steps R12 before its call of `free`: `block_call_free_reg` and `Tail.callReg` are
those lemmas with each callee-saved register after the call the value the block gives it
(`hreg`), for any block.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.MemDrop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Shim.Drop

public section

variable [Host] {rt : Runtime} {S : Nat}

/-- **A block that calls `free` on a live block**, its only write the call's return address, RDI
the block: `block_call_free_hole` with each callee-saved register after the call the block's
value of it. -/
theorem block_call_free_reg (hfree : FreeSpec rt S) {env : Env} {S0 S' : SState}
    {bc : List Directive} {kc : Nat} {st : MachineState} {σ : RtState} {r d : Sym}
    {buf : BitVec 64} {n : Nat} {R : MachineState → Prop}
    (hk : bc.IsInfixAt Host.prog kc) (hx : exec bc S0 = some (S', .call "free")) (hwf : env.WF)
    (hret : env.ret = (Host.addrOf (kc + bc.length)).toBitVec) (hm : Match env S0 st.data)
    (hd : st.data.dmem = env.mem0) (hrsp : S'.reg .rsp = some r)
    (hr : r.eval env = rspOf st.data - 8#64)
    (hw : ∀ a, Written env S' a → InRange (rspOf st.data - 8#64) 8 a)
    (hrdi : S'.reg .rdi = some d) (hdv : d.eval env = buf)
    (hpc : st.pc = Host.addrOf kc) (hpre : RtPre rt (S + 8) σ st.data) (hdf : st.data.df = false)
    (h16 : (rspOf st.data).toNat % 16 = 0) (hl : (buf, n) ∈ σ.live)
    (hoff : ∀ i < n, ¬ scratchRet st.data (S + 8) (buf + BitVec.ofNat 64 i))
    (cont : ∀ st3 σ', st3.pc = Host.addrOf (kc + bc.length) → rspOf st3.data = rspOf st.data →
      (∀ q, calleeSaved q = true → ∀ v, S'.reg q = some v → st3.data.regs.get64 q = v.eval env) →
      st3.data.df = false →
      Frame rt σ σ' (scratch st.data (S + 8)) (InRange buf n) st.data st3.data →
      σ'.live = σ.live.erase (buf, n) → HoleKept st.data st3.data → Eventually (step1 Host.exe) R st3) :
    Eventually (step1 Host.exe) R st := by
  refine hm.df_then (exec_at (R := fun st' ↦ Match env S' st'.data ∧
      PcOk env (.call "free") (Host.addrOf (kc + bc.length)) st') hk hx hwf (fun _ _ ↦ hret) hpc
    hm fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ ?_
  have hkept : Kept st.data.dmem st2.data.dmem := hd ▸ hm2.kept hwf
  have hrsp2 : rspOf st2.data = rspOf st.data - 8#64 := by
    show st2.data.regs.get64 .rsp = _
    rw [hm2.regs .rsp _ hrsp, hr]
  have hrdi2 : reg st2.data .rdi = buf := by
    show st2.data.regs.get64 .rdi = _
    rw [hm2.regs .rdi _ hrdi, hdv]
  have hso : SameOutside st.data.dmem st2.data.dmem (InRange (rspOf st.data - 8#64) 8) := by
    intro q hq
    rw [hd]
    exact hm2.get?_mem0 hwf fun h ↦ hq (hw q h)
  have h1 := hpre.1.1
  have h2 := hpre.1.2.1
  have hpre2 : RtPre rt S σ st2.data := RtPre.of_push (j := 8) hpre hrsp2 hkept hso
  have hf1 : Frame rt σ σ (InRange (rspOf st.data - 8#64) 8) (fun _ ↦ False) st.data st2.data :=
    Frame.of_writes hpre hkept hso fun q hq ↦ by
      rw [inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega)] at hq
      rw [scratchRet_iff h1 h2]
      omega
  have hk2 : HoleKept st.data st2.data := HoleKept.of_sameOutside hso fun q hq ↦
    stackOk_mapped hpre.1 (by
      rw [inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega)] at hq
      rw [scratchRet_iff h1 h2]
      omega)
  have e2 : (rspOf st2.data).toNat = (rspOf st.data).toNat - 8 := by
    rw [hrsp2, KeccakGkr.toNat_sub_of_le (by omega)]
  refine free_call_off (n := n) hfree hpc2.1 hpre2 (.of_push h16 hrsp2 (hdf2.trans hdf)) (by rw [hrdi2]; exact hl)
    (fun i hi h ↦ hoff i hi (by
      rw [hrdi2, scratchRet_iff (by omega) (by omega), e2] at h
      rw [scratchRet_iff h1 h2]
      omega))
    fun st3 σ' hpc3 hrsp3 hsv3 hdf3 hf3 hl3 hk3 ↦ cont st3 σ' (by rw [hpc3, hpc2.2])
      (by rw [hrsp3, hrsp2]; exact BitVec.sub_add_cancel _ _)
      (fun q hq v hv ↦ (hsv3 q hq).trans (hm2.regs q v hv)) hdf3
      ((hf1.trans hf3).mono (fun q hq ↦ ?_) fun q hq ↦ ?_) (by rw [hl3, hrdi2]) (hk2.trans hk3)
  · rcases hq with hq | hq
    · rw [inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega)] at hq
      rw [scratch_iff h1]
      omega
    · rw [scratch_iff (by omega), e2] at hq
      rw [scratch_iff h1]
      omega
  · rcases hq with hq | hq
    · exact hq.elim
    · rwa [hrdi2] at hq

variable {F : Fr} {σ : RtState} {objs all : List Blk} {m0 mp : MachineData} {d : List Blk}
  {st : MachineState}

/-- **A block that calls `free` on the next block `b`**, its only write the return address in the
frame's first 8 bytes: `Tail.call` with each callee-saved register after the call the block's
value of it. -/
theorem Tail.callReg (V : Pre F rt S σ objs all m0) (P : Pushed F rt S σ m0 mp)
    {Sf : Nat} (hSf : Sf ≤ S) (hfree : FreeSpec rt Sf) (B : Tail F rt S σ all m0 mp d st)
    {env : Env} {S0 S' : SState} {bc : List Directive} {kc : Nat} {b : Blk} {dv : Sym}
    {R : MachineState → Prop}
    (hk : bc.IsInfixAt Host.prog kc) (hx : exec bc S0 = some (S', .call "free")) (hwf : env.WF)
    (hret : env.ret = (Host.addrOf (kc + bc.length)).toBitVec) (hm : Match env S0 st.data)
    (hd : st.data.dmem = env.mem0) (h0 : env.regions[0]? = some (frm F m0))
    (hmem : S'.mem = [⟨0, 0, 8, .retAddr⟩]) (hrsp : S'.reg .rsp = some (.ptr 0 0))
    (hrdi : S'.reg .rdi = some dv) (hdv : dv.eval env = b.1)
    (hpc : st.pc = Host.addrOf kc) {r : List Blk} (hp : d ++ b :: r <+: all)
    (cont : ∀ st3, Tail F rt S σ all m0 mp (d ++ [b]) st3 →
      st3.pc = Host.addrOf (kc + bc.length) →
      (∀ q, calleeSaved q = true → ∀ v, S'.reg q = some v → st3.data.regs.get64 q = v.eval env) →
      (∀ a, Loc F m0 a → st3.data.dmem.get? a = st.data.dmem.get? a) →
      Eventually (step1 Host.exe) R st3) (hal : F.P % 16 = 8 := by decide) :
    Eventually (step1 Host.exe) R st := by
  have hb : b ∈ all := hp.subset (List.mem_append_right _ List.mem_cons_self)
  have hl : b ∈ eraseAll d σ.live := mem_eraseAll (V.live b hb) (not_mem_of_prefix hp V.nodup)
  have hp' : d ++ [b] <+: all := (List.prefix_append (d ++ [b]) r).trans (by simpa using hp)
  obtain ⟨σ', hf, hlv⟩ := B.frame
  have := V.T; have := V.top; have hF := V.base
  have hrs : rspOf st.data = rspOf mp := B.rsp.trans P.rsp.symm
  have hpre : RtPre rt (Sf + 8) σ' st.data := RtPre.of_frame P.pre hf hrs (by omega)
    fun a h hs ↦ V.blocks_off B.pfx h (by
      rw [scratchRet_iff (by rw [P.rsp, KeccakGkr.toNat_sub_of_le (by omega)]; omega)
        (by rw [P.rsp, KeccakGkr.toNat_sub_of_le (by omega)]; omega), P.rsp,
        KeccakGkr.toNat_sub_of_le (by omega)] at hs
      rw [scratchRet_iff V.T V.top]
      omega)
  have hb0 : env.base 0 = stackBelow m0 (F.P + 8) := Env.base_eq h0
  have hst : (rspOf st.data - 8#64).toNat = (rspOf m0).toNat - (F.P + 8) := by
    rw [B.rsp, KeccakGkr.toNat_sub_of_le (S := 8) (by rw [KeccakGkr.toNat_sub_of_le (by omega)]; omega),
      KeccakGkr.toNat_sub_of_le (by omega)]
    omega
  have hrmp : (rspOf mp).toNat = (rspOf m0).toNat - F.P := by
    rw [P.rsp]; exact KeccakGkr.toNat_sub_of_le (by omega)
  refine block_call_free_reg (n := b.2) hfree hk hx hwf hret hm hd hrsp ?_ ?_ hrdi hdv hpc hpre
    B.df (by have := V.df.align; rw [B.rsp, KeccakGkr.toNat_sub_of_le (by omega)]; omega) (by rw [hlv]; exact hl)
    (fun i hi h ↦ (V.blocks b hb i hi).1 (by
      rw [scratchRet_iff (by rw [B.rsp, KeccakGkr.toNat_sub_of_le (by omega)]; omega)
        (by rw [B.rsp, KeccakGkr.toNat_sub_of_le (by omega)]; omega), B.rsp, KeccakGkr.toNat_sub_of_le (by omega)] at h
      rw [scratchRet_iff V.T V.top]
      omega)) fun st3 σ'' hpc3 hrsp3 hreg3 hdf3 hf3 hl3 hk3 ↦ cont st3
      ⟨hrsp3.trans B.rsp, hdf3, ⟨σ'', (hf.trans hf3).mono
        (fun q hq ↦ hq.elim id fun h ↦ Or.inl (by
          rw [scratch_congr hrs] at h
          exact scratch_mono (by omega) (by rw [hrmp]; omega) h))
        (fun q hq ↦ InBlocks.concat hq), by rw [hl3, hlv, eraseAll_concat]⟩, hp', B.hole.trans hk3⟩
      hpc3 hreg3 fun a ha ↦ ?_
  · show env.base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, frm0, B.rsp]
  · rintro a ⟨w, hw, b', sz, hbs, h1, h2⟩
    rw [hmem, List.mem_singleton] at hw
    subst hw
    rw [h0] at hbs
    cases hbs
    simp only at h1 h2
    rw [inRange_num hst (by omega)]
    rw [hF] at h1 h2
    omega
  · have hw := V.wr_in P (Or.inr ha)
    have hloc : (rspOf m0).toNat - F.P ≤ a.toNat := by
      unfold Loc at ha
      rw [inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by have := V.ok.loc; omega)] at ha
      omega
    refine hf3.get_eq (Pre.loc_own P V hf B.pfx ha).1 (fun h ↦ ?_) (fun h ↦ ?_) ((B.kept P).2 a (fun h ↦ h.elim (V.pre.2.2.2.1 _ hw.1) fun h ↦ V.blocks_off B.pfx h hw.1) ?_)
    · rw [scratch_iff (by rw [B.rsp, KeccakGkr.toNat_sub_of_le (by omega)]; omega), B.rsp,
        KeccakGkr.toNat_sub_of_le (by omega)] at h
      omega
    · exact V.blk_off hb h hw.1
    · have := V.pre.1.2.2 ((a - (rspOf m0 - BitVec.ofNat 64 (S + F.P + 8))).toNat) (by
        have := hw.1
        rw [scratchRet_iff V.T V.top] at this
        rw [BitVec.toNat_sub, V.stk]; have := a.isLt; omega)
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

end

end ProverX64V3Clmul.Execute.ExecOnce.MemDrop
