module

public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Run
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.FreesW
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.PreOf
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.StepsB

/-!
# `segments::run`'s tail (x86-64): its calls

`AtCall`: a call leaf of the tail's run, RSP `R - 8`, with `Sofar` there for the function's blocks
not given back (`left`). From one:

- `t_free`: `free` of a block `b` of the function's;
- `t_copy`: `memcpy` of a g-power table's 648 bytes;
- `t_drop`: `GPow`'s drop of the placeholder table in the `Mem`.

Each returns to a machine of the run (`TRun`), with what it kept.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt GPowDropSpec HeapOk ConstsOff HintsConsts ConstByte ConstArea
  gpowBytes gpowDropLabel inRange_off0 inRange_sub)
open ProverX64V3Clmul.KeccakGkr (Frame free_call apart_of_pairwise not_inRange_of_apart')
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame segRunImageRegions)
open ProverX64V3Clmul.Execute.WalkMem (constRegs)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (InTab call_safe tab_safe tab_obj ma_obj memcpy_ret
  gpow_copy)
open ProverAsm.Commit.X64 (InRange.exists)

@[expose] public section

/-- The blocks of `lv` not in `ds`. -/
def left (lv ds : List Region) : List Region := lv.filter fun x ↦ decide (x ∉ ds)

/-- **A call leaf of the tail's run**, the machine `m` at the call. -/
structure AtCall [Host] (c : Ctx) (σ : RtState) (X : BitVec 64 → Prop) (me : MachineData)
    (lv ds : List Region) (tb : Option GPowHdr) (σ' : RtState) (m : MachineData) : Prop where
  rsp : rspOf m = c.R - 8#64
  df : m.df = false
  frame : Frame c.rt σ σ' (fun p ↦ c.callStk p ∨ X p) (InRegions ds) (c.virt me.dmem)
    (c.virt m.dmem)
  hole : HoleKept (c.virt me.dmem) (c.virt m.dmem)
  sofar : Sofar c σ' (left lv ds) tb m.dmem

end

public section

/-- What is left. -/
theorem mem_left {lv ds : List Region} (x : Region) : x ∈ left lv ds ↔ x ∈ lv ∧ x ∉ ds := by
  unfold left
  rw [List.mem_filter, decide_eq_true_eq]

variable [Host] {c : Ctx} {σ σ' : RtState} {lv ds : List Region} {tb : Option GPowHdr}
  {me m m1 : MachineData} {X : BitVec 64 → Prop} {b : Region}

/-- `Sofar` along the run, for the blocks left. -/
theorem sofar_of (hL : Layout c) (hso : Sofar c σ lv tb me.dmem) (henv : RunEnv c σ tb me.dmem)
    (hd : ∀ x ∈ ds, x ∈ lv) (hx : ∀ p, X p → TailW c p)
    (hF : Frame c.rt σ σ' (fun p ↦ c.callStk p ∨ X p) (InRegions ds) (c.virt me.dmem)
      (c.virt m.dmem)) (hl : LiveSwap σ σ' ds [])
    (hh : HoleKept (c.virt me.dmem) (c.virt m.dmem)) : Sofar c σ' (left lv ds) tb m.dmem :=
  hso.freesW henv hd mem_left (fun p hp ↦ hp.elim (fun h ↦ .inl (c.call_scratch h))
    fun h ↦ (hx p h).wable hso []) hF hl hh hL

/-- **`Sofar` at a machine of the run.** -/
theorem TRun.sofar (hL : Layout c) (hso : Sofar c σ lv tb me.dmem) (henv : RunEnv c σ tb me.dmem)
    (hd : ∀ x ∈ ds, x ∈ lv) (D : TRun c σ X me ds σ' m) : Sofar c σ' (left lv ds) tb m.dmem :=
  sofar_of hL hso henv hd D.xw D.frame D.live D.hole

/-- **At a call leaf** `m1`, whose own writes are the return address and the run's `X`. -/
theorem TRun.call (hL : Layout c) (hso : Sofar c σ lv tb me.dmem) (henv : RunEnv c σ tb me.dmem)
    (hd : ∀ x ∈ ds, x ∈ lv) (D : TRun c σ X me ds σ' m) {Y : BitVec 64 → Prop}
    (hk : Kept m.dmem m1.dmem) (hs : SameOutside m.dmem m1.dmem Y)
    (hY : ∀ p, Y p → InRange (c.R - 8#64) 8 p ∨ X p) (hrsp : rspOf m1 = c.R - 8#64)
    (hdf : m1.df = m.df) : AtCall c σ X me lv ds tb σ' m1 :=
  have ⟨h1, h2, _⟩ := D.write hL hso hd hk hs hY
  ⟨hrsp, hdf.trans D.df, h1, h2, sofar_of hL hso henv hd D.xw h1 D.live h2⟩

/-- **`free` of a block of the function's** not given back yet. -/
theorem t_free (hfree : FreeSpec c.rt (c.S + WalkMem.walkFrame)) (hso : Sofar c σ lv tb me.dmem)
    (D : TRun c σ X me ds σ' m) {st1 : MachineState} (A : AtCall c σ X me lv ds tb σ' st1.data)
    (hpc : st1.pc = Kraken.label! "free") (hrdi : reg st1.data .rdi = b.1) (hb : b ∈ lv)
    (hn : b ∉ ds) {Q : MachineState → Prop}
    (cont : ∀ st2 σ2, st2.pc = retOf st1.data → TRun c σ X me (ds ++ [b]) σ2 st2.data →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) →
      (∀ p, Safe c σ' st1.data.dmem p → ¬ InRange b.1 b.2 p →
        st2.data.dmem.get? p = st1.data.dmem.get? p) → Eventually (step1 Host.exe) Q st2) :
    Eventually (step1 Host.exe) Q st1 := by
  have hl : b ∈ σ'.live := (D.mem_live b).mpr ⟨hso.live_of_lv hb, hn⟩
  refine free_call (n := b.2) hfree hpc (A.sofar.rtPre_callee A.rsp) A.df (by rw [hrdi]; exact hl)
    fun st2 σ2 hpc2 hrsp2 hsv hdf2 hF hlv hh ↦ ?_
  rw [hrdi] at hF hlv
  have hpost : RtPost c.rt (c.S + WalkMem.walkFrame) σ' σ2 (InRange b.1 b.2) st1.data st2.data :=
    ProverX64V3Clmul.KeccakGkr.RtPost.of_frame hsv.1 hF fun _ h ↦ h
  have hin : ∀ p, InRange b.1 b.2 p → InRegions [b] p := fun p hp ↦ ⟨b, List.mem_singleton_self _, hp⟩
  refine cont st2 σ2 hpc2 (D.ret (ds2 := [b]) A.frame A.hole A.rsp hpost (fun p hp ↦ .inr (hin p hp))
    (fun p hp ↦ (hpost.2.2.2.2.1 p hp).imp_right fun h ↦ h.imp_right (hin p)) (fun x ↦ ?_) hrsp2 hdf2
    hh) hsv.1 fun p hp hnp ↦ call_safe A.rsp hpost hp hnp
  rw [hlv, (nodup_live A.sofar.apart).mem_erase_iff]
  simp only [List.mem_singleton, List.not_mem_nil, or_false]
  exact and_comm

/-- **`memcpy` of a g-power table's 648 bytes** from `src` to `dst`, bytes the run writes. -/
theorem t_copy (hcpy : MemcpySpec (c.S + WalkMem.walkFrame)) (hL : Layout c)
    (hso : Sofar c σ lv tb me.dmem) (D : TRun c σ X me ds σ' m)
    {st1 : MachineState} (A : AtCall c σ X me lv ds tb σ' st1.data)
    (hpc : st1.pc = Kraken.label! "memcpy") {dst src : BitVec 64} (hrdi : reg st1.data .rdi = dst)
    (hrsi : reg st1.data .rsi = src) (hrdx : reg st1.data .rdx = 648#64)
    (hsm : Mapped st1.data.dmem src 648) (hnd : NoWrap dst 648) (hns : NoWrap src 648)
    (hap : Apart dst 648 src 648) (hds : Apart dst 648 (c.R - 8#64) 8)
    (hX : ∀ p, InRange dst 648 p → X p)
    (hsc : ∀ p, InRange dst 648 p → ¬ scratch st1.data (c.S + WalkMem.walkFrame) p)
    {hg : GPowHdr} {t : GPow} (hgp : GPowAt st1.data.dmem src hg t)
    (hgl : ∀ b ∈ hg.blocks t, b ∈ σ'.live) {Q : MachineState → Prop}
    (cont : ∀ st2, st2.pc = retOf st1.data → TRun c σ X me ds σ' st2.data →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) →
      GPowAt st2.data.dmem dst hg t → Eventually (step1 Host.exe) Q st2) :
    Eventually (step1 Host.exe) Q st1 := by
  have hrdx' : (reg st1.data .rdx).toNat = 648 := by rw [hrdx]; rfl
  have hrt := A.sofar.rtPre_callee A.rsp
  have hw : ∀ p, InRange dst 648 p → ¬ σ'.own p ∧ OffGot p ∧ (st1.data.dmem.get? p).isSome :=
    fun p hp ↦
      have h := A.sofar.wOk p ((D.xw p (hX p hp)).wable hso (left lv ds))
      ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩
  have hmp : MemcpyPre st1.data := by
    show StackOk st1.data 0 ∧ Mapped st1.data.dmem (reg st1.data .rdi) (reg st1.data .rdx).toNat ∧
      Mapped st1.data.dmem (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat ∧
      NoWrap (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (reg st1.data .rsi)
        (reg st1.data .rdx).toNat ∧
      Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
    rw [hrdi, hrsi, hrdx', A.rsp]
    exact ⟨ProverX64V3Clmul.Runtime.StackOk.mono hrt.1 (Nat.zero_le _),
      fun i hi ↦ (hw _ (inRange_off0 hi)).2.2, hsm, hnd, hns, hap, hds⟩
  refine Eventually.bind (Spec.apply hcpy hpc ⟨hmp, hrt.1, A.df⟩) fun st2 ⟨hpc2, hrsp2, hup, hdf2⟩ ↦ ?_
  have h := memcpy_ret hrt hup (by rw [hrsi, hrdx']; exact hsm)
    (by rw [hrdi, hrdx']; exact fun p hp ↦ (hw p hp).1)
    (by rw [hrdi, hrdx']; exact fun l hl i hi h ↦ (hw _ h).2.1 l hl i hi rfl)
    (by rw [hrdi, hrdx']; exact fun i hi ↦ hsc _ (inRange_off0 hi))
  rw [hrdi, hrsi, hrdx'] at h
  obtain ⟨hpost, hcp, hsoC⟩ := h
  have hh : HoleKept st1.data st2.data := HoleKept.of_sameOutside hsoC fun p hp ↦
    hp.elim (fun hp ↦ (hw p hp).2.2) fun hp ↦
      A.sofar.stack_mapped (scratchRet_of_scratch (scratch_callee A.rsp hp))
  have hno : ∀ p, InRange dst 648 p → ¬ σ'.own p := fun p hp ↦ (hw p hp).1
  have hR := D.ret (ds2 := []) A.frame A.hole A.rsp hpost (fun p hp ↦ .inl (hX p hp))
    (fun p hp ↦ (hpost.2.2.2.2.1 p hp).imp_right fun h ↦ h.imp_right fun h ↦ absurd hp (hno p h))
    (fun x ↦ by simp) hrsp2 hdf2 hh
  rw [List.append_nil] at hR
  exact cont st2 hpc2 hR hpost.1.1 (gpow_copy hgp hsm hgl A.sofar A.rsp hpost
    (fun b hb p hp hin ↦ live_not_tailW hL hso ((D.mem_live b).mp (hgl b hb)).1 hp
      (D.xw p (hX p hin))) hcp)

/-- The hints' constants are static bytes. -/
theorem const_static (hpre : EntryPre c) {p : BitVec 64} (hp : ConstByte p) :
    Static c p := by
  refine image_static0 hpre ?_
  have hco : ∀ r ∈ constRegs, InRange r.1 r.2 p → InRegions segRunImageRegions p := fun r hr hin ↦
    ⟨r, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hr))), hin⟩
  rcases hp with ⟨l, hl, hp⟩ | hp
  · exact hco _ (List.mem_append_left _ (List.mem_map_of_mem hl)) hp
  · exact hco _ (List.mem_append_right _ List.mem_cons_self) hp

/-- **The hints' constants at a call leaf of the tail.** -/
theorem AtCall.consts (hpre : EntryPre c)
    (A : AtCall c σ X me lv ds tb σ' m1) (off : StatOff c tb m1.dmem) :
    HintsConsts σ' m1 (c.S + WalkMem.walkFrame) := by
  obtain ⟨hsb, hR8, -, h1, -⟩ := A.sofar.toNats
  have hn := segRunFrame_eq
  have hst : ∀ {p}, ConstByte p → m1.dmem.get? p = c.m0.dmem.get? p ∧ ¬ σ'.own p := fun {p} hp ↦
    have hs := const_static hpre hp
    ⟨(off.image _ (.inl (by
      have hco : ∀ r ∈ constRegs, InRange r.1 r.2 p → InRegions segRunImageRegions p :=
        fun r hr hin ↦ ⟨r, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ hr))), hin⟩
      rcases hp with ⟨l, hl, hp⟩ | hp
      · exact hco _ (List.mem_append_left _ (List.mem_map_of_mem hl)) hp
      · exact hco _ (List.mem_append_right _ List.mem_cons_self) hp))).2,
      (Sofar.static A.sofar hs).1.1⟩
  have hc : HintsConsts c.σ0 (c.virt m1.dmem) (c.S + segRunFrame) :=
    hintsConsts_agree (d := c.m0.dmem) hpre.consts.1 A.sofar.kept fun p hp ↦ (hst hp).1
  have hc' : HintsConsts σ' (c.virt m1.dmem) (c.S + segRunFrame) :=
    ⟨fun l hl ↦ ⟨(hc.1 l hl).1, (hc.1 l hl).2.1, (hc.1 l hl).2.2.1, (hc.1 l hl).2.2.2.1,
        fun i hi ↦ (hst (.inl ⟨l, hl, inRange_off0 hi⟩)).2⟩,
      hc.2.1, hc.2.2.1, hc.2.2.2.1, fun i hi ↦ (hst (.inr (inRange_off0 hi))).2⟩
  refine ProverX64V3Clmul.Hints.HintsConsts.of_agree hc' (fun _ h ↦ h) (fun _ _ ↦ rfl) h1 ?_ ?_ ?_
  · rw [A.rsp, hR8]
    exact Prep.callee_le hn h1
  · rw [A.rsp, hR8]
    exact Prep.callee_base hn h1
  · rw [A.rsp, hR8]
    exact Nat.sub_le _ _

/-- **`GPow`'s drop of the `Mem`'s placeholder table**, its blocks given back. -/
theorem t_drop {S1 : Nat} (hdrop : GPowDropSpec c.rt S1)
    (hS1 : S1 + ProverX64V3Clmul.Hints.dropFrame = c.S + WalkMem.walkFrame)
    (hpre : EntryPre c) (hL : Layout c) (hso : Sofar c σ lv tb me.dmem) (D : TRun c σ X me ds σ' m)
    {st1 : MachineState} (A : AtCall c σ X me lv ds tb σ' st1.data) (off : StatOff c tb st1.data.dmem)
    (hpc : st1.pc = Kraken.label! gpowDropLabel) (hrdi : reg st1.data .rdi = c.ma + 48#64)
    {hg : GPowHdr} {t : GPow} (hgp : GPowAt st1.data.dmem (c.ma + 48#64) hg t) (hi : t.Inv)
    (hbl : ∀ x ∈ hg.blocks t, x ∈ lv ∧ x ∉ ds)
    (hpw : (hg.blocks t).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2)
    (hoff : ConstsOff ((c.ma + 48#64, gpowBytes) :: hg.blocks t)) {Q : MachineState → Prop}
    (cont : ∀ st2 σ2, st2.pc = retOf st1.data → TRun c σ X me (ds ++ hg.blocks t) σ2 st2.data →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) →
      RtPost c.rt (c.S + WalkMem.walkFrame) σ' σ2 (InRegions (hg.blocks t)) st1.data st2.data →
      Eventually (step1 Host.exe) Q st2) :
    Eventually (step1 Host.exe) Q st1 := by
  have hlv : ∀ x ∈ hg.blocks t, x ∈ σ'.live := fun x hx ↦
    (D.mem_live x).mpr ⟨hso.live_of_lv (hbl x hx).1, (hbl x hx).2⟩
  have hla := A.sofar.apart
  have hobj : ∀ {p}, InRange (c.ma + 48#64) 648 p → InTab c p := fun h ↦ h
  have hstkN : NoWrap (rspOf st1.data - BitVec.ofNat 64 (c.S + WalkMem.walkFrame))
      (c.S + WalkMem.walkFrame + 8) := by
    rw [A.rsp, c.callStk_base]
    have h := A.sofar.stack_noWrap
    unfold NoWrap at h ⊢
    exact Nat.le_trans (Prep.callee_end segRunFrame_eq) h
  have hstk : ∀ p, InRange (rspOf st1.data - BitVec.ofNat 64 (c.S + WalkMem.walkFrame))
      (c.S + WalkMem.walkFrame + 8) p → scratchRet c.m0 (c.S + segRunFrame) p := fun p hp ↦
    scratchRet_of_scratch (c.call_scratch (c.callStk_of_scratchRet A.rsp hp))
  have hpreD : ProverX64V3Clmul.Hints.GPowPre c.rt (S1 + ProverX64V3Clmul.Hints.dropFrame) σ' hg t
      st1.data := by
    unfold ProverX64V3Clmul.Hints.GPowPre
    rw [hS1, hrdi]
    refine ⟨A.sofar.rtPre_callee A.rsp, A.df, ?_, A.consts hpre off, hgp, hi,
      ⟨fun x hx ↦ ⟨hlv x hx, (hla.2.2 x (hlv x hx)).1, (hla.2.2 x (hlv x hx)).2.1⟩,
        fun i hi ↦ (tab_safe hL A.sofar (hobj (inRange_off0 hi))).1.2, ⟨?_, ?_⟩, ?_, ?_⟩, hoff⟩
    · rw [A.rsp, c.R_sub8]
      exact toNat_sub2448_mod16 hL.align
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hstkN
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Prep.tab_noWrap hL
      · exact (hla.2.2 r (hlv r hr)).2.1
    · refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, hpw⟩⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact apart_of_inRange (Nat.succ_pos _) (Nat.succ_pos _) fun p h1 h2 ↦
            (tab_safe hL A.sofar (hobj h2)).2 (hstk p h1)
        · exact apart_of_inRange (Nat.succ_pos _) (hla.2.2 r (hlv r hr)).2.2.2.2.1 fun p h1 h2 ↦
            (A.sofar.live_safe (hlv r hr) h2).2 (hstk p h1)
      · exact apart_of_inRange (Nat.succ_pos _) (hla.2.2 r (hlv r hr)).2.2.2.2.1 fun p h1 h2 ↦
          Prep.live_not_tab hL A.sofar (hlv r hr) h2 (hobj h1)
    · rintro p ⟨r, hr, hp⟩
      rw [List.mem_singleton] at hr
      subst hr
      exact (tab_safe hL A.sofar (hobj hp)).1.1
    · exact fun l hl i hi hin ↦ (A.sofar.wOk _ (.inr ⟨_, List.mem_append_left _ (ma_obj c),
        tab_obj (hobj hin)⟩)).2.2.2.1 l hl i hi rfl
  refine Eventually.bind (Spec.apply (hdrop σ' hg t) hpc hpreD) fun st2 ⟨hpc2, hrsp2, hQ⟩ ↦ ?_
  have hQ' : st2.data.df = false ∧ ∃ σ2, RtPost c.rt (S1 + ProverX64V3Clmul.Hints.dropFrame) σ' σ2
      (InRegions (hg.blocks t)) st1.data st2.data ∧ LiveSwap σ' σ2 (hg.blocks t) [] ∧
        HoleKept st1.data st2.data := hQ
  rw [hS1] at hQ'
  obtain ⟨hdf2, σ2, hpost, hls, hh⟩ := hQ'
  exact cont st2 σ2 hpc2 (D.ret (ds2 := hg.blocks t) A.frame A.hole A.rsp hpost (fun p hp ↦ .inr hp)
    hpost.2.2.2.2.1 hls hrsp2 hdf2 hh) hpost.1.1 hpost

end

end ProverX64V3Clmul.Execute.SegRun.Top.Leave
