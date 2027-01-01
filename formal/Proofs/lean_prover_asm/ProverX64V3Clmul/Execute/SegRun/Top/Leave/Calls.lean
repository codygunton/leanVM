module

public import Elf.MemMono
public import Elf.X64.Sym.Access
public import Elf.X64.Sym.Basic
public import Elf.X64.Sym.Cfg.At
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Cut
public import Elf.X64.Sym.Cfg.Cut2
public import Elf.X64.Sym.Cfg.Frame
public import Elf.X64.Sym.Cfg.NoNew
public import Elf.X64.Sym.Cfg.RtKeep
public import Elf.X64.Sym.Run
public import ProverAsm.Model.Execute.EmitCount
public import ProverAsm.Model.Execute.Hints
public import ProverAsm.Model.Execute.SimE
public import ProverAsm.Model.HashTable.Rehash
public import ProverAsm.Model.Hints.Dlog
public import ProverAsm.Model.Segments.E2Facts
public import ProverAsm.Model.Segments.E2Links
public import ProverAsm.Model.Segments.E2b
public import ProverAsm.Model.Segments.E3
public import ProverAsm.Model.Segments.E3Facts
public import ProverAsm.Model.Segments.E3Links
public import ProverAsm.Model.Segments.FixupsOk
public import ProverAsm.Model.Segments.Frame
public import ProverAsm.Model.Segments.MemInv
public import ProverAsm.Model.Segments.Preserve
public import ProverAsm.Model.Segments.Reorder
public import ProverAsm.Model.Segments.SegEmitsTail
public import ProverAsm.Model.Segments.SegMachine
public import ProverAsm.Model.Segments.Serial
public import ProverAsm.Model.Segments.SerialInv
public import ProverAsm.Model.Segments.SerialKeep
public import ProverAsm.Model.Segments.Sim.Esc
public import ProverAsm.Model.Segments.Sim.Hist
public import ProverAsm.Model.Segments.Sim.Link
public import ProverAsm.Model.Segments.Sim.Store
public import ProverAsm.Model.Segments.Simulate
public import ProverAsm.Model.Trace.Rows
public import ProverAsm.Runtime.FixupsTable
public import ProverAsm.Runtime.Hole
public import ProverAsm.Runtime.LibcWitness.Heap
public import ProverAsm.Runtime.TraceAppendSite
public import ProverAsm.Runtime.X64.FinishGrow
public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Execute.ExecOnce.ImageTail
public import ProverX64V3Clmul.Execute.SegRun.Top.AgreeObjs
public import ProverX64V3Clmul.Execute.SegRun.Top.AgreeObjsTail
public import ProverX64V3Clmul.Execute.SegRun.Top.AllocCall
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Cut
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Entry
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.FreesW
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.PreOf
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Run
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopAWin
public import ProverX64V3Clmul.Execute.SegRun.Top.PassPre
public import ProverX64V3Clmul.Execute.SegRun.Top.PreKeep
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Frame
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Go
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Inv
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.StepsB
public import ProverX64V3Clmul.Execute.SegRun.Top.Safe
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Free
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Stack
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write
public import ProverX64V3Clmul.Execute.SegRun.Worker.PoolsAt
public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Shared
public import ProverX64V3Clmul.Execute.SegWalk.Loop.State
public import ProverX64V3Clmul.Execute.SegWalk.Op
public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.WalkMem.E5.Read
public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Execute.WalkMem.RowSwap
public import ProverX64V3Clmul.Execute.WalkMem.Rows
public import ProverX64V3Clmul.Execute.WalkMem.StepTrans
public import ProverX64V3Clmul.Hints.Contract
public import ProverX64V3Clmul.Pool.FinishCall.OutDrops
public import ProverX64V3Clmul.Hints.Extend.Keep
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Pool.FinishCall.CutTail
public import ProverX64V3Clmul.Pool.FinishCall.Frame
public import ProverX64V3Clmul.Runtime.Common
public import ProverX64V3Clmul.Runtime.Publish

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
open ProverX64V3Clmul.Hints (GPowHdr GPowAt GPowDropSpec HeapOk ConstsOff HintsConsts ConstByte ConstArea gpowBytes gpowDropLabel inRange_off0 inRange_sub)
open ProverX64V3Clmul.KeccakGkr (Frame free_call_off apart_of_pairwise not_inRange_of_apart')
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame segRunImageRegions)
open ProverX64V3Clmul.Execute.WalkMem (constRegs)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (InTab call_safe tab_safe tab_obj ma_obj memcpy_ret gpow_copy)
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
theorem t_free (hL : Layout c) (hfree : FreeSpec c.rt (c.S + WalkMem.walkFrame)) (hso : Sofar c σ lv tb me.dmem)
    (D : TRun c σ X me ds σ' m) {st1 : MachineState} (A : AtCall c σ X me lv ds tb σ' st1.data)
    (hpc : st1.pc = Kraken.label! "free") (hrdi : reg st1.data .rdi = b.1) (hb : b ∈ lv)
    (hn : b ∉ ds) {Q : MachineState → Prop}
    (cont : ∀ st2 σ2, st2.pc = retOf st1.data → TRun c σ X me (ds ++ [b]) σ2 st2.data →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) →
      (∀ p, Safe c σ' st1.data.dmem p → ¬ InRange b.1 b.2 p →
        st2.data.dmem.get? p = st1.data.dmem.get? p) → Eventually (step1 Host.exe) Q st2) :
    Eventually (step1 Host.exe) Q st1 := by
  have hl : b ∈ σ'.live := (D.mem_live b).mpr ⟨hso.live_of_lv hb, hn⟩
  refine free_call_off (n := b.2) hfree hpc (A.sofar.rtPre_callee A.rsp) (A.sofar.callRule hL A.rsp A.df) (by rw [hrdi]; exact hl)
    (fun i hi h ↦ (A.sofar.live_safe hl (inRange_off0 hi)).2 (by
      rw [hrdi] at h
      exact scratchRet_of_scratch (c.call_scratch (c.callStk_of_scratchRet A.rsp h))))
    fun st2 σ2 hpc2 hrsp2 hsv hdf2 hF hlv hh ↦ ?_
  rw [hrdi] at hF hlv
  have hpost : RtPostRel c.rt (c.S + WalkMem.walkFrame) σ' σ2 (InRange b.1 b.2) (InRange b.1 b.2) st1.data st2.data :=
    ProverX64V3Clmul.KeccakGkr.RtPostFree.of_frame hsv hF fun _ h ↦ h
  have hin : ∀ p, InRange b.1 b.2 p → InRegions [b] p := fun p hp ↦ ⟨b, List.mem_singleton_self _, hp⟩
  refine cont st2 σ2 hpc2 (D.ret (ds2 := [b]) A.frame A.hole A.rsp hpost hin (fun p hp ↦ .inr (hin p hp))
    (fun p hp ↦ (hpost.2.2.2.2.1 p hp).imp_right fun h ↦ h.imp_right (hin p)) (fun x ↦ ?_) hrsp2 hdf2
    hh) hsv fun p hp hnp ↦ call_safe A.rsp hpost hp hnp
  rw [hlv, (nodup_live A.sofar.apart).mem_erase_iff]
  simp only [List.mem_singleton, List.not_mem_nil, or_false]
  exact and_comm
/-- **`memcpy` of a g-power table's 648 bytes** from `src` to `dst`, bytes the run writes. -/
theorem t_copy (hcpy : MemcpySpec c.rt (c.S + WalkMem.walkFrame)) (hL : Layout c)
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
  refine Eventually.bind (Spec.apply hcpy hpc ⟨hmp, hrt.1, .of_rt (A.sofar.callRule hL A.rsp A.df) hrt fun q hq ↦ (hw q (by rwa [hrdi, hrdx'] at hq)).1⟩) fun st2 ⟨hpc2, hrsp2, hup, hdf2⟩ ↦ ?_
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
  have hR := D.ret (ds2 := []) A.frame A.hole A.rsp hpost (fun _ h ↦ h.elim) (fun p hp ↦ .inl (hX p hp))
    (fun p hp ↦ (hpost.2.2.2.2.1 p hp).imp_right fun h ↦ h.imp_right fun h ↦ absurd hp (hno p h))
    (fun x ↦ by simp) hrsp2 hdf2 hh
  rw [List.append_nil] at hR
  exact cont st2 hpc2 hR hpost.1.1 (gpow_copy hgp hsm hgl A.sofar A.rsp hpost
    (fun b hb p hp hin ↦ live_not_tailW hL hso ((D.mem_live b).mp (hgl b hb)).1 hp
      (D.xw p (hX p hin))) hcp)
omit [Host] in
/-- A `Vec` with a capacity frees its buffer. -/
theorem vecFree_of_hdr {d : DataMem} {a : BitVec 64} {v : VecHdr} {n : Nat} (h : VecHdrAt d a v n)
    (h0 : v.cap ≠ 0) : DropGlue.vecFree d a = [v.ptr] := by
  obtain ⟨h1, h2, -, -⟩ := h
  have e1 : ProverAsm.Model.End.fieldOf d a 0 = v.cap.toNat := by
    show wordOf d (a + BitVec.ofNat 64 (8 * 0)) 8 = _
    rw [show a + BitVec.ofNat 64 (8 * 0) = a from BitVec.add_zero a]
    exact h1.2
  have e2 : DropGlue.ptrOf d a 1 = v.ptr := by
    show BitVec.ofNat 64 (wordOf d (a + BitVec.ofNat 64 (8 * 1)) 8) = _
    rw [show wordOf d (a + BitVec.ofNat 64 (8 * 1)) 8 = v.ptr.toNat from h2.2, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  rw [DropGlue.vecFree, ite_eq_right (by rw [e1]; exact fun h ↦ h0 (BitVec.eq_of_toNat_eq h)), e2]
omit [Host] in
/-- **What `GPow`'s drop frees is its blocks**: no `Vec` of a sound table is without a buffer. -/
theorem gpowFree_blocks {d : DataMem} {a : BitVec 64} {hg : GPowHdr} {t : GPow} (h : GPowAt d a hg t)
    (hi : t.Inv) : DropGlue.GPow.gpowFree d a = (hg.blocks t).map (·.1) := by
  obtain ⟨h1, hc, -, ⟨i1, i2, -⟩, ⟨c1, c2, -⟩, -⟩ := h
  obtain ⟨e, -, hn⟩ := hi.index_wf.pow
  obtain ⟨e', -, hn'⟩ := hi.coarse_wf.pow
  have hz : ∀ {n : Nat}, 0 < n → n ≤ (BitVec.ofNat 64 n).toNat → BitVec.ofNat 64 n ≠ 0 :=
    fun h h' e ↦ by rw [e] at h'; exact absurd h' (Nat.not_le.mpr h)
  have p1 : 0 < t.index.slots.size := hn ▸ Nat.two_pow_pos e
  have p2 : 0 < t.coarse.slots.size := hn' ▸ Nat.two_pow_pos e'
  have a0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  have a1 : a + BitVec.ofNat 64 48 = a + BitVec.ofNat 64 24 + 24#64 := by rw [BitVec.add_assoc]; rfl
  have a2 : a + BitVec.ofNat 64 104 = a + BitVec.ofNat 64 80 + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [DropGlue.GPow.gpowFree, a0, a1, a2, vecFree_of_hdr h1 hc,
    vecFree_of_hdr (a := a + BitVec.ofNat 64 24) i1 (hz p1 i1.2.2.2),
    vecFree_of_hdr (a := a + BitVec.ofNat 64 24 + 24#64) i2 (hz p1 i2.2.2.2),
    vecFree_of_hdr (a := a + BitVec.ofNat 64 80) c1 (hz p2 c1.2.2.2),
    vecFree_of_hdr (a := a + BitVec.ofNat 64 80 + 24#64) c2 (hz p2 c2.2.2.2)]
  rfl
/-- **`GPow`'s drop of the `Mem`'s placeholder table**, its blocks given back. -/
theorem t_drop (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + WalkMem.walkFrame))
    (hL : Layout c) (hso : Sofar c σ lv tb me.dmem) (D : TRun c σ X me ds σ' m)
    {st1 : MachineState} (A : AtCall c σ X me lv ds tb σ' st1.data)
    (hpc : st1.pc = Kraken.label! gpowDropLabel) (hrdi : reg st1.data .rdi = c.ma + 48#64)
    {hg : GPowHdr} {t : GPow} (hgp : GPowAt st1.data.dmem (c.ma + 48#64) hg t) (hi : t.Inv)
    (hbl : ∀ x ∈ hg.blocks t, x ∈ lv ∧ x ∉ ds) (hnd : (hg.blocks t).Nodup) {Q : MachineState → Prop}
    (cont : ∀ st2 σ2, st2.pc = retOf st1.data → TRun c σ X me (ds ++ hg.blocks t) σ2 st2.data →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) →
      RtPostRel c.rt (c.S + WalkMem.walkFrame) σ' σ2 (InRegions (hg.blocks t)) (InRegions (hg.blocks t))
        st1.data st2.data → Eventually (step1 Host.exe) Q st2) :
    Eventually (step1 Host.exe) Q st1 := by
  have hlv : ∀ x ∈ hg.blocks t, x ∈ σ'.live := fun x hx ↦
    (D.mem_live x).mpr ⟨hso.live_of_lv (hbl x hx).1, (hbl x hx).2⟩
  have hla := A.sofar.apart
  have hobj : ∀ {p}, InRange (c.ma + 48#64) 120 p → InTab c p := fun h ↦
    Nat.lt_of_lt_of_le h (by decide : 120 ≤ 648)
  have hstk : ∀ p, scratchRet st1.data (c.S + WalkMem.walkFrame) p → scratchRet c.m0 (c.S + segRunFrame) p :=
    fun p hp ↦ scratchRet_of_scratch (c.call_scratch (c.callStk_of_scratchRet A.rsp hp))
  refine Eventually.bind (Spec.apply (hdrop σ' (hg.blocks t)) hpc ⟨trivial, A.sofar.rtPre_callee A.rsp, A.sofar.callRule hL A.rsp A.df,
    ?_, ?_, ?_, hnd, fun b hb ↦ ⟨hlv b hb, (hla.2.2 b (hlv b hb)).2.2.2.2.1⟩, fun b hb i hi ↦ ⟨?_, ?_⟩,
    fun r hr ↦ absurd hr List.not_mem_nil⟩) fun st2 ⟨hpc2, hrsp2, hQ⟩ ↦ ?_
  · intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    rw [hrdi]
    exact ⟨fun i hi ↦ (tab_safe hL A.sofar (hobj (inRange_off0 hi))).1.2,
      Nat.le_trans (Nat.add_le_add_left (by decide : 120 ≤ 648) _) (Prep.tab_noWrap hL), fun i hi ↦
      have h := tab_safe hL A.sofar (hobj (inRange_off0 hi))
      ⟨h.1.1, fun hp ↦ h.2 (hstk _ hp)⟩⟩
  · intro o ho
    rw [List.mem_singleton] at ho
    subst ho
    rw [hrdi]
    exact fun l hl i hi hin ↦ (A.sofar.wOk _ (.inr ⟨_, List.mem_append_left _ (ma_obj c),
      tab_obj (hobj hin)⟩)).2.2.2.1 l hl i hi rfl
  · rw [hrdi]
    exact (gpowFree_blocks hgp hi).symm
  · intro o ho hin
    rw [List.mem_singleton] at ho
    subst ho
    rw [hrdi] at hin
    exact Prep.live_not_tab hL A.sofar (hlv b hb) (inRange_off0 hi) (hobj hin)
  · exact fun hp ↦ (A.sofar.live_safe (hlv b hb) (inRange_off0 hi)).2 (hstk _ hp)
  obtain ⟨⟨σ2, hpost, hl, hdf2⟩, hh⟩ := hQ
  have hpost : RtPostRel c.rt (c.S + WalkMem.walkFrame) σ' σ2 (InRegions (hg.blocks t)) (InRegions (hg.blocks t))
      st1.data st2.data := hpost
  refine cont st2 σ2 hpc2 (D.ret (ds2 := hg.blocks t) A.frame A.hole A.rsp hpost (fun _ h ↦ h)
    (fun p hp ↦ .inr hp) hpost.2.2.2.2.1 (fun b ↦ ?_) hrsp2 hdf2 hh) hpost.1.1 hpost
  rw [hl, ProverX64V3Clmul.Pool.FinishCall.mem_eraseAll_iff (nodup_live hla)]
  exact ⟨.inl, fun h ↦ h.resolve_right List.not_mem_nil⟩
end
end ProverX64V3Clmul.Execute.SegRun.Top.Leave
