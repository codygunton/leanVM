module

public import ProverX64V3Clmul.Execute.SegWalk.GLog.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Find.Contract
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Call

/-!
# `walk::<Segment>`'s inlined `g_log_below` (x86-64): the copy's calls

A copy calls `GPow::find` and the cache's `insert`. Between its entry `z.m0` and a cut, the machine
`m` is on its segment as `s` (`GSt`): a step from the entry whose own writes are the callees'
stack below `R` (`scratch z.m0 (z.S + 8)`, which holds the calls' return slot).

- `GSt.start`, `GSt.congr`: the entry, and a machine of the same memory;
- `GSt.on`, `GSt.frameOk`: the machine on its segment, its frame apart;
- `GSt.callPre`: at a call (the walk wrote the return slot only), the callee's `SegCallPre`;
- `GSt.call`: a callee's `SegCallPost` is a step;
- `find_call`, `insert_call`: `GPow::find` and the cache's insert from a call leaf, by
  `find_seg` and `cacheInsert_seg`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (window_iff out_window frame_of)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' Frame)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The machine `m` on its segment as `s`**, in the runtime `σ`, the tables `h` and `TABLE`
`tb`: a step from the copy's entry writing the callees' stack, the segment's own ranges kept. -/
structure GSt [Kraken.Labels] (z : HCtx) (σ : RtState) (h : SegHdrs) (s : SegMem GPow)
    (tb : Option GPowHdr) (m : MachineData) : Prop where
  own : s.seg.own = z.s.seg.own
  step : SegStep z.rt (z.S + 8) z.σ z.sa z.h z.s z.pg z.pgt z.ga z.n z.gh z.tb
    (scratch z.m0 (z.S + 8)) σ h s tb z.m0 m

end

public section

variable [Host] {z : HCtx} {σ : RtState} {h : SegHdrs} {s : SegMem GPow}
  {tb : Option GPowHdr} {m m1 : MachineData}

/-- The copy's entry is the step's start. -/
theorem GSt.start (H : HFrame z) : GSt z z.σ z.h z.s z.tb z.m0 :=
  ⟨rfl, SegStep.of_writes (X := fun _ ↦ False) H.on.rt.2.1 H.on.rt.2.2.1 H.on.rt.2.2.2.2.1
    H.on.held.live (fun _ h ↦ h) (fun _ _ ↦ rfl) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
    (fun _ _ _ _ h ↦ h.elim) H.on.held rfl⟩

/-- A machine of the same memory. -/
theorem GSt.congr (hS : GSt z σ h s tb m) (hd : m1.dmem = m.dmem) : GSt z σ h s tb m1 where
  own := hS.own
  step :=
    { frame := Frame.congr hS.step.frame hd
      held := hd ▸ hS.step.held
      g := hS.step.g
      table := hS.step.table
      live := hS.step.live
      handed := fun b hb ↦ (hS.step.handed b hb).imp id fun h ↦ ⟨hd ▸ h.1, h.2⟩
      tableHanded := fun b hb ↦ ⟨hd ▸ (hS.step.tableHanded b hb).1, (hS.step.tableHanded b hb).2⟩
      empty := hS.step.empty }

/-- **The callees' stack is no read-only data.** -/
theorem scratch_not_ro (H : HFrame z) {p : BitVec 64} (hp : scratch z.m0 (z.S + 8) p) :
    ¬ RoByte p := fun hro ↦ by
  obtain ⟨x, hx, -, hca, -⟩ := H.on.ro hro
  exact not_inRange_of_apart' hca.1 (stack_noWrap H.on.rt.1) hca.2.1 hx
    (Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _))

/-- **At a cut, RSP `R`, the machine is on its segment.** -/
theorem GSt.on (H : HFrame z) (hS : GSt z σ h s tb m) (hr : rspOf m = z.R) (hdf : m.df = false) :
    SegOn z.rt (z.S + 8) σ z.sa h s z.pg z.pgt z.ga z.n z.gh tb m :=
  H.on.of_step hS.step (by rw [hr, H.rsp]) hdf fun _ h ↦ scratch_not_ro H h

/-- **At a cut the frame is apart from the machine.** -/
theorem GSt.frameOk (H : HFrame z) (hS : GSt z σ h s tb m) :
    FrameOk σ m.dmem z.R z.sa h s z.pg z.pgt z.ga z.n z.gh tb ∧
      ∀ l ∈ lookupLabels, OffTable tb [(addrOf l, 16)] :=
  FrameOk.of_step H.on H.frame H.lookupsOff hS.step

omit [Host] in
/-- The return slot `[R - 8, R)` is a byte of the frame. -/
theorem retSlot_frame {p : BitVec 64} (hp : InRange (z.R - 8#64) 8 p) :
    InRange (frameReg z.R).1 (frameReg z.R).2 p :=
  Nat.lt_of_lt_of_le hp (by simp [frameReg, frameRegBytes])

/-- The return slot `[R - 8, R)` is a byte of the callees' stack. -/
theorem retSlot_scratch (H : HFrame z) {p : BitVec 64} (hp : InRange (z.R - 8#64) 8 p) :
    scratch z.m0 (z.S + 8) p := by
  have hT1 := H.on.rt.1.1
  have hT2 := H.on.rt.1.2.1
  rw [H.rsp] at hT1 hT2
  obtain ⟨-, -, w3⟩ := window_iff (p := p) hT1 hT2
  have hnw : NoWrap (z.R - 8#64) 8 := by
    unfold NoWrap
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)]
    omega
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw,
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at hp
  unfold scratch
  rw [H.rsp, show z.R - BitVec.ofNat 64 (z.S + 8) = z.R - 8#64 - BitVec.ofNat 64 z.S by
    rw [BitVec.ofNat_add]; bv_omega]
  exact w3.mpr (by omega)

/-- **A callee's stack at `R - 8` is the copy's callees' stack.** -/
theorem scratch_ret (H : HFrame z) (hr : rspOf m1 = z.R - 8#64) {p : BitVec 64}
    (hp : scratch m1 z.S p) : scratch z.m0 (z.S + 8) p := by
  have hT1 := H.on.rt.1.1
  have hT2 := H.on.rt.1.2.1
  rw [H.rsp] at hT1 hT2
  unfold scratch at hp
  rw [hr] at hp
  obtain ⟨-, w2, w3⟩ := window_iff (p := p) hT1 hT2
  rw [w2] at hp
  unfold scratch
  rw [H.rsp, show z.R - BitVec.ofNat 64 (z.S + 8) = z.R - 8#64 - BitVec.ofNat 64 z.S by
    rw [BitVec.ofNat_add]; bv_omega]
  exact w3.mpr (by omega)

/-- **At a call** (RSP `R - 8` at `m1`, from a cut's machine `m`, RSP `R`, the walk writing the
return slot only): the callee's `SegCallPre` with `S` bytes of stack, and `m1` on its segment. -/
theorem GSt.callPre (H : HFrame z) (hS : GSt z σ h s tb m) (hr : rspOf m = z.R)
    (hdf : m.df = false) (hr1 : rspOf m1 = z.R - 8#64) (hdf1 : m1.df = false)
    (hk : Kept m.dmem m1.dmem) (hw : SameOutside m.dmem m1.dmem (InRange (z.R - 8#64) 8)) :
    SegCallPre z.rt z.S σ z.sa h s z.pg z.pgt z.ga z.n z.gh tb m1 ∧ GSt z σ h s tb m1 := by
  have O := hS.on H hr hdf
  have F := (hS.frameOk H).1
  have hwF : SameOutside m.dmem m1.dmem (InRange (frameReg z.R).1 (frameReg z.R).2) :=
    hw.mono fun _ hp ↦ retSlot_frame hp
  have hP := SegOn.call O F hr H.align hr1 hdf1 hk hwF
  have hs2 : SegStep z.rt (z.S + 8) σ z.sa h s z.pg z.pgt z.ga z.n z.gh tb
      (scratch z.m0 (z.S + 8)) σ h s tb m m1 :=
    SegStep.of_writes (X := InRange (z.R - 8#64) 8) O.rt.2.1 O.rt.2.2.1 O.rt.2.2.2.2.1 O.held.live
      hk hw (fun p hp ↦ .inr (retSlot_scratch H hp))
      (fun p hp ho ↦ F.notOwned p ⟨_, List.mem_singleton_self _, retSlot_frame hp⟩ ho)
      (fun l hl i hi hp ↦ F.got l hl i hi (retSlot_frame hp)) hP.held rfl
  refine ⟨hP, hS.own, (SegStep.trans H.on.rt.2.2.1 H.on.held.live hS.step hs2 hS.own
    fun p h1 h2 ↦ absurd (by unfold scratchRet at h1 ⊢; rw [hr, ← H.rsp]; exact h1) h2).mono
    fun _ hp ↦ hp.elim id id⟩

/-- **A callee's return is a step**: from the call's machine `m1` (RSP `R - 8`) on its segment,
the callee's `SegCallPost` to `m2`, writing nothing of its own. -/
theorem GSt.call (H : HFrame z) (hS : GSt z σ h s tb m1) (hr1 : rspOf m1 = z.R - 8#64)
    {s' : SegMem GPow} {m2 : MachineData} {ret : SegHdrs → MachineData → Prop}
    (hown : s'.seg.own = s.seg.own)
    (hp : SegCallPost z.rt z.S σ z.sa h s z.pg z.pgt z.ga z.n z.gh tb s' (fun _ ↦ False) ret m1 m2) :
    ∃ σ' h' tb', Saved m1 m2 ∧ m2.df = false ∧ GSt z σ' h' s' tb' m2 ∧ ret h' m2 := by
  obtain ⟨σ', h', tb', hsv, hdf, hs2, hret⟩ := SegStep.of_post hp
  refine ⟨σ', h', tb', hsv, hdf, ⟨hown.trans hS.own, ?_⟩, hret⟩
  exact (SegStep.trans H.on.rt.2.2.1 H.on.held.live hS.step hs2 hS.own fun p h1 h2 ↦
    out_window H hr1 h1 h2).mono fun p hp ↦ hp.elim id fun h ↦ h.elim
      (fun h ↦ scratch_ret H hr1 h) False.elim

/-! ## The calls -/

variable {k : Nat}

/-- **`GPow::find` from a call leaf** (back at `k + i`): from the call's machine (RSP `R - 8`, RDI
the `GPow`, RDX the bound `b ≤ MAX_INDEX`), the walk from a cut's machine `m` writing the return
slot only: the return (RSP `R`, the callee-saved registers kept, `findBelow`'s result in
EAX:EDX, the machine on its segment, unchanged), or a stop. -/
theorem find_call {T : Nat} (hF : FindSpec z.rt T) (hT : T + findFrame = z.S) (H : HFrame z)
    {m : MachineData} (hS : GSt z σ h s tb m) (hr : rspOf m = z.R) (hdf : m.df = false)
    {st : MachineState} {i : Nat} (hpc : st.pc = Kraken.Labels.label! gpowFindLabel)
    (hret : retOf st.data = Host.addrOf (k + i)) (hr1 : rspOf st.data = z.R - 8#64)
    (hdf1 : st.data.df = false) (hk : Kept m.dmem st.data.dmem)
    (hw : SameOutside m.dmem st.data.dmem (InRange (z.R - 8#64) 8))
    (hdi : reg st.data .rdi = z.ga) {b : Nat} (hdx : reg st.data .rdx = BitVec.ofNat 64 b)
    (hb : b ≤ ProverAsm.Model.Hints.maxIndex) {R : MachineState → Prop}
    (cont : ∀ (st' : MachineState) σ' h' tb', st'.pc = Host.addrOf (k + i) →
      rspOf st'.data = z.R → Saved st.data st'.data → st'.data.df = false →
      GSt z σ' h' s tb' st'.data →
      OptU32 st'.data (s.mem.g.findBelow ⟨UInt64.ofBitVec (reg st.data .rsi)⟩ b) →
      Eventually (step1 Host.exe) R st')
    (stop : ∀ st', AtStop st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hP, hS1⟩ := hS.callPre H hr hdf hr1 hdf1 hk hw
  have hbn : (reg st.data .rdx).toNat = b := by
    rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (lt_of_le_of_lt hb (by unfold ProverAsm.Model.Hints.maxIndex; decide))]
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (find_seg hF σ z.sa h s z.pg z.pgt z.ga z.n z.gh tb d
    ⟨hT ▸ hP, hdi, hbn ▸ hb⟩) fun st' hst ↦ ?_
  rcases hst with ⟨hpc', hrsp', hpost⟩ | hst
  · obtain ⟨σ', h', tb', hsv, hdf', hS', hopt⟩ := hS1.call H hr1 rfl (hT ▸ hpost)
    refine cont st' σ' h' tb' (hpc'.trans hret) ?_ hsv hdf' hS' (hbn ▸ hopt)
    rw [hrsp', hr1, BitVec.sub_add_cancel]
  · exact stop st' hst

/-- **The cache's insert from a call leaf** (back at `k + i`): from the call's machine (RSP
`R - 8`, RDI the cache's header), the walk from a cut's machine `m` writing the return slot only:
the return (RSP `R`, the callee-saved registers kept, the machine on its segment with the key
`RSI`'s word mapped to EDX's), or a stop. -/
theorem insert_call (hI : CacheInsertSpec z.rt z.S) (H : HFrame z)
    {m : MachineData} (hS : GSt z σ h s tb m) (hr : rspOf m = z.R) (hdf : m.df = false)
    {st : MachineState} {i : Nat} (hpc : st.pc = Kraken.Labels.label! cacheInsertLabel)
    (hret : retOf st.data = Host.addrOf (k + i)) (hr1 : rspOf st.data = z.R - 8#64)
    (hdf1 : st.data.df = false) (hk : Kept m.dmem st.data.dmem)
    (hw : SameOutside m.dmem st.data.dmem (InRange (z.R - 8#64) 8))
    (hdi : reg st.data .rdi = z.sa + 192#64) {R : MachineState → Prop}
    (cont : ∀ (st' : MachineState) σ' h' tb', st'.pc = Host.addrOf (k + i) →
      rspOf st'.data = z.R → Saved st.data st'.data → st'.data.df = false →
      GSt z σ' h' (cacheNote s (cacheArgs st.data).1 (cacheArgs st.data).2) tb' st'.data →
      Eventually (step1 Host.exe) R st')
    (stop : ∀ st', AtStop st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hP, hS1⟩ := hS.callPre H hr hdf hr1 hdf1 hk hw
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (cacheInsert_seg hI σ z.sa h s z.pg z.pgt z.ga z.n z.gh tb d
    ⟨hP, hdi⟩) fun st' hst ↦ ?_
  rcases hst with ⟨hpc', hrsp', hpost⟩ | hst
  · obtain ⟨σ', h', tb', hsv, hdf', hS', -⟩ :=
      GSt.call H hS1 hr1 (s' := cacheNote s (cacheArgs d).1 (cacheArgs d).2) rfl hpost
    refine cont st' σ' h' tb' (hpc'.trans hret) ?_ hsv hdf' hS'
    rw [hrsp', hr1, BitVec.sub_add_cancel]
  · exact stop st' hst

end

end ProverX64V3Clmul.Execute.SegWalk.GLog
