module

public import ProverX64V3Clmul.Execute.SegWalk.GLog.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Find.Confined
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Confined
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Call
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Inv

/-!
# `walk::<Segment>`'s inlined `g_log_below` (x86-64): the copy's calls

A copy calls `GPow::find` and the cache's `insert`. Between its entry `z.m0` and a cut, the machine
`m` is on its segment as `s` (`GSt z l`): a step from the entry whose own writes are the callees'
stack below `R` (`scratch z.m0 (z.S + 8)`, which holds the calls' return slot) and the bytes of
the copy's result `l` (`Loc.Bytes`; none for a register, a frame slot past `R + 8` and below the
cache's word at `R + 496`, `LocOk`).

- `GSt.start`, `GSt.congr`: the entry, and a machine of the same memory;
- `GSt.on`, `GSt.frameOk`: the machine on its segment, its frame apart;
- `frame_kept`: a step from a cut keeps the frame's bytes it does not write;
- `GSt.write`: the copy's store of its result;
- `GSt.callPre`: at a call (the walk wrote the return slot and the result's bytes only), the
  callee's `SegCallPre`;
- `GSt.call`: a callee's `SegCallPost` is a step, the frame's bytes kept;
- `find_call`, `insert_call`: `GPow::find` and the cache's insert from a call leaf, by
  `FindE` and `cacheInsert_segE`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (window_iff out_window frame_of frame_sub)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' Frame)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The result's bytes in the frame**, past `R + 8` and below the cache's word at `R + 496`. -/
def LocOk (z : HCtx) (l : Loc) : Prop :=
  ∀ p, l.Bytes z p → InRange (z.R + 8#64) 488 p

/-- **The machine `m` on its segment as `s`**, in the runtime `σ`, the tables `h` and `TABLE`
`tb`: a step from the copy's entry writing the callees' stack and the result's bytes `l`, the
segment's own ranges kept. -/
structure GSt [Kraken.Labels] (z : HCtx) (l : Loc) (σ : RtState) (h : SegHdrs) (s : SegMem GPow)
    (tb : Option GPowHdr) (m : MachineData) : Prop where
  own : s.seg.own = z.s.seg.own
  step : SegStep z.rt (z.S + 8) z.σ z.sa z.h z.s z.pg z.pgt z.ga z.n z.gh z.tb
    (fun p ↦ scratch z.m0 (z.S + 8) p ∨ l.Bytes z p) σ h s tb z.m0 m
  /-- No byte is lost since the entry: true of a claim's run (`RunCfg.Full`). -/
  kept : Kept z.m0.dmem m.dmem

end

/-! ## The result's bytes -/

public section

variable [Host] {z : HCtx} {l : Loc}

omit [Host] in
/-- A register's bytes: none. -/
theorem LocOk.inReg (r : Reg64) : LocOk z (.inReg r) := fun _ h ↦ h.elim

/-- **The frame's bytes past `R + 8`**, as numbers, and in the frame. -/
theorem frame8 (H : HFrame z) :
    NoWrap (z.R + 8#64) 488 ∧ (z.R + 8#64).toNat = z.R.toNat - 8 + 16 ∧
      ∀ p, InRange (z.R + 8#64) 488 p → InRange (frameReg z.R).1 (frameReg z.R).2 p :=
  frame_sub H (j := 16) (n := 488) (by decide) (by decide) (by decide)

/-- A frame slot `n > 0` bytes at `o(%rsp)`, from `8` to below `496`. -/
theorem LocOk.inFrame (H : HFrame z) {o n : Nat} (ho : 8 ≤ o) (hn : o + n ≤ 496) (h0 : 0 < n) :
    LocOk z (.inFrame o n) := fun p hp ↦ by
  obtain ⟨hnw, e, -⟩ := frame_sub H (j := o + 8) (n := n) (by omega) (by show o + 8 + n ≤ 2808; omega) h0
  rw [Nat.add_sub_cancel] at hnw e
  obtain ⟨hnw8, e8, -⟩ := frame8 H
  have hp' : InRange (z.R + BitVec.ofNat 64 o) n p := hp
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, e] at hp'
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw8, e8]
  omega

/-- **A byte of the result**, a frame byte past `R + 8` and below `R + 496`. -/
theorem LocOk.bytes (H : HFrame z) (hl : LocOk z l) {p : BitVec 64} (hp : l.Bytes z p) :
    InRange (frameReg z.R).1 (frameReg z.R).2 p ∧ z.R.toNat + 8 ≤ p.toNat ∧
      p.toNat < z.R.toNat + 496 := by
  obtain ⟨hnw8, e8, hfr⟩ := frame8 H
  have h8 : 8 ≤ z.R.toNat := by
    have := H.on.rt.1.1
    rw [H.rsp] at this
    omega
  have hq := hl p hp
  refine ⟨hfr p hq, ?_⟩
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw8, e8] at hq
  omega

end

public section

variable [Host] {z : HCtx} {l : Loc} {σ : RtState} {h : SegHdrs} {s : SegMem GPow}
  {tb : Option GPowHdr} {m m1 : MachineData}

/-- The copy's entry is the step's start. -/
theorem GSt.start (H : HFrame z) : GSt z l z.σ z.h z.s z.tb z.m0 :=
  ⟨rfl, SegStep.of_writes (X := fun _ ↦ False) H.on.rt.2.1 H.on.rt.2.2.1 H.on.rt.2.2.2.2.1
    H.on.held.live (fun _ h ↦ h) (fun _ _ ↦ rfl) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
    (fun _ _ _ _ h ↦ h.elim) H.on.held rfl (fun _ h ↦ h.elim), fun _ h ↦ h⟩

/-- A machine of the same memory. -/
theorem GSt.congr (hS : GSt z l σ h s tb m) (hd : m1.dmem = m.dmem) : GSt z l σ h s tb m1 where
  own := hS.own
  step :=
    { frame := Frame.congr hS.step.frame hd
      held := hd ▸ hS.step.held
      g := hS.step.g
      table := hS.step.table
      live := hS.step.live
      handed := fun b hb ↦ (hS.step.handed b hb).imp id fun h ↦ ⟨hd ▸ h.1, h.2⟩
      tableHanded := fun b hb ↦ ⟨hd ▸ (hS.step.tableHanded b hb).1, (hS.step.tableHanded b hb).2⟩
      empty := hS.step.empty
      hole := fun p hp hn ↦ by rw [hd]; exact hS.step.hole p hp hn }
  kept := hd ▸ hS.kept

/-- **The callees' stack is no read-only data.** -/
theorem scratch_not_ro (H : HFrame z) {p : BitVec 64} (hp : scratch z.m0 (z.S + 8) p) :
    ¬ RoByte p := fun hro ↦ by
  obtain ⟨x, hx, -, hca, -⟩ := H.on.ro hro
  exact not_inRange_of_apart' hca.1 (stack_noWrap H.on.rt.1) hca.2.1 hx
    (Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _))

/-- **A frame byte is no read-only data.** -/
theorem frame_not_ro (H : HFrame z) {p : BitVec 64}
    (hp : InRange (frameReg z.R).1 (frameReg z.R).2 p) : ¬ RoByte p := by
  have hnwF : NoWrap (frameReg z.R).1 (frameReg z.R).2 := H.frame.noWrap
  have O := H.on
  rintro (h | h | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩)
  · exact const_not_frame O.consts H.frame h hp
  · exact not_inRange_of_apart' hnwF O.vtable.1.2 H.frame.vtable.symm hp h
  · exact not_inRange_of_apart' hnwF
      (O.pool_solid (List.mem_append_left _ (List.mem_append_left _ hx))).1
      (H.frame.pools x (List.mem_append_left _ hx)).symm hp hin
  · exact not_inRange_of_apart' hnwF
      (O.pool_solid (List.mem_append_left _ (List.mem_append_right _ hx))).1
      (H.frame.pools x (List.mem_append_right _ hx)).symm hp hin
  · exact not_inRange_of_apart' hnwF (O.pool_solid (List.mem_append_right _ hx)).1
      (H.frame.segConsts x hx).symm hp hin

/-- **At a cut, RSP `R`, the machine is on its segment.** -/
theorem GSt.on (H : HFrame z) (hl : LocOk z l) (hS : GSt z l σ h s tb m) (hr : rspOf m = z.R)
    (hdf : m.df = false) : SegOn z.rt (z.S + 8) σ z.sa h s z.pg z.pgt z.ga z.n z.gh tb m :=
  H.on.of_step hS.step (by rw [hr, H.rsp]) hdf fun _ h ↦
    h.elim (scratch_not_ro H) fun hb ↦ frame_not_ro H (hl.bytes H hb).1

/-- **At a cut the frame is apart from the machine.** -/
theorem GSt.frameOk (H : HFrame z) (hS : GSt z l σ h s tb m) :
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

/-- A frame byte, as a number: from `R - 8`. -/
theorem frame_ge (H : HFrame z) {p : BitVec 64} (hp : InRange (frameReg z.R).1 (frameReg z.R).2 p) :
    z.R.toNat - 8 ≤ p.toNat := by
  have hnwF : NoWrap (frameReg z.R).1 (frameReg z.R).2 := H.frame.noWrap
  have h8 : 8 ≤ z.R.toNat := by
    have := H.on.rt.1.1
    rw [H.rsp] at this
    omega
  have := ((ProverX64V3Clmul.Runtime.inRange_iff hnwF).mp hp).1
  rwa [show (frameReg z.R).1.toNat = z.R.toNat - 8 from
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) h8] at this

/-- **A step from a cut keeps the frame's bytes it does not write**: from `m1` (the machine `s1`
held in the tables `h1`, the frame apart), a step writing `W`. -/
theorem frame_kept {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow}
    {tb1 : Option GPowHdr} (Hh : SegHeld σ1 m1.dmem z.sa h1 s1 z.pg z.pgt z.ga z.n z.gh tb1)
    (F : FrameOk σ1 m1.dmem z.R z.sa h1 s1 z.pg z.pgt z.ga z.n z.gh tb1) {S : Nat}
    {W : BitVec 64 → Prop} {σ2 : RtState} {h2 : SegHdrs} {s2 : SegMem GPow}
    {tb2 : Option GPowHdr} {m2 : MachineData}
    (hs : SegStep z.rt S σ1 z.sa h1 s1 z.pg z.pgt z.ga z.n z.gh tb1 W σ2 h2 s2 tb2 m1 m2)
    {p : BitVec 64} (hp : InRange (frameReg z.R).1 (frameReg z.R).2 p) (hW : ¬ W p) :
    m2.dmem.get? p = m1.dmem.get? p := by
  have hnwF : NoWrap (frameReg z.R).1 (frameReg z.R).2 := F.noWrap
  have hnwP : ∀ i < z.n, NoWrap (z.pg i) (cellBytes * pageCells) := fun i hi ↦
    Hh.disj.1 _ (by
      simp only [segRegions, List.cons_append, List.mem_cons, List.mem_append]
      exact .inr (.inr (.inr (.inl (.inl (List.mem_map.2 ⟨_, List.mem_range.2 hi, rfl⟩))))))
  have hT := Hh.table
  have hoff := F.table (frameReg z.R) List.mem_cons_self
  refine SegStep.keeps_entry (c := { z with σ := σ1, h := h1, s := s1, tb := tb1, m0 := m1 }) hs
    (by have := F.mapped _ hp; rwa [base_off] at this)
    (F.notOwned p ⟨_, List.mem_singleton_self _, hp⟩) (fun hw ↦ ?_) (fun ht ↦ ?_) hW
  · obtain ⟨x, hx, hin⟩ := Arith.Reads.RC.segW_regions (ga := z.ga) (pgt := z.pgt) (gh := z.gh)
      (t := s1.mem.g) hw hnwP
    exact not_inRange_of_apart' hnwF (Hh.disj.1 x hx) (F.seg x hx) hp hin
  · rcases ht with ht | ⟨g, hg, b, hb, hin⟩
    · exact not_inRange_of_apart' hnwF hT.2.1 hoff.1 hp ht
    · rw [show tb1 = some g from hg] at hT
      exact not_inRange_of_apart' hnwF (hT.2.2.2.2.2.2.2.1 b hb).2.2 (hoff.2 g hg b hb) hp hin

/-- **The copy's own writes to its frame** (the result's bytes, RSP `R`): the machine stays on
its segment. -/
theorem GSt.write (H : HFrame z) (hl : LocOk z l) (hS : GSt z l σ h s tb m) (hr : rspOf m = z.R)
    (hdf : m.df = false) (hr1 : rspOf m1 = z.R) (hdf1 : m1.df = false)
    (hk : Kept m.dmem m1.dmem) (hw : SameOutside m.dmem m1.dmem (l.Bytes z)) :
    GSt z l σ h s tb m1 := by
  have O := hS.on H hl hr hdf
  have F := (hS.frameOk H).1
  have O1 := SegOn.of_frame O F (hr1.trans hr.symm) hdf1 hk
    (hw.mono fun _ hp ↦ (hl.bytes H hp).1)
  have hs2 : SegStep z.rt (z.S + 8) σ z.sa h s z.pg z.pgt z.ga z.n z.gh tb
      (fun p ↦ scratch z.m0 (z.S + 8) p ∨ l.Bytes z p) σ h s tb m m1 :=
    SegStep.of_writes (X := l.Bytes z) O.rt.2.1 O.rt.2.2.1 O.rt.2.2.2.2.1 O.held.live hk hw
      (fun _ hp ↦ .inr (.inr hp))
      (fun p hp ho ↦ F.notOwned p ⟨_, List.mem_singleton_self _, (hl.bytes H hp).1⟩ ho)
      (fun l' hl' i hi hp ↦ F.got l' hl' i hi (hl.bytes H hp).1) O1.held rfl
      fun p hp ↦ mapped_byte F.mapped (hl.bytes H hp).1
  exact ⟨hS.own, (SegStep.trans H.on.rt.2.2.1 H.on.held.live hS.step hs2 hS.own
    fun p h1 h2 ↦ absurd (by unfold scratchRet at h1 ⊢; rw [hr, ← H.rsp]; exact h1) h2).mono
    fun _ hp ↦ hp.elim id id, hS.kept.trans hk⟩

/-- **At a call** (RSP `R - 8` at `m1`, from a cut's machine `m`, RSP `R`, the walk writing the
return slot and the result's bytes only): the callee's `SegCallPre` with `S` bytes of stack, and
`m1` on its segment. -/
theorem GSt.callPre (H : HFrame z) (hl : LocOk z l) (hS : GSt z l σ h s tb m) (hr : rspOf m = z.R)
    (hdf : m.df = false) (hr1 : rspOf m1 = z.R - 8#64) (hdf1 : m1.df = false)
    (hk : Kept m.dmem m1.dmem)
    (hw : SameOutside m.dmem m1.dmem fun p ↦ InRange (z.R - 8#64) 8 p ∨ l.Bytes z p) :
    SegCallPre z.rt z.S σ z.sa h s z.pg z.pgt z.ga z.n z.gh tb m1 ∧ GSt z l σ h s tb m1 := by
  have O := hS.on H hl hr hdf
  have F := (hS.frameOk H).1
  have hX : ∀ {p}, (InRange (z.R - 8#64) 8 p ∨ l.Bytes z p) →
      InRange (frameReg z.R).1 (frameReg z.R).2 p :=
    fun hp ↦ hp.elim retSlot_frame fun hb ↦ (hl.bytes H hb).1
  have hP := SegOn.call O F hr H.align hr1 hdf1 hk (hw.mono fun _ hp ↦ hX hp)
  have hs2 : SegStep z.rt (z.S + 8) σ z.sa h s z.pg z.pgt z.ga z.n z.gh tb
      (fun p ↦ scratch z.m0 (z.S + 8) p ∨ l.Bytes z p) σ h s tb m m1 :=
    SegStep.of_writes O.rt.2.1 O.rt.2.2.1 O.rt.2.2.2.2.1 O.held.live hk hw
      (fun p hp ↦ .inr (hp.imp (retSlot_scratch H) id))
      (fun p hp ho ↦ F.notOwned p ⟨_, List.mem_singleton_self _, hX hp⟩ ho)
      (fun l' hl' i hi hp ↦ F.got l' hl' i hi (hX hp)) hP.held rfl
      fun p hp ↦ mapped_byte F.mapped (hX hp)
  refine ⟨hP, hS.own, (SegStep.trans H.on.rt.2.2.1 H.on.held.live hS.step hs2 hS.own
    fun p h1 h2 ↦ absurd (by unfold scratchRet at h1 ⊢; rw [hr, ← H.rsp]; exact h1) h2).mono
    fun _ hp ↦ hp.elim id id, hS.kept.trans hk⟩

/-- **A callee's return is a step**: from the call's machine `m1` (RSP `R - 8`) on its segment,
the callee's `SegCallPost` to `m2`, writing nothing of its own; the frame's bytes kept. -/
theorem GSt.call {E : RunCfg} (hF : E.Full) (hI : HIn E z) (H : HFrame z) (hS : GSt z l σ h s tb m1) (hr1 : rspOf m1 = z.R - 8#64)
    {s' : SegMem GPow} {m2 : MachineData} {ret : SegHdrs → MachineData → Prop}
    (hown : s'.seg.own = s.seg.own)
    (hp : SegCallPost z.rt z.S σ z.sa h s z.pg z.pgt z.ga z.n z.gh tb s' (fun _ ↦ False) ret m1 m2) :
    ∃ σ' h' tb', Saved m1 m2 ∧ m2.df = false ∧ GSt z l σ' h' s' tb' m2 ∧ ret h' m2 ∧
      ∀ p, InRange (frameReg z.R).1 (frameReg z.R).2 p → m2.dmem.get? p = m1.dmem.get? p := by
  obtain ⟨σ', h', tb', hsv, hdf, hs2, hret⟩ := SegStep.of_post hp
  have hk : Kept m1.dmem m2.dmem := by
    obtain ⟨-, -, σ', h', tb', hrt, -⟩ := hp
    exact hF.kept (hI.rt ▸ hS.step.frame.2.1) (hI.rt ▸ hrt.2.1) hrt.2.2.1 (G := InRegions h.blocks)
      (fun _ ⟨b, hb, hin⟩ ↦ ⟨b, (hS.step.held.live b hb).1, hin⟩) hrt.1.2
  refine ⟨σ', h', tb', ⟨hsv, hk⟩, hdf, ⟨hown.trans hS.own, ?_, hS.kept.trans hk⟩, hret, fun p hp ↦ ?_⟩
  · exact (SegStep.trans H.on.rt.2.2.1 H.on.held.live hS.step hs2 hS.own fun p h1 h2 ↦
      out_window H hr1 h1 h2).mono fun p hp ↦ hp.elim id fun h ↦ h.elim
        (fun h ↦ .inl (scratch_ret H hr1 h)) False.elim
  · refine frame_kept hS.step.held (hS.frameOk H).1 hs2 hp fun hw ↦ ?_
    rcases hw with hw | hw
    · -- The callee's stack lies below `R - 8`, the frame from it.
      have hT1 := H.on.rt.1.1
      have hT2 := H.on.rt.1.2.1
      rw [H.rsp] at hT1 hT2
      obtain ⟨-, w2, -⟩ := window_iff (p := p) hT1 hT2
      unfold scratch at hw
      rw [hr1, w2] at hw
      have := frame_ge H hp
      omega
    · exact hw

/-! ## The calls -/

variable {E : RunCfg} {k : Nat}

/-- **`GPow::find` from a call leaf** (back at `k + i`): from the call's machine (RSP `R - 8`, RDI
the `GPow`, RDX the bound `b ≤ MAX_INDEX`), the walk from a cut's machine `m` writing the return
slot only: the return (RSP `R`, the callee-saved registers kept, `findBelow`'s result in
EAX:EDX, the machine on its segment, unchanged), or a stop. -/
theorem find_call (hF : E.Full) (hI : HIn E z) (hFd : FindE E z.rt z.S) (H : HFrame z)
    (hl : LocOk z l) {m : MachineData} (hS : GSt z l σ h s tb m) (hrd : segReads s.seg = segReads z.s.seg) (hr : rspOf m = z.R)
    (hdf : m.df = false) {st : MachineState} {i : Nat}
    (hpc : st.pc = Kraken.Labels.label! gpowFindLabel)
    (hret : retOf st.data = Host.addrOf (k + i)) (hr1 : rspOf st.data = z.R - 8#64)
    (hdf1 : st.data.df = false) (hk : Kept m.dmem st.data.dmem)
    (hw : SameOutside m.dmem st.data.dmem (InRange (z.R - 8#64) 8))
    (hdi : reg st.data .rdi = z.ga) {b : Nat} (hdx : reg st.data .rdx = BitVec.ofNat 64 b)
    (hb : b ≤ ProverAsm.Model.Hints.maxIndex) {R : MachineState → Prop}
    (cont : ∀ (st' : MachineState) σ' h' tb', st'.pc = Host.addrOf (k + i) →
      rspOf st'.data = z.R → Saved st.data st'.data → st'.data.df = false →
      GSt z l σ' h' s tb' st'.data →
      OptU32 st'.data (s.mem.g.findBelow ⟨UInt64.ofBitVec (reg st.data .rsi)⟩ b) →
      Eventually E.tr R st')
    (stop : ∀ st', E.Stp st' → Eventually E.tr R st') :
    Eventually E.tr R st := by
  obtain ⟨hP, hS1⟩ := hS.callPre H hl hr hdf hr1 hdf1 hk (hw.mono fun _ hp ↦ .inl hp)
  have hbn : (reg st.data .rdx).toNat = b := by
    rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (lt_of_le_of_lt hb (by unfold ProverAsm.Model.Hints.maxIndex; decide))]
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bindR (hFd σ z.sa h s z.pg z.pgt z.ga z.n z.gh tb d
    ⟨⟨hP, hdi, hbn ▸ hb⟩, hI.segIn hr1 hS.own hrd hS.step.g hS.step.empty⟩) fun st' hst ↦ ?_
  rcases hst with ⟨hpc', hrsp', hpost⟩ | hst
  · obtain ⟨σ', h', tb', hsv, hdf', hS', hopt, -⟩ := hS1.call hF hI H hr1 rfl hpost
    refine cont st' σ' h' tb' (hpc'.trans hret) ?_ hsv hdf' hS' (hbn ▸ hopt)
    rw [hrsp', hr1, BitVec.sub_add_cancel]
  · exact stop st' hst

/-- **The cache's insert from a call leaf** (back at `k + i`): from the call's machine (RSP
`R - 8`, RDI the cache's header), the walk from a cut's machine `m` writing the return slot and
the result's bytes only: the return (RSP `R`, the callee-saved registers and the frame's bytes
kept, the machine on its segment with the key `RSI`'s word mapped to EDX's), or a stop. -/
theorem insert_call (hF : E.Full) (hI : HIn E z) (hC : CacheInsertE E z.rt z.S) (H : HFrame z) (hl : LocOk z l)
    {m : MachineData} (hS : GSt z l σ h s tb m) (hcs : CacheSound s) (hr : rspOf m = z.R) (hdf : m.df = false)
    {st : MachineState} {i : Nat} (hpc : st.pc = Kraken.Labels.label! cacheInsertLabel)
    (hret : retOf st.data = Host.addrOf (k + i)) (hr1 : rspOf st.data = z.R - 8#64)
    (hdf1 : st.data.df = false) (hk : Kept m.dmem st.data.dmem)
    (hw : SameOutside m.dmem st.data.dmem fun p ↦ InRange (z.R - 8#64) 8 p ∨ l.Bytes z p)
    (hdi : reg st.data .rdi = z.sa + 192#64) {R : MachineState → Prop}
    (cont : ∀ (st' : MachineState) σ' h' tb', st'.pc = Host.addrOf (k + i) →
      rspOf st'.data = z.R → Saved st.data st'.data → st'.data.df = false →
      GSt z l σ' h' (cacheNote s (cacheArgs st.data).1 (cacheArgs st.data).2) tb' st'.data →
      (∀ p, InRange (frameReg z.R).1 (frameReg z.R).2 p →
        st'.data.dmem.get? p = st.data.dmem.get? p) →
      Eventually E.tr R st')
    (stop : ∀ st', E.Stp st' → Eventually E.tr R st') :
    Eventually E.tr R st := by
  obtain ⟨hP, hS1⟩ := hS.callPre H hl hr hdf hr1 hdf1 hk hw
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  -- The run's bytes at the tables `h`.
  have hIh : HIn E { z with h := h } := { hI with empty := fun e he ↦ hI.empty e (hS.step.empty e he) }
  refine Eventually.bindR (cacheInsert_segE hC σ z.sa h s z.pg z.pgt z.ga z.n z.gh tb d
    ⟨⟨hP, hdi⟩, hIh.cacheIn (H.on.held.disj.1 _ List.mem_cons_self) hr1 hdi hP.toSegOn hS.step.g, hcs⟩) fun st' hst ↦ ?_
  rcases hst with ⟨hpc', hrsp', hpost⟩ | hst
  · obtain ⟨σ', h', tb', hsv, hdf', hS', -, hfr⟩ :=
      GSt.call hF hI H hS1 hr1 (s' := cacheNote s (cacheArgs d).1 (cacheArgs d).2) rfl hpost
    refine cont st' σ' h' tb' (hpc'.trans hret) ?_ hsv hdf' hS' hfr
    rw [hrsp', hr1, BitVec.sub_add_cancel]
  · exact stop st' hst

end

end ProverX64V3Clmul.Execute.SegWalk.GLog
