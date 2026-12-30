module

import Elf.X64.Sym.Cfg.RtPost
public import Elf.MemMono
public import Elf.X64.Sym.Access
public import Elf.X64.Sym.Basic
public import Elf.X64.Sym.Cfg.At
public import Elf.X64.Sym.Cfg.Cut
public import Elf.X64.Sym.Cfg.Cut2
public import Elf.X64.Sym.Cfg.Frame
public import Elf.X64.Sym.Cfg.NoNew
public import Elf.X64.Sym.Run
public import ProverAsm.Model.Execute.EmitCount
public import ProverAsm.Model.Execute.Hints
public import ProverAsm.Model.Execute.MemFacts
public import ProverAsm.Model.Execute.Ops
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
public import ProverAsm.Model.Segments.Model
public import ProverAsm.Model.Segments.OverFrom
public import ProverAsm.Model.Segments.Reorder
public import ProverAsm.Model.Segments.SegEmitsTail
public import ProverAsm.Model.Segments.SegMachine
public import ProverAsm.Model.Segments.Serial
public import ProverAsm.Model.Segments.SerialInv
public import ProverAsm.Model.Segments.SerialKeep
public import ProverAsm.Model.Segments.Sim.Esc
public import ProverAsm.Model.Segments.Sim.Hist
public import ProverAsm.Model.Segments.Sim.Link
public import ProverAsm.Model.Segments.Sim.Observe
public import ProverAsm.Model.Segments.Sim.Store
public import ProverAsm.Model.Trace.Rows
public import ProverAsm.Runtime.FixupsTable
public import ProverAsm.Runtime.Hole
public import ProverAsm.Runtime.LibcWitness.Heap
public import ProverAsm.Runtime.TraceAppendSite
public import ProverAsm.Runtime.X64.FinishGrow
public import ProverX64V3Clmul.Execute.Ends.Drop
public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Execute.SegRun.Top.Agree
public import ProverX64V3Clmul.Execute.SegRun.Top.AgreeObjs
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
public import ProverX64V3Clmul.Execute.SegRun.Top.Held
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Cut
public import ProverX64V3Clmul.Execute.SegRun.Top.LinesOff
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadB
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopA
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopAWin
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopB
public import ProverX64V3Clmul.Execute.SegRun.Top.PassPre
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Frame
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Go
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Own
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.StepsB
public import ProverX64V3Clmul.Execute.SegRun.Top.Safe
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Frees
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Stack
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Execute.SegRun.Worker.PoolsAt
public import ProverX64V3Clmul.Execute.SegWalk.Agree
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Shared
public import ProverX64V3Clmul.Execute.SegWalk.Loop.State
public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.WalkMem.E5.Read
public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Execute.WalkMem.Leaf
public import ProverX64V3Clmul.Execute.WalkMem.RowSwap
public import ProverX64V3Clmul.Execute.WalkMem.StepTrans
public import ProverX64V3Clmul.Hints.Extend.Ctx
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.KeccakGkr.Blocks
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Pool.FinishCall.CutTail
public import ProverX64V3Clmul.Pool.FinishCall.Frame
public import ProverX64V3Clmul.Pool.FinishCall.Frame
public import ProverX64V3Clmul.Runtime.Publish

/-!
# `segments::run`'s tail (x86-64): its run

The tail frees the function's blocks one by one, moves the g-power table back and writes a few words
of its own. `TRun` is the run from its start `me` to a machine `m`, the blocks `ds` given back: one
`Frame` whose writes are the callees' stack and the tail's own (`TailW`), its live blocks less `ds`,
the hole left alone.

- `TRun.keeps`, `TRun.slot`, `TRun.block_eq`, `TRun.table_eq`: what the run leaves as it was;
- `TRun.leaf`: across a walk's leaf whose writes are the tail's own or the return address's slot;
- `TRun.ret`: across a callee, its postcondition with the blocks it takes back.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.KeccakGkr (Frame Frame.trans Frame.mono Frame.get_eq apart_of_pairwise not_isNone_of_isSome not_inRange_of_apart')
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (InTab win_stack win_wable win_add win_toNat tab_safe tab_obj ma_obj)
open ProverAsm.Commit.X64 (InRange.exists)
@[expose] public section
/-- The frame's words the tail writes (offset from `R`, bytes): the next pass's state (`4736` to
`4752`). -/
def tailWords : List (Nat × Nat) :=
  [(36, 4), (72, 4), (88, 4), (160, 8), (168, 4), (176, 8), (192, 8), (248, 8)]
/-- **What the tail writes itself**: the table's copy at `R + 1024`, the `Mem`'s table, the result's
first 9 bytes, the frame's words `tailWords`. -/
def TailW [Kraken.Labels] (c : Ctx) (p : BitVec 64) : Prop :=
  InRange (c.R + 1024#64) 648 p ∨ InTab c p ∨ InRange c.res 9 p ∨
    ∃ w ∈ tailWords, InRange (c.R + BitVec.ofNat 64 w.1) w.2 p
/-- The frame's bytes `[o, o + n)` are none of the tail's own writes. -/
def SlotOk (o n : Nat) : Prop :=
  o + n ≤ 2448 ∧ (o + n ≤ 1024 ∨ 1672 ≤ o) ∧ ∀ w ∈ tailWords, o + n ≤ w.1 ∨ w.1 + w.2 ≤ o
instance (o n : Nat) : Decidable (SlotOk o n) := by unfold SlotOk; infer_instance
/-- **The tail's run from its start `me` to `m`**, its own writes `X` (within `TailW`), the blocks
`ds` given back. -/
structure TRun [Host] (c : Ctx) (σ : RtState) (X : BitVec 64 → Prop) (me : MachineData)
    (ds : List Region) (σ' : RtState) (m : MachineData) : Prop where
  rsp : rspOf m = c.R
  df : m.df = false
  xw : ∀ p, X p → TailW c p
  frame : Frame c.rt σ σ' (fun p ↦ c.callStk p ∨ X p) (InRegions ds) (c.virt me.dmem)
    (c.virt m.dmem)
  live : LiveSwap σ σ' ds []
  hole : HoleKept (c.virt me.dmem) (c.virt m.dmem)
end
public section
variable [Host] {c : Ctx} {σ σ' σ2 : RtState} {lv ds ds2 : List Region} {tb : Option GPowHdr}
  {me m m1 m2 : MachineData} {X X' : BitVec 64 → Prop}
/-- The tail's own writes are the call's. -/
theorem TailW.wable (hso : Sofar c σ lv tb me.dmem) {p : BitVec 64} (h : TailW c p)
    (l : List Region) : Wable c l p := by
  rcases h with h | h | h | ⟨w, hw, h⟩
  · exact win_wable hso (a := 1024) (n := 648) (by decide) h l
  · exact .inr ⟨_, List.mem_append_left _ (ma_obj c), tab_obj h⟩
  · exact .inr ⟨(c.res, walkResBytes), List.mem_append_left _ List.mem_cons_self,
      Nat.lt_of_lt_of_le h (by decide : 9 ≤ walkResBytes)⟩
  · have hle : w.1 + w.2 ≤ 2440 :=
      (by decide : ∀ w ∈ tailWords, w.1 + w.2 ≤ 2440) w hw
    exact win_wable hso hle h l
/-- **The frame's bytes the tail does not write** are none of its own writes. -/
theorem not_tailW (hL : Layout c) (hso : Sofar c σ lv tb me.dmem) {o n i : Nat} (hs : SlotOk o n)
    (hi : i < n) : ¬ TailW c (c.R + BitVec.ofNat 64 (o + i)) := by
  obtain ⟨h1, h2, h3⟩ := hs
  have hoi : o + i < 2448 := by omega
  have hstk : scratchRet c.m0 (c.S + segRunFrame) (c.R + BitVec.ofNat 64 (o + i)) :=
    hso.frame_stack (Prep.frame_in _ hoi)
  have key : ∀ a k : Nat, a + k ≤ 2448 → o + n ≤ a ∨ a + k ≤ o →
      ¬ InRange (c.R + BitVec.ofNat 64 a) k (c.R + BitVec.ofNat 64 (o + i)) := by
    intro a k hak hd hin
    obtain ⟨j, hj, e⟩ := InRange.exists hin
    rw [win_add] at e
    have e2 := congrArg BitVec.toNat e
    rw [win_toNat hL hoi, win_toNat hL (show a + j < 2448 by omega)] at e2
    omega
  rintro (h | h | h | ⟨w, hw, h⟩)
  · exact key 1024 648 (by decide) h2 h
  · exact (tab_safe hL hso h).2 hstk
  · exact (hso.obj_safe hL (r := (c.res, walkResBytes)) List.mem_cons_self
      (Nat.lt_of_lt_of_le h (by decide : 9 ≤ walkResBytes))).2 hstk
  · have hle : w.1 + w.2 ≤ 2448 := (by decide : ∀ w ∈ tailWords, w.1 + w.2 ≤ 2448) w hw
    exact key w.1 w.2 hle (h3 w hw) h
/-- **No run yet.** -/
theorem TRun.start (hso : Sofar c σ lv tb me.dmem) (hrsp : rspOf me = c.R) (hdf : me.df = false)
    (hX : ∀ p, X p → TailW c p) : TRun c σ X me [] σ me :=
  ⟨hrsp, hdf, hX, ProverX64V3Clmul.KeccakGkr.Frame.refl hso.rtPre, fun x ↦ by simp, HoleKept.refl _⟩
/-- The run with more writes allowed. -/
theorem TRun.widen (D : TRun c σ X me ds σ' m) (h : ∀ p, X p → X' p)
    (hX : ∀ p, X' p → TailW c p) : TRun c σ X' me ds σ' m :=
  ⟨D.rsp, D.df, hX, D.frame.mono (fun p hp ↦ hp.imp_right (h p)) fun _ h ↦ h, D.live, D.hole⟩
/-- The run at a machine of the same memory, RSP and direction flag. -/
theorem TRun.congr (D : TRun c σ X me ds σ' m) (hd : m1.dmem = m.dmem) (hr : rspOf m1 = rspOf m)
    (hdf : m1.df = m.df) : TRun c σ X me ds σ' m1 := by
  refine ⟨hr.trans D.rsp, hdf.trans D.df, D.xw, ?_, D.live, ?_⟩
  · rw [hd]; exact D.frame
  · rw [hd]; exact D.hole
/-- The live blocks after the run. -/
theorem TRun.mem_live (D : TRun c σ X me ds σ' m) (x : Region) : x ∈ σ'.live ↔ x ∈ σ.live ∧ x ∉ ds :=
  mem_of_swap D.live x
/-- **The stack holds no byte of a block given back.** -/
theorem stk_off (hso : Sofar c σ lv tb me.dmem) (hd : ∀ x ∈ ds, x ∈ lv) {p : BitVec 64}
    (hp : scratchRet c.m0 (c.S + segRunFrame) p) : ¬ InRegions ds p := fun ⟨b, hb, hin⟩ ↦
  have hl := hso.live_of_lv (hd b hb)
  not_inRange_of_apart' (hso.apart.2.2 b hl).2.1 hso.stack_noWrap (hso.stackLive b hl) hin hp
/-- **The runtime's precondition for the call's whole stack**, along the run. -/
theorem TRun.rtPre (hso : Sofar c σ lv tb me.dmem) (hd : ∀ x ∈ ds, x ∈ lv)
    (D : TRun c σ X me ds σ' m) : RtPre c.rt (c.S + segRunFrame) σ' (c.virt m.dmem) :=
  ProverX64V3Clmul.KeccakGkr.RtPre.of_frame hso.rtPre D.frame rfl (Nat.le_refl _)
    fun _ hp hs ↦ stk_off hso hd hs hp
/-- **A safe byte the run neither wrote nor gave back** keeps its value. -/
theorem TRun.keeps (D : TRun c σ X me ds σ' m) {p : BitVec 64} (hp : Safe c σ me.dmem p)
    (hX : ¬ X p) (hn : ¬ InRegions ds p) : m.dmem.get? p = me.dmem.get? p :=
  Frame.get_eq D.frame hp.1.1
    (fun h ↦ h.elim (fun h ↦ hp.2 (scratchRet_of_scratch (c.call_scratch h))) hX) hn hp.1.2
/-- **A frame's byte** the tail does not write keeps its value. -/
theorem TRun.frame_eq (hL : Layout c) (hso : Sofar c σ lv tb me.dmem) (hd : ∀ x ∈ ds, x ∈ lv)
    (D : TRun c σ X me ds σ' m) {o n i : Nat} (hs : SlotOk o n) (hi : i < n) :
    m.dmem.get? (c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      me.dmem.get? (c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have hoi : o + i < 2448 := by have := hs.1; omega
  have hst := hso.frame_stack (Prep.frame_in (c := c) _ hoi)
  rw [win_add]
  refine Frame.get_eq D.frame (hso.rtPre.2.2.2.1 _ hst) ?_ (stk_off hso hd hst)
    (hso.stack_mapped hst)
  rintro (h | h)
  · exact hso.not_callStk (ProverX64V3Clmul.Hints.inRange_off0 hoi) h
  · exact not_tailW hL hso hs hi (D.xw _ h)
/-- **A frame's word** the tail does not write keeps its value. -/
theorem TRun.slot (hL : Layout c) (hso : Sofar c σ lv tb me.dmem) (hd : ∀ x ∈ ds, x ∈ lv)
    (D : TRun c σ X me ds σ' m) {o n v : Nat} (hs : SlotOk o n)
    (hw : WordAt me.dmem (c.R + BitVec.ofNat 64 o) n v) :
    WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun _ hi ↦ D.frame_eq hL hso hd hs hi
/-- A `Vec`'s header in the frame keeps its words. -/
theorem TRun.vec (hL : Layout c) (hso : Sofar c σ lv tb me.dmem) (hd : ∀ x ∈ ds, x ∈ lv)
    (D : TRun c σ X me ds σ' m) {o n : Nat} {v : VecHdr} (hs : SlotOk o 24)
    (hw : VecHdrAt me.dmem (c.R + BitVec.ofNat 64 o) v n) :
    VecHdrAt m.dmem (c.R + BitVec.ofNat 64 o) v n :=
  SegWalk.VecHdrAt.agree hw fun _ hi ↦ D.frame_eq hL hso hd hs hi
/-- **A block of the function's not given back** shares no byte with those that are. -/
theorem block_off (hso : Sofar c σ lv tb me.dmem) (hd : ∀ x ∈ ds, x ∈ lv) {b : Region}
    (hb : b ∈ σ.live) (hn : b ∉ ds) {p : BitVec 64} (hp : InRange b.1 b.2 p) : ¬ InRegions ds p :=
  fun ⟨x, hx, hin⟩ ↦
  have hl := hso.live_of_lv (hd x hx)
  not_inRange_of_apart' (hso.apart.2.2 b hb).2.1 (hso.apart.2.2 x hl).2.1
    (apart_of_pairwise hso.apart.2.1 hb hl fun e ↦ hn (e ▸ hx)) hp hin
/-- A live block's byte is none the tail writes. -/
theorem live_not_tailW (hL : Layout c) (hso : Sofar c σ lv tb me.dmem) {b : Region}
    (hb : b ∈ σ.live) {p : BitVec 64} (hp : InRange b.1 b.2 p) : ¬ TailW c p := by
  have hs := (hso.live_safe hb hp).2
  rintro (h | h | h | ⟨w, hw, h⟩)
  · exact hs (win_stack hso (a := 1024) (n := 648) (by decide) h)
  · exact Prep.live_not_tab hL hso hb hp h
  · exact not_inRange_of_apart' (hL.objs_noWrap _ List.mem_cons_self) (hso.apart.2.2 b hb).2.1
      (hso.objsLive (c.res, walkResBytes) List.mem_cons_self b hb)
      (Nat.lt_of_lt_of_le h (by decide : 9 ≤ walkResBytes)) hp
  · exact hs (win_stack hso ((by decide : ∀ w ∈ tailWords, w.1 + w.2 ≤ 2448) w hw) h)
/-- **A live block not given back keeps its bytes.** -/
theorem TRun.block_eq (hL : Layout c) (hso : Sofar c σ lv tb me.dmem) (hd : ∀ x ∈ ds, x ∈ lv)
    (D : TRun c σ X me ds σ' m) {b : Region} (hb : b ∈ σ.live) (hn : b ∉ ds) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) : m.dmem.get? p = me.dmem.get? p :=
  D.keeps (hso.live_safe hb hp) (fun h ↦ live_not_tailW hL hso hb hp (D.xw _ h)) (block_off hso hd hb hn hp)
/-- **The tail's own writes along the run** are data memory, none the runtime's, none of its GOT
slots'. -/
theorem TRun.write_ok (hL : Layout c) (hso : Sofar c σ lv tb me.dmem) (hd : ∀ x ∈ ds, x ∈ lv)
    (D : TRun c σ X me ds σ' m) {p : BitVec 64} (hp : TailW c p) :
    ¬ σ'.own p ∧ OffGot p ∧ (m.dmem.get? p).isSome ∧ ¬ InRegions ds p := by
  obtain ⟨h1, -, -, h4, h5⟩ := hso.wOk p (hp.wable hso lv)
  have h6 : ¬ InRegions ds p := fun ⟨b, hb, hin⟩ ↦
    live_not_tailW hL hso (hso.live_of_lv (hd b hb)) hin hp
  refine ⟨fun ho ↦ ?_, h4, D.frame.1 _ (fun h ↦ h.elim h1 h6) h5, h6⟩
  rcases D.frame.2.2.2.2.1 p ho with h | h | h
  · exact h1 h
  · exact not_isNone_of_isSome h5 h
  · exact h6 h
/-- **Across the tail's own code**: a machine at RSP `R` or `R - 8` whose memory differs in the
run's own writes `X` and the return address's slot. -/
theorem TRun.write (hL : Layout c) (hso : Sofar c σ lv tb me.dmem) (hd : ∀ x ∈ ds, x ∈ lv)
    (D : TRun c σ X me ds σ' m) {Y : BitVec 64 → Prop} (hk : Kept m.dmem m1.dmem)
    (hs : SameOutside m.dmem m1.dmem Y) (hX : ∀ p, Y p → InRange (c.R - 8#64) 8 p ∨ X p) :
    Frame c.rt σ σ' (fun p ↦ c.callStk p ∨ X p) (InRegions ds) (c.virt me.dmem)
        (c.virt m1.dmem) ∧ HoleKept (c.virt me.dmem) (c.virt m1.dmem) ∧
      RtPre c.rt (c.S + segRunFrame) σ' (c.virt m1.dmem) := by
  have hP := D.rtPre hso hd
  have hslot : ∀ p, InRange (c.R - 8#64) 8 p → scratchRet c.m0 (c.S + segRunFrame) p := fun p hp ↦
    scratchRet_of_scratch (c.call_scratch (hso.ret_callStk hp))
  have hF : Frame c.rt σ σ' (fun p ↦ (c.callStk p ∨ X p) ∨ Y p) (InRegions ds)
      (c.virt me.dmem) (c.virt m1.dmem) :=
    ProverX64V3Clmul.KeccakGkr.Frame.ext (m := c.virt m.dmem) D.frame hk hs
      (fun p hp ↦ (hX p hp).elim (fun h ↦ hP.2.2.2.1 p (hslot p h))
        fun h ↦ (D.write_ok hL hso hd (D.xw _ h)).1)
      fun l hl i hi h ↦ (hX _ h).elim (fun h ↦ hP.2.2.2.2.2 l hl i hi (hslot _ h))
        fun h ↦ (D.write_ok hL hso hd (D.xw _ h)).2.1 l hl i hi rfl
  have hF' : Frame c.rt σ σ' (fun p ↦ c.callStk p ∨ X p) (InRegions ds) (c.virt me.dmem)
      (c.virt m1.dmem) := hF.mono (fun p hp ↦ hp.elim id fun h ↦ (hX p h).imp_left hso.ret_callStk)
    fun _ h ↦ h
  have hh : HoleKept (c.virt me.dmem) (c.virt m1.dmem) :=
    D.hole.trans (HoleKept.of_sameOutside (m := c.virt m.dmem) (m' := c.virt m1.dmem) hs fun p hp ↦
      (hX p hp).elim (fun h ↦ D.frame.1 p
        (fun h' ↦ h'.elim (hso.rtPre.2.2.2.1 p (hslot p h)) (stk_off hso hd (hslot p h)))
        (hso.stack_mapped (hslot p h)))
        fun h ↦ (D.write_ok hL hso hd (D.xw _ h)).2.2.1)
  exact ⟨hF', hh, ProverX64V3Clmul.KeccakGkr.RtPre.of_frame hso.rtPre hF' rfl (Nat.le_refl _)
    fun _ hp hs' ↦ stk_off hso hd hs' hp⟩
/-- **Across a callee** called from the leaf `m1` (RSP `R - 8`), which returns at `m2`: its writes
the run's own or in the blocks `ds2` it takes back, which alone may be gone from memory (`Rel`). -/
theorem TRun.ret (D : TRun c σ X me ds σ' m)
    (hF : Frame c.rt σ σ' (fun p ↦ c.callStk p ∨ X p) (InRegions ds) (c.virt me.dmem)
      (c.virt m1.dmem)) (hh : HoleKept (c.virt me.dmem) (c.virt m1.dmem))
    (hr : rspOf m1 = c.R - 8#64) {G Rel : BitVec 64 → Prop}
    (hpost : RtPostRel c.rt (c.S + WalkMem.walkFrame) σ' σ2 G Rel m1 m2) (hRel : ∀ p, Rel p → InRegions ds2 p)
    (hG : ∀ p, G p → X p ∨ InRegions ds2 p)
    (hgift : ∀ p, σ2.own p → σ'.own p ∨ (m1.dmem.get? p).isNone ∨ InRegions ds2 p)
    (hlive : LiveSwap σ' σ2 ds2 []) (hr2 : rspOf m2 = rspOf m1 + 8#64) (hdf : m2.df = false)
    (hhole : HoleKept m1 m2) : TRun c σ X me (ds ++ ds2) σ2 m2 := by
  have hF2 : Frame c.rt σ' σ2 (fun p ↦ c.callStk p ∨ X p) (InRegions ds2) (c.virt m1.dmem)
      (c.virt m2.dmem) := by
    refine ⟨hpost.1.2.mono fun p h ↦ h.imp_right (hRel p), hpost.2.1, hpost.2.2.1,
      fun p hp ↦ hpost.2.2.2.1 p fun h ↦ hp ?_, hgift, hpost.2.2.2.2.2.1, hpost.2.2.2.2.2.2⟩
    rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl (.inl (c.callStk_of_scratch hr h)))
    · exact (hG p h).elim (fun h ↦ .inr (.inl (.inr h))) fun h ↦ .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  refine ⟨?_, hdf, D.xw, (hF.trans hF2).mono (fun p hp ↦ hp.elim id id) fun p hp ↦ ?_, fun x ↦ ?_,
    hh.trans hhole⟩
  · rw [hr2, hr]
    exact BitVec.sub_add_cancel _ _
  · rcases hp with ⟨b, hb, hin⟩ | ⟨b, hb, hin⟩
    · exact ⟨b, List.mem_append_left _ hb, hin⟩
    · exact ⟨b, List.mem_append_right _ hb, hin⟩
  · rw [mem_of_swap hlive x, D.mem_live x]
    simp only [List.mem_append, not_or, List.not_mem_nil, or_false, and_assoc]
end
end ProverX64V3Clmul.Execute.SegRun.Top.Leave
