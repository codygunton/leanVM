module

public import Elf.MemMono
public import Elf.X64.Sym.Basic
public import Elf.X64.Sym.Cfg.Cut
public import Elf.X64.Sym.Cfg.Cut2
public import Elf.X64.Sym.Cfg.Frame
public import Elf.X64.Sym.Run
public import ProverAsm.FieldE.Batch
public import ProverAsm.Model.Execute.EmitCount
public import ProverAsm.Model.Execute.Interp
public import ProverAsm.Model.Execute.Model
public import ProverAsm.Model.HashTable.Rehash
public import ProverAsm.Model.Hints.Dlog
public import ProverAsm.Model.Hints.Equiv
public import ProverAsm.Model.Hints.Index
public import ProverAsm.Model.Segments.E2Facts
public import ProverAsm.Model.Segments.E2Links
public import ProverAsm.Model.Segments.E2b
public import ProverAsm.Model.Segments.E3
public import ProverAsm.Model.Segments.E3Links
public import ProverAsm.Model.Segments.FixupsOk
public import ProverAsm.Model.Segments.Frame
public import ProverAsm.Model.Segments.Reorder
public import ProverAsm.Model.Segments.SegEmitsTail
public import ProverAsm.Model.Segments.SegMachine
public import ProverAsm.Model.Segments.Serial
public import ProverAsm.Model.Segments.SerialInv
public import ProverAsm.Model.Segments.SerialKeep
public import ProverAsm.Model.Segments.Sim.Esc
public import ProverAsm.Model.Segments.Sim.GPow
public import ProverAsm.Model.Segments.Sim.Hist
public import ProverAsm.Model.Segments.Sim.Link
public import ProverAsm.Model.Segments.Sim.Store
public import ProverAsm.Model.Trace.Equiv
public import ProverAsm.Model.Trace.Rows
public import ProverAsm.Model.Trace.Trace
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.FixupsTable
public import ProverAsm.Runtime.LibcWitness.Heap
public import ProverAsm.Runtime.LibcWitness.Memmove
public import ProverAsm.Runtime.TraceAppendSite
public import ProverAsm.Runtime.X64.FinishGrow
public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Execute.ExecOnce.ImageTail
public import ProverX64V3Clmul.Execute.FormatContract
public import ProverX64V3Clmul.Execute.SegRun.Frame
public import ProverX64V3Clmul.Execute.SegRun.Launch.Keep
public import ProverX64V3Clmul.Execute.SegRun.Repr
public import ProverX64V3Clmul.Execute.SegRun.Top.Agree
public import ProverX64V3Clmul.Execute.SegRun.Top.AgreeObjs
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
public import ProverX64V3Clmul.Execute.SegRun.Top.Held
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Entry
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.PreOf
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Run
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadB
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadEntry
public import ProverX64V3Clmul.Execute.SegRun.Top.PassPre
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Frame
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Go
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Objs
public import ProverX64V3Clmul.Execute.SegRun.Top.Safe
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Stack
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Execute.SegRun.Worker.PoolsAt
public import ProverX64V3Clmul.Execute.SegWalk.Agree
public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Shared
public import ProverX64V3Clmul.Execute.SegWalk.Loop.State
public import ProverX64V3Clmul.Execute.SegWalk.Op
public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held
public import ProverX64V3Clmul.Execute.WalkMem.Callees
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Full
public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Regions
public import ProverX64V3Clmul.Execute.WalkMem.E5.Read
public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Execute.WalkMem.RowSwap
public import ProverX64V3Clmul.Execute.WalkMem.Rows
public import ProverX64V3Clmul.Execute.WalkMem.StepTrans
public import ProverX64V3Clmul.Hints.Contract
public import ProverX64V3Clmul.Hints.Extend.Ctx
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.KeccakGkr.Blocks
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Pool.FinishCall.CutTail
public import ProverX64V3Clmul.Pool.FinishCall.Frame
public import ProverX64V3Clmul.Runtime.Publish

/-!
# `segments::run`'s tail (x86-64): the objects after it

`HeldAt`: `Top.ObjsHeld` with the `Mem`'s headers `hm` named, whose placeholder table the tail drops.
`objs_end`: after the tail's run, the g-power table `t` back in the `Mem`, the objects hold the state
with that table (`withG w t`), owning the table's blocks in place of the placeholder's.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions NotOwned VecHdr VecHdrAt BlocksLive)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt OffTable inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs MemFullAt EmptyGroupOk RowsHdr RowSetAt links_words rowSetBlocks lanesBytes memBytes)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange)
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome not_inRange_of_apart')
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (InTab tab_obj ma_obj win_stack)
open ProverAsm.Commit.X64 (InRange.exists)
@[expose] public section
/-- The state with the g-power table `t`. -/
def withG (w : WalkState GPow) (t : GPow) : WalkState GPow := ({ w.1 with g := t }, w.2)
/-- **`Top.ObjsHeld` with the `Mem`'s headers `hm`** and the other objects' blocks `rest`. -/
def HeldAt [Host] (c : Ctx) (σ : RtState) (tb : Option GPowHdr) (d : DataMem) (w : WalkState GPow)
    (es : List ProverAsm.Model.Trace.Emit) (hm : MemHdrs) (rest : List Region) : Prop :=
  ∃ (hs : VecHdr) (ent : Nat → BitVec 64 × Nat) (hc : VecHdr) (pcs : Nat) (rh : List RowsHdr)
      (hk : VecHdr),
    WalkMem.MemHeld σ d c.ma hm (gless w.1) tb ∧ RunAt d c.ra hs ent hc pcs w.2.1 ∧
    (∀ i (hi : i < w.2.1.streams.size), c.K.Entries d (ent i) w.2.1.streams[i] ∧
      SegWalk.StreamNameIn c.K.reads d (hs.ptr + BitVec.ofNat 64 (40 * i))) ∧
    WordAt d (c.ra + 240#64) 8 (2 ^ 64 - 1) ∧ RowSetAt d (c.ra + 48#64) rh ∧
    VecHdrAt d c.la hk w.2.2.size ∧
    c.K.Held d (c.ra + 48#64) c.la es w.2.2 (rowSetBlocks rh ++ hk.block lanesBytes) ∧
    rest = hs.block 40 ++ (hc.block 4 ++ (rowSetBlocks rh ++ hk.block lanesBytes)) ∧
    EmptyGroupOk σ d c.ma
      (((rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame), c.S + segRunFrame + 8) :: σ.live) ++
        objRegions c) ∧ RhAligned rh ∧ WalkMem.VecsForm hc hk
/-- **A byte the tail's run leaves alone**: safe, none of the tail's own writes, in no block given
back. -/
def Quiet [Host] (c : Ctx) (σ : RtState) (d : DataMem) (ds : List Region) (p : BitVec 64) : Prop :=
  Safe c σ d p ∧ ¬ TailW c p ∧ ¬ InRegions ds p
end
public section
variable [Host] {c : Ctx} {σ σ' : RtState} {lv ds bl rest : List Region} {tb : Option GPowHdr}
  {d : DataMem} {me m : MachineData} {w : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
  {hm : MemHdrs} {p : BitVec 64} {X : BitVec 64 → Prop}
omit [Host] in
/-- A `RowSet`'s headers are aligned if one set of headers that the memory gives is. -/
theorem rhAligned_of {a : BitVec 64} {rh rh' : List RowsHdr} (h : RowSetAt d a rh) (al : RhAligned rh)
    (h' : RowSetAt d a rh') : RhAligned rh' := fun r hr ↦ by
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hr
  obtain ⟨n, hn⟩ := h'.2 t ht
  exact rowsAligned h al t (h'.1 ▸ ht) _ _ hn
omit [Host] in
/-- **The six tables' chunks lie as the build reads them** where their headers are aligned and their blocks live: no live block is
at `0`. -/
theorem rowSetForm_of {a : BitVec 64} {rh : List RowsHdr} (hla : LiveApart σ d) (h : RowSetAt d a rh) (al : RhAligned rh)
    (hl : ∀ x ∈ rowSetBlocks rh, x ∈ σ.live) : WalkMem.RowSetForm rh := by
  intro r hr
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hr
  have hrb : t < WalkMem.rowBytes.length := by
    have := h.1
    simp [WalkMem.rowBytes]
    omega
  have hz : t < (rh.zip WalkMem.rowBytes).length := by
    rw [List.length_zip]
    omega
  obtain ⟨n, hn⟩ := h.2 t ht
  refine ⟨(al _ hr).1, fun c hc ↦ ⟨?_, (al _ hr).2 c hc⟩⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have h0 : rh[t].chunks[i].cap ≠ 0 := fun e ↦ by
    have := (hn.2.2.2 i hi).1
    rw [e] at this
    exact absurd this (by decide)
  refine (hla.2.2 (rh[t].chunks[i].ptr, WalkMem.rowBytes[t] * rh[t].chunks[i].cap.toNat)
    (hl _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hz, ?_⟩))).2.2.1
  rw [List.getElem_zip]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, mem_vecBlock _ _ h0⟩)
/-- The objects held, their headers named. -/
theorem held_at (h : ObjsHeld c σ tb d w es bl) : ∃ hm rest,
    HeldAt c σ tb d w es hm rest ∧
      bl = hm.base w.1 ++ (hm.gh.blocks (GPow.new 0) ++ rest) := by
  obtain ⟨hm, hs, ent, hc, pcs, rh, hk, hM, hR, hE, h240, hRS, hV, hH, hbl, hG, hal⟩ := h
  refine ⟨hm, _, ⟨hs, ent, hc, pcs, rh, hk, hM, hR, hE, h240, hRS, hV, hH, rfl, hG, hal⟩, ?_⟩
  rw [hbl, WalkMem.MemHdrs.blocks_eq]
  simp only [List.append_assoc]
  rfl
/-- The tail's own writes are on the stack, in the `Mem`'s table or in the result. -/
theorem TailW.cases (hso : Sofar c σ lv tb d) (h : TailW c p) :
    scratchRet c.m0 (c.S + segRunFrame) p ∨ InTab c p ∨ InRange c.res walkResBytes p := by
  rcases h with h | h | h | ⟨w, hw, h⟩
  · exact .inl (win_stack hso (a := 1024) (n := 648) (by decide) h)
  · exact .inr (.inl h)
  · exact .inr (.inr (Nat.lt_of_lt_of_le h (by decide : 9 ≤ walkResBytes)))
  · exact .inl (win_stack hso ((by decide : ∀ w ∈ tailWords, w.1 + w.2 ≤ 2448) w hw) h)
/-- **A quiet byte keeps its value**, and is not the runtime's after the run. -/
theorem Quiet.eq (D : TRun c σ X me ds σ' m) (h : Quiet c σ me.dmem ds p) :
    m.dmem.get? p = me.dmem.get? p ∧ ¬ σ'.own p := by
  refine ⟨D.keeps h.1 (fun hx ↦ h.2.1 (D.xw _ hx)) h.2.2, fun ho ↦ ?_⟩
  rcases D.frame.2.2.2.2.1 p ho with h' | h' | h'
  · exact h.1.1.1 h'
  · exact not_isNone_of_isSome h.1.1.2 h'
  · exact h.2.2 h'
/-- A static byte is quiet. -/
theorem Quiet.static (hso : Sofar c σ lv tb me.dmem) (hd : ∀ x ∈ ds, x ∈ lv) (hs : Static c p) :
    Quiet c σ me.dmem ds p := by
  obtain ⟨h1, h2, h3⟩ := Sofar.static hso hs
  exact ⟨⟨h1, h2⟩, fun h ↦ Sofar.static_off hso hs (h.wable hso lv), fun ⟨b, hb, hin⟩ ↦
    h3 ⟨b, List.mem_append_right _ (hd b hb), hin⟩⟩
/-- A byte of an object's, not its table's or the result's, is quiet. -/
theorem Quiet.obj (hL : Layout c) (hso : Sofar c σ lv tb me.dmem) (hd : ∀ x ∈ ds, x ∈ lv)
    {r : Region} (hr : r ∈ objRegions c) (hp : InRange r.1 r.2 p) (ht : ¬ InTab c p)
    (hx : ¬ InRange c.res walkResBytes p) : Quiet c σ me.dmem ds p := by
  have hs := hso.obj_safe hL hr hp
  refine ⟨hs, fun h ↦ ?_, fun ⟨b, hb, hin⟩ ↦ ?_⟩
  · rcases TailW.cases hso h with h | h | h
    · exact hs.2 h
    · exact ht h
    · exact hx h
  · have hl := hso.live_of_lv (hd b hb)
    exact not_inRange_of_apart' (hL.objs_noWrap r hr) (hso.apart.2.2 b hl).2.1
      (hso.objsLive r hr b hl) hp hin
/-- A byte of the `Run`'s or of the steps' `Vec`'s is quiet. -/
theorem Quiet.runVec (hL : Layout c) (hso : Sofar c σ lv tb me.dmem) (hd : ∀ x ∈ ds, x ∈ lv)
    {r : Region} (hr : r ∈ [(c.ra, SegRun.runBytes), (c.la, 24)]) (hp : InRange r.1 r.2 p) :
    Quiet c σ me.dmem ds p := by
  have hma : NoWrap c.ma 768 := hL.objs_noWrap _ (ma_obj c)
  have hres : NoWrap c.res 104 := hL.objs_noWrap (c.res, 104) List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · have ho : (c.ra, SegRun.runBytes) ∈ objRegions c :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact .obj hL hso hd ho hp
      (fun h ↦ not_inRange_of_apart' hma (hL.objs_noWrap _ ho)
        (hL.apart 3 4 (c.ma, 768) (c.ra, 288) (by decide) (by decide) rfl rfl) (tab_obj h) hp)
      fun h ↦ not_inRange_of_apart' hres (hL.objs_noWrap _ ho)
        (hL.apart 1 4 (c.res, 104) (c.ra, 288) (by decide) (by decide) rfl rfl) h hp
  · have ho : (c.la, 24) ∈ objRegions c :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact .obj hL hso hd ho hp
      (fun h ↦ not_inRange_of_apart' hma (hL.objs_noWrap _ ho)
        (hL.apart 3 5 (c.ma, 768) (c.la, 24) (by decide) (by decide) rfl rfl) (tab_obj h) hp)
      fun h ↦ not_inRange_of_apart' hres (hL.objs_noWrap _ ho)
        (hL.apart 1 5 (c.res, 104) (c.la, 24) (by decide) (by decide) rfl rfl) h hp
/-- A byte of the `Mem`'s off its table is quiet. -/
theorem Quiet.mem (hL : Layout c) (hso : Sofar c σ lv tb me.dmem) (hd : ∀ x ∈ ds, x ∈ lv) {i : Nat}
    (hi : i < memBytes) (ho : i < 48 ∨ 696 ≤ i) :
    Quiet c σ me.dmem ds (c.ma + BitVec.ofNat 64 i) := by
  have hma : NoWrap c.ma 768 := hL.objs_noWrap _ (ma_obj c)
  have hi' : i < 768 := hi
  refine .obj hL hso hd (ma_obj c) (inRange_off0 hi) (fun ht ↦ ?_) fun h ↦
    not_inRange_of_apart' (hL.objs_noWrap (c.res, 104) List.mem_cons_self) hma
      (hL.apart 1 3 (c.res, 104) (c.ma, 768) (by decide) (by decide) rfl rfl) h (inRange_off0 hi)
  obtain ⟨j, hj, e⟩ := InRange.exists ht
  have e' : c.ma + BitVec.ofNat 64 i = c.ma + BitVec.ofNat 64 (48 + j) := by
    rw [e, BitVec.ofNat_add, ← BitVec.add_assoc]
  have e2 := congrArg BitVec.toNat e'
  rw [Merge.win_toNat hma hi', Merge.win_toNat hma (show 48 + j < 768 by omega)] at e2
  omega
/-- A byte of the links' static empty group is quiet. -/
theorem Quiet.group (hL : Layout c) (hso : Sofar c σ lv tb me.dmem) (hd : ∀ x ∈ ds, x ∈ lv)
    (hG : EmptyGroupOk σ me.dmem c.ma
      (((rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame), c.S + segRunFrame + 8) :: σ.live) ++
        objRegions c)) {ctrl : BitVec 64} (h1 : WordAt me.dmem (c.ma + 696#64) 8 ctrl.toNat)
    (h2 : WordAt me.dmem (c.ma + 704#64) 8 0) (hp : InRange ctrl 16 p) :
    Quiet c σ me.dmem ds p := by
  obtain ⟨a1, a2, a3, -, a5⟩ := hG ctrl h1 h2
  have hstk : ¬ scratchRet c.m0 (c.S + segRunFrame) p :=
    not_inRange_of_apart' a1 hso.stack_noWrap (a5 _ (List.mem_append_left _ List.mem_cons_self)) hp
  have hob : ∀ r ∈ objRegions c, ¬ InRange r.1 r.2 p := fun r hr ↦
    not_inRange_of_apart' a1 (hL.objs_noWrap r hr) (a5 r (List.mem_append_right _ hr)) hp
  have hm : (me.dmem.get? p).isSome := by
    obtain ⟨i, hi, rfl⟩ := InRange.exists hp
    rw [a2 i (by simpa using hi)]
    rfl
  refine ⟨⟨⟨a3 p ⟨_, List.mem_singleton_self _, hp⟩, hm⟩, hstk⟩, fun h ↦ ?_, fun ⟨b, hb, hin⟩ ↦ ?_⟩
  · rcases TailW.cases hso h with h | h | h
    · exact hstk h
    · exact hob _ (ma_obj c) (tab_obj h)
    · exact hob _ List.mem_cons_self h
  · have hl := hso.live_of_lv (hd b hb)
    exact not_inRange_of_apart' a1 (hso.apart.2.2 b hl).2.1
      (a5 b (List.mem_append_left _ (List.mem_cons_of_mem _ hl))) hp hin
/-- **The objects after the tail's run**, the table `t` back in the `Mem`: `Going` at the state with
that table, given the model's `GoOk` there. -/
theorem objs_end (hpre : EntryPre c) (hL : Layout c) (hso : Sofar c σ lv tb me.dmem)
    (henv : RunEnv c σ tb me.dmem) (hd : ∀ x ∈ ds, x ∈ lv) (D : TRun c σ X me ds σ' m)
    (ho : HeldAt c σ tb me.dmem w es hm rest)
    (hlive : ∀ x ∈ hm.base w.1 ++ rest, x ∈ σ.live) (hnd : ∀ x ∈ hm.base w.1 ++ rest, x ∉ ds)
    {hg : GPowHdr} {t : GPow} (ht : GPowAt m.dmem (c.ma + 48#64) hg t) (hi : t.Inv) :
    WalkMem.ObjsAt c.K m.dmem c.ma c.ra c.la (withG w t) es
        (hm.base w.1 ++ (hg.blocks t ++ rest)) ∧
      (∃ ph, c.K.Shared m.dmem c.pl c.plan c.prog ph ∧
        WordAt m.dmem (c.ma + 728#64) 8 ph.program.toNat) ∧
      EmptyGroupOk σ' m.dmem c.ma
        (((rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame), c.S + segRunFrame + 8) :: σ'.live) ++
          objRegions c) ∧
      (∀ ctrl : BitVec 64, WordAt m.dmem (c.ma + 696#64) 8 ctrl.toNat →
        WordAt m.dmem (c.ma + 704#64) 8 0 → OffTable tb [(ctrl, 16)]) ∧
      ∀ rh', RowSetAt m.dmem (c.ra + 48#64) rh' → RhAligned rh' := by
  obtain ⟨hs, ent, hc, pcs, rh, hk, hM, hR, hE, h240, hRS, hV, hH, rfl, hG, hal⟩ := ho
  have hF := hM.full
  obtain ⟨hw1, hw2⟩ := links_words hF
  -- what stays
  have blk : ∀ {x : Region}, x ∈ hm.base w.1 ++ (hs.block 40 ++ (hc.block 4 ++
      (rowSetBlocks rh ++ hk.block lanesBytes))) → ∀ p, InRange x.1 x.2 p →
        m.dmem.get? p = me.dmem.get? p := fun hx _ hp ↦
    D.block_eq hL hso hd (hlive _ hx) (hnd _ hx) hp
  have hinB : ∀ L : List Region, (∀ x ∈ L, x ∈ hs.block 40 ++ (hc.block 4 ++
      (rowSetBlocks rh ++ hk.block lanesBytes))) → ∀ p, InRegions L p →
        m.dmem.get? p = me.dmem.get? p := fun L hL' p ⟨x, hx, hin⟩ ↦
    blk (List.mem_append_right _ (hL' x hx)) p hin
  have hraE : ∀ p, InRange c.ra 288 p → m.dmem.get? p = me.dmem.get? p := fun p hp ↦
    ((Quiet.runVec hL hso hd (r := (c.ra, SegRun.runBytes)) List.mem_cons_self hp).eq D).1
  have hlaE : ∀ p, InRange c.la 24 p → m.dmem.get? p = me.dmem.get? p := fun p hp ↦
    ((Quiet.runVec hL hso hd (r := (c.la, 24))
      (List.mem_cons_of_mem _ List.mem_cons_self) hp).eq D).1
  have hra : ∀ o i, o + i < 288 → m.dmem.get? (c.ra + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      me.dmem.get? (c.ra + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o i h ↦
    hraE _ (ProverX64V3Clmul.Hints.inRange_off h)
  have hmaE : ∀ i < memBytes, i < 48 ∨ 696 ≤ i →
      m.dmem.get? (c.ma + BitVec.ofNat 64 i) = me.dmem.get? (c.ma + BitVec.ofNat 64 i) :=
    fun i h1 h2 ↦ ((Quiet.mem hL hso hd h1 h2).eq D).1
  have hreads : ∀ p, c.K.reads p → m.dmem.get? p = me.dmem.get? p := fun p hp ↦
    ((Quiet.static hso hd (reads_static0 hpre hp)).eq D).1
  have hword : ∀ o v, 696 ≤ o → o + 8 ≤ 768 → (WordAt m.dmem (c.ma + BitVec.ofNat 64 o) 8 v ↔
      WordAt me.dmem (c.ma + BitVec.ofNat 64 o) 8 v) := fun o v h1 h2 ↦ by
    have hag : ∀ i < 8, m.dmem.get? (c.ma + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
        me.dmem.get? (c.ma + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hmaE (o + i) (show o + i < 768 by omega) (.inr (by omega))
    exact ⟨fun h ↦ h.of_agree fun i hi ↦ (hag i hi).symm, fun h ↦ h.of_agree hag⟩
  have hgrp : ∀ {ctrl : BitVec 64}, WordAt me.dmem (c.ma + 696#64) 8 ctrl.toNat →
      WordAt me.dmem (c.ma + 704#64) 8 0 → ∀ p, InRange ctrl 16 p →
        m.dmem.get? p = me.dmem.get? p ∧ ¬ σ'.own p := fun h1 h2 p hp ↦
    (Quiet.group hL hso hd hG h1 h2 hp).eq D
  -- the `Mem`
  have hfull : MemFullAt m.dmem c.ma { hm with gh := hg } { gless w.1 with g := t } := by
    refine hF.withG (fun h0 ↦ (hG _ hw1 (h0 ▸ hw2)).2.1) hmaE
      (fun x hx ↦ AgreeAt.of_inRange fun p hp ↦ blk (List.mem_append_left _ hx) p hp)
      (fun h0 ↦ AgreeAt.of_inRange fun p hp ↦ (hgrp hw1 (h0 ▸ hw2) p hp).1) ht hi
  have hRS' : RowSetAt m.dmem (c.ra + 48#64) rh := by
    refine hRS.agree (fun i hi ↦ hra 48 i (by omega)) fun j hj i hi k hk' ↦ ?_
    obtain ⟨n, hn⟩ := hRS.2 j hj
    have h6 : j < 6 := hRS.1 ▸ hj
    have hjz : j < (rh.zip WalkMem.rowBytes).length := by simp [hRS.1, WalkMem.rowBytes]; omega
    refine hinB ((rh[j]'hj).outer.block 24) (fun x hx ↦ ?_) _ (vec_elem_in hn.1 hi hk')
    have hrs : x ∈ rowSetBlocks rh := List.mem_flatMap.mpr ⟨_, List.getElem_mem hjz, by
      rw [List.getElem_zip]
      exact List.mem_append_left _ hx⟩
    simp [hrs]
  refine ⟨⟨{ hm with gh := hg }, hs, ent, hc, pcs, rh, hk, hfull, ?_, ?_, ?_, hRS', ?_, ?_, ?_⟩,
    ?_, ?_, fun ctrl h1 h2 ↦ ?_, fun _ h' ↦ rhAligned_of hRS' hal.1 h'⟩
  · refine hR.agree (AgreeAt.of_inRange hraE) (fun i hi j hj ↦ ?_) (fun i hi j hj ↦ ?_)
    · exact hinB (hs.block 40) (fun x hx ↦ by simp [hx]) _ (vec_elem_in hR.streams hi hj)
    · exact hinB (hc.block 4) (fun x hx ↦ by simp [hx]) _ (vec_elem_in hR.counts hi hj)
  · exact fun i hi ↦ ⟨c.K.entries_frame me.dmem m.dmem _ _ (hE i hi).1 hreads,
      (hE i hi).2.transfer (fun _ h ↦ h) fun j hj ↦ hinB (hs.block 40)
        (fun x hx ↦ by simp [hx]) _ (vec_elem_in hR.streams hi (by omega))⟩
  · exact WordAt.of_agree h240 fun i hi ↦ hra 240 i (by omega)
  · exact SegWalk.VecHdrAt.agree hV (AgreeAt.of_inRange hlaE)
  · refine c.K.held_move me.dmem m.dmem _ _ _ _ _ _ hH (fun i hi ↦ hra 48 i (by omega)) fun p hp ↦ ?_
    rcases hp with hp | hp
    · exact hlaE p hp
    · exact hinB _ (fun x hx ↦ by
        rcases List.mem_append.mp hx with hx | hx <;> simp [hx]) p hp
  · refine ⟨?_, rowSetForm_of hso.apart hRS hal.1 fun x hx ↦ hlive x (by simp [hx]), hal.2⟩
    show _ = hm.base w.1 ++ hg.blocks t ++ hs.block 40 ++ hc.block 4 ++
      rowSetBlocks rh ++ hk.block lanesBytes
    simp only [List.append_assoc]
  · obtain ⟨ph, h1, h2⟩ := henv.shared
    exact ⟨ph, c.K.shared_frame _ _ _ _ _ _ h1 hreads,
      (hword 728 _ (by decide) (by decide)).mpr h2⟩
  · intro ctrl h1 h2
    have h1' := (hword 696 _ (by decide) (by decide)).mp h1
    have h2' := (hword 704 _ (by decide) (by decide)).mp h2
    obtain ⟨a1, a2, -, a4, a5⟩ := hG ctrl h1' h2'
    refine ⟨a1, fun i hi ↦ ?_, fun p ⟨r, hr, hp⟩ ↦ ?_, a4, fun r hr ↦ ?_⟩
    · rw [(hgrp h1' h2' _ (inRange_off0 (show i < 16 by simpa using hi))).1]
      exact a2 i hi
    · rw [List.mem_singleton] at hr
      subst hr
      exact (hgrp h1' h2' p hp).2
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact a5 _ (List.mem_append_left _ List.mem_cons_self)
        · exact a5 r (List.mem_append_left _ (List.mem_cons_of_mem _ ((D.mem_live r).mp hr).1))
      · exact a5 r (List.mem_append_right _ hr)
  · have h1' := (hword 696 _ (by decide) (by decide)).mp h1
    have h2' := (hword 704 _ (by decide) (by decide)).mp h2
    have e1 : hm.ctrl = ctrl := BitVec.eq_of_toNat_eq (hw1.2.symm.trans h1'.2)
    have e2 : hm.t.mask = 0 := hw2.2.symm.trans h2'.2
    rw [← e1]
    exact hM.empty.2 e2
end
end ProverX64V3Clmul.Execute.SegRun.Top.Leave
