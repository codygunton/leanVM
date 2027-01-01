module

public import Elf.MemMono
public import Elf.X64.Sym.Access
public import Elf.X64.Sym.Basic
public import Elf.X64.Sym.Cfg.At
public import Elf.X64.Sym.Cfg.Cut
public import Elf.X64.Sym.Cfg.Cut2
public import Elf.X64.Sym.Cfg.Frame
public import Elf.X64.Sym.Run
public import ProverAsm.Model.Execute.EmitCount
public import ProverAsm.Model.Execute.Link
public import ProverAsm.Model.HashTable.Rehash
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
public import ProverAsm.Model.Segments.Sim.Observe
public import ProverAsm.Model.Segments.Sim.Store
public import ProverAsm.Model.Segments.Simulate
public import ProverAsm.Model.Trace.Rows
public import ProverAsm.Runtime.FixupsTable
public import ProverAsm.Runtime.TraceAppendSite
public import ProverX64V3Clmul.Execute.Ends.Basic
public import ProverX64V3Clmul.Execute.Ends.Drop
public import ProverX64V3Clmul.Execute.ExecOnce.ImageTail
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Calls
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Env
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Fail
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Head
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Run
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Step
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Walks
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopAWin
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Frame
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write
public import ProverX64V3Clmul.Execute.SegRun.Worker.PoolsAt
public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Shared
public import ProverX64V3Clmul.Execute.SegWalk.Loop.State
public import ProverX64V3Clmul.Execute.SegWalk.Op
public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.WalkMem.E5.Read
public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Execute.WalkMem.Rows
public import ProverX64V3Clmul.Execute.WalkMem.StepTrans
public import ProverX64V3Clmul.Hints.Contract
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Pool.FinishCall.CutTail
public import ProverX64V3Clmul.Pool.FinishCall.Frame
public import ProverX64V3Clmul.Runtime.Common
public import ProverX64V3Clmul.Runtime.Publish

/-!
# `segments::run`'s tail (x86-64): after a merged dispatch, from BL's test (4717) to `continue`

`next_run`: the bounds and the prediction's `Vec`s freed, the next pass's words written in the frame,
on to 4753, `frame1`'s buffer still the function's.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt)
open ProverX64V3Clmul.Execute.Ends (LSpec LeafIs meets walk_meets callsTo leaf_pc)
open ProverX64V3Clmul.Execute.SegmentsRun (code jumpTargets)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (InTab win_stack win_toNat win_noWrap)
@[expose] public section
/-- The next pass's words. -/
def Words [Kraken.Labels] (c : Ctx) (p : BitVec 64) : Prop :=
  ∃ w ∈ tailWords, InRange (c.R + BitVec.ofNat 64 w.1) w.2 p
/-- The writes of the merged end: the next pass's words too. -/
def X4 [Kraken.Labels] (c : Ctx) (p : BitVec 64) : Prop := X2 c p ∨ Words c p
/-- The next pass's words as the walk's ranges. -/
def nextLim : List (Nat × Nat × Nat) := tailWords.map fun w ↦ (0, w.1 + 8, w.1 + w.2 + 8)
end
public section
variable [Host] {c : Ctx} {σ σ' : RtState} {lv ds F : List Region} {tb : Option GPowHdr}
  {me m : MachineData} {K : BitVec 64 → Prop}
theorem x4_tail (p : BitVec 64) (h : X4 c p) : TailW c p :=
  h.elim (x2_tail p) fun h ↦ .inr (.inr (.inr h))
/-- **The bytes the walk from 4736 may write.** -/
theorem lim_next (hL : Layout c) {ret p : BitVec 64} (h : InLim (tEnv c m ret) nextLim p) :
    Words c p := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
  have hb' : (tRegions c)[0]? = some (b, sz) := hb
  cases hb'
  have hle : 0 < w.2 ∧ w.1 + w.2 ≤ 2440 := (by decide : ∀ w ∈ tailWords, 0 < w.2 ∧ w.1 + w.2 ≤ 2440) w hw
  have e := win_toNat hL (o := w.1) (by omega)
  have hn := win_noWrap hL (a := w.1) hle.1 (by omega)
  unfold NoWrap at hn
  refine ⟨w, hw, (ProverX64V3Clmul.Runtime.inRange_iff (by omega)).mpr ?_⟩
  dsimp only at h1 h2
  omega
/-- **From 4717 with BL not `0` to 4753.** -/
theorem next_run (S : TSite c σ me lv tb F K) {st : MachineState} (D : TRun c σ (X2 c) me ds σ' st.data)
    (hpc : st.pc = Host.addrOf (c.k + 4717)) (hbl : (reg st.data .rbx).setWidth 8 ≠ 0#8)
    {bp : BitVec 64} {nb nc nd na : Nat} {hc hd ha : VecHdr} {buf : List Region}
    (hF : F = ds ++ [(bp, nb)] ++ hc.block 8 ++ hd.block 8 ++ ha.block 48 ++ buf)
    (hbp : WordAt me.dmem (c.R + 112#64) 8 bp.toNat) (hcu : VecHdrAt me.dmem (c.R + 328#64) hc nc)
    (hst : VecHdrAt me.dmem (c.R + 360#64) hd nd) (har : VecHdrAt me.dmem (c.R + 384#64) ha na)
    {hg : GPowHdr} {t : GPow} (hgp : GPowAt st.data.dmem (c.ma + 48#64) hg t)
    (hK : ∀ p, K p ↔ KeptB c (hg.blocks t) p) {Q : MachineState → Prop}
    (cont : ∀ st2 σ2, st2.pc = Host.addrOf (c.k + 4753) →
      TRun c σ (X4 c) me (ds ++ [(bp, nb)] ++ hc.block 8 ++ hd.block 8 ++ ha.block 48) σ2 st2.data →
      GPowAt st2.data.dmem (c.ma + 48#64) hg t → Eventually (step1 Host.exe) Q st2) :
    Eventually (step1 Host.exe) Q st := by
  have hL := S.layout
  have hso := S.sofar
  have p5 : ds ++ [(bp, nb)] ++ hc.block 8 ++ hd.block 8 ++ ha.block 48 <+: F := ⟨buf, hF.symm⟩
  have p4 := (List.prefix_append _ _).trans p5
  have p3 := (List.prefix_append _ _).trans p4
  have p2 := (List.prefix_append _ _).trans p3
  have p1 : ds <+: F := (List.prefix_append _ _).trans p2
  -- the bounds
  refine opt_free S D hpc bl_meets (cnd := cBl) (z := true) (i1 := 4972) (i := 4722)
    (x := .load 0 120 8) (y := .reg .rbx) (r := .rbx) (bs := [(bp, nb)]) rfl
    (fun sp hs ↦ by simpa only [blSp, List.mem_cons, List.not_mem_nil, or_false, Bool.not_true]
      using hs) (by simp [callsTo, blSp, atSp, freeSp]) p2
    (.inr ⟨by rw [bl_eval, decide_eq_false hbl]; rfl, _, rfl,
      ptr_load (o := 112) (D.slot hL hso (S.ds_lv p1) (o := 112) (by decide) hbp)⟩)
    fun st1 σ1 hpc1 D1 _ hk1 ↦ ?_
  -- the prediction's three `Vec`s
  refine vec_free S D1 hpc1 cursors_meets (o := 328) (by decide) hcu p3 fun st2 σ2 hpc2 D2 _ hk2 ↦ ?_
  refine vec_free S D2 hpc2 steps_meets (o := 360) (by decide) hst p4 fun st3 σ3 hpc3 D3 _ hk3 ↦ ?_
  refine vec_free S D3 hpc3 args_meets (o := 384) (by decide) har p5 fun st4 σ4 hpc4 D4 _ hk4 ↦ ?_
  have hgp4 : GPowAt st4.data.dmem (c.ma + 48#64) hg t :=
    ProverX64V3Clmul.Hints.GPowAt.of_agree hgp fun p hp ↦ by
      have hp' : K p := (hK p).mpr (hp.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h))
      exact (hk4 p hp').trans ((hk3 p hp').trans ((hk2 p hp').trans (hk1 p hp')))
  -- the next pass's words
  obtain ⟨hwf4, hm4⟩ := S.start p5 D4 (Host.addrOf (c.k + 0)).toBitVec
  refine walk_meets (r := 0) S.placed next_meets hwf4 rfl (by simp [callsTo, nextSp]) hpc4 hm4
    fun sp hs lf st5 his hl ↦ ?_
  obtain ⟨hm5, -, hst5⟩ := hl
  simp only [nextSp, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst hs
  have hw : writesWithin lf.S nextLim = true := by
    unfold writesWithin
    rw [his.2.2.1]
    decide
  have hso5 : SameOutside st4.data.dmem st5.data.dmem (Words c) := fun p hp ↦
    hm5.sameOutside_within hwf4 hw p fun h ↦ hp (lim_next hL h)
  have D4' := D4.widen (X' := X4 c) (fun _ h ↦ .inl h) x4_tail
  obtain ⟨hf5, hh5, -⟩ := D4'.write hL hso (S.ds_lv p5) (hm5.kept_ro hwf4) hso5
    fun p hp ↦ .inr (.inr hp)
  have D5 : TRun c σ (X4 c) me _ σ4 st5.data :=
    ⟨(his.reg hm5 (r := .rsp) (v := .ptr 0 8) (by simp)).trans tEnv_rsp, hm5.df.trans D4.df, x4_tail,
      hf5, D4.live, hh5⟩
  refine cont st5 σ4 (leaf_pc his rfl hst5) D5 ?_
  refine ProverX64V3Clmul.Hints.GPowAt.of_agree hgp4 fun p hp ↦ hso5 p fun ⟨w, hw, h⟩ ↦ ?_
  have hp' : K p := (hK p).mpr (hp.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h))
  have hs4 := D4.sofar hL hso S.env (S.ds_lv p5)
  exact (S.keep_safe p5 D4.mem_live hs4 hp').1.2 (win_stack hs4 (a := w.1) (n := w.2)
    ((by decide : ∀ w ∈ tailWords, w.1 + w.2 ≤ 2448) w hw) h)
end
end ProverX64V3Clmul.Execute.SegRun.Top.Leave
