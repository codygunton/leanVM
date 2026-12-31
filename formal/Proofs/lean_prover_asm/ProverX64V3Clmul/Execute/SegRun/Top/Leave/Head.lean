module

public import Elf.MemMono
public import Elf.X64.Sym.Basic
public import Elf.X64.Sym.Cfg.At
public import Elf.X64.Sym.Cfg.Cut
public import Elf.X64.Sym.Cfg.Cut2
public import Elf.X64.Sym.Cfg.Frame
public import Elf.X64.Sym.Run
public import Elf.X64.Sym.Types
public import ProverAsm.FieldLanes.X4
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
public import ProverAsm.Runtime.FixupsTable
public import ProverAsm.Runtime.LibcWitness.Heap
public import ProverAsm.Runtime.TraceAppendSite
public import ProverAsm.Runtime.X64.FinishGrow
public import ProverX64V3Clmul.Execute.Ends.Basic
public import ProverX64V3Clmul.Execute.Ends.Drop
public import ProverX64V3Clmul.Execute.ExecOnce.ImageTail
public import ProverX64V3Clmul.Execute.SegRun.Frame
public import ProverX64V3Clmul.Execute.SegRun.Top.AllocCall
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
public import ProverX64V3Clmul.Execute.SegRun.Top.Held
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Calls
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Cut
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Entry
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Env
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Run
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Stat
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Step
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Walks
public import ProverX64V3Clmul.Execute.SegRun.Top.LinesOff
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadEntry
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadStep
public import ProverX64V3Clmul.Execute.SegRun.Top.PassPre
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Frame
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Go
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Own
public import ProverX64V3Clmul.Execute.SegRun.Top.Safe
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Stack
public import ProverX64V3Clmul.Execute.SegRun.Top.Step
public import ProverX64V3Clmul.Execute.SegRun.Worker.PoolsAt
public import ProverX64V3Clmul.Execute.SegWalk.Agree
public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Moved
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Shared
public import ProverX64V3Clmul.Execute.SegWalk.Loop.State
public import ProverX64V3Clmul.Execute.SegWalk.Op
public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.WalkMem.E5.Read
public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Execute.WalkMem.Leaf
public import ProverX64V3Clmul.Execute.WalkMem.Rows
public import ProverX64V3Clmul.Execute.WalkMem.StepTrans
public import ProverX64V3Clmul.Hints.Contract
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.KeccakGkr.Blocks
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Pool.FinishCall.CutTail
public import ProverX64V3Clmul.Pool.FinishCall.Frame
public import ProverX64V3Clmul.Runtime.Publish

/-!
# `segments::run`'s tail (x86-64): from 4693 to the test of BL (4717)

`head_run`: the outputs' block freed, the g-power table moved from `R + 1744` over `R + 1024` into the
`Mem` in place of the placeholder, which is dropped, the pages' `Vec` freed.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt GPowDropSpec ConstsOff gpowBytes gpowDropLabel inRange_off0)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' apart_of_pairwise)
open ProverX64V3Clmul.Execute.Ends (LSpec LeafIs meets walk_meets callsTo leaf_pc cZ cZ_eval)
open ProverX64V3Clmul.Execute.SegmentsRun (code jumpTargets)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (InTab tab_safe tab_obj ma_obj win_stack win_noWrap win_apart win_apart_ret win_apart_tab win_not_tab win_notCallee tab_noWrap live_not_tab)
open ProverAsm.Commit.X64 (InRange.exists)
@[expose] public section
/-- The writes to 4709: the table's copy at `R + 1024`. -/
def X1 [Kraken.Labels] (c : Ctx) (p : BitVec 64) : Prop := InRange (c.R + 1024#64) 648 p
/-- The writes to 4717: the `Mem`'s table too. -/
def X2 [Kraken.Labels] (c : Ctx) (p : BitVec 64) : Prop := X1 c p ∨ InTab c p
/-- **What the later cuts read in memory**: the result, the `Mem`'s table and its blocks `kb`. -/
def KeptB [Kraken.Labels] (c : Ctx) (kb : List Region) (p : BitVec 64) : Prop :=
  InRange c.res 104 p ∨ InTab c p ∨ InRegions kb p
end
public section
variable [Host] {c : Ctx} {σ σ' : RtState} {lv ds F : List Region} {tb : Option GPowHdr}
  {me m m1 : MachineData} {X : BitVec 64 → Prop} {K : BitVec 64 → Prop}
theorem x1_tail (p : BitVec 64) (h : X1 c p) : TailW c p := .inl h
theorem x2_tail (p : BitVec 64) (h : X2 c p) : TailW c p := h.elim .inl fun h ↦ .inr (.inl h)
/-- **A frame's address, as the walks compute it.** -/
theorem fptr {ret : BitVec 64} (o : Nat) :
    (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval (tEnv c m ret) = c.R + BitVec.ofNat 64 o :=
  (eval_ptr (show (tEnv c m ret).regions[0]? = some (c.R - 8#64, 2456) from rfl) (o + 8)).trans
    (Merge.frame_add c o)
omit [Host] in
/-- The low byte of a truncated register. -/
theorem trunc_low (x : BitVec 64) :
    (UnOp.apply .trunc .W32 x).setWidth 8 = x.setWidth 8 := by
  simp only [UnOp.apply, low, ext, Width.bits]
  ext i hi
  simp
/-- **A `GPow` across a call leaf** that wrote its return address only: its bytes off that slot, its
blocks live. -/
theorem gpow_at_leaf {a : BitVec 64} {hg : GPowHdr} {t : GPow} (h : GPowAt m.dmem a hg t)
    (hs : SameOutside m.dmem m1.dmem (InRange (c.R - 8#64) 8))
    (ha : ∀ p, InRange a 648 p → ¬ InRange (c.R - 8#64) 8 p)
    (hso : Sofar c σ' lv tb m1.dmem) (hl : ∀ b ∈ hg.blocks t, b ∈ σ'.live) :
    GPowAt m1.dmem a hg t :=
  ProverX64V3Clmul.Hints.GPowAt.of_agree h fun p hp ↦ hs p (hp.elim (ha p) fun ⟨b, hb, hin⟩ ↦
    safe_not_slot (me := m1) hso (hso.live_safe (hl b hb) hin))
/-- A window of the frame is off the return address's slot. -/
theorem win_slot (hL : Layout c) {a : Nat} (ha : a + 648 ≤ 2448) (p : BitVec 64)
    (hp : InRange (c.R + BitVec.ofNat 64 a) 648 p) : ¬ InRange (c.R - 8#64) 8 p := by
  have hnw : NoWrap (c.R - 8#64) 8 := by
    have h := Prep.frame_noWrap hL
    unfold NoWrap at h ⊢
    omega
  exact not_inRange_of_apart' (win_noWrap hL (n := 648) (by decide) ha) hnw
    (win_apart_ret hL (by decide) ha) hp
/-- The `Mem`'s table is off the return address's slot. -/
theorem tab_slot (hL : Layout c) (hso : Sofar c σ' lv tb m1.dmem) (p : BitVec 64)
    (hp : InRange (c.ma + 48#64) 648 p) : ¬ InRange (c.R - 8#64) 8 p :=
  safe_not_slot (me := m1) hso (tab_safe hL hso hp)
/-- **From 4693 to 4717.** -/
theorem head_run {rt : Runtime} (S : TSite c σ me lv tb F K)
    (hcpy : MemcpySpec rt (c.S + WalkMem.walkFrame))
    (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + WalkMem.walkFrame))
    {st : MachineState} (hme : st.data = me) (hpc : st.pc = Host.addrOf (c.k + 4693))
    (hrsp : rspOf me = c.R) (hdf : me.df = false) {ob : BitVec 64} {cap nB : Nat} (hcap0 : cap ≠ 0)
    (hcap : WordAt me.dmem (c.R + 192#64) 8 cap) (hob : WordAt me.dmem (c.R + 24#64) 8 ob.toNat)
    {hg gh : GPowHdr} {t t0 : GPow} {hp : VecHdr} {np : Nat} {tl : List Region}
    (hF : F = [(ob, nB)] ++ gh.blocks t0 ++ hp.block 8 ++ tl)
    (hgp : GPowAt me.dmem (c.R + 1744#64) hg t) (hgl : ∀ b ∈ hg.blocks t, b ∈ σ.live ∧ b ∉ F)
    (hg0 : GPowAt me.dmem (c.ma + 48#64) gh t0) (hi0 : t0.Inv)
    (hnd : (gh.blocks t0).Nodup)
    (hpg : VecHdrAt me.dmem (c.R + 776#64) hp np)
    (hK : ∀ p, K p ↔ KeptB c (hg.blocks t) p) {Q : MachineState → Prop}
    (cont : ∀ st2 σ2, st2.pc = Host.addrOf (c.k + 4717) →
      TRun c σ (X2 c) me ([(ob, nB)] ++ gh.blocks t0 ++ hp.block 8) σ2 st2.data →
      (reg st2.data .rbx).setWidth 8 = (reg me .rbp).setWidth 8 →
      GPowAt st2.data.dmem (c.ma + 48#64) hg t → Eventually (step1 Host.exe) Q st2) :
    Eventually (step1 Host.exe) Q st := by
  subst hme
  have hL := S.layout
  have hso := S.sofar
  have p3 : [(ob, nB)] ++ gh.blocks t0 ++ hp.block 8 <+: F := ⟨tl, hF.symm⟩
  have p2 : [(ob, nB)] ++ gh.blocks t0 <+: F := (List.prefix_append _ _).trans p3
  have p1 : [(ob, nB)] <+: F := (List.prefix_append _ _).trans p2
  have hgF : ∀ {ds : List Region}, ds <+: F → ∀ b ∈ hg.blocks t, b ∉ ds := fun h b hb hd ↦
    (hgl b hb).2 (h.subset hd)
  -- the outputs' block
  have D0 : TRun c σ (X1 c) st.data [] σ st.data := TRun.start hso hrsp hdf x1_tail
  refine opt_free S D0 hpc out_meets (cnd := cZ (.load 0 200 8)) (z := true) (i1 := 4699)
    (i := 4698) (x := .load 0 32 8) (y := .reg .rbp) (r := .rbp) (bs := [(ob, nB)]) rfl
    (fun sp hs ↦ by simpa only [outSp, List.mem_cons, List.not_mem_nil, or_false, Bool.not_true]
      using hs) (by simp [callsTo, outSp, atSp, freeSp]) p1 (.inr ⟨?_, _, rfl, ptr_load (o := 24) hob⟩)
    fun st1 σ1 hpc1 D1 hrb1 _ ↦ ?_
  · rw [cZ_eval]
    have h := tload (ret := (Host.addrOf (c.k + 4698)).toBitVec) (o := 192) hcap
    have h' : (Sym.load 0 200 8).eval (envAt c st.data 4698) = BitVec.ofNat 64 cap := h
    rw [h']
    exact decide_eq_false fun h ↦ hcap0 ((Ends.wordAt_ofNat_zero hcap).mp h)
  have hrb1' : reg st1.data .rbp = reg st.data .rbp := hrb1
  rw [List.nil_append] at D1
  -- the table to `R + 1024`
  obtain ⟨hwf1, hm1⟩ := S.start p1 D1 (Host.addrOf (c.k + 4706)).toBitVec
  refine walk_meets S.placed outCopy_meets hwf1 rfl (by simp [callsTo, outCopySp]) hpc1 hm1
    fun sp hs lf st2 his hl ↦ ?_
  obtain ⟨hm2, -, hst2⟩ := hl
  simp only [outCopySp, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst hs
  obtain ⟨A2, -, hso2⟩ := S.leaf p1 D1 his hm2 rfl (by simp)
  rw [his.2.1] at hst2
  have hmc := tgot D1 (ret := (Host.addrOf (c.k + 4706)).toBitVec) (l := "memcpy") (by decide)
    (r := 2) rfl
  obtain ⟨hpf2, hrt2⟩ := callAt_ok hst2 hmc
  have hgl1 : ∀ b ∈ hg.blocks t, b ∈ σ1.live := fun b hb ↦
    (D1.mem_live b).mpr ⟨(hgl b hb).1, hgF p1 b hb⟩
  have hsrc1 : GPowAt st1.data.dmem (c.R + 1744#64) hg t :=
    ProverX64V3Clmul.Hints.GPowAt.of_agree hgp fun p hp ↦ hp.elim (fun hp ↦ by
      obtain ⟨i, hi, rfl⟩ := InRange.exists hp
      exact D1.frame_eq hL hso (S.ds_lv p1) (o := 1744) (n := 648) (by decide) hi)
      fun ⟨b, hb, hin⟩ ↦ D1.block_eq hL hso (S.ds_lv p1) (hgl b hb).1 (hgF p1 b hb) hin
  have hsrc2 := gpow_at_leaf hsrc1 hso2 (win_slot hL (a := 1744) (by decide)) A2.sofar hgl1
  have e1032 : reg st2.data .rdi = c.R + 1024#64 :=
    (his.reg hm2 (v := .ptr 0 1032) (by simp)).trans (fptr 1024)
  have e1752 : reg st2.data .rsi = c.R + 1744#64 :=
    (his.reg hm2 (v := .ptr 0 1752) (by simp)).trans (fptr 1744)
  refine t_copy hcpy hL hso D1 A2 hpf2 e1032 e1752 (his.reg hm2 (v := .lit 648) (by simp))
    (fun i hi ↦ A2.sofar.stack_mapped (win_stack A2.sofar (a := 1744) (n := 648) (by decide)
      (inRange_off0 hi))) (win_noWrap hL (a := 1024) (n := 648) (by decide) (by decide))
    (win_noWrap hL (a := 1744) (n := 648) (by decide) (by decide))
    (win_apart hL (a := 1024) (n := 648) (b := 1744) (k := 648) (by decide) (by decide) (by decide)
      (by decide) (by decide)) (win_apart_ret hL (a := 1024) (n := 648) (by decide) (by decide))
    (fun _ h ↦ h) (fun p hp ↦ win_notCallee A2.sofar A2.rsp (a := 1024) (n := 648) (by decide) hp)
    hsrc2 hgl1 fun st3 hpc3 D3 hsv3 hgp3 ↦ ?_
  have hrb3 : (reg st3.data .rbx).setWidth 8 = (reg st.data .rbp).setWidth 8 := by
    rw [show reg st3.data .rbx = reg st2.data .rbx from hsv3 .rbx rfl,
      his.reg hm2 (r := .rbx) (v := .un .trunc .W32 (.reg .rbp)) (by simp), ← hrb1']
    exact trunc_low _
  have h12 : reg st3.data .r12 = (Kraken.label! "memcpy").toBitVec :=
    (hsv3 .r12 rfl).trans ((his.reg hm2 (r := .r12) (v := .load 2 0 8) (by simp)).trans hmc)
  have h15 : reg st3.data .r15 = c.R + 1024#64 :=
    (hsv3 .r15 rfl).trans ((his.reg hm2 (r := .r15) (v := .ptr 0 1032) (by simp)).trans (fptr 1024))
  -- the placeholder's drop
  obtain ⟨hwf3, hm3⟩ := S.start p1 D3 (Host.addrOf (c.k + 4709)).toBitVec
  refine walk_meets S.placed drop_meets hwf3 rfl (by simp [callsTo, dropSp]) (hpc3.trans hrt2) hm3
    fun sp hs lf st4 his4 hl ↦ ?_
  obtain ⟨hm4, -, hst4⟩ := hl
  simp only [dropSp, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst hs
  obtain ⟨A4, -, hso4⟩ := S.leaf p1 D3 his4 hm4 rfl (by simp)
  rw [his4.2.1] at hst4
  have hmem : ∀ {m : MachineData} {ds : List Region} {σ' : RtState} {X : BitVec 64 → Prop}
      {ret : BitVec 64}, ds <+: F → TRun c σ X st.data ds σ' m →
      (Sym.load 0 664 8).eval (tEnv c m ret) = c.ma + 48#64 := fun {m ds σ' X ret} hp D ↦ by
    obtain ⟨it, hit⟩ : ∃ w, WordAt st.data.dmem (c.R + 656#64) 8 w ∧ w = (c.ma + 48#64).toNat :=
      ⟨_, S.gslot, rfl⟩
    have h := tload (ret := ret) (o := 656) (D.slot hL hso (S.ds_lv hp) (o := 656) (by decide) hit.1)
    rw [hit.2, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
    exact h
  have h14 : reg st4.data .r14 = c.ma + 48#64 :=
    (his4.reg hm4 (v := .load 0 664 8) (by simp)).trans (hmem p1 D3)
  have hb0 : ∀ x ∈ gh.blocks t0, x ∈ F := fun x hx ↦ p2.subset (List.mem_append_right _ hx)
  have hn0 : ∀ x ∈ gh.blocks t0, x ∉ [(ob, nB)] := fun x hx ↦ Ends.not_mem_of_prefix S.nodup p2 hx
  have h03 : GPowAt st3.data.dmem (c.ma + 48#64) gh t0 :=
    ProverX64V3Clmul.Hints.GPowAt.of_agree hg0 fun p hp ↦ hp.elim (fun hp ↦
      D3.keeps (tab_safe hL hso hp) (fun h ↦ win_not_tab hL hso (a := 1024) (n := 648) (by decide) h hp)
        fun ⟨b, hb, hin⟩ ↦ live_not_tab hL hso (hso.live_of_lv (S.ds_lv p1 b hb)) hin hp)
      fun ⟨b, hb, hin⟩ ↦ D3.block_eq hL hso (S.ds_lv p1) (hso.live_of_lv (S.sub b (hb0 b hb)))
        (hn0 b hb) hin
  have h04 := gpow_at_leaf h03 hso4 (tab_slot hL A4.sofar) A4.sofar fun b hb ↦
    (D3.mem_live b).mpr ⟨hso.live_of_lv (S.sub b (hb0 b hb)), hn0 b hb⟩
  have hgp4 := gpow_at_leaf hgp3 hso4 (win_slot hL (a := 1024) (by decide)) A4.sofar hgl1
  refine t_drop hdrop hL hso D3 A4
    hst4.1 ((his4.reg hm4 (v := .load 0 664 8) (by simp)).trans (hmem p1 D3)) h04 hi0
    (fun x hx ↦ ⟨S.sub x (hb0 x hx), hn0 x hx⟩) hnd fun st5 σ5 hpc5 D5 hsv5 hpost5 ↦ ?_
  have hgp5 : GPowAt st5.data.dmem (c.R + 1024#64) hg t := by
    have hoffb : ∀ b ∈ hg.blocks t, ∀ p, InRange b.1 b.2 p → ¬ InRegions (gh.blocks t0) p :=
      fun b hb p hp ⟨x, hx, hin⟩ ↦ by
        have hxl := hso.live_of_lv (S.sub x (hb0 x hx))
        exact not_inRange_of_apart' (hso.apart.2.2 b (hgl b hb).1).2.1 (hso.apart.2.2 x hxl).2.1
          (apart_of_pairwise hso.apart.2.1 (hgl b hb).1 hxl fun e ↦ (hgl b hb).2 (e ▸ hb0 x hx)) hp hin
    refine Prep.gpow_call (o := 1024) hgp4 (by decide) hgl1 A4.sofar A4.rsp hpost5 (fun i hi h ↦ ?_) hoffb
    obtain ⟨x, hx, hin⟩ := h
    exact (hso.live_safe (hso.live_of_lv (S.sub x (hb0 x hx))) hin).2
      (hso.frame_stack (Prep.frame_in _ (by omega)))
  -- the table into the `Mem`
  have D5' := D5.widen (X' := X2 c) (fun _ h ↦ .inl h) x2_tail
  obtain ⟨hwf5, hm5⟩ := S.start p2 D5' (Host.addrOf (c.k + 4713)).toBitVec
  refine walk_meets S.placed back_meets hwf5 rfl (by simp [callsTo, backSp]) (hpc5.trans hst4.2) hm5
    fun sp hs lf st6 his6 hl ↦ ?_
  obtain ⟨hm6, -, hst6⟩ := hl
  simp only [backSp, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst hs
  obtain ⟨A6, -, hso6⟩ := S.leaf p2 D5' his6 hm6 rfl (by simp)
  rw [his6.2.1] at hst6
  have h12' : reg st5.data .r12 = (Kraken.label! "memcpy").toBitVec :=
    (hsv5 .r12 rfl).trans ((his4.reg hm4 (r := .r12) (v := .reg .r12) (by simp)).trans h12)
  have h15' : reg st5.data .r15 = c.R + 1024#64 :=
    (hsv5 .r15 rfl).trans ((his4.reg hm4 (r := .r15) (v := .reg .r15) (by simp)).trans h15)
  have h14' : reg st5.data .r14 = c.ma + 48#64 := (hsv5 .r14 rfl).trans h14
  obtain ⟨hpf6, hrt6⟩ := callAt_ok hst6 (show (Sym.reg .r12).eval _ = _ from h12')
  have hgl5 : ∀ b ∈ hg.blocks t, b ∈ σ5.live := fun b hb ↦
    (D5.mem_live b).mpr ⟨(hgl b hb).1, hgF p2 b hb⟩
  have hgp6 := gpow_at_leaf hgp5 hso6 (win_slot hL (a := 1024) (by decide)) A6.sofar hgl5
  refine t_copy hcpy hL hso D5' A6 hpf6 ((his6.reg hm6 (v := .reg .r14) (by simp)).trans h14')
    ((his6.reg hm6 (v := .reg .r15) (by simp)).trans h15') (his6.reg hm6 (v := .lit 648) (by simp))
    (fun i hi ↦ A6.sofar.stack_mapped (win_stack A6.sofar (a := 1024) (n := 648) (by decide)
      (inRange_off0 hi))) (tab_noWrap hL) (win_noWrap hL (a := 1024) (n := 648) (by decide) (by decide))
    (Merge.apart_swap (win_apart_tab hL (a := 1024) (n := 648) (by decide) (by decide)))
    (apart_of_inRange (by decide) (by decide) fun p h1 h2 ↦ tab_slot hL A6.sofar p h1 h2)
    (fun _ h ↦ .inr h) (fun p hp hs ↦ (tab_safe hL A6.sofar hp).2
      (scratchRet_of_scratch (scratch_callee A6.rsp hs))) hgp6 hgl5 fun st7 hpc7 D7 hsv7 hgp7 ↦ ?_
  -- the pages' `Vec`
  refine vec_free S D7 (hpc7.trans hrt6) pages_meets (o := 776) (by decide) hpg p3
    fun st8 σ8 hpc8 D8 hrb8 hk8 ↦ cont st8 σ8 hpc8 D8 ?_ ?_
  · rw [hrb8, show reg st7.data .rbx = reg st6.data .rbx from hsv7 .rbx rfl,
      his6.reg hm6 (r := .rbx) (v := .reg .rbx) (by simp),
      show (Sym.reg .rbx).eval (tEnv c st5.data _) = reg st5.data .rbx from rfl,
      show reg st5.data .rbx = reg st4.data .rbx from hsv5 .rbx rfl,
      his4.reg hm4 (r := .rbx) (v := .reg .rbx) (by simp)]
    exact hrb3
  · exact ProverX64V3Clmul.Hints.GPowAt.of_agree hgp7 fun p hp ↦ hk8 p ((hK p).mpr
      (hp.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h)))
end
end ProverX64V3Clmul.Execute.SegRun.Top.Leave
