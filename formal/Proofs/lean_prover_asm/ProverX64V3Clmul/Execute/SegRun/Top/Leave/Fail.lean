module

public import Elf.MemMono
public import Elf.X64.Sym.Basic
public import Elf.X64.Sym.Cfg.At
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Cut
public import Elf.X64.Sym.Cfg.Cut2
public import Elf.X64.Sym.Cfg.Frame
public import Elf.X64.Sym.Mem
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
public import ProverAsm.Runtime.TraceAppendSite
public import ProverX64V3Clmul.Execute.Ends.Basic
public import ProverX64V3Clmul.Execute.Ends.Drop
public import ProverX64V3Clmul.Execute.ExecOnce.ImageTail
public import ProverX64V3Clmul.Execute.LoopEnv
public import ProverX64V3Clmul.Execute.SegRun.Frame
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
public import ProverX64V3Clmul.Execute.SegRun.Top.Held
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Calls
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Env
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Head
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Objs
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Run
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Step
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Walks
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Frame
public import ProverX64V3Clmul.Execute.SegRun.Top.Safe
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Frees
public import ProverX64V3Clmul.Execute.SegRun.Worker.PoolsAt
public import ProverX64V3Clmul.Execute.SegWalk.Agree
public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Moved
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
public import ProverX64V3Clmul.KeccakGkr.Blocks
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Pool.FinishCall.CutTail
public import ProverX64V3Clmul.Pool.FinishCall.Frame
public import ProverX64V3Clmul.Runtime.Common
public import ProverX64V3Clmul.Runtime.Publish

/-!
# `segments::run`'s tail (x86-64): after a failed dispatch, from BL's test (4717) to the epilogue

`fail_run`: the result `Ok(false)` written, the bounds, the prediction's `Vec`s and `frame1`'s buffer
freed, on to 4843.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt inRange_off0)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.Ends (LSpec LeafIs meets walk_meets callsTo leaf_pc cZ cZ_eval)
open ProverX64V3Clmul.Execute.SegmentsRun (code jumpTargets)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (InTab tab_safe tab_obj ma_obj live_not_tab)
@[expose] public section
/-- The writes of the failed end: the result's 9 bytes too. -/
def X3 [Kraken.Labels] (c : Ctx) (p : BitVec 64) : Prop := X2 c p ∨ InRange c.res 9 p
/-- **`Ok(false)` in the result's slot.** -/
def FalseAt [Kraken.Labels] (c : Ctx) (d : DataMem) : Prop :=
  WordAt d c.res 8 (2 ^ 64 - 1) ∧ WordAt d (c.res + 8#64) 1 0
end
public section
variable [Host] {c : Ctx} {σ σ' : RtState} {lv ds F : List Region} {tb : Option GPowHdr}
  {me m m1 : MachineData} {K : BitVec 64 → Prop}
theorem x3_tail (p : BitVec 64) (h : X3 c p) : TailW c p :=
  h.elim (x2_tail p) fun h ↦ .inr (.inr (.inl h))
/-- `BL = 0`, as the walk tests it. -/
theorem bl_eval {i : Nat} : cBl.eval (envAt c m i) = decide ((reg m .rbx).setWidth 8 = 0#8) := by
  show (low .W8 (ext .W8 (low .W8 (reg m .rbx) &&& low .W8 (reg m .rbx))) ==
    low .W8 (BitVec.ofNat 64 0)) = _
  simp only [low, ext, Width.bits, BitVec.and_self]
  rw [show (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 8 (reg m .rbx)))) =
    BitVec.setWidth 8 (reg m .rbx) by simp]
  exact beq_eq_decide _ _
/-- `frame1`'s buffer's flag, as the walk tests it. -/
theorem flag_eval {i f : Nat} (h : WordAt m.dmem (c.R + 7#64) 1 f) :
    cFlag.eval (envAt c m i) = !decide (f = 0) := by
  have hf : f < 256 := by
    have := LoopEnv.lt_of_wordAt h
    simpa using this
  have e : (Sym.load 0 15 1).eval (envAt c m i) = BitVec.ofNat 64 f :=
    tload (ret := (Host.addrOf (c.k + i)).toBitVec) (o := 7) h
  show (!(low .W8 ((Sym.load 0 15 1).eval (envAt c m i)) == low .W8 (BitVec.ofNat 64 0))) = _
  rw [e]
  congr 1
  rw [beq_eq_decide]
  refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h := congrArg BitVec.toNat h
  simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
  omega
/-- **The bytes a walk may write in the frame's return slot and the result's 9 bytes.** -/
theorem lim_false (hL : Layout c) {ret p : BitVec 64}
    (h : InLim (tEnv c m ret) [(0, 0, 8), (3, 0, 9)] p) :
    InRange (c.R - 8#64) 8 p ∨ InRange c.res 9 p := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hf := Prep.frame_noWrap hL
  have hr : NoWrap c.res 104 := hL.objs_noWrap (c.res, 104) List.mem_cons_self
  unfold NoWrap at hf hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · have hb' : (tRegions c)[0]? = some (b, sz) := hb
    cases hb'
    refine .inl ((ProverX64V3Clmul.Runtime.inRange_iff (by omega)).mpr ?_)
    dsimp only at h1 h2
    omega
  · have hb' : (tRegions c)[3]? = some (b, sz) := hb
    cases hb'
    refine .inr ((ProverX64V3Clmul.Runtime.inRange_iff (by omega)).mpr ?_)
    dsimp only at h1 h2
    omega
/-- **From 4717 with BL `0` to 4843.** -/
theorem fail_run (S : TSite c σ me lv tb F K) {st : MachineState} (D : TRun c σ (X2 c) me ds σ' st.data)
    (hpc : st.pc = Host.addrOf (c.k + 4717)) (hbl : (reg st.data .rbx).setWidth 8 = 0#8)
    {bp : BitVec 64} {nb nc nd na : Nat} {hc hd ha : VecHdr} {buf : List Region}
    (hF : F = ds ++ [(bp, nb)] ++ hc.block 8 ++ hd.block 8 ++ ha.block 48 ++ buf)
    (hbp : WordAt me.dmem (c.R + 112#64) 8 bp.toNat) (hcu : VecHdrAt me.dmem (c.R + 328#64) hc nc)
    (hst : VecHdrAt me.dmem (c.R + 360#64) hd nd) (har : VecHdrAt me.dmem (c.R + 384#64) ha na)
    (hbuf : BufAt c buf me.dmem) {hg : GPowHdr} {t : GPow}
    (hgp : GPowAt st.data.dmem (c.ma + 48#64) hg t) (hgl : ∀ b ∈ hg.blocks t, b ∈ σ.live ∧ b ∉ F)
    (hK : ∀ p, K p ↔ KeptB c (hg.blocks t) p) {Q : MachineState → Prop}
    (cont : ∀ st2 σ2, st2.pc = Host.addrOf (c.k + 4843) → TRun c σ (X3 c) me F σ2 st2.data →
      FalseAt c st2.data.dmem → GPowAt st2.data.dmem (c.ma + 48#64) hg t →
      Eventually (step1 Host.exe) Q st2) : Eventually (step1 Host.exe) Q st := by
  have hL := S.layout
  have hso := S.sofar
  have p5 : ds ++ [(bp, nb)] ++ hc.block 8 ++ hd.block 8 ++ ha.block 48 <+: F := ⟨buf, hF.symm⟩
  have p4 := (List.prefix_append _ _).trans p5
  have p3 := (List.prefix_append _ _).trans p4
  have p2 := (List.prefix_append _ _).trans p3
  have p1 : ds <+: F := (List.prefix_append _ _).trans p2
  -- BL's test
  refine opt_free' S D hpc bl_meets (cnd := cBl) (z := true) (i1 := 4972) (i := 4722)
    (x := .load 0 120 8) (y := .reg .rbx) (r := .rbx) (bs := []) rfl
    (fun sp hs ↦ by simpa only [blSp, List.mem_cons, List.not_mem_nil, or_false, Bool.not_true]
      using hs) (by simp [callsTo, blSp, atSp, freeSp]) (by rwa [List.append_nil])
    (.inl ⟨by rw [bl_eval]; exact decide_eq_true hbl, rfl⟩) fun st1 σ1 hpc1 _ D1 _ hk1 ↦ ?_
  rw [List.append_nil] at D1
  have hgp1 : GPowAt st1.data.dmem (c.ma + 48#64) hg t :=
    ProverX64V3Clmul.Hints.GPowAt.of_agree hgp fun p hp ↦ hk1 p ((hK p).mpr
      (hp.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h)))
  -- `Ok(false)` and the bounds' free
  obtain ⟨hwf1, hm1⟩ := S.start p1 D1 (Host.addrOf (c.k + 4978)).toBitVec
  refine walk_meets S.placed false_meets hwf1 rfl (by simp [callsTo, falseSp]) (hpc1 rfl) hm1
    fun sp hs lf st2 his hl ↦ ?_
  obtain ⟨hm2, -, hst2⟩ := hl
  simp only [falseSp, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst hs
  have hw : writesWithin lf.S [(0, 0, 8), (3, 0, 9)] = true := by
    unfold writesWithin
    rw [his.2.2.1]
    decide
  have D1' := D1.widen (X' := X3 c) (fun _ h ↦ .inl h) x3_tail
  have hr2 : rspOf st2.data = c.R - 8#64 := (his.reg hm2 (r := .rsp) (v := .ptr 0 0) (by simp)).trans (by
    show (tEnv c st1.data _).base 0 + BitVec.ofInt 64 0 = _
    rw [show (tEnv c st1.data _).base 0 = c.R - 8#64 from Env.base_eq rfl,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  have hso2 : SameOutside st1.data.dmem st2.data.dmem
      (fun p ↦ InRange (c.R - 8#64) 8 p ∨ InRange c.res 9 p) := fun p hp ↦
    hm2.sameOutside_within hwf1 hw p fun h ↦ hp (lim_false hL h)
  have A2 : AtCall c σ (X3 c) me lv ds tb σ1 st2.data :=
    D1'.call hL hso S.env (S.ds_lv p1) (hm2.kept_ro hwf1) hso2
      (fun p hp ↦ hp.imp_right .inr) hr2 hm2.df
  have hf2 : FalseAt c st2.data.dmem := by
    have hws : Ends.writesWords lf.S.mem
        [(3, 0, 8, .lit 18446744073709551615), (3, 8, 1, .lit 0)] = true := by
      rw [his.2.2.1]
      decide
    have hb3 : (tEnv c st1.data (Host.addrOf (c.k + 4978)).toBitVec).regions[3]? =
        some (c.res, 104) := rfl
    have h1 := Ends.Match.word_written hm2 hws (r := 3) (o := 0) (n := 8) List.mem_cons_self hb3
      (by decide)
    have h2 := Ends.Match.word_written hm2 hws (r := 3) (o := 8) (n := 1)
      (List.mem_cons_of_mem _ List.mem_cons_self) hb3 (by decide)
    rw [show c.res + BitVec.ofNat 64 0 = c.res from BitVec.add_zero _] at h1
    exact ⟨h1, h2⟩
  have hsafe2 : ∀ p, K p → Safe c σ1 st2.data.dmem p := fun p hp ↦
    (S.keep_safe p1 D1'.mem_live A2.sofar hp).1
  have hgp2 : GPowAt st2.data.dmem (c.ma + 48#64) hg t := by
    refine ProverX64V3Clmul.Hints.GPowAt.of_agree hgp1 fun p hp ↦ hso2 p fun h ↦ h.elim
      (safe_not_slot (me := st2.data) A2.sofar (hsafe2 p ((hK p).mpr (hp.elim (fun h ↦ .inr (.inl h))
        fun h ↦ .inr (.inr h))))) fun h ↦ ?_
    rcases hp with hp | ⟨b, hb, hin⟩
    · exact not_inRange_of_apart' (hL.objs_noWrap (c.res, 104) List.mem_cons_self)
        (hL.objs_noWrap _ (ma_obj c))
        (hL.apart 1 3 (c.res, 104) (c.ma, 768) (by decide) (by decide) rfl rfl)
        (Nat.lt_of_lt_of_le h (by decide : 9 ≤ 104)) (tab_obj hp)
    · exact live_not_tailW hL hso (hgl b hb).1 hin (.inr (.inr (.inl h)))
  rw [his.2.1] at hst2
  obtain ⟨hpf2, hrt2⟩ := callAt_ok hst2 (tgot D1 (l := "free") (by decide) (r := 1) rfl)
  have hbF : (bp, nb) ∈ F := p2.subset (List.mem_append_right _ (List.mem_singleton_self _))
  have hbd : (bp, nb) ∉ ds := Ends.not_mem_of_prefix S.nodup p2 (List.mem_singleton_self _)
  refine t_free S.layout S.free hso D1' A2 hpf2 ((his.reg hm2 (v := .load 0 120 8) (by simp)).trans
    (ptr_load (o := 112) (D1.slot hL hso (S.ds_lv p1) (o := 112) (by decide) hbp))) (S.sub _ hbF) hbd
    fun st3 σ3 hpc3 D3 _ hk3 ↦ ?_
  have k3 : ∀ p, K p → st3.data.dmem.get? p = st2.data.dmem.get? p := fun p hp ↦
    hk3 p (hsafe2 p hp) ((S.keep_safe p1 D1'.mem_live A2.sofar hp).2 _ hbF hbd)
  -- the prediction's three `Vec`s
  have hcu3 := S.vec p2 D3 (o := 328) (by decide) hcu
  refine opt_free S D3 (hpc3.trans hrt2) fcursors_meets (cnd := (cZ (.load 0 336 8)).not)
    (z := false) (i1 := 4875) (i := 4875) (x := .load 0 344 8) (y := .load 0 56 8) (r := .rbx) rfl
    (fun sp hs ↦ by
      simp only [curSp, List.mem_cons, List.not_mem_nil, or_false] at hs
      exact hs.symm) (by simp [callsTo, curSp, atSp, freeSp]) p3 ?_ fun st4 σ4 hpc4 D4 hrb4 hk4 ↦ ?_
  · rw [show (cZ (.load 0 336 8)).not.eval (envAt c st3.data 4875) =
      !(cZ (.load 0 336 8)).eval (envAt c st3.data 4875) from rfl, cap_test (o := 328) hcu3.1,
      ptr_load (o := 336) hcu3.2]
    rcases vec_case hc 8 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact .inl ⟨by rw [decide_eq_true e1]; rfl, e2, rfl⟩
    · exact .inr ⟨by rw [decide_eq_false e1], _, e2, rfl⟩
  refine vec_free S D4 hpc4 fsteps_meets (o := 360) (by decide) hst p4 fun st5 σ5 hpc5 D5 hrb5 hk5 ↦ ?_
  refine vec_free S D5 hpc5 fargs_meets (o := 384) (by decide) har p5 fun st6 σ6 hpc6 D6 hrb6 hk6 ↦ ?_
  -- `frame1`'s buffer
  obtain ⟨f, hf, hfb⟩ := hbuf
  have hf6 := D6.slot hL hso (S.ds_lv p5) (o := 7) (by decide) hf
  have fin : ∀ st7 σ7, st7.pc = Host.addrOf (c.k + 4843) →
      TRun c σ (X3 c) me (ds ++ [(bp, nb)] ++ hc.block 8 ++ hd.block 8 ++ ha.block 48 ++ buf) σ7
        st7.data → (∀ p, K p → st7.data.dmem.get? p = st6.data.dmem.get? p) →
      Eventually (step1 Host.exe) Q st7 := fun st7 σ7 hpc7 D7 hk7 ↦ by
    have kk : ∀ p, K p → st7.data.dmem.get? p = st2.data.dmem.get? p := fun p hp ↦
      (hk7 p hp).trans ((hk6 p hp).trans ((hk5 p hp).trans ((hk4 p hp).trans (k3 p hp))))
    rw [← hF] at D7
    refine cont st7 σ7 hpc7 D7 ⟨hf2.1.of_agree fun i hi ↦ ?_, hf2.2.of_agree fun i hi ↦ ?_⟩
      (ProverX64V3Clmul.Hints.GPowAt.of_agree hgp2 fun p hp ↦ kk p ((hK p).mpr
        (hp.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h))))
    · exact kk _ ((hK _).mpr (.inl (inRange_off0 (by omega))))
    · refine kk _ ((hK _).mpr (.inl ?_))
      rw [show c.res + 8#64 + BitVec.ofNat 64 i = c.res + BitVec.ofNat 64 (8 + i) by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]]
      exact inRange_off0 (by omega)
  refine opt_free' S D6 hpc6 fbuf_meets (cnd := cFlag) (z := true) (i1 := 4843) (i := 4893)
    (x := .reg .rbx) (y := .reg .rbx) (r := .rbx) (bs := buf) rfl
    (fun sp hs ↦ by simpa only [bufSp, List.mem_cons, List.not_mem_nil, or_false, Bool.not_true]
      using hs) (by simp [callsTo, bufSp, atSp, freeSp]) ⟨[], by rw [List.append_nil, hF]⟩ ?_
    fun st7 σ7 h7 h7' D7 _ hk7 ↦ ?_
  · rw [flag_eval hf6]
    rcases hfb with ⟨h0, hb⟩ | ⟨h0, b, hb, hp⟩
    · exact .inl ⟨by rw [decide_eq_false h0]; rfl, hb⟩
    · refine .inr ⟨by rw [decide_eq_true h0], b, hb, ?_⟩
      exact hrb6.trans (hrb5.trans (hrb4.trans
        (ptr_load (o := 48) (D3.slot hL hso (S.ds_lv p2) (o := 48) (by decide) hp))))
  · by_cases hb : buf = []
    · exact fin st7 σ7 (h7 hb) D7 hk7
    · have pF : ds ++ [(bp, nb)] ++ hc.block 8 ++ hd.block 8 ++ ha.block 48 ++ buf <+: F :=
        ⟨[], by rw [List.append_nil, hF]⟩
      obtain ⟨hwf7, hm7⟩ := S.start pF D7 (Host.addrOf (c.k + 0)).toBitVec
      refine walk_meets (r := 0) S.placed fon_meets hwf7 rfl (by simp [callsTo, onSp]) (h7' hb) hm7
        fun sp hs lf st8 his8 hl ↦ ?_
      obtain ⟨hm8, -, hst8⟩ := hl
      simp only [onSp, List.mem_cons, List.not_mem_nil, or_false] at hs
      subst hs
      refine fin st8 σ7 (leaf_pc his8 rfl hst8) (D7.at_leaf hwf7 his8 hm8 rfl (by simp)) fun p hp ↦ ?_
      rw [hm8.dmem_eq_ro hwf7 his8.2.2.1]
      exact hk7 p hp
end
end ProverX64V3Clmul.Execute.SegRun.Top.Leave
