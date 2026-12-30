module

public import ProverX64V3Clmul.Execute.ExecOnce.CallRo
public import ProverX64V3Clmul.Execute.ExecOnce.CallClauses
import ProverX64V3Clmul.Execute.ExecOnce.LoopMove
import ProverX64V3Clmul.Execute.WalkMem.Bridge
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Heavy

/-!
# `segments::run`'s precondition at 1229 (x86-64)

`segRunPre_call`: `SegRunPre` at the call, at the real runtime `r`. The runtime, the frame, the blocks and the read-only
data come from the walk of `execute_once`. `CallRest` names what is still asked: the plan in memory and where the shared
reads lie, the plan's facts from the model, and the pool.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.Execute (Plan PlanWF WalkState)
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM.Parameters (E)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun (Fr runBytes walkResBytes)
open ProverX64V3Clmul.Execute.WalkMem

@[expose] public section

/-- **What the call still asks**, for the kit `K` and the pool's environment `Ev`: the plan at RSI (`shared`), its facts
from the model (`planWF`, `ins`, `streamsLen`, `noPrint`, `marks`), the counts' length, where the shared reads lie
(`reads`), and the pool. -/
structure CallRest [Host] (K : MemWalkKit) (Ev : DispatchEnv) (σ' r : RtState) (n : Nat) (plan : Plan)
    (prog : LeanIsaProgram) (threads nc : Nat) (x : WalkState ProverAsm.Model.Hints.GPow) (bl : List Region)
    (d : MachineData) : Prop where
  shared : ∃ ph, K.Shared d.dmem (reg d .rsi) plan prog ph ∧ WordAt d.dmem (reg d .rdx + 728#64) 8 ph.program.toNat
  planWF : PlanWF plan
  ins : InsMatch plan prog
  streamsLen : plan.streams.size ≤ x.2.1.streams.size
  noPrint : plan.NoPrint
  marks : ∀ pc l st, plan.lists pc = some l → l.mark = some st →
    ProverAsm.Model.Segments.mayBeLoop (ProverAsm.Model.Segments.streamLen x st) = true
  size : plan.prog.size = nc
  reads : ∀ p, K.reads p → (d.dmem.get? p).isSome ∧ ¬ σ'.own p ∧ ¬ scratchRet d n p ∧ ¬ WalkW d bl p ∧
    (∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i) ∧ ¬ InRegions segRunImageRegions p
  pool : Ev.Ok r d threads
  poolReads : ∀ p, Ev.reads d p → ¬ WalkW d bl p ∧ ¬ scratchRet d n p
  poolNeeds : ∀ b ∈ bl, ¬ Ev.needs d b
  poolRo : ∀ p, InRegions segRunImageRegions p → ¬ Ev.writes d p ∧ ¬ Ev.reads d p

end

public section

variable [Host] {c : Call} {x : PCx} {H : StrHdr} {ss : List StrE} {ps hsv : List Nat} {lp : BitVec 64} {L' : Nat}
  {lq : Nat → BitVec 64} {ln fs : Nat → Nat} {G : DataMem → Prop} {mf nc : Nat} {v0 v1 : E} {g : Nat → BitVec 64}
  {h : GPowHdr} {pt : VecHdr} {pg : Nat → BitVec 64} {d0 d : MachineData} {σ' r : RtState} {B F L : List Region}

/-- The links' table of the `Mem` points at the static empty group. -/
theorem linksStatic_call (hd : SegIn c d0 d)
    (hC : CallMem c x H ss ps hsv lp L' lq ln fs G mf nc v0 v1 g h pt pg d.dmem) :
    LinksStatic d.dmem (reg d .rdx) := by
  intro ctrl h1 _
  have e : memA c + BitVec.ofNat 64 696 = c.fr.base + BitVec.ofNat 64 2192 := addr_add _ _ _
  have h2 : WordAt d.dmem (reg d .rdx + 696#64) 8 (addrOf SegRun.Args.emptyGroupLabel).toNat := by
    rw [hd.rdx]
    exact e.symm ▸ hC.s.w.lkC
  exact BitVec.eq_of_toNat_eq (wordAt_unique h1 h2)

/-- `TABLE` and its blocks are off the call's stack, none of their bytes on it. -/
theorem table_stack {n : Nat} {tb : Option GPowHdr} (hT : DlogTableAt r d.dmem tb) (hM : LiveMapped r d.dmem)
    (hs : ∀ q, TableMem tb q → ¬ scratchRet d n q) : TableOffStack d n ∧ TableBlocksOffStack tb d n := by
  refine ⟨Apart.symm' (ProverAsm.Runtime.apart_of_bytes (by omega) (Nat.zero_lt_succ 663) fun i hi ↦
    hs _ (.inl (ProverAsm.Runtime.inRange_add hi))), fun hb e b hbm ↦ ?_⟩
  subst e
  obtain ⟨-, -, -, -, -, -, -, hl, -⟩ := hT
  exact Apart.symm' (ProverAsm.Runtime.apart_of_bytes (by omega) (hM b (hl b hbm).1).2.2.2.2.1 fun i hi ↦
    hs _ (.inr ⟨hb, rfl, b, hbm, ProverAsm.Runtime.inRange_add hi⟩))

/-- **`segments::run`'s precondition at the call.** `hrr`: the real runtime's, `hT`, `hTb`, `hTs`: `TABLE` (all of
`ready_open`). -/
theorem segRunPre_call {K : MemWalkKit} {Ev : DispatchEnv} {rt : Runtime} {S threads : Nat} {plan : Plan}
    {prog : LeanIsaProgram} {tb : Option GPowHdr} (hS : S + segRunFrame = c.S) (he : Entry c) (hE : EntryLive c)
    (hO : EntryRo c) (hro : LoopRo c) (hrt : c.fr.RtNow σ' B d) (hd : SegIn c d0 d) (hb : CallBlks c B F L)
    (hR : RealRt σ' r) (hrr : RtPre rt (S + segRunFrame) r d) (hdf : d.df = false) (hI : SegRunImage d.dmem)
    (hTb : DlogTableAt r d.dmem tb) (hT : ∀ q, ¬ σ'.own q → ¬ TableMem tb q)
    (hTs : ∀ q, TableMem tb q → ¬ scratchRet d (S + segRunFrame) q)
    (hC : CallMem c x H ss ps hsv lp L' lq ln fs G mf nc v0 v1 g h pt pg d.dmem) (h31 : g 31 = BitVec.ofNat 64 nc)
    (hnc : nc < 2 ^ 64)
    (hobj : ObjsAt K d.dmem (reg d .rdx) (reg d .rcx) (reg d .r8) (callState x mf nc v0 v1) [] (F ++ L))
    (hC' : CallRest K Ev σ' r (S + segRunFrame) plan prog threads nc (callState x mf nc v0 v1) (F ++ L) d) :
    SegRunPre K Ev rt S r plan prog threads (callState x mf nc v0 v1) [] (F ++ L) tb d := by
  have hM : LiveMapped r d.dmem := hrr.2.2.1.2.2
  have hP : RoHere r (S + segRunFrame) (F ++ L) tb d := roHere_call hR he hO hrt hd hb hT hS
  have hstk : NoWrap (rspOf d - BitVec.ofNat 64 (S + segRunFrame)) (S + segRunFrame + 8) := call_noWrap he hd hS
  have hK : ∀ p, InRegions segRunImageRegions p → ¬ K.reads p := fun p hp hr ↦ (hC'.reads p hr).2.2.2.2.2 hp
  have hL := linksStatic_call hd hC
  have hw : ∀ p, WalkW d (F ++ L) p → ¬ r.own p ∧ ¬ scratchRet d (S + segRunFrame) p ∧
      ∀ b ∈ r.live, b ∉ F ++ L → ¬ InRange b.1 b.2 p := by
    rw [hS]
    exact wOwn_real hR he hE hrt hd hb
  have hw' : ∀ p, WalkW d (F ++ L) p → ¬ σ'.own p := fun p hp ↦ (wOwn_call he hE hrt hd hb p hp).1
  have hdis := disj_call he hE hrt hd hb
  have hro' : ∀ {q : Region}, q ∈ segRunImageRegions → ∀ p, WalkW d (F ++ L) p → ¬ InRange q.1 q.2 p :=
    fun hq p hp hin ↦ hP.written p ⟨_, hq, hin⟩ hp
  have hcr : ∀ {q : Region}, q ∈ (constRegs : List Region) → ∀ p, WalkW d (F ++ L) p → ¬ InRange q.1 q.2 p :=
    fun hq ↦ hro' (mem_constRegs hq)
  exact {
    rt := hrr
    df := hdf
    align := align_call he hd
    shared := hC'.shared
    planWF := hC'.planWF
    ins := hC'.ins
    readsOk := fun p hp ↦
      let q := hC'.reads p hp
      ⟨q.1, fun ho ↦ q.2.1 (hR.own p ho), q.2.2.1, hT p q.2.1⟩
    readsGot := fun p hp ↦ (hC'.reads p hp).2.2.2.2.1
    counts := counts_call
    cnts := cnts_call
    empty := by
      refine ⟨hP.emptyGroup hI hL fun q hq ↦ ?_, fun ctrl h1 h2 ↦ ?_⟩
      · have hq' : q = (rspOf d - BitVec.ofNat 64 (S + segRunFrame), S + segRunFrame + 8) ∨
            q ∈ callObjs d ++ (F ++ L) := by
          rcases List.mem_append.mp hq with hq | hq
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl
            · exact .inr (List.mem_append_left _ List.mem_cons_self)
            · exact .inr (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
            · exact .inr (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            · exact .inr (List.mem_append_left _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
            · exact .inl rfl
          · exact .inr (List.mem_append_right _ hq)
        refine hq'.imp_right fun hm ↦ ⟨?_, fun p hp hin ↦ hP.written p hp ⟨q, hm, hin⟩⟩
        rcases List.mem_append.mp hm with hm | hm
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · exact (show 0 < 104 by decide)
          · exact (show 0 < 768 by decide)
          · exact (show 0 < 288 by decide)
          · exact (show 0 < 24 by decide)
        · exact pos_call hrt hb q hm
      · obtain rfl := hL ctrl h1 h2
        exact hP.offTable hTb hM fun q hq ↦ by
          rw [List.mem_singleton] at hq
          exact hq ▸ mem_segRo emptyGroup_mem
    emptyLive := hP.emptyGroup hI hL fun q hq ↦ .inr ⟨(hM q hq).2.2.2.2.1, fun p hp ↦ hP.live p hp q hq⟩
    objs := hobj
    live := live_real hR hrt hb
    disj := hdis
    res := res_call he hE hrt hd
    jt := hI.jt
    wconsts := hI.wconsts
    roTable := hP.offTable hTb hM fun _ hq ↦ mem_roData hq
    constsTable := hP.offTable hTb hM fun _ hq ↦ mem_constRegs hq
    ro := hP.ro
    objsMapped := objsMapped_call he hE hrt hd
    countsLen := hC'.size.symm ▸ countsLen_call hd hC h31 hnc
    streamsLen := hC'.streamsLen
    fpLt := fpLt_call
    pos := pos_call hrt hb
    consts := hP.consts hI
    table := ⟨hTb, table_stack hTb hM hTs⟩
    wOk := fun p hp ↦ by
      refine ⟨(hw p hp).1, (hw p hp).2.1, fun hr ↦ (hC'.reads p hr).2.2.2.1 hp, (hw p hp).2.2, hT p (hw' p hp),
        fun q hq ↦ hro' (mem_roData hq) p hp, fun l hl ↦ ?_, ?_, ?_, ?_, fun q hq ↦ hro' (mem_segPool hq) p hp⟩
      · exact hcr (q := (addrOf l, 16)) (List.mem_append_left _ (List.mem_map_of_mem hl)) p hp
      · exact hcr (q := (addrOf Field.Inv.frobLabel, 6144)) (by simp [constRegs]) p hp
      · exact hcr (q := (addrOf vtableLabel + 32#64, 8)) (by simp [constRegs]) p hp
      · exact hcr (q := (errnoSlot, 8)) (by simp [constRegs]) p hp
    wGot := wGot_call he hE hrt hd hb
    errConsts := hP.errConsts hI hTb hM hK
    roReads := hK
    noPrint := hC'.noPrint
    marks := hC'.marks
    pool := hC'.pool
    poolReads := hC'.poolReads
    poolNeeds := hC'.poolNeeds
    stackLive := stackLive_real hR hM he hE hrt hd hS
    planHead := by
      rw [hS]
      exact planHead_real hR he hE hrt hd hb
    runRo := hP.runRo hI fun p hp ↦ (hC'.poolRo p hp).1
    segRo := ⟨hI.segRo, hP.placed hstk hC'.poolRo fun _ hq ↦ List.mem_append_left _ hq, hI.groupPool⟩
    segPools := ⟨hI.segPools, hP.placed hstk hC'.poolRo fun _ hq ↦ List.mem_append_right _ hq⟩
    rowsAligned := rowsAligned_call hd hC
    hole := hole_call hro hrt }

#guard_axioms segRunPre_call

end

end ProverX64V3Clmul.Execute.ExecOnce
