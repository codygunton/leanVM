module

public import ProverX64V3Clmul.Execute.ExecOnce.CallPre
public import ProverX64V3Clmul.Execute.ExecOnce.CallImage
public import ProverX64V3Clmul.Execute.ExecOnce.CallReads
public import ProverX64V3Clmul.Execute.ExecOnce.CallHeld
public import ProverX64V3Clmul.Execute.ExecOnce.Call1249
import ProverX64V3Clmul.Execute.ExecOnce.LoopMove
import ProverAsm.Heavy

/-!
# From 1216 to `segments::run`'s precondition (x86-64)

`segRunPre_1229`: at the call that `to_call` reaches from 1216, `SegRunPre` holds with the kit
`fixedKit (eoReadsOf c wb pb) rowsHeld`, `wb` the witness's blocks, `pb` the plan's buffers. What it takes from others:

- `RtOpen`: the real runtime and `TABLE` behind the walk's runtime (`ready_open`);
- `PlanIn`: the plan in memory, and its facts from the model;
- `PoolIn`: the pool's environment;
- of the entry: `EntryLive`, `EntryRo`, `EntryReads`, `LoopRo`, the image's bytes, the empty `Vec<Lanes>` and its
  buffer's alignment.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt InRegions)
open ProverAsm.Model.Execute (Plan PlanWF WalkState)
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM.Parameters (E)
open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.WalkMem

@[expose] public section

/-- **The real runtime behind the walk's** at a call from `d` with `n` bytes of stack: its state `r`, and `TABLE` at
`tb`, off the call's stack and all of it the walk's runtime's. -/
structure RtOpen [Host] (rt : Runtime) (n : Nat) (σ' r : RtState) (tb : Option GPowHdr) (d : MachineData) : Prop where
  real : RealRt σ' r
  pre : RtPre rt n r d
  table : DlogTableAt r d.dmem tb
  own : ∀ q, ¬ σ'.own q → ¬ TableMem tb q
  stack : ∀ q, TableMem tb q → ¬ scratchRet d n q

/-- The objects' blocks that the function has: the `Mem`'s, the streams', the counts'. -/
abbrev fnBlk (H : StrHdr) (mf nc : Nat) (p : BitVec 64) (h : GPowHdr) (pt : VecHdr) (pg : Nat → BitVec 64) :
    List Region :=
  memBlk pt pg ((max mf 2 - 1) / 65536 + 1) h (max (nc + 2) mf) ++ H.s.block 40 ++ hsBlk nc p

/-- The plan's buffers: the hints' stream numbers, the lists, the dispatch's other blocks. -/
abbrev planBufs (x : PCx) (lp : BitVec 64) (L : Nat) (E' : List Region) : List Region :=
  hsBlk x.K x.hp ++ (lsBlk L lp ++ E')

/-- **The plan at the call**: in memory at RSI under the kit `K`, and what the model says of it. -/
structure PlanIn [Host] (K : MemWalkKit) (plan : Plan) (prog : LeanIsaProgram) (nc : Nat)
    (x : WalkState ProverAsm.Model.Hints.GPow) (d : MachineData) : Prop where
  shared : ∃ ph, K.Shared d.dmem (reg d .rsi) plan prog ph ∧ WordAt d.dmem (reg d .rdx + 728#64) 8 ph.program.toNat
  wf : PlanWF plan
  ins : InsMatch plan prog
  size : plan.prog.size = nc
  streams : x.2.1.streams = plan.streams
  marks : ∀ pc l st, plan.lists pc = some l → l.mark = some st →
    ProverAsm.Model.Segments.mayBeLoop (ProverAsm.Model.Segments.streamLen x st) = true

/-- **The pool's environment at the call.** -/
structure PoolIn [Host] (Ev : DispatchEnv) (r : RtState) (n threads : Nat) (bl : List Region) (d : MachineData) :
    Prop where
  ok : Ev.Ok r d threads
  reads : ∀ p, Ev.reads d p → ¬ WalkW d bl p ∧ ¬ scratchRet d n p
  needs : ∀ b ∈ bl, ¬ Ev.needs d b
  ro : ∀ p, InRegions segRunImageRegions p → ¬ Ev.writes d p ∧ ¬ Ev.reads d p

end

public section

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {g0 g : Nat → BitVec 64} {x : PCx} {lp : BitVec 64}
  {L : Nat} {lq : Nat → BitVec 64} {ln fs : Nat → Nat} {E' : List Region} {G : DataMem → Prop} {mf nc : Nat} {v0 v1 : E}
  {H : StrHdr} {ss : List StrE} {ps hsv : List Nat} {tm : String → Option Nat} {h : GPowHdr} {pt : VecHdr}
  {pg : Nat → BitVec 64} {p : BitVec 64} {hk : VecHdr} {st : MachineState} {d : MachineData} {σ' r : RtState}
  {wb : List Region}

omit [Host] in
private theorem perm_swap (M A B P : List Region) : (M ++ A ++ B ++ P).Perm (M ++ (B ++ (A ++ P))) := by
  have h : (A ++ B ++ P).Perm (B ++ A ++ P) := List.perm_append_comm.append_right P
  rw [List.append_assoc, List.append_assoc] at h
  rw [List.append_assoc, List.append_assoc]
  exact h.append_left M

omit [Host] in
/-- The function's blocks at 1216 are the objects' and the plan's. -/
theorem blk_perm : (fnBlk H mf nc p h pt pg ++ planBufs x lp L E').Perm
    (memBlk pt pg ((max mf 2 - 1) / 65536 + 1) h (max (nc + 2) mf) ++ (hsBlk nc p ++ blk1026 x H lp L E')) :=
  perm_swap _ _ _ _

omit [Host] in
theorem callBlks_1229 {B : List Region}
    (hB : (fnBlk H mf nc p h pt pg ++ planBufs x lp L E').Perm B) (hnd : B.Nodup)
    (hk1 : ∀ b ∈ hk.block lanesBytes, b ∈ c.σ.live) : CallBlks c B (fnBlk H mf nc p h pt pg) (hk.block lanesBytes) where
  sub X hX := hB.mem_iff.mp (List.mem_append_left _ hX)
  ndF := (List.nodup_append.mp (hB.nodup_iff.mpr hnd)).1
  lan := hk1
  ndL := by
    unfold VecHdr.block
    split
    · exact List.nodup_nil
    · exact List.nodup_singleton _

/-- **What the run writes is none of the runtime's**, at the call: the objects and their blocks. -/
theorem wOwn_1229 {d0 : MachineData} {q : BitVec 64} (he : Entry c) (hE : EntryLive c)
    (hnd : (memBlk pt pg ((max mf 2 - 1) / 65536 + 1) h (max (nc + 2) mf) ++
      (hsBlk nc q ++ blk1026 x H lp L E')).Nodup)
    (hlan : ∀ b ∈ hk.block lanesBytes, b ∈ c.σ.live) (hd : SegIn c d0 d)
    (hrt : c.fr.RtNow σ' (memBlk pt pg ((max mf 2 - 1) / 65536 + 1) h (max (nc + 2) mf) ++
      (hsBlk nc q ++ blk1026 x H lp L E')) d) :
    ∀ a, WalkW d (callBlk H hk mf nc q h pt pg) a → ¬ σ'.own a := fun a ha ↦
  (wOwn_call he hE hrt hd (callBlks_1229 blk_perm hnd hlan) a ha).1

/-- **The stop's bytes are free** at the call: data memory, none of what the run writes, off the call's stack. -/
theorem stop_1229 {d0 : MachineData} {q : BitVec 64} (he : Entry c) (hE : EntryLive c)
    (hnd : (memBlk pt pg ((max mf 2 - 1) / 65536 + 1) h (max (nc + 2) mf) ++
      (hsBlk nc q ++ blk1026 x H lp L E')).Nodup)
    (hlan : ∀ b ∈ hk.block lanesBytes, b ∈ c.σ.live) (hd : SegIn c d0 d)
    (hrt : c.fr.RtNow σ' (memBlk pt pg ((max mf 2 - 1) / 65536 + 1) h (max (nc + 2) mf) ++
      (hsBlk nc q ++ blk1026 x H lp L E')) d) :
    StopFree c d (callBlk H hk mf nc q h pt pg) :=
  stopFree_call he hE hrt hd (callBlks_1229 blk_perm hnd hlan)

/-- **The plan's buffers are live**, and none of the callee's blocks. -/
theorem planBufs_1229 {q : BitVec 64} (he : Entry c)
    (hnd : (memBlk pt pg ((max mf 2 - 1) / 65536 + 1) h (max (nc + 2) mf) ++
      (hsBlk nc q ++ blk1026 x H lp L E')).Nodup)
    (hlan : ∀ b ∈ hk.block lanesBytes, b ∈ c.σ.live)
    (hrt : c.fr.RtNow σ' (memBlk pt pg ((max mf 2 - 1) / 65536 + 1) h (max (nc + 2) mf) ++
      (hsBlk nc q ++ blk1026 x H lp L E')) d) :
    ∀ b ∈ planBufs x lp L E', b ∈ σ'.live ∧ b ∉ callBlk H hk mf nc q h pt pg := fun b hb ↦
  have hbB := blk_perm.mem_iff.mp (List.mem_append_right (fnBlk H mf nc q h pt pg) hb)
  ⟨(hrt.live b).mpr (.inl hbB), fun hm ↦ (List.mem_append.mp hm).elim
    (fun hf ↦ (List.nodup_append.mp (blk_perm.nodup_iff.mpr hnd)).2.2 b hf b hb rfl) fun hl ↦
      block_not_entry he hrt hbB (hlan b hl)⟩

/-- **`segments::run`'s precondition at the call from 1216.** -/
theorem segRunPre_1229 {Ev : DispatchEnv} {rt : Runtime} {S threads : Nat} {plan : Plan} {prog : LeanIsaProgram}
    {tb : Option GPowHdr} (hS : S + segRunFrame = c.S) (he : Entry c) (hE : EntryLive c) (hO : EntryRo c)
    (hI : SegRunImage c.m0.dmem) (hro : LoopRo c) (hD : ∀ a n, c.fr.Area a n → ∀ i < n, ¬ D (a + BitVec.ofNat 64 i))
    (hQ : EntryReadsOf c wb (hk.block lanesBytes)) (hlan : ∀ b ∈ hk.block lanesBytes, b ∈ c.σ.live)
    (hv : VecHdrAt d.dmem c.vec hk 0) (hkf : hk.ptr ≠ 0 ∧ hk.ptr.toNat % 8 = 0)
    (h168 : g 168 ≠ 0 ∧ (g 168).toNat % 4 = 0) (hstr : StrOk c H ss ps tm) (hst : PSt c x x.T H ss ps hsv)
    (hsh : ∀ n ∈ (modelAt x x.T).1, n.utf8ByteSize < 2 ^ 32) (hG : StrG H ss.length g) (hw : WitOf c x.wit x.we)
    (hM : HeldM c (hsBlk nc (g 168) ++ blk1026 x H lp L E')
      (CntM (fun d ↦ mem1026 c x H ss ps hsv lp L lq ln fs G d ∧ HintB d) (g 168) nc))
    (hA : AtD k c D c1216 (PMem c g0 (hsBlk nc (g 168) ++ blk1026 x H lp L E')
      (CntM (fun d ↦ mem1026 c x H ss ps hsv lp L lq ln fs G d ∧ HintB d) (g 168) nc) (max (nc + 2) mf) h pt pg
      ((max mf 2 - 1) / 65536 + 1) (max mf 2) (pubCells v0 v1)) g st)
    (h30 : g0 30 = BitVec.ofNat 64 mf) (h31 : g0 31 = BitVec.ofNat 64 nc) (hmf : mf < 2 ^ 32)
    (hnc : 4 * (nc + 2) < 2 ^ 64) (hu : max (nc + 2) mf < ProverAsm.Model.Hints.maxIndex)
    (hd : SegIn c st.data d)
    (hrt : c.fr.RtNow σ' (memBlk pt pg ((max mf 2 - 1) / 65536 + 1) h (max (nc + 2) mf) ++
      (hsBlk nc (g 168) ++ blk1026 x H lp L E')) d)
    (hR : RtOpen rt (S + segRunFrame) σ' r tb d)
    (hEn : ∀ i (hi : i < (modelAt x x.T).2.1.length),
      (fixedKit (eoReadsOf c wb (planBufs x lp L E')) rowsHeld).Entries d.dmem (entAt d.dmem H.s.ptr i)
        (modelAt x x.T).2.1[i])
    (hP : PlanIn (fixedKit (eoReadsOf c wb (planBufs x lp L E')) rowsHeld) plan prog nc (callState x mf nc v0 v1) d)
    (hV : PoolIn Ev r (S + segRunFrame) threads (callBlk H hk mf nc (g 168) h pt pg) d) :
    SegRunPre (fixedKit (eoReadsOf c wb (planBufs x lp L E')) rowsHeld) Ev rt S r plan prog threads
      (callState x mf nc v0 v1) [] (callBlk H hk mf nc (g 168) h pt pg) tb d := by
  have hPM : PMem c g0 _ _ _ h pt pg _ _ _ g st.data := hA.p
  have g30 : g 30 = BitVec.ofNat 64 mf := (hPM.ghosts 30 (by decide)).trans h30
  have g31 : g 31 = BitVec.ofNat 64 nc := (hPM.ghosts 31 (by decide)).trans h31
  have hC := callMem_1216 hM hA hd
  obtain ⟨σ₀, hrt0⟩ := hPM.rt
  have hI' : SegRunImage d.dmem := image_call he hD hA hrt0 hd hO hI
  have hB := callBlks_1229 (c := c) blk_perm hPM.nd hlan
  have hobj := objs_call hro hd hC hstr hst hG hw hrt
    (fun X hX ↦ hB.sub X (List.mem_append_left _ (List.mem_append_right _ hX))) hPM.ptCap hPM.ptForm ⟨h168, hkf⟩
    g30 g31 hmf hnc hu hsh
    (fun _ hp ↦ eoReadsOf_program hp) hEn hv (rowsHeld_call hC.rows hv)
  have hdis := (List.nodup_append.mp (blk_perm.nodup_iff.mpr hPM.nd)).2.2
  have hreads := reads_call he hE hO hQ hrt hd hB (pb := planBufs x lp L E') (fun b hb ↦
    have hbB := blk_perm.mem_iff.mp (List.mem_append_right (fnBlk H mf nc (g 168) h pt pg) hb)
    ⟨hbB, fun hm ↦ (List.mem_append.mp hm).elim (fun hf ↦ hdis b hf b hb rfl) fun hl ↦
      block_not_entry he hrt hbB (hlan b hl)⟩) hS
  exact segRunPre_call hS he hE hO hro hrt hd hB hR.real hR.pre (hd.df.trans hPM.df) hI' hR.table hR.own hR.stack hC g31
    (by omega) hobj
    { shared := hP.shared
      planWF := hP.wf
      ins := hP.ins
      streamsLen := Nat.le_of_eq (congrArg Array.size hP.streams).symm
      noPrint := hP.wf.noPrint
      marks := hP.marks
      size := hP.size
      reads := hreads
      pool := hV.ok
      poolReads := hV.reads
      poolNeeds := hV.needs
      poolRo := hV.ro }

#guard_axioms wOwn_1229
#guard_axioms stop_1229
#guard_axioms planBufs_1229
#guard_axioms segRunPre_1229

end

end ProverX64V3Clmul.Execute.ExecOnce
