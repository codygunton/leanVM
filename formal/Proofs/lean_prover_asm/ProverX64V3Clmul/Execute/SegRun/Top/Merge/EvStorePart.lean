module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EnvWinPart
public import ProverX64V3Clmul.Execute.WalkMem.CellStorePart
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvStoreDef
public import ProverX64V3Clmul.Execute.WalkMem.MemCallDef

/-!
# Part of `EvStore` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvStore`:
`leaf_off`, `linkPoolsOk`, `ofCell`, `atPc`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Mem Cell)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Event)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr pageCells)

public section

variable [Host] {c : Ctx} {i i' : Nat} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl bl' own ab xb : List Region} {σ σ' : RtState}
  {tb tb' : Option GPowHdr} {l l' : List Event} {m m' mo mo' : Mem GPow} {st st' : MachineState} {d d' : DataMem}

/-- **The state inside an event at another directive**, memory the same. -/
theorem EvMid.atPc [ObPin] (h : EvMid c i s t yp p n j es' bl own ab xb σ tb l m mo st)
    (hd : st'.data.dmem = st.data.dmem) (hb : Base c i' σ (bl ++ own ++ (ab ++ xb)) tb st') :
    EvMid c i' s t yp p n j es' bl own ab xb σ tb l m mo st' where
  env := h.env.atPc hd hb
  passE := h.passE
  kitOff := h.kitOff
  aEnd := by rw [hd]; exact h.aEnd
  held := by rw [hd]; exact h.held
  next := by rw [hd]; exact h.next
  room := h.room
  model := by rw [hd]; exact h.model

/-- **Memory off the frame** across a leaf that writes scratch words only. -/
theorem leaf_off {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st c.rel)
    (h0 : (A.regions g)[0]? = some (c.R - 8#64, 2456)) (hnw : NoWrap (c.R - 8#64) 2456) {S : SState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) (hw : writesWithin S scrLim = true) :
    ∀ q, ¬ InRange (c.R - 8#64) 2456 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun x hx ↦ by
  refine hm.sameOutside_within hA.wf hw x fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ hx ?_
  obtain ⟨hq0, hq2⟩ := (by decide : ∀ q ∈ scrLim, q.1 = 0 ∧ q.2.2 ≤ 2456) q hq
  rw [hq0, show (A.envAt c.k g st.data).regions[0]? = some (c.R - 8#64, 2456) from h0] at hb
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
  omega

/-- **A cell's store, as what a call on the `Mem` leaves**: memory kept mapped, changed only in cell `a`'s 32 bytes,
which hold `y`; the `Mem`'s blocks and the runtime are the same. -/
theorem MemBack.ofCell (hL : Layout c) {hm : MemHdrs} {x : Mem GPow} {rest : List Region}
    (hso : Sofar c σ (hm.blocks x ++ rest) tb d) (hM : MemHeld σ d c.ma hm x tb) {a : Nat}
    (ha : a < pageCells * x.pages) (hk : Kept d d')
    (hag : ∀ q, ¬ InRange (cellAddr hm.pg a) 32 q → d'.get? q = d.get? q) {y : Cell}
    (hy : CellAt d' (cellAddr hm.pg a) y) :
    MemBack c σ σ hm hm x (x.setCell a y) tb tb rest d d' := by
  have hq : (hm.pg (a / pageCells), pageBytes) ∈ hm.blocks x :=
    (hm.blocks_perm x).mem_iff.mpr (List.mem_append_left _ (page_mem ha))
  have hnwq : NoWrap (hm.pg (a / pageCells)) pageBytes := hM.disj.1 _ (List.mem_cons_of_mem _ hq)
  have hin : ∀ {q}, InRange (cellAddr hm.pg a) 32 q → InRange (hm.pg (a / pageCells)) pageBytes q :=
    fun h ↦ cell_in_page hnwq h
  have hnwM : NoWrap c.ma memBytes := hM.disj.1 _ List.mem_cons_self
  have hapM : Apart c.ma memBytes (hm.pg (a / pageCells)) pageBytes := (List.pairwise_cons.mp hM.disj.2).1 _ hq
  have hW : ∀ q, InRange (cellAddr hm.pg a) 32 q → Wable c (hm.blocks x ++ rest) q := fun q h ↦
    .inr ⟨_, List.mem_append_right _ (List.mem_append_left _ hq), hin h⟩
  have hso' : Sofar c σ (hm.blocks x ++ rest) tb d' :=
    hso.write hW hag hk
  refine ⟨Sofar.congr hso' fun b ↦ ?_, hM.setCell ha hk hag hy, fun _ hs ↦ (hs.write hL hso hW hag hk fun i hi ↦
      hag _ fun h ↦ hso.frame_off (List.mem_append_left _ hq) (inRange_off (show 64 + i < 2448 by omega)) (hin h)).sub
        fun b hb ↦ List.mem_append.mpr (List.mem_append.mp hb).symm, fun q _ ↦ hk q, fun q h ↦ ?_, fun i h1 h2 ↦ ?_,
    fun h ↦ ⟨h, rfl⟩, fun _ h _ ↦ h, fun b hb q h hin' ↦ ?_⟩
  · show b ∈ rest ++ hm.blocks x ↔ _
    rw [List.mem_append, List.mem_append, or_comm]
  · obtain ⟨⟨h1, h2⟩, -, h4, h5⟩ := h
    refine ⟨hag q fun h ↦ h4 ⟨_, List.mem_cons_of_mem _ hq, hin h⟩, ⟨h1, hk q h2⟩, h5, fun b hb hin' ↦
      ⟨hb, fun hbx ↦ h4 ⟨b, List.mem_cons_of_mem _ hbx, hin'⟩⟩⟩
  · exact hag _ fun h ↦ not_inRange_of_apart' hnwM hnwq hapM
      (inRange_off0 (show i < memBytes from Nat.lt_of_lt_of_le h2 (by decide))) (hin h)
  · exact h.2.2.1 ⟨b, List.mem_cons_of_mem _ hb, hin'⟩

/-- **`Mem::link`'s constant pools** at a call from the merge (RSP `R - 8`): the environment has them in place
(`WalkConsts`, `roData`), and no byte of theirs is one the call writes. -/
theorem linkPoolsOk {md : MachineData} {hm : MemHdrs} {x : Mem GPow} {rest : List Region}
    (hso : Sofar c σ (hm.blocks x ++ rest) tb md.dmem) (henv : RunEnv c σ tb md.dmem)
    (hM : MemHeld σ md.dmem c.ma hm x tb) (hrsp : rspOf md = c.R - 8#64) :
    LinkPoolsOk σ md (c.S + walkFrame) (memRegions c.ma hm x) tb := by
  have hn : Serial.Nums c := Serial.Nums.of_stackOk hso.rtPre.1
  refine ⟨henv.wconsts.2.2.2.2.2, fun r hr ↦ henv.roTable r (memLinkPools_mem r hr), fun r hr ↦ ?_⟩
  have hq := memLinkPools_mem r hr
  have hA := henv.ro r hq
  have hro : ∀ q, InRange r.1 r.2 q → RoByte c q := fun q hin ↦
    .inl ⟨r, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hq))), hin⟩
  refine ⟨⟨hA.2.1, hn.apart_callee hrsp ?_, hA.2.2.2⟩, fun b hb ↦ ?_⟩
  · exact apart_of_inRange (roData_pos r hq) (Nat.succ_pos _) fun q h1 h2 ↦ (hso.ro_quiet (hro q h1)).2.2.1 h2
  · refine apart_of_inRange (roData_pos r hq) ?_ fun q h1 h2 ↦ (hso.ro_quiet (hro q h1)).2.2.2 (.inr ⟨b, ?_, h2⟩)
    · rcases List.mem_cons.mp hb with rfl | hb
      · show 0 < memBytes
        decide
      · exact hM.pos b hb
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact List.mem_append_left _ (by simp [objRegions])
      · exact List.mem_append_right _ (List.mem_append_left _ hb)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
