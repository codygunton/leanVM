module

public import ProverX64V3Clmul.Runtime.SetupStopIn
public import ProverAsm.Contract.Prove.ColdFirst
import ProverAsm.Heavy

/-!
# A dispatch's head in a process with no pool

`ColdAt` (`Contract/Prove/ColdStatics.lean`) is the state of a process with no pool. The dispatch kit asks other facts
at its head (`HeadInvT`) and at the call of `TOPOLOGY`'s setup (`TopoInitIn`). Here both come from `ColdAt`:

- `HeadCold`: what a site shows of its frame and its pool's parameters, beside `ColdAt`;
- `headInvT_of_cold`: the head's facts;
- `ColdCall`: the state at the call. `coldCall_of_head`: the site's own code, from the head to the call, keeps it;
- `topoInitIn_at`: `TOPOLOGY`'s setup from that state; `SetupStops.topoCold`, `topoInitIn_of_cold`: its stops in a set `Stp`, in `ColdStop`;
- `poolSetupHead_of_cold`: what the path through `POOL`'s setup asks at a head;
- `TopoHead.cold`: after `TOPOLOGY`'s setup the head's data is in the cold state again.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Runtime (PubBytes)

@[expose] public section

/-- The statics and the thread-locals that a dispatch reads. -/
def pubObjs : List Obj := [.static (topologyLabel, 24), .static (poolLabel, 16), .static (globalPanicCountLabel, 8),
  .cell (inTaskDtpoffLabel, 1), .cell (workerIdDtpoffLabel, 8)]

/-- What `TOPOLOGY`'s setup writes of the program. -/
def topoAll : List Obj := .static (topologyLabel, 24) :: topoObjs

/-- **What a site shows of its dispatch in a process with no pool**, beside `ColdAt`: the dispatcher is worker `0`, its
thread-locals are in the block at `tb`; the frame's numbers; the call's stack is data memory, off the runtime, the image,
the scratch's line and the runtime's GOT slots; the job's vtable is in the image, its `call` slot the trampoline. -/
structure HeadCold [Kraken.Labels] (I : Image) (K : DispSite) (c : DispCtx) (σ : RtState) (tb : BitVec 64) (off : Nat)
    (line : BitVec 64 × Nat) (d : MachineData) : Prop where
  it : c.X.it = tb + addrOf inTaskDtpoffLabel
  cell : c.X.cell = tb + addrOf workerIdDtpoffLabel
  main : c.X.tbs 0 = tb
  offE : c.X.off = off
  w0 : c.X.w0 = 0
  fr : FrameOk K c
  mapped : ∀ q, K.Stk c q → (d.dmem.get? q).isSome
  stk : ∀ q, K.Stk c q → ¬ σ.own q ∧ ¬ InRegions (imageRegions I tb) q ∧
    ¬ InRange (lineBlock line).1 (lineBlock line).2 q ∧ GotApart q 1
  vtSlot : (K.vt, vtableCall, K.tramp) ∈ I.slots
  vtNw : NoWrap (addrOf K.vt) (vtableCall + 8)

/-- **The state at the call of `TOPOLOGY`'s setup**, but for what `TopoInitPre` states. -/
def ColdCall [Kraken.Labels] (I : Image) (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) (line : BitVec 64 × Nat)
    (σ : RtState) (m : MachineData) : Prop :=
  ColdAt I rt σ tb off line m ∧ WordAt m.dmem (addrOf topologyLabel + 16#64) 4 3 ∧
    ∀ q, scratchRet m S q → ¬ InRegions (imageRegions I tb) q ∧ ¬ InRange (lineBlock line).1 (lineBlock line).2 q

end

public section

private theorem pub_sub : ∀ o ∈ pubObjs, o ∈ setupObjs := by decide +kernel

private theorem topo_sub : ∀ o ∈ topoAll, o ∈ setupObjs := by decide +kernel

private theorem scr_in : Obj.cell (scratchDtpoffLabel, scratchCellBytes) ∈ setupObjs := by decide +kernel

private theorem top_in : Obj.static (topologyLabel, 24) ∈ setupObjs := by decide +kernel

private theorem pool_in : Obj.static (poolLabel, 16) ∈ setupObjs := by decide +kernel

private theorem panic_in : Obj.static (globalPanicCountLabel, 8) ∈ setupObjs := by decide +kernel

private theorem it_in : Obj.cell (inTaskDtpoffLabel, 1) ∈ setupObjs := by decide +kernel

private theorem worker_in : Obj.cell (workerIdDtpoffLabel, 8) ∈ setupObjs := by decide +kernel

private theorem it_worker : Obj.cell (inTaskDtpoffLabel, 1) ≠ .cell (workerIdDtpoffLabel, 8) := by decide +kernel

private theorem scr_it : Obj.cell (scratchDtpoffLabel, scratchCellBytes) ≠ .cell (inTaskDtpoffLabel, 1) := by
  decide +kernel

private theorem pool_top : Obj.static (poolLabel, 16) ≠ .static (topologyLabel, 24) := by decide +kernel

private theorem topo_off : ∀ o ∈ topoAll, o ≠ .cell (inTaskDtpoffLabel, 1) ∧ o ≠ .cell (workerIdDtpoffLabel, 8) ∧
    o ≠ .static (poolLabel, 16) ∧ o ≠ .static (globalPanicCountLabel, 8) ∧
    o ≠ .cell (scratchDtpoffLabel, scratchCellBytes) := by decide +kernel

private theorem spawn_in : ∀ o ∈ spawnObjs, o ∈ setupObjs := by decide +kernel

private theorem spawn_off : ∀ o ∈ spawnObjs, o ≠ .cell (inTaskDtpoffLabel, 1) ∧ o ≠ .cell (workerIdDtpoffLabel, 8) ∧
    o ≠ .static (topologyLabel, 24) ∧ o ≠ .cell (scratchDtpoffLabel, scratchCellBytes) := by decide +kernel

private theorem add_off (a q : BitVec 64) : a + BitVec.ofNat 64 (q - a).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

section
variable [Kraken.Labels] {I : Image} {K : DispSite} {c : DispCtx} {rt : Runtime} {σ : RtState} {tb : BitVec 64}
  {off : Nat} {line : BitVec 64 × Nat} {d : MachineData} {q : BitVec 64}

private theorem top_byte (h : InRange (addrOf topologyLabel) topoBytes q) : InRange (addrOf topologyLabel) 24 q :=
  Nat.lt_of_lt_of_le h (by decide)

private theorem pool_byte (h : InRange (addrOf poolLabel) poolStaticBytes q) : InRange (addrOf poolLabel) 16 q :=
  Nat.lt_of_lt_of_le h (by decide)

/-- `IN_TASK` is its object's byte. -/
theorem HeadCold.itSelf (hc : HeadCold I K c σ tb off line d) :
    InRange (Obj.at tb (.cell (inTaskDtpoffLabel, 1))).1 (Obj.at tb (.cell (inTaskDtpoffLabel, 1))).2 c.X.it := by
  rw [hc.it]
  exact inRange_self _

/-- A shared byte before the setups is the scratch's line's, or in an object that a dispatch reads. -/
theorem HeadCold.shared (hc : HeadCold I K c σ tb off line d) (h : SharedU c line q) :
    InRange (lineBlock line).1 (lineBlock line).2 q ∨ ∃ o ∈ pubObjs, InRange (o.at tb).1 (o.at tb).2 q := by
  rcases h with h | (h | h | h) | h | h
  · exact .inl h
  · exact .inr ⟨.static (topologyLabel, 24), by simp [pubObjs], top_byte h⟩
  · exact .inr ⟨.static (poolLabel, 16), by simp [pubObjs], pool_byte h⟩
  · exact .inr ⟨.static (globalPanicCountLabel, 8), by simp [pubObjs], h⟩
  · rw [hc.it] at h
    exact .inr ⟨.cell (inTaskDtpoffLabel, 1), by simp [pubObjs], h⟩
  · rw [hc.cell] at h
    exact .inr ⟨.cell (workerIdDtpoffLabel, 8), by simp [pubObjs], h⟩

/-- The scratch's line: data memory, none of the runtime's, of no object of the image, off the GOT slots. -/
theorem cold_line (h : ColdAt I rt σ tb off line d) (hq : InRange (lineBlock line).1 (lineBlock line).2 q) :
    (d.dmem.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (imageRegions I tb) q := by
  have h0 : 0 < line.2 := Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at hq
  have hlv := (h.scratch 0 Nat.one_pos).2.1 h0
  have ho := h.run.2.1.1 _ hlv _ hq
  rw [add_off] at ho
  exact ⟨BarFix.mapped (h.run.2.1.2.2 _ hlv).1 hq, ho, (h.run.2.2.2.1 _ hlv).at_byte hq,
    fun ⟨r, hr, hin⟩ ↦ ((h.image r hr).2 q hin).2 _ hlv hq⟩

/-- **An object's byte at the head**: data memory, none of the runtime's, of no GOT slot, off the call's stack, off the
vtable's slot. -/
theorem HeadCold.obj (hc : HeadCold I K c σ tb off line d) (h : ColdAt I rt σ tb off line d) (hl : ImageLink I tb)
    (hI : setupImage.Sub I) {o : Obj} (ho : o ∈ setupObjs) (hq : InRange (o.at tb).1 (o.at tb).2 q) :
    (d.dmem.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ K.Stk c q ∧
      ∀ i < 8, q ≠ addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i := by
  have hr : o.at tb ∈ imageRegions I tb := Obj.region (setupObj_in hI ho)
  exact ⟨BarFix.mapped (h.image _ hr).1 hq, ((h.image _ hr).2 q hq).1, (hl.got hr).at_byte hq,
    fun hs ↦ (hc.stk q hs).2.1 ⟨_, hr, hq⟩, fun i hi e ↦
      obj_fixed hl (setupObj_in hI ho) (slot_fixed hc.vtSlot) (ProverAsm.Runtime.inRange_add hi) (e ▸ hq)⟩

/-- A byte of the dispatcher's `SCRATCH` is its object's. -/
theorem HeadCold.scr (hc : HeadCold I K c σ tb off line d) (h : ColdAt I rt σ tb off line d)
    (hq : InRange (scratchCell (c.X.tbs 0) c.X.off) scratchCellBytes q) :
    InRange (Obj.at tb (.cell (scratchDtpoffLabel, scratchCellBytes))).1
      (Obj.at tb (.cell (scratchDtpoffLabel, scratchCellBytes))).2 q := by
  rw [hc.main, hc.offE, scratchCell_obj h.loader.scratch] at hq
  exact hq

/-- **What `TOPOLOGY`'s setup writes is off what the head's facts read.** -/
theorem HeadCold.topoOff (hc : HeadCold I K c σ tb off line d) (h : ColdAt I rt σ tb off line d) (hl : ImageLink I tb)
    (hI : setupImage.Sub I) (hq : InRange (addrOf topologyLabel) topoSize q ∨ InStatics (topoStatics tb) q) :
    ¬ K.Stk c q ∧ q ≠ c.X.it ∧ ¬ InRange c.X.cell 8 q ∧ ¬ InRange (addrOf poolLabel) 16 q ∧
      ¬ InRange (addrOf globalPanicCountLabel) 8 q ∧
      ¬ InRange (scratchCell (c.X.tbs 0) c.X.off) scratchCellBytes q ∧
      ∀ i < 8, q ≠ addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i := by
  obtain ⟨o, ho, hin⟩ : ∃ o ∈ topoAll, InRange (o.at tb).1 (o.at tb).2 q := by
    rcases hq with hq | hq
    · exact ⟨_, List.mem_cons_self, hq⟩
    · rw [topoStatics_eq] at hq
      obtain ⟨o, ho, hin⟩ := inStatics_objs hq
      exact ⟨o, List.mem_cons_of_mem _ ho, hin⟩
  have hs := topo_sub o ho
  obtain ⟨n1, n2, n3, n4, n5⟩ := topo_off o ho
  obtain ⟨-, -, -, o4, o5⟩ := hc.obj h hl hI hs hin
  have dis : ∀ {b : Obj}, b ∈ setupObjs → o ≠ b → ¬ InRange (b.at tb).1 (b.at tb).2 q := fun hb hne ↦
    obj_disjoint hl (setupObj_in hI hs) (setupObj_in hI hb) hne hin
  exact ⟨o4, fun e ↦ dis it_in n1 (e ▸ hc.itSelf), fun hx ↦ dis worker_in n2 (by rw [hc.cell] at hx; exact hx),
    dis pool_in n3, dis panic_in n4, fun hx ↦ dis scr_in n5 (hc.scr h hx), o5⟩

/-- **What `POOL`'s bytes are off.** -/
theorem HeadCold.poolOff (hc : HeadCold I K c σ tb off line d) (h : ColdAt I rt σ tb off line d) (hl : ImageLink I tb)
    (hI : setupImage.Sub I) (hq : InRange (addrOf poolLabel) 16 q) : ¬ K.Stk c q ∧ q ≠ c.X.it ∧
      ¬ InRange c.X.cell 8 q ∧ ¬ InRange (addrOf topologyLabel) topoBytes q ∧
      ¬ InRange (lineBlock line).1 (lineBlock line).2 q ∧
      ¬ InRange (scratchCell (c.X.tbs 0) c.X.off) scratchCellBytes q ∧
      ∀ i < 8, q ≠ addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i := by
  obtain ⟨-, -, -, o4, o5⟩ := hc.obj h hl hI (o := .static (poolLabel, 16)) pool_in hq
  have dis : ∀ {b : Obj}, b ∈ setupObjs → Obj.static (poolLabel, 16) ≠ b → ¬ InRange (b.at tb).1 (b.at tb).2 q :=
    fun hb hne ↦ obj_disjoint hl (setupObj_in hI pool_in) (setupObj_in hI hb) hne hq
  exact ⟨o4, fun e ↦ dis it_in nofun (e ▸ hc.itSelf), fun hx ↦ dis worker_in nofun (by rw [hc.cell] at hx; exact hx),
    fun hx ↦ dis top_in pool_top (top_byte hx),
    fun hx ↦ (cold_line h hx).2.2.2 ⟨_, Obj.region (setupObj_in hI pool_in), hq⟩,
    fun hx ↦ dis scr_in nofun (hc.scr h hx), o5⟩

/-- The dispatcher's scratch, at the kit's parameters. -/
theorem HeadCold.tls (hc : HeadCold I K c σ tb off line d) (h : ColdAt I rt σ tb off line d) :
    TlsScratch σ 1 c.X.tbs c.X.off (fun _ ↦ line) d.dmem := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  obtain ⟨h1, h2, -, h4, h5, h6, h7⟩ := h.scratch 0 hi
  have hw : ∀ {p}, ThreadWord c.X.tbs 0 p → ThreadWord (fun _ ↦ tb) 0 p := fun hp ↦ by
    unfold ThreadWord at hp ⊢
    rwa [hc.main] at hp
  rw [hc.main, hc.offE]
  exact ⟨h1, h2, fun j hj hne ↦ absurd (Nat.lt_one_iff.mp hj).symm hne, h4, h5, fun p hp ↦
    ⟨(h6 p (hw hp)).1, (h6 p (hw hp)).2.1, fun j hj ↦ by
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      rw [hc.main]
      exact (h6 p (hw hp)).2.2 0 hj⟩, fun p hp ↦ h7 p (hp.imp id hw)⟩

/-- **`IN_TASK` is none of the statics and no byte of `WORKER_ID`.** -/
theorem HeadCold.itOff (hc : HeadCold I K c σ tb off line d) (hl : ImageLink I tb) (hI : setupImage.Sub I) :
    ¬ ProverX64V3Clmul.Runtime.Statics c.X.it ∧ ¬ InRange c.X.cell 8 c.X.it := by
  have dit : ∀ {b : Obj}, b ∈ setupObjs → Obj.cell (inTaskDtpoffLabel, 1) ≠ b →
      ¬ InRange (b.at tb).1 (b.at tb).2 c.X.it := fun hb hne ↦
    obj_disjoint hl (setupObj_in hI it_in) (setupObj_in hI hb) hne hc.itSelf
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases hx with hx | hx | hx
    · exact dit top_in nofun (top_byte hx)
    · exact dit pool_in nofun (pool_byte hx)
    · exact dit panic_in nofun hx
  · rw [hc.cell] at hx
    exact dit worker_in it_worker hx

/-- **The scratch's line is off the other shared bytes.** -/
theorem HeadCold.lineOff (hc : HeadCold I K c σ tb off line d) (h : ColdAt I rt σ tb off line d)
    (hI : setupImage.Sub I) (hq : InRange (lineBlock line).1 (lineBlock line).2 q) : ¬ PubBytes c.X.it c.X.cell q := by
  have reg : ∀ {o : Obj}, o ∈ setupObjs → InRange (o.at tb).1 (o.at tb).2 q → False := fun ho hin ↦
    (cold_line h hq).2.2.2 ⟨_, Obj.region (setupObj_in hI ho), hin⟩
  rintro ((hx | hx | hx) | hx | hx)
  · exact reg top_in (top_byte hx)
  · exact reg pool_in (pool_byte hx)
  · exact reg panic_in hx
  · rw [hc.it] at hx
    exact reg it_in hx
  · rw [hc.cell] at hx
    exact reg worker_in hx

/-- **The job's vtable at the head**: its `call` slot, off the stack, the shared bytes and the runtime. -/
theorem HeadCold.vtAt (hc : HeadCold I K c σ tb off line d) (h : ColdAt I rt σ tb off line d) (hl : ImageLink I tb)
    (hI : setupImage.Sub I) : VtableSlotAt d.dmem (addrOf K.vt) vtableCall (Kraken.label! K.tramp) ∧
      ∀ i < 8, ¬ K.Stk c (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) ∧
        ¬ SharedU c line (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) ∧
        ¬ σ.own (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) := by
  have hvtf : (addrOf K.vt + BitVec.ofNat 64 vtableCall, 8) ∈ imageRegions I tb := fixed_region (slot_fixed hc.vtSlot)
  refine ⟨⟨h.file.slot (K.vt, vtableCall, K.tramp) hc.vtSlot, hc.vtNw⟩, fun i hi ↦ ?_⟩
  have hvb : InRange (addrOf K.vt + BitVec.ofNat 64 vtableCall) 8
      (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi
  refine ⟨fun hs ↦ (hc.stk _ hs).2.1 ⟨_, hvtf, hvb⟩, fun hx ↦ ?_, ((h.image _ hvtf).2 _ hvb).1⟩
  rcases hc.shared hx with hx | ⟨o, ho, hin⟩
  · exact (cold_line h hx).2.2.2 ⟨_, hvtf, hvb⟩
  · exact (hc.obj h hl hI (pub_sub o ho) hin).2.2.2.2 i hi rfl

/-- **The shared bytes at the head**: data memory, none of the runtime's, of no GOT slot, off the call's stack. -/
theorem HeadCold.sharedOk (hc : HeadCold I K c σ tb off line d) (h : ColdAt I rt σ tb off line d) (hl : ImageLink I tb)
    (hI : setupImage.Sub I) (hq : SharedU c line q) :
    (d.dmem.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ K.Stk c q := by
  rcases hc.shared hq with hx | ⟨o, ho, hin⟩
  · obtain ⟨h1, h2, h3, -⟩ := cold_line h hx
    exact ⟨h1, h2, h3, fun hs ↦ (hc.stk q hs).2.2.1 hx⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := hc.obj h hl hI (pub_sub o ho) hin
    exact ⟨h1, h2, h3, h4⟩

/-- **The head's facts in a process with no pool.** -/
theorem headInvT_of_cold (h : ColdAt I c.rt σ tb off line d) (hl : ImageLink I tb) (hI : setupImage.Sub I)
    (hc : HeadCold I K c σ tb off line d) (hit : WordAt d.dmem c.X.it 1 0)
    (ht : WordAt d.dmem (addrOf topologyLabel + 16#64) 4 3) :
    HeadInvT K c σ line (InStatics (topoStatics tb)) d := by
  have hpool : (addrOf poolLabel, 16) ∈ imageRegions I tb := Obj.region (setupObj_in hI pool_in)
  have htop : (addrOf topologyLabel, 24) ∈ imageRegions I tb := Obj.region (setupObj_in hI top_in)
  have hpan : (addrOf globalPanicCountLabel, 8) ∈ imageRegions I tb := Obj.region (setupObj_in hI panic_in)
  have hscr : ∀ q, InRange (scratchCell (c.X.tbs 0) c.X.off) scratchCellBytes q → ¬ K.Stk c q ∧ q ≠ c.X.it := fun q hq ↦
    ⟨(hc.obj h hl hI scr_in (hc.scr h hq)).2.2.2.1, fun e ↦
      obj_disjoint hl (setupObj_in hI scr_in) (setupObj_in hI it_in) scr_it (hc.scr h hq) (e ▸ hc.itSelf)⟩
  have hcw : WordAt d.dmem c.X.cell 8 0 := by rw [hc.cell]; exact h.worker
  exact
    { fr := hc.fr
      stkMapped := hc.mapped
      stackX := fun q hs hx ↦ (hc.sharedOk h hl hI hx).2.2.2 hs
      stkOwn := fun q hs ↦ (hc.stk q hs).1
      stkGot := fun l hl' i hi hs ↦ (hc.stk _ hs).2.2.2 l hl' i hi (inRange_self _)
      rt := h.run
      inTask := hit
      cellW := hcw
      w0 := hc.w0
      poolNw := hl.noWrap hpool
      panicNw := hl.noWrap hpan
      itStatics := (hc.itOff hl hI).1
      itCell := (hc.itOff hl hI).2
      tls := hc.tls h
      scr := hscr
      own := fun q hq ↦ ⟨(hc.sharedOk h hl hI hq).2.1, fun _ ↦ (hc.sharedOk h hl hI hq).2.2.1⟩
      itGot := (hc.obj h hl hI it_in hc.itSelf).2.2.1
      mapped := fun q hq ↦ (hc.sharedOk h hl hI hq).1
      lineApart := fun q hq ↦ hc.lineOff h hI hq
      vt := hc.vtAt h hl hI
      uninit := h.once
      noPanic := h.panic
      poolMap := (h.image _ hpool).1
      poolGot := hl.got hpool
      poolOwn := fun q hq ↦ ((h.image _ hpool).2 q hq).1
      poolOff := fun q hq ↦ hc.poolOff h hl hI hq
      topo := ⟨3, ht, by decide⟩
      topoMap := (h.image _ htop).1
      topoNw := hl.noWrap htop
      topoGot := hl.got htop
      topoOff := fun q hq ↦ hc.topoOff h hl hI hq }

/-- **From the head to a call that the site makes the state stays**: the site's code writes its stack and `IN_TASK`. The
other bytes of the image are the same. -/
theorem HeadCold.at_call (hc : HeadCold I K c σ tb off line d) (h : ColdAt I rt σ tb off line d) (hl : ImageLink I tb)
    (hI : setupImage.Sub I) {m : MachineData} (hk : Kept d.dmem m.dmem)
    (hso : SameOutside d.dmem m.dmem fun q ↦ K.Stk c q ∨ q = c.X.it) : ColdAt I rt σ tb off line m ∧
      ∀ q, InRange (addrOf topologyLabel) 24 q → m.dmem.get? q = d.dmem.get? q := by
  have hit := hc.obj h hl hI it_in hc.itSelf
  -- a byte of a GOT slot is of no byte apart from the slots
  have got : ∀ {l : Label}, l ∈ runtimeSyms → ∀ {q}, InRange (gotAddr l) 8 q → ¬ GotApart q 1 := fun hl' q hq hg ↦ by
    refine hg _ hl' _ hq ?_
    rw [add_off]
    exact inRange_self _
  have hag : ∀ q, σ.own q ∨ (InRegions (imageRegions I tb) q ∧ q ≠ tb + addrOf inTaskDtpoffLabel) ∨
      (∃ l ∈ runtimeSyms, InRange (gotAddr l) 8 q) → m.dmem.get? q = d.dmem.get? q := fun q hq ↦ hso q fun hx ↦ by
    rcases hx with hs | rfl
    · obtain ⟨h1, h2, -, h4⟩ := hc.stk q hs
      rcases hq with hq | ⟨hq, -⟩ | ⟨l, hl', hq⟩
      · exact h1 hq
      · exact h2 hq
      · exact got hl' hq h4
    · rcases hq with hq | ⟨-, hq⟩ | ⟨l, hl', hq⟩
      · exact hit.2.1 hq
      · exact hq hc.it
      · exact got hl' hq hit.2.2.1
  refine ⟨h.same hl hI hk hag fun q hq ↦ ?_, fun q hq ↦ hag _ (.inr (.inl
    ⟨⟨_, Obj.region (setupObj_in hI top_in), hq⟩, fun e ↦ ?_⟩))⟩
  · have hn := h.hole q hq
    rw [hso q fun hx ↦ hx.elim (fun hs ↦ not_none_of_some (hc.mapped q hs) hn) fun e ↦
      not_none_of_some hit.1 (e ▸ hn)]
    exact hn
  · refine obj_disjoint hl (setupObj_in hI top_in) (setupObj_in hI it_in) nofun hq ?_
    rw [e, ← hc.it]
    exact hc.itSelf

/-- **The stack of a call that the site makes.** -/
theorem HeadCold.stack (hc : HeadCold I K c σ tb off line d) {S : Nat} (hS : S + 8 ≤ c.S) {m : MachineData}
    (hk : Kept d.dmem m.dmem) (hr : rspOf m = c.base + 8#64) (hdf : m.df = false) : SetupStack I S σ tb line m := by
  have hs : ∀ {q}, scratchRet m S q → K.Stk c q := fun hq ↦ scratchRet_stk hc.fr hr hS hq
  refine ⟨stackOk_of hc.fr hr hS fun q hq ↦ hk q (hc.mapped q hq), fun q hq ↦ ?_, fun l hl i hi hq ↦ ?_, hdf, ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := hc.stk q (hs hq)
    exact ⟨h1, h2, h3⟩
  · exact (hc.stk _ (hs hq)).2.2.2 l hl i hi (inRange_self _)
  · have := hc.fr.top; have := hc.fr.f24; have := hc.fr.al
    rw [hr, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega

/-- **The state at the call of `TOPOLOGY`'s setup.** -/
theorem coldCall_of_head (h : ColdAt I rt σ tb off line d) (hl : ImageLink I tb) (hI : setupImage.Sub I)
    (hc : HeadCold I K c σ tb off line d) (ht : WordAt d.dmem (addrOf topologyLabel + 16#64) 4 3) {S : Nat}
    (hS : S + 8 ≤ c.S) {m : MachineData} (hk : Kept d.dmem m.dmem)
    (hso : SameOutside d.dmem m.dmem fun q ↦ K.Stk c q ∨ q = c.X.it) (hr : rspOf m = c.base + 8#64) :
    ColdCall I rt S tb off line σ m := by
  obtain ⟨h1, h2⟩ := hc.at_call h hl hI hk hso
  refine ⟨h1, ht.of_agree fun i hi ↦ h2 _ ?_, fun q hq ↦
    ⟨(hc.stk q (scratchRet_stk hc.fr hr hS hq)).2.1, (hc.stk q (scratchRet_stk hc.fr hr hS hq)).2.2.1⟩⟩
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ProverAsm.Runtime.add_ofNat_add]
  exact ProverAsm.Runtime.inRange_add (show 16 + i < 24 by omega)

/-- **What `POOL`'s setup asks at the head**, in a process with no pool with `TOPOLOGY` detected. -/
theorem poolSetupHead_of_cold (h : ColdAt I c.rt σ tb off line d) (hl : ImageLink I tb) (hI : setupImage.Sub I)
    (hc : HeadCold I K c σ tb off line d) (ht : TopologyAt c.X.T d.dmem) (hT : c.X.T < 2 ^ 64) :
    PoolSetupHead K c σ line d where
  pre S m hS hk hso hr hdf := by
    obtain ⟨h1, h2⟩ := hc.at_call h hl hI hk hso
    rw [hc.main, hc.offE]
    exact poolPre_of_cold h1 hl (hc.stack hS hk hr hdf) hI (ProverX64V3Clmul.Runtime.TopologyAt.of_agree ht
      fun i hi ↦ h2 _ (top_byte (ProverAsm.Runtime.inRange_add hi))) hT
  cell0 := by rw [hc.main, hc.cell]
  stdOff _ q hq := by
    rw [h.main, spawnStatics_eq] at hq
    obtain ⟨o, ho, hin⟩ := inStatics_objs hq
    have hs := spawn_in o ho
    obtain ⟨n1, n2, n3, n4⟩ := spawn_off o ho
    obtain ⟨-, -, -, o4, o5⟩ := hc.obj h hl hI hs hin
    have dis : ∀ {b : Obj}, b ∈ setupObjs → o ≠ b → ¬ InRange (b.at tb).1 (b.at tb).2 q := fun hb hne ↦
      obj_disjoint hl (setupObj_in hI hs) (setupObj_in hI hb) hne hin
    exact ⟨o4, fun e ↦ dis it_in n1 (e ▸ hc.itSelf), fun hx ↦ dis worker_in n2 (by rw [hc.cell] at hx; exact hx),
      fun hx ↦ dis top_in n3 (top_byte hx),
      fun hx ↦ (cold_line h hx).2.2.2 ⟨_, Obj.region (setupObj_in hI hs), hin⟩, fun hx ↦ dis scr_in n4 (hc.scr h hx), o5⟩

/-- **The head's data after `TOPOLOGY`'s setup is in the cold state again**, `TOPOLOGY` detected. -/
theorem TopoHead.cold (h : ColdAt I c.rt σ tb off line d) (hl : ImageLink I tb) (hI : setupImage.Sub I)
    (hc : HeadCold I K c σ tb off line d) {σ' : RtState} {T : Nat} {d1 : MachineData}
    (hT : TopoHead K c σ line (InStatics (topoStatics tb)) d σ' T d1) :
    ColdAt I c.rt σ' tb off line d1 ∧ HeadCold I K (topoCtx c T) σ' tb off line d1 ∧
      PoolSetupHead K (topoCtx c T) σ' line d1 := by
  have hdt : TopologyAt T d1.dmem := hT.inv.pub.topo
  have hit1 : (d1.dmem.get? c.X.it).isSome := BarFix.mapped hT.inv.pub.inTask.1 (inRange_self _)
  obtain ⟨S, m, m', hS, hr, hdf, hk, hso, ⟨hp, hg, hlv, -, hlt, hh, hn, hstd, hrnd⟩, hd⟩ := hT.post
  have hm := (hc.at_call h hl hI hk hso).1
  have hs := hc.stack hS hk hr hdf
  have hk' : SetupKept S σ σ' tb (.static (topologyLabel, 24) :: topoObjs) m m' :=
    .of_post hp rfl (fun q hq ↦ hq.elim (fun hq ↦ ⟨_, List.mem_cons_self, hq⟩) fun hq ↦ by
      rw [topoStatics_eq] at hq
      obtain ⟨o, ho, hin⟩ := inStatics_objs hq
      exact ⟨o, List.mem_cons_of_mem _ ho, hin⟩) hg hn hlv hh
  have h1 : ColdAt I c.rt σ' tb off line m' := hm.after_topology hl hs hI hp hk' (h.main ▸ hstd) hrnd
  have hiti : InRegions (imageRegions I tb) c.X.it := ⟨_, Obj.region (setupObj_in hI it_in), hc.itSelf⟩
  obtain ⟨hits, hito, hitg⟩ : (m'.dmem.get? c.X.it).isSome ∧ ¬ σ'.own c.X.it ∧ GotApart c.X.it 1 := by
    obtain ⟨r, hr', hin⟩ := hiti
    exact ⟨BarFix.mapped (h1.image r hr').1 hin, ((h1.image r hr').2 _ hin).1, (hl.got hr').at_byte hin⟩
  have h2 : ColdAt I c.rt σ' tb off line d1 := by
    refine h1.same hl hI (fun q hq ↦ ?_) (fun q hq ↦ hd q fun e ↦ ?_) fun q hq ↦ ?_
    · by_cases e : q = c.X.it
      · exact e ▸ hit1
      · rwa [hd q e]
    · subst e
      rcases hq with hq | ⟨-, hq⟩ | ⟨l, hl', hq⟩
      · exact hito hq
      · exact hq hc.it
      · refine hitg _ hl' _ hq ?_
        rw [add_off]
        exact inRange_self _
    · have hx := h1.hole q hq
      rw [hd q fun e ↦ not_none_of_some hits (e ▸ hx)]
      exact hx
  have hc2 : HeadCold I K (topoCtx c T) σ' tb off line d1 :=
    { it := hc.it
      cell := hc.cell
      main := hc.main
      offE := hc.offE
      w0 := hc.w0
      fr := hT.inv.fr
      mapped := hT.inv.stkMapped
      stk := fun q hq ↦ ⟨hT.inv.stkOwn q hq, (hc.stk q hq).2⟩
      vtSlot := hc.vtSlot
      vtNw := hc.vtNw }
  exact ⟨h2, hc2, poolSetupHead_of_cold (c := topoCtx c T) h2 hl hI hc2 hdt hlt⟩

end

section
variable [Host] {I : Image} {rt : Runtime} {tb : BitVec 64} {off S : Nat} {line : BitVec 64 × Nat}

/-- **`TOPOLOGY`'s setup in a process with no pool**, from the trusted `TopologyInitSpec`. -/
theorem topoInitIn_at (hdk : DfKept) (hspec : TopologyInitSpec rt S tb) (hl : ImageLink I tb)
    (hI : setupImage.Sub I) :
    TopoInitIn (TopologyInitEnd AtStop rt) rt S (ColdCall I rt S tb off line) (InStatics (topoStatics tb)) := fun σ ↦ by
  rintro m ⟨h1, -, -, -, -, hdf, hal, h, ht, hs⟩
  have hS : SetupStack I S σ tb line m := ⟨h1.1, fun q hq ↦ ⟨h1.2.2.2.1 q hq, hs q hq⟩, h1.2.2.2.2.2, hdf, hal⟩
  have hp := topologyPre_of_cold h hl hS hI (.inl ht)
  obtain rfl := h.main
  refine (Eventually.dfKept hdk (hspec σ m hp)).mono fun _ h' ↦ h'.1.imp_left ?_
  rintro ⟨hpc, hsp, σ', T, hpost⟩
  exact ⟨hpc, hsp, ⟨σ', T, hpost⟩, h'.2.trans hdf⟩

/-- **`TOPOLOGY`'s setup in a process with no pool**, from its contract with the flag. -/
theorem topoInitIn_of_df (hspec : Topo.TopologyInitDfIn (TopologyInitEnd AtStop rt) rt S tb) (hl : ImageLink I tb)
    (hI : setupImage.Sub I) :
    TopoInitIn (TopologyInitEnd AtStop rt) rt S (ColdCall I rt S tb off line) (InStatics (topoStatics tb)) := fun σ ↦ by
  rintro m ⟨h1, -, -, -, -, hdf, hal, h, ht, hs⟩
  have hS : SetupStack I S σ tb line m := ⟨h1.1, fun q hq ↦ ⟨h1.2.2.2.1 q hq, hs q hq⟩, h1.2.2.2.2.2, hdf, hal⟩
  have hp := topologyPre_of_cold h hl hS hI (.inl ht)
  obtain rfl := h.main
  refine (hspec σ m hp).mono fun _ h' ↦ h'.imp ?_ id
  rintro ⟨hpc, hsp, σ', T, a, b, c, d, e, f, g, u, v, hd⟩
  exact ⟨hpc, hsp, ⟨σ', T, a, b, c, d, e, f, g, u, v⟩, hd⟩

/-- **`TOPOLOGY`'s setup in a process with no pool**, its stops in `Stp`. -/
theorem SetupStops.topoCold {Stp : MachineState → Prop} (h : SetupStops Stp rt tb off) (hbS : rt.budget ≤ S) (hdk : Topo.TopologyInitDfIn (TopologyInitEnd AtStop rt) rt S tb) (hspec : TopologyInitSpec rt S tb)
    (hl : ImageLink I tb) (hI : setupImage.Sub I) : TopoInitIn Stp rt S (ColdCall I rt S tb off line) (InStatics (topoStatics tb)) :=
  h.topo hbS (fun σ m ⟨h1, _, _, _, _, hdf, hal, h, ht, hs⟩ ↦ by
    have hS : SetupStack I S σ tb line m := ⟨h1.1, fun q hq ↦ ⟨h1.2.2.2.1 q hq, hs q hq⟩, h1.2.2.2.2.2, hdf, hal⟩
    obtain ⟨-, p1, -, -, p2, -, p3, p4, p5, p6, p7, p8, p9, p10, p11, -, -⟩ := topologyPre_of_cold h hl hS hI (.inl ht)
    obtain rfl := p1
    exact ⟨rfl, fun p hp ↦ (p2 p hp).2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩) hspec (topoInitIn_of_df hdk hl hI)

/-- **`TOPOLOGY`'s setup in a process with no pool**, its stops in `ColdStop`. -/
theorem topoInitIn_of_cold (hdk : DfKept) (hspec : TopologyInitSpec rt S tb) (hl : ImageLink I tb)
    (hI : setupImage.Sub I) :
    TopoInitIn (ColdStop rt) rt S (ColdCall I rt S tb off line) (InStatics (topoStatics tb)) :=
  fun σ ↦ callOrStop_cold (topoInitIn_at hdk hspec hl hI σ)

end

end

#guard_axioms headInvT_of_cold
#guard_axioms coldCall_of_head
#guard_axioms SetupStops.topoCold
#guard_axioms topoInitIn_of_cold
#guard_axioms TopoHead.cold

end ProverX64V3Clmul.DispKit
