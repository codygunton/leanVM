module

public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Execute.ExecOnce.Image
import ProverX64V3Clmul.Execute.SegRun.WriteSafe
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Runtime.Ranges
import ProverAsm.Heavy

/-!
# `segments::run`'s read-only data at a call (x86-64)

`RoHere` says where the read-only regions lie at the call: off its stack, and no byte the runtime's, written by the
run, `TABLE`'s or in a live block. From it and `SegRunImage` (their bytes) come the clauses of `SegRunPre` on the
read-only data: `roTable`, `constsTable`, `ro`, `consts`, `errConsts`, `runRo`, `segRo`, `segPools`, `empty`,
`emptyLive`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints (babyTable)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem

@[expose] public section

/-- **Where the read-only regions lie at the call from `m`**, the runtime at `σ` and `TABLE` at `tb`: data memory, off
the stack (`n` bytes below RSP, and the return address), no byte the runtime's, written by the run, `TABLE`'s or in a
live block. The slot of `__errno_location` is itself a GOT slot, so `got` is of the other regions. -/
structure RoHere [Host] (σ : RtState) (n : Nat) (bl : List Region) (tb : Option GPowHdr) (m : MachineData) : Prop where
  mapped : ∀ r ∈ segRunImageRegions, Mapped m.dmem r.1 r.2
  noWrap : ∀ r ∈ segRunImageRegions, NoWrap r.1 r.2
  stack : ∀ r ∈ segRunImageRegions, Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 n) (n + 8)
  own : ∀ p, InRegions segRunImageRegions p → ¬ σ.own p
  written : ∀ p, InRegions segRunImageRegions p → ¬ WalkW m bl p
  table : ∀ p, InRegions segRunImageRegions p → ¬ TableMem tb p
  live : ∀ p, InRegions segRunImageRegions p → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 p
  got : ∀ r ∈ segRunRoRegions ++ SegWalk.segPoolRegions, GotApart r.1 r.2

/-- The links' table at `ma`, where empty, points at the static group. -/
def LinksStatic [Kraken.Labels] (d : DataMem) (ma : BitVec 64) : Prop :=
  ∀ ctrl : BitVec 64, WordAt d (ma + 696#64) 8 ctrl.toNat → WordAt d (ma + 704#64) 8 0 →
    ctrl = addrOf SegRun.Args.emptyGroupLabel

end

public section

section parts
variable [Kraken.Labels] {r : Region}

theorem mem_roData (h : r ∈ roData) : r ∈ segRunImageRegions := by
  simp only [segRunImageRegions, List.mem_append]; tauto

theorem mem_constRegs (h : r ∈ constRegs) : r ∈ segRunImageRegions := by
  simp only [segRunImageRegions, List.mem_append]; tauto

theorem mem_errConst (h : r ∈ errConstRegions) : r ∈ segRunImageRegions := by
  simp only [segRunImageRegions, List.mem_append]; tauto

theorem mem_runRo (h : r ∈ ProverAsm.Statement.tableRegions runRoData) : r ∈ segRunImageRegions := by
  simp only [segRunImageRegions, List.mem_append]; tauto

theorem mem_segRo (h : r ∈ segRunRoRegions) : r ∈ segRunImageRegions := by
  simp only [segRunImageRegions, List.mem_append]; tauto

theorem mem_segPool (h : r ∈ SegWalk.segPoolRegions) : r ∈ segRunImageRegions := by
  simp only [segRunImageRegions, List.mem_append]; tauto

omit [Kraken.Labels] in
private theorem pos_of_all {rs : List Region} (h : rs.all (fun r ↦ decide (0 < r.2)) = true) : ∀ r ∈ rs, 0 < r.2 :=
  fun r hr ↦ of_decide_eq_true (List.all_eq_true.mp h r hr)

/-- No read-only region is empty. -/
theorem image_pos : ∀ r ∈ (segRunImageRegions : List Region), 0 < r.2 := by
  intro r hr
  simp only [segRunImageRegions, List.mem_append] at hr
  rcases hr with (((h | h) | h) | h) | (h | h)
  · exact pos_of_all rfl r h
  · exact pos_of_all rfl r h
  · exact errConstRegion_pos r h
  · exact pos_of_all rfl r h
  · exact pos_of_all rfl r h
  · exact pos_of_all rfl r h

theorem emptyGroup_mem : (addrOf SegRun.Args.emptyGroupLabel, 16) ∈ segRunRoRegions := by
  unfold segRunRoRegions
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr
    ⟨(SegRun.Args.emptyGroupLabel, List.replicate 16 HashTable.ctrlEmpty), List.mem_cons_self, rfl⟩))

end parts

variable [Host] {σ : RtState} {n S : Nat} {bl : List Region} {tb : Option GPowHdr} {m : MachineData}
  {E : DispatchEnv} {K : MemWalkKit}

theorem mem_byte {rs : List Region} (hs : ∀ r ∈ rs, r ∈ segRunImageRegions) {p : BitVec 64}
    (hp : InRegions rs p) : InRegions segRunImageRegions p :=
  let ⟨r, hr, hq⟩ := hp
  ⟨r, hs r hr, hq⟩

theorem region_byte {r : Region} (hr : r ∈ segRunImageRegions) {i : Nat} (hi : i < r.2) :
    InRegions segRunImageRegions (r.1 + BitVec.ofNat 64 i) :=
  ⟨r, hr, ProverAsm.Runtime.inRange_add hi⟩

namespace RoHere

/-- A read-only region is apart from a range none of its bytes lies in. -/
theorem apart_of (h : RoHere σ n bl tb m) {r b : Region} (hr : r ∈ segRunImageRegions) (hb : 0 < b.2)
    (hn : ∀ p, InRegions segRunImageRegions p → ¬ InRange b.1 b.2 p) : Apart r.1 r.2 b.1 b.2 :=
  have _ := h.noWrap r hr
  Apart.symm' (ProverAsm.Runtime.apart_of_bytes hb (image_pos r hr) fun _ hi ↦ hn _ (region_byte hr hi))

/-- **Read-only regions are off `TABLE`** and the blocks of the table built. -/
theorem offTable (h : RoHere σ n bl tb m) (hT : DlogTableAt σ m.dmem tb) (hM : LiveMapped σ m.dmem)
    {rs : List Region} (hs : ∀ r ∈ rs, r ∈ segRunImageRegions) : OffTable tb rs := fun r hr ↦ by
  refine ⟨h.apart_of (b := (addrOf tableLabel, tableBytes)) (hs r hr) (Nat.zero_lt_succ 663) fun p hp hq ↦
    h.table p hp (.inl hq), fun hb e b hbm ↦ ?_⟩
  subst e
  obtain ⟨-, -, -, -, -, -, -, hl, -⟩ := hT
  exact h.apart_of (hs r hr) (hM b (hl b hbm).1).2.2.2.2.1 fun p hp hq ↦ h.table p hp (.inr ⟨hb, rfl, b, hbm, hq⟩)

theorem area (h : RoHere σ n bl tb m) {r : Region} (hr : r ∈ segRunImageRegions) : ConstArea σ m n r.1 r.2 :=
  ⟨h.noWrap r hr, h.stack r hr, fun _ hi ↦ h.own _ (region_byte hr hi)⟩

/-- `SegRunPre.ro`. -/
theorem ro (h : RoHere σ n bl tb m) : ∀ r ∈ roData, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧
    Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 n) (n + 8) ∧ ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i) :=
  fun r hr ↦ ⟨h.mapped r (mem_roData hr), h.area (mem_roData hr)⟩

/-- `SegRunPre.consts`. -/
theorem consts (h : RoHere σ n bl tb m) (hI : SegRunImage m.dmem) : HintsConsts σ m n ∧ VtableAt m.dmem ∧
    VtableOffStack σ m n ∧ ConstsOffTable := by
  have hv : (addrOf vtableLabel + 32#64, 8) ∈ (constRegs : List Region) := by simp [constRegs]
  have hf : (addrOf Field.Inv.frobLabel, 6144) ∈ (constRegs : List Region) := by simp [constRegs]
  have he : (errnoSlot, 8) ∈ (constRegs : List Region) := by simp [constRegs]
  have hl : ∀ l ∈ lookupLabels, (addrOf l, 16) ∈ (constRegs : List Region) := fun l hl ↦
    List.mem_append_left _ (List.mem_map_of_mem hl)
  refine ⟨⟨fun l hm ↦ ⟨(hI.lookups l hm).1, (hI.lookups l hm).2, h.area (mem_constRegs (hl l hm))⟩,
    ⟨hI.frob, ⟨h.mapped _ (mem_constRegs he), h.area (mem_constRegs he)⟩, ?_⟩, h.area (mem_constRegs hf)⟩,
    hI.vtable, h.area (mem_constRegs hv), hI.constsOffTable⟩
  exact Apart.symm' (h.apart_of (b := (addrOf tableLabel, tableBytes)) (mem_constRegs he) (Nat.zero_lt_succ 663)
    fun p hp hq ↦ h.table p hp (.inl hq))

/-- `SegRunPre.errConsts`. -/
theorem errConsts (h : RoHere σ n bl tb m) (hI : SegRunImage m.dmem) (hT : DlogTableAt σ m.dmem tb)
    (hM : LiveMapped σ m.dmem) (hK : ∀ p, InRegions segRunImageRegions p → ¬ K.reads p) :
    ErrConstsAt σ m n ∧ OffTable tb errConstRegions ∧
      ∀ p, InRegions errConstRegions p → ¬ WalkW m bl p ∧ ¬ K.reads p :=
  ⟨⟨hI.errBytes, fun _ hr ↦ h.area (mem_errConst hr)⟩, h.offTable hT hM fun _ hr ↦ mem_errConst hr, fun p hp ↦
    have hp' := mem_byte (fun _ hr ↦ mem_errConst hr) hp
    ⟨h.written p hp', hK p hp'⟩⟩

/-- `SegRunPre.runRo`. -/
theorem runRo (h : RoHere σ n bl tb m) (hI : SegRunImage m.dmem)
    (hE : ∀ p, InRegions segRunImageRegions p → ¬ E.writes m p) :
    ProverAsm.Statement.TablesAt m n runRoData ∧ NotOwned σ (ProverAsm.Statement.tableRegions runRoData) ∧
      ∀ p, InRegions (ProverAsm.Statement.tableRegions runRoData) p → ¬ WalkW m bl p ∧ ¬ TableMem tb p ∧
        ¬ E.writes m p :=
  ⟨fun t ht ↦
    have hr := mem_runRo (List.mem_map_of_mem ht)
    ⟨hI.runRo t ht, h.mapped _ hr, h.noWrap _ hr, h.stack _ hr⟩,
  fun p hp ↦ h.own p (mem_byte (fun _ hr ↦ mem_runRo hr) hp), fun p hp ↦
    have hp' := mem_byte (fun _ hr ↦ mem_runRo hr) hp
    ⟨h.written p hp', h.table p hp', hE p hp'⟩⟩

/-- `RoPlaced` of the regions with `got`: the second parts of `SegRunPre.segRo` and `segPools`. -/
theorem placed (h : RoHere σ (S + segRunFrame) bl tb m) (hs : NoWrap (rspOf m - BitVec.ofNat 64 (S + segRunFrame))
      (S + segRunFrame + 8)) (hE : ∀ p, InRegions segRunImageRegions p → ¬ E.writes m p ∧ ¬ E.reads m p)
    {rs : List Region} (hr : ∀ r ∈ rs, r ∈ segRunRoRegions ++ SegWalk.segPoolRegions) :
    RoPlaced E S σ bl tb m rs := fun r hm ↦
  have hg := hr r hm
  have hi : r ∈ segRunImageRegions := (List.mem_append.mp hg).elim mem_segRo mem_segPool
  ⟨h.mapped r hi, h.noWrap r hi, h.got r hg, fun _ hlt ↦
    have hp := region_byte hi hlt
    ⟨Apart.not_inRange (h.stack r hi) (h.noWrap r hi) hs hlt, h.own _ hp, h.written _ hp, h.table _ hp, (hE _ hp).1,
      (hE _ hp).2, h.live _ hp⟩⟩

/-- **The static empty group**: `SegRunPre.empty` (`rs` the objects, the stack and `bl`) and `emptyLive`. -/
theorem emptyGroup (h : RoHere σ n bl tb m) (hI : SegRunImage m.dmem) {ma : BitVec 64} (hL : LinksStatic m.dmem ma)
    {rs : List Region} (hrs : ∀ r ∈ rs, r = (rspOf m - BitVec.ofNat 64 n, n + 8) ∨
      (0 < r.2 ∧ ∀ p, InRegions segRunImageRegions p → ¬ InRange r.1 r.2 p)) : EmptyGroupOk σ m.dmem ma rs := by
  intro ctrl h1 h2
  obtain rfl := hL ctrl h1 h2
  have hg := emptyGroup_mem
  have hm := mem_segRo hg
  refine ⟨h.noWrap _ hm, (hI.segRo.2.2.1 _ List.mem_cons_self).1, fun p ⟨r, hr, hq⟩ ↦ ?_,
    ⟨h.got _ (List.mem_append_left _ hg), rfl⟩, fun r hr ↦ ?_⟩
  · rw [List.mem_singleton] at hr
    exact h.own p ⟨_, hm, hr ▸ hq⟩
  · rcases hrs r hr with rfl | ⟨h0, h3⟩
    · exact h.stack _ hm
    · exact h.apart_of hm h0 h3

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.RoHere.consts
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.RoHere.errConsts
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.RoHere.runRo
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.RoHere.placed
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.RoHere.emptyGroup

end RoHere

end

end ProverX64V3Clmul.Execute.ExecOnce
