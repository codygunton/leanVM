module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Contract
public import ProverAsm.Model.Hints.Equiv
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Rt
public import ProverX64V3Clmul.Execute.SegWalk.Locals
public import ProverX64V3Clmul.Execute.SegWalk.Op
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# Code on a segment's machine after a step (x86-64)

`SegOn.of_step`: code on the segment's machine (`SegOn`, `Execute/SegWalk/Held.lean`) that has run
a step (`SegStep`, `Execute/SegWalk/Step.lean`: a call on the segment, its own writes, or several),
at the same RSP, is again on the machine the step left, with the same stack: a second call on the
segment gets its `SegCallPre` from the first's `SegCallPost`.

What the step did not write is kept; the read-only data the calls read (`RoByte`: the module's
constants, `TABLE`'s closure's vtable word, `over`'s and `link`'s pools, the cache insert's) must
lie outside the step's own writes `W`; it lies off `TABLE` (`SegOn.ro_table`, from
`ConstsOffTable`, the built table's `ConstsOff`, `vtableOff` and `poolsOff`). A new block (the
segment's or `TABLE`'s) was handed out off the call's stack; an empty table's static group is an
old one (`SegStep.empty`).

`OffTable.of_step`: a region off `TABLE` stays off it (the pools, `poolsOff`). `FrameOk.of_step`:
the loop's frame and the lookups off `TABLE` carry over a step.

Each is proved for an opcode handler's run (`OpStep`, `Op.lean`), which also swaps the rows'
blocks `rb` for `rb'` as it does the segment's: the read-only data and the stack lie off `rb`. The
`SegStep` versions are the instance with no rows' blocks (`SegStep.toOpStep`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow babyTable)

@[expose] public section

/-- A byte of the read-only data the segment's calls read: the module's constants (`ConstByte`),
`TABLE`'s closure's vtable word, `over`'s and `link`'s pools (`poolRegions`), the cache insert's
(`cachePools`). -/
def RoByte [Kraken.Labels] (p : BitVec 64) : Prop :=
  ConstByte p ∨ InRange (addrOf vtableLabel + 32#64) 8 p ∨ InRegions poolRegions p ∨
    InRegions (HashTable.poolRegions cachePools) p ∨ InRegions (HashTable.poolRegions segConsts) p

/-- **The blocks of the baby table are not empty**: the strides' (capacity not zero) and the two
indices' (a power of two of slots). -/
theorem tableBlocks_pos {d : DataMem} {a : BitVec 64} {x : GPowHdr}
    (hG : GPowAt d a x babyTable) : ∀ b ∈ x.blocks babyTable, 0 < b.2 := by
  have hinv := (ProverAsm.Model.Hints.GPow.dense_spec (upto := 2 ^ 17 - 1)
    (by rw [ProverAsm.Model.Hints.maxIndex_eq]; omega)).1
  rw [← ProverAsm.Model.Hints.babyTable_def] at hinv
  obtain ⟨e1, -, hs1⟩ := hinv.index_wf.pow
  obtain ⟨e2, -, hs2⟩ := hinv.coarse_wf.pow
  have hcap : x.cap.toNat ≠ 0 := fun h0 ↦ hG.2.1 (BitVec.eq_of_toNat_eq (by simp [h0]))
  have p1 := Nat.two_pow_pos e1
  have p2 := Nat.two_pow_pos e2
  intro b hb
  simp only [GPowHdr.blocks, IndexHdr.blocks, List.cons_append, List.mem_cons,
    List.nil_append, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

/-- The rows' blocks are not empty. -/
theorem rowBlocks_pos {rs : Nat → RowTable} {b : Region} (hb : b ∈ rowBlocks rs) :
    0 < b.2 := by
  simp only [rowBlocks, RowTable.blocks, List.mem_flatMap, List.mem_range, List.mem_append,
    VecHdr.block] at hb
  have hr : ∀ t, 0 < rowBytes t := fun t ↦ by unfold rowBytes; split <;> decide
  obtain ⟨t, -, hb | ⟨ch, -, hb⟩⟩ := hb
  · split at hb
    · cases hb
    · next hc =>
      simp only [List.mem_singleton] at hb
      subst hb
      have : ¬ (_ : BitVec 64).toNat = 0 := fun e ↦ hc (BitVec.eq_of_toNat_eq (by simpa using e))
      dsimp only
      omega
  · split at hb
    · cases hb
    · next hc =>
      simp only [List.mem_singleton] at hb
      subst hb
      have : ¬ (_ : BitVec 64).toNat = 0 := fun e ↦ hc (BitVec.eq_of_toNat_eq (by simpa using e))
      have := hr t
      dsimp only
      exact Nat.mul_pos this (by omega)

section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {sa : BitVec 64}
  {h h' : SegHdrs} {s s' : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat}
  {gh : GPowHdr} {tb tb' : Option GPowHdr} {W : BitVec 64 → Prop} {m0 m1 : MachineData}
  {rb rb' : List Region}
  {d : DataMem}

/-- A byte of a page cell is a byte of a page. -/
theorem ownCells_page (H : SegHeld σ d sa h s pg pgt ga n gh tb)
    {g : ProverAsm.Model.Segments.Segment}
    {p : BitVec 64} (hp : OwnCells g pg n p) :
    ∃ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, InRange r.1 r.2 p := by
  obtain ⟨kc, hkc, -, hin⟩ := hp
  have hj : kc / pageCells < n := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.mul_comm]; exact hkc
  have hpm : (pg (kc / pageCells), cellBytes * pageCells) ∈
      segRegions sa ga pgt n pg h gh s.mem.g :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩)))))
  refine ⟨_, hpm, inRange_of_off (H.disj.1 _ hpm)
    (o := cellBytes * (kc % pageCells)) (k := cellBytes) (by
      have := Nat.mod_lt kc (show 0 < pageCells by decide)
      simp only [cellBytes] at *; omega) hin⟩

/-- **A read-only byte's region**: data memory, a constant area of the call, apart from the
machine's regions. -/
theorem SegOn.ro (O : SegOn rt S σ sa h s pg pgt ga n gh tb m0) {p : BitVec 64} (hp : RoByte p) :
    ∃ x : Region, InRange x.1 x.2 p ∧ Mapped m0.dmem x.1 x.2 ∧ ConstArea σ m0 S x.1 x.2 ∧
      ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart x.1 x.2 r.1 r.2 := by
  have H := O.held
  obtain ⟨hl, hfr, hfa⟩ := O.consts
  rcases hp with (⟨l, hlm, hin⟩ | hin | hin) | hin | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩
  · obtain ⟨hb, -, hca⟩ := hl l hlm
    exact ⟨(addrOf l, 16), hin, fun i hi ↦ by
        rw [hb i (by simpa [Field.Inv.spillBytes] using hi)]; rfl,
      hca, fun r hr ↦ (H.consts r hr).1 l hlm⟩
  · exact ⟨(addrOf Field.Inv.frobLabel, 6144), hin, frob_mapped hfr.1, hfa,
      fun r hr ↦ (H.consts r hr).2.1⟩
  · exact ⟨(errnoSlot, 8), hin, hfr.2.1.1, hfr.2.1.2, fun r hr ↦ (H.consts r hr).2.2⟩
  · exact ⟨(addrOf vtableLabel + 32#64, 8), hin, O.vtable.1.1.1, O.vtable.2,
      fun r hr ↦ H.vtable r hr⟩
  · obtain ⟨hpl, hu, hua, hur⟩ := O.pools
    simp only [poolRegions, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · obtain ⟨hb, -, hca, hr⟩ := hpl overPoolLabel (by simp)
      exact ⟨(addrOf overPoolLabel, 16), hin,
        fun i hi ↦ by rw [hb i (by simpa [poolBytes] using hi)]; rfl, hca, hr⟩
    · obtain ⟨hb, -, hca, hr⟩ := hpl linkPoolLabel (by simp)
      exact ⟨(addrOf linkPoolLabel, 16), hin,
        fun i hi ↦ by rw [hb i (by simpa [poolBytes] using hi)]; rfl, hca, hr⟩
    · exact ⟨(addrOf unwrittenLabel, 32), hin, fun i hi ↦ by rw [hu i (by simpa using hi)]; rfl,
        hua, hur⟩
  · obtain ⟨hpa, -, hcp⟩ := O.cachePools
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hca, hr⟩ := hcp _ hx
    exact ⟨_, hin, fun i hi ↦ by rw [(hpa q hq).1 i hi]; rfl, hca, hr⟩
  · obtain ⟨hpa, hcp⟩ := O.segConsts
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hca, hr⟩ := hcp _ hx
    exact ⟨_, hin, fun i hi ↦ by rw [(hpa q hq).1 i hi]; rfl, hca, hr⟩

omit [Kraken.Labels] in
theorem not_inRegions_nil {p : BitVec 64} : ¬ InRegions [] p := fun ⟨_, hb, _⟩ ↦ by cases hb

/-- **A step on the segment's machine alone** is an opcode handler's run with no rows' blocks. -/
theorem SegStep.toOpStep (hs : SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h' s' tb' m0 m1) :
    OpStep rt S σ sa h s pg pgt ga n gh tb W [] σ' h' s' tb' [] m0 m1 where
  frame := hs.frame.mono (fun _ hp ↦ hp.imp_right (Or.imp_right .inl)) fun _ hp ↦ .inl hp
  held := hs.held
  g := hs.g
  table := hs.table
  live := by simpa only [List.append_nil] using hs.live
  handed := fun b hb ↦ by
    rw [List.append_nil] at hb ⊢
    exact (hs.handed b hb).imp_right fun hd ↦ Handed.mono_gift hd fun _ h ↦ .inl h
  tableHanded := fun b hb ↦ Handed.mono_gift (hs.tableHanded b hb) fun _ h ↦ .inl h
  empty := hs.empty
  apart := fun _ hb ↦ by cases hb
  hole := hs.hole

/-- **A run keeps the read-only data**: none of it the runtime's after, its bytes the same. The
rows' blocks `rb` hold none of it. -/
theorem SegOn.ro_opStep (O : SegOn rt S σ sa h s pg pgt ga n gh tb m0)
    (hs : OpStep rt S σ sa h s pg pgt ga n gh tb W rb σ' h' s' tb' rb' m0 m1)
    (hW : ∀ p, W p → ¬ RoByte p) (hT : ∀ p, RoByte p → ¬ TableMem tb p)
    (hR : ∀ p, RoByte p → ¬ InRegions rb p) {p : BitVec 64}
    (hp : RoByte p) : ¬ σ'.own p ∧ m1.dmem.get? p = m0.dmem.get? p := by
  have H := O.held
  obtain ⟨x, hin, hm, ⟨hnw, -, hown⟩, hap⟩ := O.ro hp
  have hno : ¬ σ.own p := by
    have := hown _ (show (p - x.1).toNat < x.2 from hin)
    rwa [base_off] at this
  have hsome : (m0.dmem.get? p).isSome := mapped_byte hm hin
  have hnotR : ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, ¬ InRange r.1 r.2 p := fun r hr ↦
    not_inRange_of_apart' hnw (H.disj.1 r hr) (hap r hr) hin
  have hnotB : ¬ InRegions h.blocks p := fun ⟨b, hb, hpb⟩ ↦ hnotR b (mem_segRegions hb) hpb
  have hnotG : ¬ (InRegions h.blocks p ∨ InRegions rb p) := fun h ↦ h.elim hnotB (hR p hp)
  -- A byte of a table built in the step was handed: the runtime's, unmapped or the old blocks'.
  have hnotT : ¬ TableMem tb' p := by
    intro ht
    cases htb : tb with
    | some y =>
      have := hs.table (by rw [htb]; rfl)
      rw [this] at ht
      exact hT p hp ht
    | none =>
      rcases ht with ht | ⟨y, hy, hpy⟩
      · exact hT p hp (by rw [htb]; exact .inl ht)
      · obtain ⟨b, hb, hpb⟩ := hpy
        have hbn : b ∈ tableNew tb tb' := by rw [htb, hy]; exact hb
        rcases (handed_byte (hs.tableHanded b hbn) hpb).1 with h1 | h1 | h1
        · exact hno h1
        · exact not_isNone_of_isSome hsome h1
        · exact hnotG h1
  refine ⟨fun ho ↦ ?_, hs.frame.2.2.2.1 p fun hh ↦ ?_⟩
  · rcases hs.frame.2.2.2.2.1 p ho with h1 | h1 | h1
    · exact hno h1
    · exact not_isNone_of_isSome hsome h1
    · exact hnotG h1
  · rcases hh with h1 | (h1 | h1 | h1 | h1) | h1 | h1
    · exact hno h1
    · rcases h1 with h2 | h2 | h2
      · exact hnotR _ List.mem_cons_self h2
      · exact hnotB h2
      · obtain ⟨r, hr, hpr⟩ := ownCells_page H h2
        exact hnotR r hr hpr
    · exact hnotT h1
    · exact hW p h1 hp
    · exact hR p hp h1
    · exact hnotG h1
    · exact not_isNone_of_isSome hsome h1

/-- **A step keeps the read-only data**: none of it the runtime's after, its bytes the same. -/
theorem SegOn.ro_step (O : SegOn rt S σ sa h s pg pgt ga n gh tb m0)
    (hs : SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h' s' tb' m0 m1)
    (hW : ∀ p, W p → ¬ RoByte p) (hT : ∀ p, RoByte p → ¬ TableMem tb p) {p : BitVec 64}
    (hp : RoByte p) : ¬ σ'.own p ∧ m1.dmem.get? p = m0.dmem.get? p :=
  O.ro_opStep hs.toOpStep hW hT (fun _ _ ↦ not_inRegions_nil) hp

omit [Kraken.Labels] in
/-- A region whose every byte is not on the call's stack, not wrapping and not empty, is apart
from it. -/
theorem apart_stack_of_bytes {m : MachineData} {b : Region} (hst : StackOk m S)
    (hnw : NoWrap b.1 b.2) (hpos : 0 < b.2) (hb : ∀ p, InRange b.1 b.2 p → ¬ scratchRet m S p) :
    Apart b.1 b.2 (rspOf m - BitVec.ofNat 64 S) (S + 8) :=
  apart_of_bytes (b := (rspOf m - BitVec.ofNat 64 S, S + 8)) hnw (stack_noWrap hst) hpos
    (by omega) fun p hp hq ↦ hb p hp hq

/-- **A read-only region stays apart from the machine's regions after a step**: not wrapping, not
empty, data memory, none the runtime's and apart from the old regions, it is apart from the old
blocks a step keeps and from the new ones it hands out. -/
theorem OpStep.apart_regions (H : SegHeld σ m0.dmem sa h s pg pgt ga n gh tb)
    (hs : OpStep rt S σ sa h s pg pgt ga n gh tb W rb σ' h' s' tb' rb' m0 m1) {x : Region}
    (hxnw : NoWrap x.1 x.2) (hxpos : 0 < x.2) (hm : Mapped m0.dmem x.1 x.2)
    (hown : ∀ i < x.2, ¬ σ.own (x.1 + BitVec.ofNat 64 i))
    (hrb : ∀ p, InRange x.1 x.2 p → ¬ InRegions rb p)
    (hold : ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart x.1 x.2 r.1 r.2) :
    ∀ r ∈ segRegions sa ga pgt n pg h' gh s'.mem.g, Apart x.1 x.2 r.1 r.2 := by
  intro r hr
  have H' := hs.held
  rw [hs.g] at hr
  by_cases hb' : r ∈ h'.blocks
  · rcases hs.handed r (List.mem_append_left _ hb') with hold' | hd
    · rcases List.mem_append.1 hold' with hold' | hold'
      · exact hold r (mem_segRegions hold')
      · exact apart_of_bytes hxnw (H'.disj.1 r (mem_segRegions hb')) hxpos (H'.pos r hb')
          fun p hpx hpr ↦ hrb p hpx ⟨r, hold', hpr⟩
    · refine apart_of_bytes hxnw hd.2.1 hxpos (H'.pos r hb') fun p hpx hpr ↦ ?_
      rcases (handed_byte hd hpr).1 with h1 | h1 | ⟨b, hb, hpb⟩ | h1
      · have := hown _ (show (p - x.1).toNat < x.2 from hpx)
        rw [base_off] at this
        exact this h1
      · exact not_isNone_of_isSome (mapped_byte hm hpx) h1
      · exact not_inRange_of_apart' hxnw (H.disj.1 b (mem_segRegions hb))
          (hold b (mem_segRegions hb)) hpx hpb
      · exact hrb p hpx h1
  · have : r ∈ segRegions sa ga pgt n pg h gh s.mem.g := by
      simp only [segRegions, List.cons_append, List.mem_cons, List.mem_append] at hr ⊢
      tauto
    exact hold r this

/-- **A read-only region stays apart from the machine's regions after a step** (`OpStep`'s). -/
theorem SegStep.apart_regions (H : SegHeld σ m0.dmem sa h s pg pgt ga n gh tb)
    (hs : SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h' s' tb' m0 m1) {x : Region}
    (hxnw : NoWrap x.1 x.2) (hxpos : 0 < x.2) (hm : Mapped m0.dmem x.1 x.2)
    (hown : ∀ i < x.2, ¬ σ.own (x.1 + BitVec.ofNat 64 i))
    (hold : ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart x.1 x.2 r.1 r.2) :
    ∀ r ∈ segRegions sa ga pgt n pg h' gh s'.mem.g, Apart x.1 x.2 r.1 r.2 :=
  hs.toOpStep.apart_regions H hxnw hxpos hm hown (fun _ _ ↦ not_inRegions_nil) hold

/-- **A block handed out of the runtime's memory, unmapped memory or `o` is apart from the
segment's and `TABLE`'s blocks**, which are live, so none of the runtime's and mapped, and apart
from `o`. -/
theorem SegHeld.apart_fresh {d : DataMem} (H : SegHeld σ d sa h s pg pgt ga n gh tb')
    (hl : LiveApart σ d) {o : List Region} (ho : ∀ q ∈ o, NoWrap q.1 q.2) {z : Region}
    (hz : z ∈ h.blocks ++ tableNew tb tb') (hzo : ∀ q ∈ o, Apart z.1 z.2 q.1 q.2) {y : Region}
    (hy : NoWrap y.1 y.2) (hyp : 0 < y.2) (hf : FreshIn σ d o y) : Apart y.1 y.2 z.1 z.2 := by
  obtain ⟨hlive, hm, hnw, hpos⟩ : z ∈ σ.live ∧ Mapped d z.1 z.2 ∧ NoWrap z.1 z.2 ∧ 0 < z.2 := by
    rcases List.mem_append.1 hz with hz | hz
    · exact ⟨(H.live z hz).1, (H.live z hz).2.1, (H.live z hz).2.2, H.pos z hz⟩
    · obtain ⟨-, x, hx, hzx⟩ := mem_tableNew hz
      have hT := H.table
      rw [hx] at hT
      exact ⟨(hT.2.2.2.2.2.2.2.1 z hzx).1, (hT.2.2.2.2.2.2.2.1 z hzx).2.1,
        (hT.2.2.2.2.2.2.2.1 z hzx).2.2, tableBlocks_pos hT.2.2.2.2.2.1 z hzx⟩
  exact apart_symm (Solid.apart_fresh ⟨hnw, hpos, fun p hp ↦ ⟨not_own_of_live hl hlive hp,
    mapped_byte hm hp⟩, hzo⟩ ho hy hyp hf)

/-- **A region off `TABLE` stays off it after a step**: not wrapping, not empty, data memory, none
of it the runtime's or the old tables', it is apart from `TABLE`'s blocks the step builds. -/
theorem OffTable.of_opStep
    (hs : OpStep rt S σ sa h s pg pgt ga n gh tb W rb σ' h' s' tb' rb' m0 m1) {x : Region}
    (hxnw : NoWrap x.1 x.2) (hxpos : 0 < x.2) (hm : Mapped m0.dmem x.1 x.2)
    (hown : ∀ p, InRange x.1 x.2 p → ¬ σ.own p)
    (hblk : ∀ p, InRange x.1 x.2 p → ¬ (InRegions h.blocks p ∨ InRegions rb p))
    (hold : OffTable tb [x]) : OffTable tb' [x] := by
  intro r hr
  rw [List.mem_singleton.1 hr]
  obtain ⟨hT, hB⟩ := hold x List.mem_cons_self
  refine ⟨hT, fun y hy b hb ↦ ?_⟩
  cases htb : tb with
  | some z =>
    have e : tb' = tb := hs.table (by rw [htb]; rfl)
    rw [e] at hy
    exact hB y hy b hb
  | none =>
    have hbn : b ∈ tableNew tb tb' := by rw [htb, hy]; exact hb
    have hd := hs.tableHanded b hbn
    have hTB := hs.held.table
    rw [hy] at hTB
    exact apart_of_bytes hxnw hd.2.1 hxpos (tableBlocks_pos hTB.2.2.2.2.2.1 b hb)
      fun p hpx hpb ↦ by
        rcases (handed_byte hd hpb).1 with h1 | h1 | h1
        · exact hown p hpx h1
        · exact not_isNone_of_isSome (mapped_byte hm hpx) h1
        · exact hblk p hpx h1

/-- **A region off `TABLE` stays off it after a step** (`OffTable.of_opStep`'s). -/
theorem OffTable.of_step (hs : SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h' s' tb' m0 m1)
    {x : Region} (hxnw : NoWrap x.1 x.2) (hxpos : 0 < x.2) (hm : Mapped m0.dmem x.1 x.2)
    (hown : ∀ p, InRange x.1 x.2 p → ¬ σ.own p)
    (hblk : ∀ p, InRange x.1 x.2 p → ¬ InRegions h.blocks p) (hold : OffTable tb [x]) :
    OffTable tb' [x] :=
  OffTable.of_opStep hs.toOpStep hxnw hxpos hm hown
    (fun p hp h1 ↦ h1.elim (hblk p hp) not_inRegions_nil) hold

/-- **A pool's region**: not wrapping, not empty, data memory, none of it the runtime's or the
segment's blocks'. -/
theorem SegOn.pool_solid (O : SegOn rt S σ sa h s pg pgt ga n gh tb m0) {x : Region}
    (hx : x ∈ segPoolRegions) :
    NoWrap x.1 x.2 ∧ 0 < x.2 ∧ Mapped m0.dmem x.1 x.2 ∧ (∀ p, InRange x.1 x.2 p → ¬ σ.own p) ∧
      ∀ p, InRange x.1 x.2 p → ¬ InRegions h.blocks p := by
  have H := O.held
  obtain ⟨hnw, hpos, hm, ⟨-, -, hown⟩, hold⟩ : NoWrap x.1 x.2 ∧ 0 < x.2 ∧
      Mapped m0.dmem x.1 x.2 ∧ ConstArea σ m0 S x.1 x.2 ∧
      ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart x.1 x.2 r.1 r.2 := by
    rcases List.mem_append.1 hx with hx | hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨hpl, hu, hua, hur⟩ := O.pools
      simp only [poolRegions, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · obtain ⟨hb, -, hc, hr'⟩ := hpl overPoolLabel (by simp)
        exact ⟨hc.1, Nat.succ_pos _, fun i hi ↦ by rw [hb i (by simpa [poolBytes] using hi)]; rfl, hc,
          hr'⟩
      · obtain ⟨hb, -, hc, hr'⟩ := hpl linkPoolLabel (by simp)
        exact ⟨hc.1, Nat.succ_pos _, fun i hi ↦ by rw [hb i (by simpa [poolBytes] using hi)]; rfl, hc,
          hr'⟩
      · exact ⟨hua.1, Nat.succ_pos _, fun i hi ↦ by rw [hu i (by simpa using hi)]; rfl, hua, hur⟩
    · obtain ⟨hpa, -, hcp⟩ := O.cachePools
      obtain ⟨hca, hr'⟩ := hcp x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      have hxpos : 0 < q.2.length := by
        simp only [SegWalk.cachePools, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> simp
      exact ⟨hca.1, hxpos, fun i hi ↦ by rw [(hpa q hq).1 i hi]; rfl, hca, hr'⟩
    · obtain ⟨hpa, hcp⟩ := O.segConsts
      obtain ⟨hca, hr'⟩ := hcp x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      have hxpos : 0 < q.2.length := by
        simp only [SegWalk.segConsts, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> simp
      exact ⟨hca.1, hxpos, fun i hi ↦ by rw [(hpa q hq).1 i hi]; rfl, hca, hr'⟩
  refine ⟨hnw, hpos, hm, fun p hp ↦ ?_, fun p hp ⟨b, hb, hpb⟩ ↦
    not_inRange_of_apart' hnw (H.disj.1 b (mem_segRegions hb)) (hold b (mem_segRegions hb)) hp hpb⟩
  have := hown _ (show (p - x.1).toNat < x.2 from hp)
  rwa [base_off] at this

/-- **The read-only data is off `TABLE`**: the lookups and `FROBENIUS` (`ConstsOffTable`, and the
built table's `ConstsOff`), the vtable's word (`SegHeld.vtableOff`), the pools (`poolsOff`). -/
theorem SegOn.ro_table (O : SegOn rt S σ sa h s pg pgt ga n gh tb m0) {p : BitVec 64}
    (hp : RoByte p) : ¬ TableMem tb p := by
  have hT := O.held.table
  have hTnw : NoWrap (addrOf tableLabel) tableBytes := hT.2.1
  -- The built table's blocks: not wrapping, apart from the lookups and `FROBENIUS`.
  have hblk : ∀ y, tb = some y → ∀ b ∈ y.blocks babyTable, NoWrap b.1 b.2 ∧
      (∀ l ∈ lookupLabels, Apart (addrOf l) 16 b.1 b.2) ∧
      Apart (addrOf Field.Inv.frobLabel) 6144 b.1 b.2 ∧ Apart errnoSlot 8 b.1 b.2 := fun y hy b hb ↦ by
    subst hy
    obtain ⟨-, -, -, -, -, -, -, -, hdj, hco⟩ := hT
    exact ⟨hdj.1 b (List.mem_cons_of_mem _ hb), hco b hb⟩
  -- A read-only region off `TABLE` and its blocks.
  have off : ∀ {x : Region}, InRange x.1 x.2 p → NoWrap x.1 x.2 → OffTable tb [x] →
      ¬ TableMem tb p := fun hin hnw hoff ht ↦ by
    obtain ⟨h1, h2⟩ := hoff _ List.mem_cons_self
    rcases ht with ht | ⟨y, hy, b, hb, hpb⟩
    · exact not_inRange_of_apart' hnw hTnw h1 hin ht
    · exact not_inRange_of_apart' hnw (hblk y hy b hb).1 (h2 y hy b hb) hin hpb
  -- A pool's region.
  have pool : ∀ {x : Region}, x ∈ segPoolRegions → InRange x.1 x.2 p → ¬ TableMem tb p :=
    fun hx hin ↦ off hin (O.pool_solid hx).1 fun r hr ↦ O.poolsOff r
      (by rw [List.mem_singleton.1 hr]; exact hx)
  rcases hp with (⟨l, hl, hin⟩ | hin | hin) | hin | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩
  · obtain ⟨-, -, hnw, -, -⟩ := O.consts.1 l hl
    refine off (x := (addrOf l, 16)) hin hnw fun r hr ↦ ?_
    rw [List.mem_singleton.1 hr]
    exact ⟨O.constsOff.1 l hl, fun y hy b hb ↦ (hblk y hy b hb).2.1 l hl⟩
  · refine off (x := (addrOf Field.Inv.frobLabel, 6144)) hin O.consts.2.2.1 fun r hr ↦ ?_
    rw [List.mem_singleton.1 hr]
    exact ⟨O.constsOff.frob, fun y hy b hb ↦ (hblk y hy b hb).2.2.1⟩
  · obtain ⟨-, ⟨-, he, het⟩, -⟩ := O.consts
    refine off (x := (errnoSlot, 8)) hin he.2.1 fun r hr ↦ ?_
    rw [List.mem_singleton.1 hr]
    exact ⟨Hints.apart_symm het, fun y hy b hb ↦ (hblk y hy b hb).2.2.2⟩
  · exact off (x := (addrOf vtableLabel + 32#64, 8)) hin O.vtable.1.2 O.held.vtableOff
  · exact pool (List.mem_append_left _ (List.mem_append_left _ hx)) hin
  · exact pool (List.mem_append_left _ (List.mem_append_right _ hx)) hin
  · exact pool (List.mem_append_right _ hx) hin

/-- **Code on the machine after a run**, at the run's start's RSP: the same stack, the machine
the run left. The read-only data lies outside the run's own writes `W` and the rows' blocks `rb`,
which lie off the stack. -/
theorem SegOn.of_opStep (O : SegOn rt S σ sa h s pg pgt ga n gh tb m0)
    (hs : OpStep rt S σ sa h s pg pgt ga n gh tb W rb σ' h' s' tb' rb' m0 m1)
    (hr : rspOf m1 = rspOf m0) (hdf : m1.df = false)
    (hW : ∀ p, W p → ¬ RoByte p) (hR : ∀ p, RoByte p → ¬ InRegions rb p)
    (hrbS : ∀ p, InRegions rb p → ¬ scratchRet m0 S p) :
    SegOn rt S σ' sa h' s' pg pgt ga n gh tb' m1 := by
  have hT : ∀ p, RoByte p → ¬ TableMem tb p := fun p hp ↦ O.ro_table hp
  have H := O.held
  have H' := hs.held
  have hst := O.rt.1
  have hstN := stack_noWrap hst
  have hwin : (rspOf m1 - BitVec.ofNat 64 S) = rspOf m0 - BitVec.ofNat 64 S := by rw [hr]
  -- Bytes of the old regions, of the blocks handed out, are off the stack.
  have offR : ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, ∀ p, InRange r.1 r.2 p →
      ¬ scratchRet m0 S p := fun r hr p hp ↦
    not_inRange_of_apart' (H.disj.1 r hr) hstN (O.stack r hr) hp
  have hG : ∀ p, InRegions h.blocks p ∨ InRegions rb p → ¬ scratchRet m0 (S + 0) p :=
    fun p hp ↦ hp.elim (fun ⟨b, hb, hpb⟩ ↦ offR b (mem_segRegions hb) p hpb) (hrbS p)
  have hrt : RtPre rt S σ' m1 :=
    ProverX64V3Clmul.KeccakGkr.RtPre.at_frame (j := 0) O.rt hs.frame hG (by
      rw [hr, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero])
  have hro := fun p hp ↦ O.ro_opStep hs hW hT hR (p := p) hp
  -- A region apart from the stack at the start is apart from it now.
  have stk : ∀ {a : BitVec 64} {k : Nat}, Apart a k (rspOf m0 - BitVec.ofNat 64 S) (S + 8) →
      Apart a k (rspOf m1 - BitVec.ofNat 64 S) (S + 8) := fun h ↦ by rw [hwin]; exact h
  have hca : ∀ {a : BitVec 64} {k : Nat}, ConstArea σ m0 S a k →
      (∀ i < k, RoByte (a + BitVec.ofNat 64 i)) →
      ConstArea σ' m1 S a k := fun hc hr' ↦
    ⟨hc.1, stk hc.2.1, fun i hi ↦ (hro _ (hr' i hi)).1⟩
  have hbytes : ∀ {a : BitVec 64} {bs : List UInt8}, BytesAt m0.dmem a bs →
      (∀ i < bs.length, RoByte (a + BitVec.ofNat 64 i)) → BytesAt m1.dmem a bs :=
      fun hb hr' i hi ↦ by
    rw [(hro _ (hr' i hi)).2]; exact hb i hi
  -- The constants.
  obtain ⟨hl, ⟨hfr, he, het⟩, hfa⟩ := O.consts
  have rLk : ∀ l ∈ lookupLabels, ∀ i < 16, RoByte (addrOf l + BitVec.ofNat 64 i) := fun l hl i hi ↦
    .inl (.inl ⟨l, hl, inRange_off0 hi⟩)
  have rFr : ∀ i < 6144, RoByte (addrOf Field.Inv.frobLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inl (.inr (.inl (inRange_off0 hi)))
  have rEr : ∀ i < 8, RoByte (errnoSlot + BitVec.ofNat 64 i) := fun i hi ↦ .inl (.inr (.inr (inRange_off0 hi)))
  have rVt : ∀ i < 8, RoByte (addrOf vtableLabel + 32#64 + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inl (inRange_off0 hi))
  have rPl : ∀ x ∈ poolRegions, ∀ i < x.2, RoByte (x.1 + BitVec.ofNat 64 i) := fun x hx i hi ↦
    .inr (.inr (.inl ⟨x, hx, inRange_off0 hi⟩))
  have consts : HintsConsts σ' m1 S := by
    refine ⟨fun l hlm ↦ ?_, ⟨fun j hj i hi ↦ ?_, ⟨fun i hi ↦ ?_, hca he.2 rEr⟩, het⟩, hca hfa rFr⟩
    · obtain ⟨hb, hal, hc⟩ := hl l hlm
      exact ⟨hbytes hb (fun i hi ↦ rLk l hlm i (by simpa [Field.Inv.spillBytes] using hi)), hal,
        hca hc (rLk l hlm)⟩
    · refine kword_of_agree (hfr j hj i hi) fun t ht ↦ (hro _ (.inl (.inr (.inl ?_)))).2
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off0 (by omega)
    · rw [(hro _ (rEr i hi)).2]
      exact he.1 i hi
  -- `TABLE`'s blocks, old or handed out off the stack.
  have tblk : TableBlocksOffStack tb' m1 S := by
    intro x hx b hb
    cases htb : tb with
    | some y =>
      have := hs.table (by rw [htb]; rfl)
      rw [this, htb] at hx
      exact stk (O.tableOff.2 x (by rw [htb, hx]) b hb)
    | none =>
      have hbn : b ∈ tableNew tb tb' := by rw [htb, hx]; exact hb
      have hd := hs.tableHanded b hbn
      have hTB := H'.table
      rw [hx] at hTB
      exact stk (apart_stack_of_bytes hst hd.2.1 (tableBlocks_pos hTB.2.2.2.2.2.1 b hb)
        fun p hp ↦ (handed_byte hd hp).2.2)
  refine ⟨hrt, (by call_rule hdf), H', consts,
    ⟨⟨⟨fun i hi ↦ ?_, ?_⟩, O.vtable.1.2⟩, hca O.vtable.2 rVt⟩, O.constsOff,
    ⟨stk O.tableOff.1, tblk⟩, fun r hr ↦ ?_, fun c hc ↦ stk (O.emptyStack c (hs.empty c hc)),
    ?_, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [(hro _ (rVt i hi)).2]; exact O.vtable.1.1.1 i hi
  · obtain ⟨hm, hw⟩ := O.vtable.1.1
    rw [← hw]
    unfold wordOf
    congr 1
    refine List.map_congr_left fun i hi ↦ ?_
    rw [(hro _ (rVt i (List.mem_range.1 hi))).2]
  · -- The machine's regions: old ones, or new blocks handed out off the stack.
    have hg : s'.mem.g = s.mem.g := hs.g
    rw [hg] at hr
    by_cases hb' : r ∈ h'.blocks
    · rcases hs.handed r (List.mem_append_left _ hb') with hold | hd
      · rcases List.mem_append.1 hold with hold | hold
        · exact stk (O.stack r (mem_segRegions hold))
        · exact stk (apart_stack_of_bytes hst (H'.disj.1 r (mem_segRegions hb')) (H'.pos r hb')
            fun p hp ↦ hrbS p ⟨r, hold, hp⟩)
      · exact stk (apart_stack_of_bytes hst hd.2.1 (H'.pos r hb')
          fun p hp ↦ (handed_byte hd hp).2.2)
    · have : r ∈ segRegions sa ga pgt n pg h gh s.mem.g := by
        simp only [segRegions, List.cons_append, List.mem_cons, List.mem_append] at hr ⊢
        tauto
      exact stk (O.stack r this)
  · -- The pools.
    obtain ⟨hpl, hu, hua, hur⟩ := O.pools
    have hapR : ∀ x ∈ poolRegions, ∀ r ∈ segRegions sa ga pgt n pg h' gh s'.mem.g,
        Apart x.1 x.2 r.1 r.2 := by
      intro x hx
      obtain ⟨hxnw, hm, hown, hold⟩ : NoWrap x.1 x.2 ∧ Mapped m0.dmem x.1 x.2 ∧
          (∀ i < x.2, ¬ σ.own (x.1 + BitVec.ofNat 64 i)) ∧
          ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart x.1 x.2 r.1 r.2 := by
        simp only [poolRegions, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · obtain ⟨hb, -, hc, hr'⟩ := hpl overPoolLabel (by simp)
          exact ⟨hc.1, fun i hi ↦ by rw [hb i (by simpa [poolBytes] using hi)]; rfl, hc.2.2, hr'⟩
        · obtain ⟨hb, -, hc, hr'⟩ := hpl linkPoolLabel (by simp)
          exact ⟨hc.1, fun i hi ↦ by rw [hb i (by simpa [poolBytes] using hi)]; rfl, hc.2.2, hr'⟩
        · exact ⟨hua.1, fun i hi ↦ by rw [hu i (by simpa using hi)]; rfl, hua.2.2, hur⟩
      have hxpos : 0 < x.2 := by
        simp only [poolRegions, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> exact Nat.succ_pos _
      exact hs.apart_regions H hxnw hxpos hm hown
        (fun p hp ↦ hR p (.inr (.inr (.inl ⟨x, hx, hp⟩)))) hold
    have hU : (addrOf unwrittenLabel, 32) ∈ poolRegions := by simp [poolRegions]
    refine ⟨fun l hlm ↦ ?_, hbytes hu (fun i hi ↦ rPl _ hU i (by simpa using hi)),
      hca hua (rPl _ hU), hapR _ hU⟩
    obtain ⟨hb, hal, hc, -⟩ := hpl l hlm
    have hx : (addrOf l, 16) ∈ poolRegions := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlm
      rcases hlm with rfl | rfl <;> simp [poolRegions]
    exact ⟨hbytes hb (fun i hi ↦ rPl _ hx i (by simpa [poolBytes] using hi)), hal,
      hca hc (rPl _ hx), hapR _ hx⟩
  · -- The cache insert's pools.
    obtain ⟨hpa, hpd, hcp⟩ := O.cachePools
    have rC : ∀ x ∈ HashTable.poolRegions SegWalk.cachePools, ∀ i < x.2,
        RoByte (x.1 + BitVec.ofNat 64 i) :=
      fun x hx i hi ↦ .inr (.inr (.inr (.inl ⟨x, hx, inRange_off0 hi⟩)))
    refine ⟨fun q hq ↦ ?_, hpd, fun x hx ↦ ⟨hca (hcp x hx).1 (rC x hx), ?_⟩⟩
    · have hx : ((Kraken.label! q.1).toBitVec, q.2.length) ∈
          HashTable.poolRegions SegWalk.cachePools := List.mem_map.2 ⟨q, hq, rfl⟩
      exact ⟨hbytes (hpa q hq).1 (rC _ hx), (hpa q hq).2⟩
    · obtain ⟨⟨hxnw, -, hown⟩, hold⟩ := hcp x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      have hxpos : 0 < q.2.length := by
        simp only [SegWalk.cachePools, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> simp
      exact hs.apart_regions H hxnw hxpos (fun i hi ↦ by rw [(hpa q hq).1 i hi]; rfl) hown
        (fun p hp ↦ hR p (.inr (.inr (.inr (.inl ⟨_, hx, hp⟩))))) hold
  · -- `walk::<Segment>`'s own constants.
    obtain ⟨hpa, hcp⟩ := O.segConsts
    have rS : ∀ x ∈ HashTable.poolRegions SegWalk.segConsts, ∀ i < x.2,
        RoByte (x.1 + BitVec.ofNat 64 i) :=
      fun x hx i hi ↦ .inr (.inr (.inr (.inr ⟨x, hx, inRange_off0 hi⟩)))
    refine ⟨fun q hq ↦ ?_, fun x hx ↦ ⟨hca (hcp x hx).1 (rS x hx), ?_⟩⟩
    · have hx : ((Kraken.label! q.1).toBitVec, q.2.length) ∈
          HashTable.poolRegions SegWalk.segConsts := List.mem_map.2 ⟨q, hq, rfl⟩
      exact ⟨hbytes (hpa q hq).1 (rS _ hx), (hpa q hq).2⟩
    · obtain ⟨⟨hxnw, -, hown⟩, hold⟩ := hcp x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      have hxpos : 0 < q.2.length := by
        simp only [SegWalk.segConsts, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> simp
      exact hs.apart_regions H hxnw hxpos (fun i hi ↦ by rw [(hpa q hq).1 i hi]; rfl) hown
        (fun p hp ↦ hR p (.inr (.inr (.inr (.inr ⟨_, hx, hp⟩))))) hold
  · -- The pools off `TABLE`.
    obtain ⟨hnw, hpos, hm, hown, hblk⟩ := O.pool_solid hx
    have hroP : ∀ p, InRange x.1 x.2 p → RoByte p := fun p hp ↦ by
      rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · exact .inr (.inr (.inl ⟨x, hx, hp⟩))
        · exact .inr (.inr (.inr (.inl ⟨x, hx, hp⟩)))
      · exact .inr (.inr (.inr (.inr ⟨x, hx, hp⟩)))
    exact OffTable.of_opStep hs hnw hpos hm hown
      (fun p hp h1 ↦ h1.elim (hblk p hp) (hR p (hroP p hp)))
      (fun r hr ↦ O.poolsOff r (by rw [List.mem_singleton.1 hr]; exact hx)) x List.mem_cons_self

/-- **Code on the machine after a step** (`SegOn.of_opStep`'s), at the step's start's RSP. -/
theorem SegOn.of_step (O : SegOn rt S σ sa h s pg pgt ga n gh tb m0)
    (hs : SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h' s' tb' m0 m1)
    (hr : rspOf m1 = rspOf m0) (hdf : m1.df = false)
    (hW : ∀ p, W p → ¬ RoByte p) :
    SegOn rt S σ' sa h' s' pg pgt ga n gh tb' m1 :=
  O.of_opStep hs.toOpStep hr hdf hW (fun _ _ ↦ not_inRegions_nil)
    fun _ h ↦ absurd h not_inRegions_nil


/-- **The frame after a run**: the loop's frame and the lookups apart from `TABLE` carry over a
run on the segment's machine and the rows, the frame and the read-only data off the rows' blocks
`rb`. -/
theorem FrameOk.of_opStep (O : SegOn rt S σ sa h s pg pgt ga n gh tb m0) {R : BitVec 64}
    (hF : FrameOk σ m0.dmem R sa h s pg pgt ga n gh tb)
    (hlk : ∀ l ∈ lookupLabels, OffTable tb [(addrOf l, 16)])
    (hs : OpStep rt S σ sa h s pg pgt ga n gh tb W rb σ' h' s' tb' rb' m0 m1)
    (hR : ∀ p, RoByte p → ¬ InRegions rb p)
    (hFrb : ∀ p, InRange (frameReg R).1 (frameReg R).2 p → ¬ InRegions rb p) :
    FrameOk σ' m1.dmem R sa h' s' pg pgt ga n gh tb' ∧
      ∀ l ∈ lookupLabels, OffTable tb' [(addrOf l, 16)] := by
  have H := O.held
  have hnwF : NoWrap (frameReg R).1 (frameReg R).2 := hF.noWrap
  have hmF : Mapped m0.dmem (frameReg R).1 (frameReg R).2 := hF.mapped
  have hownF : ∀ p, InRange (frameReg R).1 (frameReg R).2 p → ¬ σ.own p :=
    fun p hp ↦ hF.notOwned p ⟨_, List.mem_singleton_self _, hp⟩
  have hblkF : ∀ p, InRange (frameReg R).1 (frameReg R).2 p →
      ¬ (InRegions h.blocks p ∨ InRegions rb p) :=
    fun p hp h1 ↦ h1.elim (fun ⟨b, hb, hpb⟩ ↦ not_inRange_of_apart' hnwF
      (H.disj.1 b (mem_segRegions hb)) (hF.seg b (mem_segRegions hb)) hp hpb) (hFrb p hp)
  have hpos : 0 < (frameReg R).2 := Nat.succ_pos _
  -- A lookup's 16 bytes: data memory, not the runtime's, apart from the old regions.
  have hlkS : ∀ l ∈ lookupLabels, NoWrap (addrOf l) 16 ∧ Mapped m0.dmem (addrOf l) 16 ∧
      (∀ p, InRange (addrOf l) 16 p → ¬ σ.own p) ∧
      ∀ p, InRange (addrOf l) 16 p → ¬ (InRegions h.blocks p ∨ InRegions rb p) := fun l hl ↦ by
    obtain ⟨hb, -, hnw, -, hown⟩ := O.consts.1 l hl
    refine ⟨hnw, fun i hi ↦ by rw [hb i (by simpa [Field.Inv.spillBytes] using hi)]; rfl,
      fun p hp ↦ ?_, fun p hp h1 ↦ h1.elim (fun ⟨b, hb', hpb⟩ ↦ ?_)
        (hR p (.inl (.inl ⟨l, hl, hp⟩)))⟩
    · have := hown _ (show (p - addrOf l).toNat < 16 from hp)
      rwa [base_off] at this
    · exact not_inRange_of_apart' hnw (H.disj.1 b (mem_segRegions hb'))
        ((H.consts b (mem_segRegions hb')).1 l hl) hp hpb
  refine ⟨{
    mapped := fun i hi ↦ hs.frame.kept_at (hF.mapped i hi) (hownF _ (inRange_off0 hi)) (hblkF _ (inRange_off0 hi))
    noWrap := hF.noWrap
    notOwned := fun p ⟨r, hr, hp⟩ ho ↦ by
      rw [List.mem_singleton.1 hr] at hp
      rcases hs.frame.2.2.2.2.1 p ho with h1 | h1 | h1
      · exact hownF p hp h1
      · exact not_isNone_of_isSome (mapped_byte hmF hp) h1
      · exact hblkF p hp h1
    got := hF.got
    seg := hs.apart_regions H hnwF hpos hmF
      (fun i hi ↦ hownF _ (inRange_off0 hi)) hFrb hF.seg
    empty := fun c hc ↦ hF.empty c (hs.empty c hc)
    table := OffTable.of_opStep hs hnwF hpos hmF hownF hblkF hF.table
    lookups := hF.lookups
    frob := hF.frob
    errno := hF.errno
    vtable := hF.vtable
    pools := hF.pools
    segConsts := hF.segConsts }, fun l hl ↦ ?_⟩
  obtain ⟨hnw, hm, hown, hblk⟩ := hlkS l hl
  exact OffTable.of_opStep hs hnw (Nat.succ_pos _) hm hown hblk (hlk l hl)

/-- **The frame after a step** (`FrameOk.of_opStep`'s): the loop's frame and the lookups apart
from `TABLE` carry over a step on the segment's machine. -/
theorem FrameOk.of_step (O : SegOn rt S σ sa h s pg pgt ga n gh tb m0) {R : BitVec 64}
    (hF : FrameOk σ m0.dmem R sa h s pg pgt ga n gh tb)
    (hlk : ∀ l ∈ lookupLabels, OffTable tb [(addrOf l, 16)])
    (hs : SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h' s' tb' m0 m1) :
    FrameOk σ' m1.dmem R sa h' s' pg pgt ga n gh tb' ∧
      ∀ l ∈ lookupLabels, OffTable tb' [(addrOf l, 16)] :=
  FrameOk.of_opStep O hF hlk hs.toOpStep (fun _ _ ↦ not_inRegions_nil)
    fun _ _ ↦ not_inRegions_nil


/-- **`SegOn`'s `TABLE` facts at `walk::<Segment>`'s entry**: from the walk's precondition
(`SegWalkPre.roOff`) and `TABLE` in its state `tb`, the lookups and `FROBENIUS` off `TABLE`
(`SegOn.constsOff`), the vtable's word off it and its blocks (`SegHeld.vtableOff`), the pools
(`SegOn.poolsOff`). -/
theorem segWalkPre_roOff {T : Type} {K : WalkKit T} {plan x stop} {bl : List Region}
    (H : SegWalkPre K rt S σ plan x stop pg pgt ga n bl m0) (ht : DlogTableAt σ m0.dmem tb) :
    ConstsOffTable ∧ OffTable tb [(addrOf vtableLabel + 32#64, 8)] ∧
      OffTable tb segPoolRegions := by
  have h := H.roOff.2 tb ht
  exact ⟨H.roOff.1, fun r hr ↦ h r (by rw [List.mem_singleton.1 hr]; exact List.mem_cons_self),
    fun r hr ↦ h r (List.mem_cons_of_mem _ hr)⟩
end

end

end ProverX64V3Clmul.Execute.SegWalk
