module

public import ProverAsm.FieldE.Batch
public import ProverAsm.Model.Execute.Model
public import ProverAsm.Model.HashTable.Rehash
public import ProverAsm.Model.Hints.Index
public import ProverAsm.Model.Trace.Rows
public import ProverAsm.Model.Trace.Trace
public import ProverX64V3Clmul.Execute.SegRun.Top.AgreeObjsTail
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.StepsB
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.StepsC
public import ProverX64V3Clmul.Execute.SegRun.Top.AgreeObjs
public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Full
public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Regions
public import ProverAsm.Model.Hints.Equiv

/-!
# `segments::run`'s dispatch's preparation (x86-64): the objects at the launch

`objsHeld_go`: from the objects at `Ready` (`FxOk.objs`), with `GPow::new(0)` in the `Mem` in blocks
`nh` handed out since, the objects hold `yp` with the placeholder table (`ObjsHeld`), owning
`Ready`'s blocks but the table's, and `nh`'s. Its parts:

- `Mid.lvReg`, `Mid.constOff`: the bytes of the `Mem` and of the call's blocks, and the read-only
  data none of them holds;
- `Mid.group`: the links' static empty group, apart from the stack, the objects and every live
  block: at `Ready` by `SegRunPre.empty` and `SegRunPre.emptyLive`, and no call hands out a byte
  of it;
- `Mid.memFull`, `Mid.memHeld`: the `Mem` in memory (`MemFullAt.withG`) and held (`MemHeld`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions NotOwned VecHdr VecHdrAt BlocksLive)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt OffTable ConstsOff ConstByte TableMem tableLabel
  tableBytes vtableLabel lookupLabels inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs MemFullAt MemHeld memRegions memBytes EmptyGroupOk
  links_words rowSetBlocks lanesBytes)
open ProverX64V3Clmul.Execute.WalkMem.E2.Callee (apart_of_bytes)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange)
open ProverAsm.Commit.X64 (InRange.exists not_inRange_of_apart')

public section

variable [Host] {c : Ctx} {r : Fx} {yp : WalkState GPow}
  {es : List ProverAsm.Model.Trace.Emit} {bl : List Region} {nb : List Region} {σ' : RtState}
  {g : Nat → BitVec 64} {m : MachineData}

/-! ## Bytes kept since `Ready` -/

/-- **An object but the `Mem` keeps its bytes.** -/
theorem Mid.obj_eq (hL : Layout c) (hr : FxOk c r yp es bl) (hM : Mid c r nb σ' g m) {x : Region}
    (hx : x ∈ [(c.ra, runBytes), (c.la, 24)]) {p : BitVec 64} (hp : InRange x.1 x.2 p) :
    m.dmem.get? p = r.d.get? p := by
  have hma : NoWrap c.ma 768 := hL.objs_noWrap _ (ma_obj c)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have ho : (c.ra, runBytes) ∈ objRegions c :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hap : Apart c.ma 768 c.ra 288 :=
      hL.apart 3 4 (c.ma, 768) (c.ra, 288) (by decide) (by decide) rfl rfl
    exact hM.go.safe p (hr.sofar.obj_safe hL ho hp) fun ht ↦
      not_inRange_of_apart' hap hma (hL.objs_noWrap _ ho) (tab_obj ht) hp
  · have ho : (c.la, 24) ∈ objRegions c :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hap : Apart c.ma 768 c.la 24 :=
      hL.apart 3 5 (c.ma, 768) (c.la, 24) (by decide) (by decide) rfl rfl
    exact hM.go.safe p (hr.sofar.obj_safe hL ho hp) fun ht ↦
      not_inRange_of_apart' hap hma (hL.objs_noWrap _ ho) (tab_obj ht) hp

/-- **The `Mem`'s bytes off its table stay.** -/
theorem Go.mem_eq (hL : Layout c) (hr : FxOk c r yp es bl) (hG : Go c r.σ r.d σ' m.dmem) {i : Nat}
    (hi : i < memBytes) (ho : i < 48 ∨ 696 ≤ i) :
    m.dmem.get? (c.ma + BitVec.ofNat 64 i) = r.d.get? (c.ma + BitVec.ofNat 64 i) := by
  have hma : NoWrap c.ma 768 := hL.objs_noWrap _ (ma_obj c)
  have hi' : i < 768 := hi
  refine hG.safe _ (hr.sofar.obj_safe hL (ma_obj c) (inRange_off0 hi)) fun ht ↦ ?_
  obtain ⟨j, hj, e⟩ := InRange.exists ht
  have e' : c.ma + BitVec.ofNat 64 i = c.ma + BitVec.ofNat 64 (48 + j) := by
    rw [e, BitVec.ofNat_add, ← BitVec.add_assoc]
  have e2 := congrArg BitVec.toNat e'
  rw [Merge.win_toNat hma hi', Merge.win_toNat hma (show 48 + j < 768 by omega)] at e2
  omega

theorem Mid.mem_eq (hL : Layout c) (hr : FxOk c r yp es bl) (hM : Mid c r nb σ' g m) {i : Nat}
    (hi : i < memBytes) (ho : i < 48 ∨ 696 ≤ i) :
    m.dmem.get? (c.ma + BitVec.ofNat 64 i) = r.d.get? (c.ma + BitVec.ofNat 64 i) := hM.go.mem_eq hL hr hi ho

/-! ## The read-only data and the call's blocks -/

/-- The hints' constants and the vtable's word: read-only data the `Mem`'s regions are off. -/
@[expose] def RoByte (p : BitVec 64) : Prop :=
  ConstByte p ∨ InRange (addrOf vtableLabel + 32#64) 8 p

/-- **The read-only data is in no block of the objects' and none taken since.** -/
theorem Mid.constOff (hL : Layout c) (hr : FxOk c r yp es bl) (hM : Mid c r nb σ' g m)
    {p : BitVec 64} (hp : RoByte p) :
    ¬ InRange c.ma memBytes p ∧ ∀ x, x ∈ bl ∨ x ∈ nb → ¬ InRange x.1 x.2 p := by
  have hW : ¬ WalkMem.WalkW (c.virt r.d) bl p := fun hw ↦ by
    obtain ⟨-, -, -, -, -, -, hlk, hfr, hvt, her, -⟩ := hr.pre.wOk p hw
    rcases hp with (⟨l, hl, h⟩ | h | h) | h
    · exact hlk l hl h
    · exact hfr h
    · exact her h
    · exact hvt h
  refine ⟨fun h ↦ hW ⟨(c.ma, memBytes),
    List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩, fun x hx h ↦ ?_⟩
  rcases hx with hx | hx
  · exact hW ⟨x, List.mem_append_right _ hx, h⟩
  · have hf : RunFoot c r.tb p := .inr (.inr (.inr (.inr (hp.elim .inl fun h ↦ .inr (.inl h)))))
    exact hM.go.new_unsafe (hM.live (List.mem_append_left _ hx)) (hM.new x hx) h
      (RunFoot.safe hL hr.sofar hr.env hf)

/-- **The plan's shared reads are in no block of the objects' and none taken since.** -/
theorem Mid.readsOff (hL : Layout c) (hr : FxOk c r yp es bl) (hM : Mid c r nb σ' g m)
    {p : BitVec 64} (hp : c.K.reads p) {x : Region} (hx : x ∈ bl ∨ x ∈ nb) :
    ¬ InRange x.1 x.2 p := fun h ↦ by
  rcases hx with hx | hx
  · exact (hr.pre.wOk p ⟨x, List.mem_append_right _ hx, h⟩).2.2.1 hp
  · exact hM.go.new_unsafe (hM.live (List.mem_append_left _ hx)) (hM.new x hx) h
      (RunFoot.safe hL hr.sofar hr.env (.inl hp))

/-! ## The links' static empty group -/

/-- **The links' static empty group at the launch**, apart from the stack, the objects and every
live block. -/
theorem Mid.group (hL : Layout c) (hr : FxOk c r yp es bl) (hM : Mid c r nb σ' g m) :
    EmptyGroupOk σ' m.dmem c.ma
        (((rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame), c.S + segRunFrame + 8) :: σ'.live) ++
          objRegions c) ∧
      ∀ ctrl : BitVec 64, WordAt r.d (c.ma + 696#64) 8 ctrl.toNat →
        WordAt r.d (c.ma + 704#64) 8 0 → (∀ p, InRange ctrl 16 p → m.dmem.get? p = r.d.get? p) ∧
          BytesAt r.d ctrl (List.replicate 16 0xFF) ∧ OffTable r.tb [(ctrl, 16)] := by
  -- the group's facts at `Ready`
  have key : ∀ ctrl : BitVec 64, WordAt r.d (c.ma + 696#64) 8 ctrl.toNat →
      WordAt r.d (c.ma + 704#64) 8 0 → NoWrap ctrl 16 ∧
      BytesAt r.d ctrl (List.replicate 16 0xFF) ∧ GotApart ctrl 16 ∧
      Apart ctrl 16 c.sb (c.S + segRunFrame + 8) ∧ (∀ x ∈ objRegions c, Apart ctrl 16 x.1 x.2) ∧
      ∀ p, InRange ctrl 16 p → Safe c r.σ r.d p ∧ ¬ InTab c p := fun ctrl h1 h2 ↦ by
    obtain ⟨a1, a20, a3, a4, a5⟩ := hr.pre.empty.1 ctrl h1 h2
    have a2 : BytesAt r.d ctrl (List.replicate 16 0xFF) := a20
    have hstk : Apart ctrl 16 c.sb (c.S + segRunFrame + 8) := a5 _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))))
    have hob : ∀ x ∈ objRegions c, Apart ctrl 16 x.1 x.2 := fun x hx ↦ by
      refine a5 x (List.mem_append_left _ ?_)
      simp only [objRegions, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))
    refine ⟨a1, a2, a4, hstk, hob, fun p hp ↦ ⟨⟨⟨a3 p ⟨_, List.mem_singleton_self _, hp⟩, ?_⟩,
      not_inRange_of_apart' hstk a1 hr.sofar.stack_noWrap hp⟩, fun ht ↦
      not_inRange_of_apart' (hob _ (ma_obj c)) a1 (hL.objs_noWrap _ (ma_obj c)) hp (tab_obj ht)⟩⟩
    obtain ⟨i, hi, rfl⟩ := InRange.exists hp
    rw [a2 i (by simpa using hi)]
    rfl
  refine ⟨fun ctrl h1 h2 ↦ ?_, fun ctrl h1 h2 ↦ ⟨fun p hp ↦ ?_, (key ctrl h1 h2).2.1,
    hr.pre.empty.2 ctrl h1 h2⟩⟩
  · have hw : ∀ o v, 696 ≤ o → o + 8 ≤ 768 → WordAt m.dmem (c.ma + BitVec.ofNat 64 o) 8 v →
        WordAt r.d (c.ma + BitVec.ofNat 64 o) 8 v := fun o v ho1 ho2 h ↦ h.of_agree fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (hM.mem_eq hL hr (show o + i < 768 by omega) (.inr (by omega))).symm
    have h1' := hw 696 _ (by decide) (by decide) h1
    have h2' := hw 704 _ (by decide) (by decide) h2
    obtain ⟨a1, a2, a4, hstk, hob, hsafe⟩ := key ctrl h1' h2'
    obtain ⟨-, -, -, -, hlv⟩ := hr.pre.emptyLive ctrl h1' h2'
    refine ⟨a1, fun i hi ↦ ?_, ?_, a4, fun x hx ↦ ?_⟩
    · obtain ⟨hs, ht⟩ := hsafe _ (inRange_off0 (show i < 16 by simpa using hi))
      rw [hM.go.safe _ hs ht]
      exact a2 i hi
    · rintro p ⟨x, hx, hp⟩ ho
      rw [List.mem_singleton] at hx
      subst hx
      obtain ⟨hs, -⟩ := hsafe p hp
      exact (hM.go.own p ho).elim hs.1.1 (isSome_isNone hs.1.2)
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hstk
        · by_cases hx0 : x ∈ r.σ.live
          · exact hlv x hx0
          · have hla := hM.sofar.apart.2.2 x hx
            exact apart_of_bytes a1 hla.2.1 (by decide) hla.2.2.2.2.1 fun p hp hin ↦
              hM.go.new_unsafe hx hx0 hin (hsafe p hp).1
      · exact hob x hx
  · obtain ⟨hs, ht⟩ := (key ctrl h1 h2).2.2.2.2.2 p hp
    exact hM.go.safe p hs ht

/-! ## The `Mem` -/

section Mem
variable {hm : MemHdrs} {nh : GPowHdr}

omit [Host] in
/-- `GPow::new(0)` is sound. -/
theorem new0_inv : (GPow.new 0).Inv := (ProverAsm.Model.Hints.GPow.Inv.new (by decide)).1

/-- **The `Mem` in memory with the placeholder table.** -/
theorem Mid.memFull (hL : Layout c) (hr : FxOk c r yp es bl) (hM : Mid c r nb σ' g m)
    (hF : MemFullAt r.d c.ma hm yp.1)
    (hb : ∀ b ∈ hm.base yp.1, b ∈ bl) (hg : GPowAt m.dmem (c.ma + 48#64) nh (GPow.new 0)) :
    MemFullAt m.dmem c.ma { hm with gh := nh } (gless yp.1) := by
  have hgrp := (hM.group hL hr).2
  obtain ⟨hw1, hw2⟩ := links_words hF
  refine hF.withG (fun h0 ↦ (hgrp _ hw1 (h0 ▸ hw2)).2.1) (fun i hi ho ↦ hM.mem_eq hL hr hi ho)
    (fun x hx ↦ AgreeAt.of_inRange fun p hp ↦ ?_)
    (fun h0 ↦ AgreeAt.of_inRange (hgrp _ hw1 (h0 ▸ hw2)).1) hg new0_inv
  exact hM.go.live_eq hL hr.sofar (hr.sofar.live_of_lv (hr.blLv.subset (hb x hx))) hp

/-- **The `Mem` held with the placeholder table** (`MemHeld`), its blocks `Ready`'s but the table's
(among `bl`), and the new table's (among those taken since). -/
theorem Mid.memHeld (hL : Layout c) (hr : FxOk c r yp es bl) (hM : Mid c r nb σ' g m)
    (hF : MemFullAt r.d c.ma hm yp.1)
    (hb : (hm.base yp.1).Sublist bl) (hnh : (nh.blocks (GPow.new 0)).Sublist nb)
    (hg : GPowAt m.dmem (c.ma + 48#64) nh (GPow.new 0)) :
    MemHeld σ' m.dmem c.ma { hm with gh := nh } (gless yp.1) r.tb := by
  have hfull := hM.memFull hL hr hF (fun b h ↦ hb.subset h) hg
  have hso := hM.sofar
  have henv := hM.env hL hr
  obtain ⟨hgrp, hgrp0⟩ := hM.group hL hr
  -- the blocks: the objects' and those taken
  have hbn : ∀ x ∈ hm.base yp.1 ++ nh.blocks (GPow.new 0), x ∈ bl ∨ x ∈ nb := fun x hx ↦
    (List.mem_append.mp hx).imp (fun h ↦ hb.subset h) fun h ↦ hnh.subset h
  have hlv : ∀ x, x ∈ bl ∨ x ∈ nb → x ∈ nb ++ r.lv := fun x hx ↦ hx.elim
    (fun h ↦ List.mem_append_right _ (hr.blLv.subset h)) fun h ↦ List.mem_append_left _ h
  have hlive : ∀ x ∈ hm.base yp.1 ++ nh.blocks (GPow.new 0), x ∈ σ'.live := fun x hx ↦
    hM.live (hlv x (hbn x hx))
  have hreg : ∀ x ∈ memRegions c.ma { hm with gh := nh } (gless yp.1), NoWrap x.1 x.2 ∧ 0 < x.2 ∧
      (∀ p, InRange x.1 x.2 p → Wable c (nb ++ r.lv) p) ∧
      ∀ p, RoByte p → ¬ InRange x.1 x.2 p := fun x hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hL.objs_noWrap _ (ma_obj c), by show 0 < memBytes; decide, fun p hp ↦
        .inr ⟨_, List.mem_append_left _ (ma_obj c), hp⟩, fun p hp ↦ (hM.constOff hL hr hp).1⟩
    · have hx' : x ∈ hm.base yp.1 ++ nh.blocks (GPow.new 0) := hx
      have hla := hso.apart.2.2 x (hlive x hx')
      exact ⟨hla.2.1, hla.2.2.2.2.1, fun p hp ↦
        .inr ⟨x, List.mem_append_right _ (hlv x (hbn x hx')), hp⟩, fun p hp ↦
        (hM.constOff hL hr hp).2 x (hbn x hx')⟩
  refine {
    full := hfull
    mapped := fun i hi ↦ (hso.obj_safe hL (ma_obj c) (inRange_off0 hi)).1.2
    live := fun b hb' ↦ ?_
    table := henv.table.1
    disj := ⟨fun x hx ↦ (hreg x hx).1, ?_⟩
    notOwned := ?_
    got := fun x hx l hl i hi hin ↦
      (hso.wOk _ ((hreg x hx).2.2.1 _ hin)).2.2.2.1 l hl i hi rfl
    offTable := fun x hx ↦ ⟨?_, fun h e b hb' ↦ ?_⟩
    consts := fun x hx ↦ ⟨fun l hl ↦ ?_, ?_, ?_⟩
    vtable := fun x hx ↦ ?_
    pos := fun b hb' ↦ (hreg b (List.mem_cons_of_mem _ hb')).2.1
    liveOff := fun b hb' p hp hma ↦ not_inRange_of_apart' (hso.objsLive _ (ma_obj c) b hb')
      (hL.objs_noWrap _ (ma_obj c)) (hso.apart.2.2 b hb').2.1 hma hp
    empty := ⟨fun ctrl h1 h2 ↦ ?_, fun h0 ↦ ?_⟩ }
  · have hla := hso.apart.2.2 b (hlive b hb')
    exact ⟨hlive b hb', hla.1, hla.2.1⟩
  · refine List.pairwise_cons.mpr ⟨fun b hb' ↦ hso.objsLive _ (ma_obj c) b (hlive b hb'), ?_⟩
    show List.Pairwise _ (hm.base yp.1 ++ nh.blocks (GPow.new 0))
    have hd := List.pairwise_append.mp hM.disj.2
    exact List.pairwise_append.mpr ⟨hd.2.1.sublist (hb.trans hr.blLv), hd.1.sublist hnh,
      fun a ha b hb' ↦ Merge.apart_swap (hd.2.2 b (hnh.subset hb') a
        (hr.blLv.subset (hb.subset ha)))⟩
  · rintro p ⟨x, hx, hp⟩
    exact (hso.wOk p ((hreg x hx).2.2.1 p hp)).1
  · exact apart_of_bytes (hreg x hx).1 henv.table.1.2.1 (hreg x hx).2.1 (by decide) fun p hp ht ↦
      (hso.wOk p ((hreg x hx).2.2.1 p hp)).2.1 (.inl ht)
  · have ht := henv.table.1
    rw [e] at ht
    have hlt := hso.apart.2.2 b (tableBlocks_live ht b hb').1
    exact apart_of_bytes (hreg x hx).1 hlt.2.1 (hreg x hx).2.1 hlt.2.2.2.2.1 fun p hp hin ↦
      (hso.wOk p ((hreg x hx).2.2.1 p hp)).2.1 (.inr ⟨h, e, b, hb', hin⟩)
  · exact apart_of_bytes (henv.consts.1.1 l hl).2.2.1 (hreg x hx).1 (by decide) (hreg x hx).2.1
      fun p hp ↦ (hreg x hx).2.2.2 p (.inl (.inl ⟨l, hl, hp⟩))
  · exact apart_of_bytes henv.consts.1.2.2.1 (hreg x hx).1 (by decide) (hreg x hx).2.1
      fun p hp ↦ (hreg x hx).2.2.2 p (.inl (.inr (.inl hp)))
  · exact apart_of_bytes henv.consts.1.2.1.2.1.2.1 (hreg x hx).1 (by decide) (hreg x hx).2.1
      fun p hp ↦ (hreg x hx).2.2.2 p (.inl (.inr (.inr hp)))
  · exact apart_of_bytes henv.consts.2.1.2 (hreg x hx).1 (by decide) (hreg x hx).2.1
      fun p hp ↦ (hreg x hx).2.2.2 p (.inr hp)
  · obtain ⟨a1, a2, a3, a4, a5⟩ := hgrp ctrl h1 h2
    refine ⟨a1, a2, a3, a4, fun x hx ↦ a5 x ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_append_right _ (ma_obj c)
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ (hlive x hx))
  · obtain ⟨hw1, hw2⟩ := links_words hF
    have h0' : hm.t.mask = 0 := h0
    exact (hgrp0 _ hw1 (h0' ▸ hw2)).2.2

end Mem

/-! ## The objects -/

/-- **The objects at the launch** hold `yp` with the placeholder table (`ObjsHeld`), owning
`Ready`'s blocks with the taken table's (`r.gh`'s) replaced by the new one's; the `Mem` at its
headers there, its page table's pointer `Ready`'s, its pages among the blocks kept. -/
theorem objsHeld_go (hL : Layout c) (hr : FxOk c r yp es bl) (hM : Mid c r nb σ' g m)
    {nh : GPowHdr}
    (hnh : (nh.blocks (GPow.new 0)).Sublist nb)
    (hg : GPowAt m.dmem (c.ma + 48#64) nh (GPow.new 0)) :
    ∃ (hm : MemHdrs) (X T : List Region), bl = X ++ (r.gh.blocks r.t ++ T) ∧
      ObjsHeld c σ' r.tb m.dmem yp es (X ++ (nh.blocks (GPow.new 0) ++ T)) ∧
      MemFullAt r.d c.ma hm yp.1 ∧ hm.pt.ptr = r.pt ∧
      MemFullAt m.dmem c.ma { hm with gh := nh } (gless yp.1) ∧
      ∀ i < yp.1.pages, (hm.pg i, WalkMem.pageBytes) ∈ X := by
  obtain ⟨hm, egh, ept, et, -, hs, ent, hc, pcs, rh, hk, hF, hR, hE, h240, hRS, hV, hH, hbl, hform, hvecs⟩ :=
    hr.objs
  have hbl' : bl = hm.base yp.1 ++ (r.gh.blocks r.t ++ (hs.block 40 ++ (hc.block 4 ++
      (rowSetBlocks rh ++ hk.block lanesBytes)))) := by
    rw [hbl, WalkMem.MemHdrs.blocks_eq, egh, et]
    simp only [List.append_assoc]
  have hb : (hm.base yp.1).Sublist bl := by
    rw [hbl']
    exact List.sublist_append_left _ _
  have hfull := hM.memFull hL hr hF (fun b h ↦ hb.subset h) hg
  refine ⟨hm, _, _, hbl', ?_, hF, ept, hfull, fun i hi ↦
    WalkMem.E2.Callee.mem_base_page hi⟩
  -- the objects' blocks keep their bytes
  have hinB : ∀ L : List Region, (∀ x ∈ L, x ∈ bl) → ∀ p, InRegions L p →
      m.dmem.get? p = r.d.get? p := fun L hL' p ⟨x, hx, hin⟩ ↦
    hM.go.live_eq hL hr.sofar (hr.sofar.live_of_lv (hr.blLv.subset (hL' x hx))) hin
  have sub : ∀ L : List Region, (∀ x ∈ L, x ∈ hm.base yp.1 ++ (r.gh.blocks r.t ++ (hs.block 40 ++
      (hc.block 4 ++ (rowSetBlocks rh ++ hk.block lanesBytes))))) → ∀ x ∈ L, x ∈ bl :=
    fun L hL' x hx ↦ hbl' ▸ hL' x hx
  have hraE : ∀ p, InRange c.ra 288 p → m.dmem.get? p = r.d.get? p := fun p hp ↦
    hM.obj_eq hL hr (x := (c.ra, runBytes)) List.mem_cons_self hp
  have hlaE : ∀ p, InRange c.la 24 p → m.dmem.get? p = r.d.get? p := fun p hp ↦
    hM.obj_eq hL hr (x := (c.la, 24)) (List.mem_cons_of_mem _ List.mem_cons_self) hp
  have hra : ∀ o i, o + i < 288 → m.dmem.get? (c.ra + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      r.d.get? (c.ra + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o i h ↦
    hraE _ (ProverX64V3Clmul.Hints.inRange_off h)
  have hreads : ∀ p, c.K.reads p → m.dmem.get? p = r.d.get? p := fun p hp ↦
    hM.go.safe p (RunFoot.safe hL hr.sofar hr.env (.inl hp)) (runFoot_offTab hr.pre (.inl hp))
  refine ⟨{ hm with gh := nh }, hs, ent, hc, pcs, rh, hk,
    hM.memHeld hL hr hF hb hnh hg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (hM.group hL hr).1,
    fun r hr ↦ ⟨(hform r hr).1, fun v hv ↦ ((hform r hr).2 v hv).2⟩, hvecs⟩
  · -- the `Run`
    refine hR.agree (AgreeAt.of_inRange hraE) (fun i hi j hj ↦ ?_) (fun i hi j hj ↦ ?_)
    · exact hinB (hs.block 40) (sub _ fun x hx ↦ by simp [hx]) _ (vec_elem_in hR.streams hi hj)
    · exact hinB (hc.block 4) (sub _ fun x hx ↦ by simp [hx]) _ (vec_elem_in hR.counts hi hj)
  · -- the streams' entries and names
    exact fun i hi ↦ ⟨c.K.entries_frame r.d m.dmem _ _ (hE i hi).1 hreads,
      (hE i hi).2.transfer (fun _ h ↦ h) fun j hj ↦ hinB (hs.block 40)
        (sub _ fun x hx ↦ by simp [hx]) _ (vec_elem_in hR.streams hi (by omega))⟩
  · -- the profile's `None`
    exact WordAt.of_agree h240 fun i hi ↦ hra 240 i (by omega)
  · -- the `RowSet`
    refine hRS.agree (fun i hi ↦ hra 48 i (by omega)) fun j hj i hi k hk' ↦ ?_
    obtain ⟨n, hn⟩ := hRS.2 j hj
    have h6 : j < 6 := hRS.1 ▸ hj
    have hjz : j < (rh.zip WalkMem.rowBytes).length := by simp [hRS.1, WalkMem.rowBytes]; omega
    refine hinB ((rh[j]'hj).outer.block 24) (sub _ fun x hx ↦ ?_) _ (vec_elem_in hn.1 hi hk')
    have hrs : x ∈ rowSetBlocks rh := List.mem_flatMap.mpr ⟨_, List.getElem_mem hjz, by
      rw [List.getElem_zip]
      exact List.mem_append_left _ hx⟩
    simp [hrs]
  · -- the steps' `Vec`
    exact SegWalk.VecHdrAt.agree hV (AgreeAt.of_inRange hlaE)
  · -- the steps
    refine c.K.held_move r.d m.dmem _ _ _ _ _ _ hH (fun i hi ↦ hra 48 i (by omega)) fun p hp ↦ ?_
    rcases hp with hp | hp
    · exact hlaE p hp
    · exact hinB _ (sub _ fun x hx ↦ by
        rcases List.mem_append.mp hx with hx | hx <;> simp [hx]) p hp
  · -- the blocks
    show _ = hm.base yp.1 ++ nh.blocks (GPow.new 0) ++ hs.block 40 ++ hc.block 4 ++
      rowSetBlocks rh ++ hk.block lanesBytes
    simp only [List.append_assoc]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
