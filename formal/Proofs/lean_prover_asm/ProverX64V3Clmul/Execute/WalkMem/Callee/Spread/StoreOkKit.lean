module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Entry

/-!
# `Mem::spread` (x86-64): the invariant across a cell's store and a call on the `Mem`

- `MemHeld.setCell`: the `Mem` held after memory changed only in one cell's 32 bytes, which hold
  `y`: the `Mem` with cell `c` `y`;
- `SInv.setCell`: the run's invariant after such a store;
- `SInv.memCallPre`: at a call from the body (RSP at the frame's base), the callee's
  `MemCallPre` with the callees' stack `S`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame not_inRange_of_apart' not_isNone_of_isSome scratchRet_iff
  toNat_sub_of_le)
open ProverX64V3Clmul.Execute.SegWalk (inRange_of_lt not_own_of_live errBytes AgreeAt handed_byte)
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr pageCells)
open ProverAsm.Model.Execute (Mem Cell)
open ProverAsm.Model.Hints (GPow babyTable)

public section

section
variable [Kraken.Labels] {σ : RtState} {d d' : DataMem} {ma : BitVec 64} {hm : MemHdrs}
  {x : Mem GPow} {tb : Option GPowHdr}

/-- **The `Mem` held after one cell's store**: memory kept mapped, changed only in cell `c`'s 32
bytes, which hold `y`. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemHeld.setCell (H : MemHeld σ d ma hm x tb)
    {c : Nat} (hc : c < pageCells * x.pages) (hk : Kept d d')
    (hag : ∀ p, ¬ InRange (cellAddr hm.pg c) 32 p → d'.get? p = d.get? p) {y : Cell}
    (hy : CellAt d' (cellAddr hm.pg c) y) (hyl : y.state = .linked → c < x.used) :
    MemHeld σ d' ma hm (x.setCell c y) tb := by
  -- The cell's page, a block of the `Mem`.
  have hq : (hm.pg (c / pageCells), pageBytes) ∈ hm.blocks x :=
    (hm.blocks_perm x).mem_iff.mpr (List.mem_append_left _ (page_mem hc))
  have hq' : (hm.pg (c / pageCells), pageBytes) ∈ memRegions ma hm x := List.mem_cons_of_mem _ hq
  have hnwq : NoWrap (hm.pg (c / pageCells)) pageBytes := H.disj.1 _ hq'
  -- A range apart from the page holds no byte of the cell.
  have off : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n →
      Apart a n (hm.pg (c / pageCells)) pageBytes → ∀ p, InRange a n p → d'.get? p = d.get? p :=
    fun hnw hap p hp ↦ hag p fun hpc ↦ not_inRange_of_apart' hnw hnwq hap hp (cell_in_page hnwq hpc)
  have hnwM : NoWrap ma memBytes := H.disj.1 _ List.mem_cons_self
  have hapM : Apart ma memBytes (hm.pg (c / pageCells)) pageBytes :=
    (List.pairwise_cons.mp H.disj.2).1 _ hq
  have hagM : AgreeAt d d' ma memBytes := SegWalk.AgreeAt.of_inRange (off hnwM hapM)
  have hDj : Disjoint ((ma, memBytes) :: hm.blocks x) := H.disj
  have e : ma + 696#64 + 8#64 = ma + 704#64 := by rw [BitVec.add_assoc]; rfl
  have hEmpty : hm.t.mask = 0 → NoWrap hm.ctrl 16 ∧ BytesAt d hm.ctrl (List.replicate 16 0xFF) ∧
      NotOwned σ [(hm.ctrl, 16)] ∧ GotApart hm.ctrl 16 ∧
      ∀ r ∈ memRegions ma hm x, Apart hm.ctrl 16 r.1 r.2 := fun h0 ↦ by
    obtain ⟨hw1, hw2⟩ := links_words H.full
    exact H.empty.1 hm.ctrl hw1 (by rw [← h0]; exact hw2)
  have hEp : hm.t.mask = 0 → ∀ q ∈ (ma, memBytes) :: pageRegs hm.pg x.pages,
      Apart hm.ctrl 16 q.1 q.2 := fun h0 q hq ↦ by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (hEmpty h0).2.2.2.2 _ List.mem_cons_self
    · exact (hEmpty h0).2.2.2.2 q (List.mem_cons_of_mem _ ((hm.blocks_perm x).mem_iff.mpr
        (List.mem_append_left _ hq)))
  have hT := H.offTable _ hq'
  refine {
    full := H.full.setCell hDj (fun h0 ↦ ⟨(hEmpty h0).1, (hEmpty h0).2.1⟩) hEp hc hag hy hyl
    mapped := fun i hi ↦ hk _ (H.mapped i hi)
    live := fun b hb ↦ ⟨(H.live b hb).1, fun i hi ↦ hk _ ((H.live b hb).2.1 i hi),
      (H.live b hb).2.2⟩
    table := Hints.DlogTableAt.of_agree H.table hk fun p hp ↦ by
      rcases hp with hp | ⟨g, hg, b, hb, hpb⟩
      · exact off H.table.2.1 (apart_symm' hT.1) p hp
      · have ht := H.table
        rw [hg] at ht
        exact off (ht.2.2.2.2.2.2.2.1 b hb).2.2 (apart_symm' (hT.2 g hg b hb)) p hpb
    disj := H.disj
    notOwned := H.notOwned
    got := H.got
    offTable := H.offTable
    consts := H.consts
    vtable := H.vtable
    pos := H.pos
    liveOff := H.liveOff
    empty := ⟨fun ctrl hc' h0 ↦ ?_, H.empty.2⟩ }
  have hc'' : WordAt d (ma + 696#64) 8 ctrl.toNat :=
    SegWalk.wAgreeLit 696 hc' (fun i hi ↦ (hagM i hi).symm) (by decide)
  have h0' : WordAt d (ma + 704#64) 8 0 :=
    SegWalk.wAgreeLit 704 h0 (fun i hi ↦ (hagM i hi).symm) (by decide)
  obtain ⟨hw1, hw2⟩ := links_words H.full
  have hmask : hm.t.mask = 0 := wordAt_eq hw2 h0'
  have hctrl : ctrl = hm.ctrl := (BitVec.eq_of_toNat_eq (wordAt_eq hw1 hc'')).symm
  subst hctrl
  obtain ⟨hnw, hby, hno0, hgot, hap⟩ := hEmpty hmask
  exact ⟨hnw, SegWalk.BytesAt.agree hby (SegWalk.AgreeAt.of_inRange (off hnw (hap _ hq'))),
    hno0, hgot, hap⟩

end

variable [Kraken.Labels] {c : SCtx} {s : St} {tmp : List Region} {m m' : MachineData}

/-- **The invariant after one cell's store**: memory kept mapped, changed only in cell `p`'s 32
bytes, which hold `y`. -/
theorem SInv.setCell (h : SInv c s tmp m) (hP : c.Pre) {p : Nat}
    (hc : p < pageCells * s.x.pages) (hk : Kept m.dmem m'.dmem)
    (hag : ∀ q, ¬ InRange (cellAddr s.hm.pg p) 32 q → m'.dmem.get? q = m.dmem.get? q) {y : Cell}
    (hy : CellAt m'.dmem (cellAddr s.hm.pg p) y) (hyl : y.state = .linked → p < s.x.used)
    (hdf : m'.df = false) : SInv c { s with x := s.x.setCell p y } tmp m' := by
  have H := h.held
  have hq : (s.hm.pg (p / pageCells), pageBytes) ∈ s.hm.blocks s.x :=
    (s.hm.blocks_perm s.x).mem_iff.mpr (List.mem_append_left _ (page_mem hc))
  have hql : (s.hm.pg (p / pageCells), pageBytes) ∈ s.σ.live := (H.live _ hq).1
  have hnwq : NoWrap (s.hm.pg (p / pageCells)) pageBytes := (H.live _ hq).2.2
  have inPage : ∀ q, InRange (cellAddr s.hm.pg p) 32 q →
      InRange (s.hm.pg (p / pageCells)) pageBytes q := fun q hq' ↦ cell_in_page hnwq hq'
  have hla := h.step.frame.2.2.1
  have hgs := h.step.frame.2.2.2.2.2
  refine ⟨h.step.write hk hag (fun q hq' ↦ ?_) (fun q hq' ↦ not_own_of_live hla hql (inPage q hq'))
      (fun l hl i hi hq' ↦ hgs.2.1 _ hql l hl i hi (inPage _ hq')),
    H.setCell hc hk hag hy hyl, fun i hi ↦ ?_, h.mask, h.tmpLive, h.tmpApart, h.tmpTable, hdf⟩
  · rcases (h.src hP (List.mem_append_left _ hq) (inPage q hq')).1 with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inl h1))
  · refine (hag _ fun hpc ↦ ?_).trans (h.kept i hi)
    have hnwM : NoWrap c.ma memBytes := H.disj.1 _ List.mem_cons_self
    exact not_inRange_of_apart' hnwM hnwq ((List.pairwise_cons.mp H.disj.2).1 _ hq)
      (inRange_of_lt _ (by unfold memBytes; rcases hi with hi | hi | hi <;> omega)) (inPage _ hpc)

/-! ## A call on the `Mem` from the body -/

omit [Kraken.Labels] in
/-- **A range of which no byte is the call's stack** is apart from it. -/
theorem apart_stack_of {a : BitVec 64} {n : Nat} (hn : 0 < n) (hnw : NoWrap a n)
    (hq : ∀ q, InRange a n q → ¬ scratchRet c.m0 c.T q) :
    Apart a n (rspOf c.m0 - BitVec.ofNat 64 c.T) (c.T + 8) :=
  apart_of_notIn hn (by omega) hnw fun i hi hin ↦ hq _ hin (inRange_of_lt _ hi)

/-- **A constant's byte is mapped.** -/
theorem hintsConsts_mapped {σ : RtState} {n : Nat} (h : HintsConsts σ m n) {p : BitVec 64}
    (hp : ConstByte p) : (m.dmem.get? p).isSome := by
  rcases hp with ⟨l, hl, hp⟩ | hp
  · have hlt : (p - addrOf l).toNat < Field.Inv.spillBytes.length := by
      simpa [InRange, Field.Inv.spillBytes] using hp
    have := (h.1 l hl).1 _ hlt
    rw [add_sub_toNat'] at this
    rw [this]; rfl
  · have hk : (p - addrOf Field.Inv.frobLabel).toNat < 6144 := hp
    set k := (p - addrOf Field.Inv.frobLabel).toNat with hkdef
    have := h.2.1 (k / 2048) (by omega) (k % 2048 / 8) (by omega) (k % 8) (by simp; omega)
    have e : addrOf Field.Inv.frobLabel + BitVec.ofNat 64 (2048 * (k / 2048)) +
        BitVec.ofNat 64 (8 * (k % 2048 / 8)) + BitVec.ofNat 64 (k % 8) = p := by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        show 2048 * (k / 2048) + (8 * (k % 2048 / 8) + k % 8) = k by omega, hkdef, add_sub_toNat']
    rw [e] at this
    rw [this]; rfl

/-- **A read-only byte keeps its value and is not the runtime's**: a byte of a range apart from
the start's `Mem`, from the call's stack, off `TABLE` at the start and apart from the result, not
the runtime's at the start, mapped. -/
theorem SInv.ro_same (h : SInv c s tmp m) (hP : c.Pre) {a : BitVec 64} {n : Nat} (hnw : NoWrap a n)
    (hapM : ∀ r ∈ memRegions c.ma c.hm0 c.x0, Apart a n r.1 r.2)
    (hst : Apart a n (rspOf c.m0 - BitVec.ofNat 64 c.T) (c.T + 8)) (hT0 : OffTable c.tb0 [(a, n)])
    (hout : Apart a n c.out errBytes) (ho : ∀ i < n, ¬ c.σ0.own (a + BitVec.ofNat 64 i))
    {p : BitVec 64} (hp : InRange a n p) (hmap : (c.m0.dmem.get? p).isSome) :
    m.dmem.get? p = c.m0.dmem.get? p ∧ ¬ s.σ.own p := by
  have ho' : ¬ c.σ0.own p := by
    have := ho _ hp
    rwa [add_sub_toNat'] at this
  have hB : ¬ InRegions c.B0 p := fun ⟨b, hb, hpb⟩ ↦ not_inRange_of_apart' hnw
    (hP.1.held.disj.1 b (List.mem_cons_of_mem _ hb)) (hapM b (List.mem_cons_of_mem _ hb)) hp hpb
  have hTm : ¬ TableMem s.tb p := by
    have ht := h.held.table
    rintro (hpr | ⟨g, hg, b, hb, hpb⟩)
    · exact not_inRange_of_apart' hnw ht.2.1 (hT0 _ List.mem_cons_self).1 hp hpr
    · rw [hg] at ht
      have hbnw := (ht.2.2.2.2.2.2.2.1 b hb).2.2
      cases ht0 : c.tb0 with
      | some g0 =>
        have e : s.tb = c.tb0 := h.step.table (by rw [ht0]; rfl)
        rw [e, ht0, Option.some.injEq] at hg
        subst hg
        exact not_inRange_of_apart' hnw hbnw ((hT0 _ List.mem_cons_self).2 _ ht0 b hb) hp hpb
      | none =>
        have hnew : b ∈ tableNew c.tb0 s.tb := by rw [ht0, hg]; exact hb
        rcases (handed_byte (h.step.tableHanded b hnew) hpb).1 with h1 | h1 | h1
        · exact ho' h1
        · exact not_isNone_of_isSome hmap h1
        · exact hB h1
  have hW : ¬ c.W p := by
    rintro (hs | hm' | ho'')
    · exact not_inRange_of_apart' hnw (Calib.frame_noWrap hP.1.rt.1) hst hp
        (scratchRet_of_scratch hs)
    · exact not_inRange_of_apart' hnw (hP.1.held.disj.1 _ List.mem_cons_self)
        (hapM _ List.mem_cons_self) hp hm'
    · exact not_inRange_of_apart' hnw hP.2.1.2.1 hout hp ho''
  exact ⟨h.same ho' hmap hB hTm hW, h.notOwn ho' hmap hB⟩

/-- **The callee's precondition at a call on the `Mem` from the body**, RSP at the frame's base. -/
theorem SInv.memCallPre (h : SInv c s tmp m) (hP : c.Pre) (hr : rspOf m = c.F) :
    MemCallPre c.rt c.S s.σ c.ma s.hm s.x s.tb m := by
  have P := hP.1
  have hT := P.rt.1.1
  have hF := hP.F_toNat
  have e : c.T = c.S + 352 := rfl
  have hrN : (rspOf m).toNat = (rspOf c.m0).toNat - 352 := by rw [hr, hF]
  have hcO : ConstsOff [(c.out, errBytes)] := hP.2.2.2.2.2.2.2.2.1
  have hvO : Apart (addrOf vtableLabel + 32#64) 8 c.out errBytes := hP.2.2.2.2.2.2.2.2.2.1
  -- `TABLE`'s blocks at the start, apart from the constants.
  have hTc : ∀ g, c.tb0 = some g → ConstsOff (g.blocks babyTable) := fun g hg ↦ by
    have ht := P.held.table
    rw [hg] at ht
    exact ht.2.2.2.2.2.2.2.2.2
  have hconst : ∀ p, ConstByte p → (c.m0.dmem.get? p).isSome →
      m.dmem.get? p = c.m0.dmem.get? p ∧ ¬ s.σ.own p := by
    rintro p (⟨l, hl, hp⟩ | hp) hmap
    · have hca := (P.consts.1 l hl).2.2
      exact h.ro_same hP hca.1 (fun r hr ↦ (P.held.consts r hr).1 l hl) hca.2.1
        (fun r hr ↦ by
          rw [List.mem_singleton.mp hr]
          exact ⟨P.constsOff.1 l hl, fun g hg b hb ↦ ((hTc g hg) b hb).1 l hl⟩)
        ((hcO _ List.mem_cons_self).1 l hl) hca.2.2 hp hmap
    · have hca := P.consts.2.2
      exact h.ro_same hP hca.1 (fun r hr ↦ (P.held.consts r hr).2) hca.2.1
        (fun r hr ↦ by
          rw [List.mem_singleton.mp hr]
          exact ⟨P.constsOff.2, fun g hg b hb ↦ ((hTc g hg) b hb).2⟩)
        (hcO _ List.mem_cons_self).2 hca.2.2 hp hmap
  -- The vtable's word.
  have hv := P.vtable.1
  have hvo := P.vtable.2
  have hvb : ∀ i < 8, m.dmem.get? (addrOf vtableLabel + 32#64 + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (addrOf vtableLabel + 32#64 + BitVec.ofNat 64 i) ∧
      ¬ s.σ.own (addrOf vtableLabel + 32#64 + BitVec.ofNat 64 i) := fun i hi ↦
    h.ro_same hP hvo.1 (fun r hr ↦ P.held.vtable r hr) hvo.2.1 P.vtableTable hvO hvo.2.2
      (inRange_of_lt _ hi) (hv.1.1 i hi)
  -- A held block is apart from the call's stack.
  have hheld : ∀ b ∈ s.hm.blocks s.x ++ tmp,
      Apart b.1 b.2 (rspOf c.m0 - BitVec.ofNat 64 c.T) (c.T + 8) := fun b hb ↦
    apart_stack_of (h.bheld.pos b hb) (h.bheld.live b hb).2.2 fun q hq hs ↦ src_not_stack hs
      (h.src hP hb hq)
  refine ⟨h.rtPre_frame hP hr, h.df, by rw [hrN]; have := P.align; omega, h.held,
    hintsConsts_keep P.consts (fun p hp hmap ↦ (hconst p hp hmap).1)
      (fun p hp ↦ (hconst p hp (hintsConsts_mapped P.consts hp)).2) hT (by omega) (by omega)
      (by omega),
    ⟨⟨WordAt.of_agree hv.1 fun i hi ↦ (hvb i hi).1, hv.2⟩,
      ⟨hvo.1, (hvo.of_stack hT (by omega) (by omega) (by omega)).2.1, fun i hi ↦ (hvb i hi).2⟩⟩,
    P.constsOff, ⟨hP.apartSub hr P.tableOff.1, fun g hg b hb ↦ ?_⟩,
    h.tableOff (by decide) hvo.1 (hP.notSrc hvo.1 hv.1.1 hvo.2.2
      (fun r hr ↦ P.held.vtable r (List.mem_cons_of_mem _ hr))) P.vtableTable,
    fun r hrm ↦ ?_, fun h0 ↦ ?_⟩
  · -- `TABLE`'s blocks: the start's, or handed out, none of the call's stack.
    refine hP.apartSub hr ?_
    have ht := h.held.table
    rw [hg] at ht
    cases ht0 : c.tb0 with
    | some g0 =>
      have e' : s.tb = c.tb0 := h.step.table (by rw [ht0]; rfl)
      rw [e', ht0, Option.some.injEq] at hg
      subst hg
      exact P.tableOff.2 _ ht0 b hb
    | none =>
      have hnew : b ∈ tableNew c.tb0 s.tb := by rw [ht0, hg]; exact hb
      exact apart_stack_of (babyBlocksPos g ht.2.2.2.2.2.1.2.1 b hb)
        (ht.2.2.2.2.2.2.2.1 b hb).2.2 fun q hq ↦ (handed_byte (h.step.tableHanded b hnew) hq).2.2
  · rcases List.mem_cons.mp hrm with rfl | hrm
    · exact hP.apartSub hr (P.stack _ List.mem_cons_self)
    · exact hP.apartSub hr (hheld r (List.mem_append_left _ hrm))
  · obtain ⟨h00, hc⟩ := h.mask h0
    rw [hc]
    exact hP.apartSub hr (P.emptyStack h00)

/-- **Off `TABLE` after a call that may build it**: a byte not the runtime's, mapped, of none of the
`Mem`'s blocks and off `TABLE`'s memory before is off it after, the new blocks handed out of the
runtime's, unmapped memory or the `Mem`'s blocks. -/
theorem tableMem_after {σ' : RtState} {tb' : Option GPowHdr}
    (hts : TableStep s.tb tb')
    (hth : ∀ b ∈ tableNew s.tb tb', Handed c.S s.σ σ' (InRegions (s.hm.blocks s.x)) m m' b.1 b.2)
    {q : BitVec 64} (ho : ¬ s.σ.own q) (hmap : (m.dmem.get? q).isSome)
    (hM : ¬ InRegions (s.hm.blocks s.x) q) (hT : ¬ TableMem s.tb q) : ¬ TableMem tb' q := by
  rintro (hq | ⟨g, hg, b, hb, hqb⟩)
  · exact hT (.inl hq)
  · cases ht : s.tb with
    | some g0 =>
      have e : tb' = s.tb := hts (by rw [ht]; rfl)
      exact hT (.inr ⟨g, e ▸ hg, b, hb, hqb⟩)
    | none =>
      have hnew : b ∈ tableNew s.tb tb' := by rw [ht, hg]; exact hb
      rcases (handed_byte (hth b hnew) hqb).1 with h1 | h1 | h1
      · exact ho h1
      · exact not_isNone_of_isSome hmap h1
      · exact hM h1

/-- **After a call on the `Mem` from the body** (RSP at the frame's base) that writes nothing but
the `Mem` and hands out no block: the invariant with the callee's `Mem` `x'`; the frame, `spread`'s
own blocks and the result kept. -/
theorem SInv.memPost (h : SInv c s tmp m) (hP : c.Pre) (hr : rspOf m = c.F) {x' : Mem GPow}
    {ret : MemHdrs → MachineData → Prop}
    (hp : MemCallPost c.rt c.S s.σ c.ma s.hm s.x s.tb x' (fun _ ↦ False) [] ret m m') :
    ∃ σ' hm' tb', SInv c ⟨σ', hm', x', tb'⟩ tmp m' ∧ ret hm' m' ∧ Saved m m' ∧
      FrameAgree c 0 m.dmem m'.dmem ∧
      ∀ q, InRegions tmp q ∨ InRange c.out errBytes q → m'.dmem.get? q = m.dmem.get? q := by
  have hF0 := hP.F_toNat
  have hT := hP.1.rt.1.1
  have e : c.T = c.S + 352 := rfl
  have hsub := hP.sub_frame hr
  have hB := h.bheld
  have H := h.held
  have hla := h.step.frame.2.2.1
  have hnotM : ∀ b ∈ tmp, b ∉ s.hm.blocks s.x := fun b hb hbM ↦ by
    have h1 := (h.tmpLive b hb).2.2 b (List.mem_cons_of_mem _ hbM)
    have h2 := (h.tmpLive b hb).2.1
    unfold Apart at h1; omega
  obtain ⟨σ', hm', tb', hs, hsv, hdf, hkept, hheld, hmask, hret, hhand, hthand, hrp⟩ :=
    BStep.of_memPost (O := tmp) (fun b hb ↦ ⟨(h.tmpLive b hb).1, hnotM b hb⟩) hp
  have hfr : Frame c.rt s.σ σ' (scratch m c.S)
      (fun p ↦ MemW c.ma s.hm s.x p ∨ False ∨ TableMem tb' p) m m' := Frame.of_post hrp
  have notTab := fun {q : BitVec 64} ↦ tableMem_after (s := s) (m := m) (m' := m') hs.table hthand (q := q)
  -- A byte of `spread`'s own blocks: not the runtime's, mapped, none of the `Mem`'s regions, off
  -- `TABLE`'s memory now.
  have tbyte : ∀ q, InRegions tmp q → ¬ s.σ.own q ∧ (m.dmem.get? q).isSome ∧
      ¬ MemW c.ma s.hm s.x q ∧ ¬ TableMem tb' q := by
    rintro q ⟨b, hb, hqb⟩
    have hbl := (h.tmpLive b hb).1
    have ho := not_own_of_live hla hbl hqb
    have hmap := isSome_of_mapped' (h.off_held hP (List.mem_append_right _ hb)).1 hqb
    obtain ⟨hf, ht⟩ := h.tmp_off hP hb hqb
    have hMW : ¬ MemW c.ma s.hm s.x q := fun hw ↦ hf (.inl hw)
    exact ⟨ho, hmap, hMW, notTab ho hmap
      (fun hw ↦ hMW (inRegions_mono (fun r hr ↦ List.mem_cons_of_mem _ hr) hw)) ht⟩
  -- A byte of the call's stack: likewise.
  have sbyte : ∀ q, scratchRet c.m0 c.T q → ¬ MemW c.ma s.hm s.x q ∧ ¬ TableMem tb' q := by
    intro q hq
    obtain ⟨hno, hreg, hma, -, ht⟩ := h.stack_off hP hq
    have hmap : (m.dmem.get? q).isSome := h.step.frame.1 _ (hP.stack0 hq).1
    have hMW : ¬ MemW c.ma s.hm s.x q := by
      rintro ⟨r, hr, hqr⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hma hqr
      · exact hreg ⟨r, List.mem_append_left _ hr, hqr⟩
    exact ⟨hMW, notTab hno hmap
      (fun hw ↦ hMW (inRegions_mono (fun r hr ↦ List.mem_cons_of_mem _ hr) hw)) ht⟩
  -- The result's bytes: likewise.
  have obyte : ∀ q, InRange c.out errBytes q → ¬ MemW c.ma s.hm s.x q ∧ ¬ TableMem tb' q := by
    intro q hq
    obtain ⟨hw0, hno, hf, ht, -⟩ := h.wbyte hP (.inr (.inr hq))
    have hmap : (m.dmem.get? q).isSome := isSome_of_mapped' (h.off_out hP).1 hq
    have hMW : ¬ MemW c.ma s.hm s.x q := fun hw ↦ hf (.inl hw)
    exact ⟨hMW, notTab hno hmap
      (fun hw ↦ hMW (inRegions_mono (fun r hr ↦ List.mem_cons_of_mem _ hr) hw)) ht⟩
  have hG : ∀ q, (MemW c.ma s.hm s.x q ∨ False ∨ TableMem tb' q) → ¬ scratchRet c.m0 c.T q :=
    fun q hq hs ↦ by
      rcases hq with hq | hq | hq
      · exact (sbyte q hs).1 hq
      · exact hq
      · exact (sbyte q hs).2 hq
  have hA : FrameAgree c 0 m.dmem m'.dmem := h.call_frameAgree hP hfr hG (by rw [hr]; omega)
    (by rw [hr]; exact (BitVec.add_zero _).symm) (by decide)
  have hkeep : ∀ q, InRegions tmp q ∨ InRange c.out errBytes q → m'.dmem.get? q = m.dmem.get? q :=
    fun q hq ↦ h.call_own hP hfr hsub.2 hq fun hg ↦ by
      rcases hq with hq | hq
      · rcases hg with hg | hg | hg
        · exact (tbyte q hq).2.2.1 hg
        · exact hg
        · exact (tbyte q hq).2.2.2 hg
      · rcases hg with hg | hg | hg
        · exact (obyte q hq).1 hg
        · exact hg
        · exact (obyte q hq).2 hg
  -- `spread`'s own blocks, in the step.
  have htmpL : ∀ b ∈ tmp, b ∈ σ'.live := fun b hb ↦
    (hs.live b).2 (.inr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb))))
  have tapart : ∀ b ∈ tmp, ∀ r, 0 < r.2 → (r ∈ s.hm.blocks s.x ∨
      Handed c.S s.σ σ' (InRegions (s.hm.blocks s.x)) m m' r.1 r.2) → Apart b.1 b.2 r.1 r.2 := by
    intro b hb r hr0 hr
    rcases hr with hr | hr
    · exact (h.tmpLive b hb).2.2 r (List.mem_cons_of_mem _ hr)
    · obtain ⟨-, hbpos, -⟩ := h.tmpLive b hb
      have hbnw := (h.off_held hP (List.mem_append_right _ hb)).2.1
      refine apart_of_notIn hbpos hr0 hbnw fun i hi hin ↦ ?_
      obtain ⟨ho, hmap, hMW, -⟩ := tbyte _ ⟨b, hb, hin⟩
      rcases ((hr.2.2 i hi).1) with h1 | h1 | h1
      · exact ho h1
      · exact not_isNone_of_isSome hmap h1
      · exact hMW (inRegions_mono (fun r hr ↦ List.mem_cons_of_mem _ hr) h1)
  have hh2 : BHeld σ' m'.dmem (hm'.blocks x' ++ tmp ++ []) tb' := by
    refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun g hg b hb ↦ ?_⟩
    · simp only [List.append_nil, List.mem_append] at hb
      rcases hb with hb | hb
      · exact hheld.live b hb
      · obtain ⟨-, hmap, hnw⟩ := hB.live b (List.mem_append_right _ hb)
        exact ⟨htmpL b hb, fun i hi ↦ hs.frame.1 _ (hmap i hi), hnw⟩
    · simp only [List.append_nil, List.mem_append] at hb
      rcases hb with hb | hb
      · exact hheld.pos b hb
      · exact (h.tmpLive b hb).2.1
    · have ht := hheld.table
      rw [hg] at ht
      have hpos := babyBlocksPos g ht.2.2.2.2.2.1.2.1 b hb
      refine ⟨hheld.tableLive g hg b hb, hpos, fun hb' ↦ ?_⟩
      have hin : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 0) := inRange_of_lt _ hpos
      simp only [List.append_nil, List.mem_append] at hb'
      rcases hb' with hb' | hb'
      · have := (hheld.offTable b (List.mem_cons_of_mem _ hb')).2 g hg b hb
        unfold Apart at this; omega
      · exact (tbyte _ ⟨b, hb', hin⟩).2.2.2 (.inr ⟨g, hg, b, hb, hin⟩)
  have hstep := (BStep.trans hP.1.rt.2.2.1 hP.1.held.live h.step hB hs hh2
    fun q hq _ ↦ hP.stack0 hq).mono (W' := c.W) (B' := hm'.blocks x' ++ tmp)
    (fun q hq ↦ by
      rcases hq with hq | hq | hq | hq
      · exact hq
      · exact .inr (.inl hq)
      · exact .inl (hsub.2 q hq)
      · exact hq.elim)
    (fun b ↦ by simp only [List.append_nil])
  refine ⟨σ', hm', tb', ⟨hstep, hheld, fun i hi ↦ (hkept i hi).trans (h.kept i hi),
    fun h0 ↦ ⟨(h.mask (hmask h0).1).1, (hmask h0).2.trans (h.mask (hmask h0).1).2⟩,
    fun b hb ↦ ⟨htmpL b hb, (h.tmpLive b hb).2.1, fun r hr ↦ ?_⟩, h.tmpApart, fun r hr ↦ ?_, hdf⟩,
    hret, hsv, hA, hkeep⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact (h.tmpLive b hb).2.2 _ List.mem_cons_self
    · exact tapart b hb r (hheld.pos r hr) (hhand r (List.mem_append_left _ hr))
  · refine ⟨(h.tmpTable r hr).1, fun g hg b hb ↦ ?_⟩
    replace hg : tb' = some g := hg
    obtain ⟨-, hrpos, -⟩ := h.tmpLive r hr
    have hrnw := (h.off_held hP (List.mem_append_right _ hr)).2.1
    have ht := hheld.table
    rw [hg] at ht
    refine apart_of_notIn hrpos (babyBlocksPos g ht.2.2.2.2.2.1.2.1 b hb) hrnw fun i hi hin ↦ ?_
    exact (tbyte _ ⟨r, hr, hin⟩).2.2.2 (.inr ⟨g, hg, b, hb, inRange_of_lt _ hi⟩)

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
