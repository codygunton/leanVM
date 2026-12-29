module

public import ProverAsm.Runtime.X64.GrowOneAlloc
public import ProverX64V3Clmul.Execute.Links.Push
public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Descend
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.CallPre
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Swap

/-!
# `Mem::link` (x86-64): runs on the `Mem`

`Mem::link` composes runs that swap some of the `Mem`'s blocks (`Swap.SwapRun`): `Mem::grow`'s, its
own writes in a page, and a push's on the links' blocks. Between the push of the first half and the
growth of the second, a link may lead to a cell not covered yet, so the `Mem` is held without that
bound (`MemCallPre0`).

- `MemFull0.update`: the `Mem` in memory with new cells and new links;
- `MemCallPre0.held`: `MemHeld`, once the links are bounded again;
- `SwapRun.pre0`: after a run, the machine is on the new `Mem`; `SwapRun.trans`: a run after one
  taken as a whole; `SwapRun.rebase`: a callee's run as one from its caller's state;
  `SwapRun.writes`: writes in some of the blocks and on the stack;
- `MemCallPre0.descend`: lower on the stack, at a call;
- `SwapRun.post`: a function's run, taken as a whole, is a call on the `Mem`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Swap

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.KeccakGkr (Frame not_isNone_of_isSome not_inRange_of_apart' isNone_of_kept
  apart_of_pairwise toNat_sub_of_le scratchRet_iff)

open ProverX64V3Clmul.Execute.WalkMem.E2.Callee

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange AgreeAt.get inRange_of_off
  not_both_off wAgree0 wAgreeLit wAgreeOff vec_agree vec_elem_agree VecHdrAt.agree)

open ProverX64V3Clmul.Execute.SegRun (MemAt PagesAt CellAt cellAddr cellBytes LinksAt linkBucket
  pageCells)

open ProverAsm.Model.Execute (Mem Cell)

open ProverAsm.Model.Hints (GPow)

public section

/-! ## The `Mem` in memory -/

/-- **The `Mem` with new cells and new links**: memory that agrees on the `Mem`'s bytes but the
links' header, on the page table's, the unwritten reads' and the g-power table's blocks, and that
holds the cells `cells'` and the links' table `t'` at `ctrl'`. -/
theorem MemFull0.update {d d' : DataMem} {ma : BitVec 64} {hm : MemHdrs} {x : Mem GPow}
    (H : MemFull0 d ma hm x) (hM0 : AgreeAt d d' ma 696) (hM1 : AgreeAt d d' (ma + 728#64) 40)
    (hpt : ∀ b ∈ hm.pt.block 8, AgreeAt d d' b.1 b.2)
    (hrd : ∀ b ∈ hm.rd.block 4, AgreeAt d d' b.1 b.2)
    (hgh : ∀ b ∈ hm.gh.blocks x.g, AgreeAt d d' b.1 b.2) {cells' : Nat → Cell}
    (hcells : ∀ k < pageCells * x.pages, CellAt d' (cellAddr hm.pg k) (cells' k))
    (hfresh : ∀ k, pageCells * x.pages ≤ k → cells' k = Cell.unwritten) {ctrl' : BitVec 64}
    {t' : ProverAsm.Model.Segments.RawTable (List Nat)} {lv' : List Region} {ls' : Nat → List Nat}
    (hL : LinksAt d' (ma + 696#64) ctrl' t' ls')
    (hG : SegWalk.GenTableAt 32 ProverAsm.Runtime.HashTable.enc32
      ProverAsm.Runtime.HashTable.foldHash32 UInt32.toNat d' (ma + 696#64) ctrl' t')
    (hV : ∃ lvh : Nat → VecHdr, lv' = linkBlocks t' lvh ∧
      ∀ i ≤ t'.mask, (t'.ctrl i).toNat < 0x80 →
        VecHdrAt d' (linkBucket ctrl' i + 8#64) (lvh i) (t'.val i).length ∧
          4 * (lvh i).cap.toNat < 2 ^ 63) :
    MemFull0 d' ma { hm with ctrl := ctrl', t := t', lv := lv' }
      { x with cells := cells', links := ls' } := by
  have hP := H.mem.pages
  have hM1' : ∀ o k, o + k ≤ 40 → AgreeAt d d' (ma + BitVec.ofNat 64 (728 + o)) k := fun o k h ↦ by
    have := hM1.sub (o := o) (k := k) h
    rwa [show ma + 728#64 + BitVec.ofNat 64 o = ma + BitVec.ofNat 64 (728 + o) by
      rw [BitVec.add_assoc, BitVec.ofNat_add]] at this
  have h48 := hM0.sub (o := 48) (k := gpowBytes) (by decide)
  exact {
    mem := {
      pages := {
        hdr := ⟨wAgree0 hP.hdr.1 hM0 (by decide), wAgreeLit 8 hP.hdr.2 hM0 (by decide)⟩
        len := wAgreeLit 16 hP.len hM0 (by decide)
        le := hP.le
        ptr := fun i hi ↦ wAgreeOff (hP.ptr i hi) (vec_agree hpt hP.le)
          (by have hi' : i < x.pages := hi; omega)
        cell := hcells }
      links := hL
      used := WordAt.of_agree H.mem.used (hM1' 8 8 (by decide))
      usedLe := H.mem.usedLe
      counts := WordAt.of_agree H.mem.counts (hM1' 32 4 (by decide)) }
    gpow := GPowAt.of_agree H.gpow fun p hp ↦ hp.elim (fun hp ↦ h48.get hp)
      fun ⟨r, hr, hp⟩ ↦ (hgh r hr).get hp
    inv := H.inv
    reads := ⟨VecHdrAt.agree H.reads.1 (hM0.sub (o := 24) (k := 24) (by decide)), fun i hi ↦
      wAgree0 (H.reads.2 i hi) (vec_elem_agree hrd H.reads.1.2.2.2 hi) (by decide)⟩
    fresh := hfresh
    linksGen := hG
    ptCap := H.ptCap
    linkVecs := hV
    ptForm := H.ptForm }

variable [Kraken.Labels] {rt : Runtime} {n n' : Nat} {σ σ' σ1 σ2 : RtState} {ma : BitVec 64}
  {hm hm' h1 h2 : MemHdrs} {x x' x1 x2 : Mem GPow} {tb : Option GPowHdr}
  {Wm Wm2 : BitVec 64 → Prop} {old new keep : List Region} {m m' m1 m2 : MachineData}

/-- **The `Mem` where memory agrees** on its regions and its links' static empty group. -/
theorem MemCallPre0.full_agree (P : MemCallPre0 rt n σ ma hm x tb m) {d' : DataMem}
    (hag : ∀ p, memFoot ma hm x p → d'.get? p = m.dmem.get? p) : MemFull0 d' ma hm x := by
  have H := P.full
  have agM : AgreeAt m.dmem d' ma memBytes := AgreeAt.of_inRange fun p hp ↦
    hag p (.inl ⟨_, List.mem_cons_self, hp⟩)
  have agB : ∀ b ∈ hm.blocks x, AgreeAt m.dmem d' b.1 b.2 := fun b hb ↦ AgreeAt.of_inRange fun p hp ↦
    hag p (.inl ⟨b, List.mem_cons_of_mem _ hb, hp⟩)
  obtain ⟨h1, h2, h3⟩ := links_agree_of H.mem.links H.linksGen H.linkVecs
    (fun h0 ↦ (P.emptyGroup h0).2.1) (agM.sub (o := 696) (k := 32) (by decide)) (fun r hr ↦ by
      unfold ProverAsm.Runtime.HashTable.regions at hr
      split at hr
      · rename_i h0
        rw [List.mem_singleton] at hr; subst hr
        exact AgreeAt.of_inRange fun p hp ↦ hag p (.inr ⟨h0, hp⟩)
      · exact agB r (by simp [MemHdrs.blocks, hr])) fun r hr ↦ agB r (by simp [MemHdrs.blocks, hr])
  have := H.update (agM.sub0 (by decide)) (agM.sub (o := 728) (by decide))
    (fun b hb ↦ agB b (by simp [MemHdrs.blocks, hb])) (fun b hb ↦ agB b (by simp [MemHdrs.blocks, hb]))
    (fun b hb ↦ agB b (by simp [MemHdrs.blocks, hb])) (cells' := x.cells) (fun k hk ↦ ?_) H.fresh h1 h2 h3
  · exact this
  · have hj : k / pageCells < x.pages := by
      rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hk
    have hmod := Nat.mod_lt k (show 0 < pageCells by decide)
    refine SegWalk.CellAt.agree (H.mem.pages.cell k hk)
      ((agB (hm.pg (k / pageCells), pageBytes) ?_).sub (o := cellBytes * (k % pageCells)) ?_)
    · simp only [MemHdrs.blocks, List.mem_append]
      exact .inl (.inl (.inl (.inl (.inr (List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩)))))
    · show cellBytes * (k % pageCells) + 32 ≤ cellBytes * pageCells
      unfold cellBytes
      omega

/-- **The `Mem` held**, its links bounded by `used`. -/
theorem MemCallPre0.held (P : MemCallPre0 rt n σ ma hm x tb m)
    (hlt : ∀ c, ∀ p ∈ x.links c, p < x.used) : MemHeld σ m.dmem ma hm x tb where
  full := P.full.full hlt
  mapped := P.mapped
  live := P.live
  table := P.table
  disj := P.disj
  notOwned := P.notOwned
  got := P.got
  offTable := P.offTable
  consts := P.constsOff
  vtable := P.vtableOff
  pos := P.pos
  liveOff := P.liveOff
  empty := P.empty

/-! ## Runs -/

/-- **After a run, on the new `Mem`** at the same RSP. -/
theorem SwapRun.pre0 (R : SwapRun rt n σ σ' ma hm x Wm old new keep m m')
    (P : MemCallPre0 rt n σ ma hm x tb m) (hfull : MemFull0 m'.dmem ma hm' x')
    (hperm : (hm'.blocks x').Perm (new ++ keep))
    (hE : hm'.t.mask = 0 → hm.t.mask = 0 ∧ hm'.ctrl = hm.ctrl) (hr : rspOf m' = rspOf m) :
    MemCallPre0 rt n σ' ma hm' x' tb m' := by
  have hmem : ∀ {r}, r ∈ memRegions ma hm' x' → r ∈ (ma, memBytes) :: keep ∨ r ∈ new :=
    fun {r} h' ↦ by
      rcases List.mem_cons.1 h' with rfl | h'
      · exact .inl List.mem_cons_self
      · exact (List.mem_append.1 (hperm.mem_iff.1 h')).symm.imp_left (List.mem_cons_of_mem _)
  have hblk : ∀ {b}, b ∈ hm'.blocks x' → b ∈ new ∨ b ∈ keep := fun hb ↦
    List.mem_append.1 (hperm.mem_iff.1 hb)
  have hkb : ∀ {b}, b ∈ keep → b ∈ hm.blocks x := fun hb ↦
    R.perm.mem_iff.2 (List.mem_append_right _ hb)
  -- A byte the runtime did not own, mapped and off the swapped blocks, is not its after.
  have hno : ∀ {p}, ¬ σ.own p → (m.dmem.get? p).isSome → ¬ InRegions old p → ¬ σ'.own p :=
    fun h1 h2 h3 ho ↦ by
      rcases R.own ho with h | h | h
      · exact h1 h
      · exact not_isNone_of_isSome h2 h
      · exact h3 h
  have hsr : ∀ p, scratchRet m' n p ↔ scratchRet m n p := fun p ↦ by unfold scratchRet; rw [hr]
  have hstk : ∀ p, scratchRet m n p →
      ¬ σ.own p ∧ (m.dmem.get? p).isSome ∧ ¬ InRegions old p := fun p hp ↦
    ⟨P.rt.2.2.2.1 p hp, isSome_of_mapped' P.rt.1.2.2 hp, fun ⟨o, ho, hpo⟩ ↦
      (P.region_ok (R.old_mem ho) hpo).2.1 hp⟩
  have hcon : ∀ p, ConstByte p → ¬ σ.own p ∧ (m.dmem.get? p).isSome ∧ ¬ scratchRet m n p ∧
      ¬ InRange ma memBytes p ∧ ¬ InRegions old p := fun p hp ↦ by
    have h := LogMissProof.HintsConsts.solid P.consts P.stack_noWrap hp
    exact ⟨h.1, h.2.1, h.2.2, LogMissProof.ConstsOff.not_in P.consts P.constsOff List.mem_cons_self
      P.noWrap hp, fun ⟨o, ho, hpo⟩ ↦ LogMissProof.ConstsOff.not_in P.consts P.constsOff
        (R.old_mem ho) (P.disj.1 o (R.old_mem ho)) hp hpo⟩
  have hvt := P.vtable
  have hvb : ∀ p, InRange (addrOf vtableLabel + 32#64) 8 p → ¬ σ.own p ∧ (m.dmem.get? p).isSome ∧
      ¬ scratchRet m n p ∧ ¬ InRange ma memBytes p ∧ ¬ InRegions old p := fun p hp ↦ by
    refine ⟨?_, isSome_of_mapped' hvt.1.1.1 hp, not_in_of_apart hvt.1.2 P.stack_noWrap hvt.2.2.1 hp,
      not_in_of_apart hvt.1.2 P.noWrap (P.vtableOff _ List.mem_cons_self) hp, fun ⟨o, ho, hpo⟩ ↦
        not_in_of_apart hvt.1.2 (P.disj.1 o (R.old_mem ho)) (P.vtableOff o (R.old_mem ho)) hp hpo⟩
    have := hvt.2.2.2 _ hp
    rwa [add_sub_toNat'] at this
  have hempty : hm.t.mask = 0 → NoWrap hm.ctrl 16 ∧
      BytesAt m'.dmem hm.ctrl (List.replicate 16 0xFF) ∧ NotOwned σ' [(hm.ctrl, 16)] ∧
      (GotApart hm.ctrl 16 ∧ hm.ctrl = addrOf SegRun.Args.emptyGroupLabel) ∧
      ∀ r ∈ memRegions ma hm' x', Apart hm.ctrl 16 r.1 r.2 := fun h0 ↦ by
    obtain ⟨hnw, hby, -, hgot, hap⟩ := P.emptyGroup h0
    have hok : ∀ p, InRange hm.ctrl 16 p →
        ¬ σ.own p ∧ (m.dmem.get? p).isSome ∧ ¬ InRegions old p := fun p hp ↦
      ⟨(P.empty_ok h0 hp).1, (P.empty_ok h0 hp).2.2, fun ⟨o, ho, hpo⟩ ↦
        not_inRange_of_apart' hnw (P.disj.1 o (R.old_mem ho)) (hap o (R.old_mem ho)) hp hpo⟩
    refine ⟨hnw, SegWalk.BytesAt.agree hby (R.empty_agree P h0), ?_, hgot, fun r h' ↦ ?_⟩
    · rintro p ⟨r, h', hp⟩
      rw [List.mem_singleton] at h'
      subst h'
      exact hno (hok p hp).1 (hok p hp).2.1 (hok p hp).2.2
    · rcases hmem h' with h' | h'
      · exact hap r (R.keep_mem h')
      · exact apart_symm (R.new_apart h' hnw (by decide) hok)
  exact {
    full := hfull
    rt := ⟨⟨by rw [hr]; exact P.rt.1.1, by rw [hr]; exact P.rt.1.2.1, fun i hi ↦ by
        rw [hr]; exact R.mapped_at (hstk _ (Hints.inRange_off0 hi))⟩, R.rt.2.1, R.rt.2.2.1, fun p hp ↦ by
        obtain ⟨h1, h2, h3⟩ := hstk p ((hsr p).1 hp)
        exact hno h1 h2 h3, R.rt.2.2.2.2.2.1, fun l hl i hi hp ↦
        P.rt.2.2.2.2.2 l hl i hi ((hsr _).1 hp)⟩
    df := R.df
    consts := Spread.hintsConsts_keep P.consts (fun p hp hs ↦ by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hcon p hp
        exact R.same ⟨h1, h3, h2⟩ (fun hw ↦ h4 (R.wm p hw)) h5) (fun p hp ↦ by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hcon p hp
        exact hno h1 h2 h5) P.rt.1.1 (by rw [hr]; exact P.rt.1.1) (by rw [hr]) (by rw [hr])
    vtable := ⟨⟨WordAt.of_agree hvt.1.1 fun i hi ↦ by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hvb _ (inRange_off0 hi)
        exact R.same ⟨h1, h3, h2⟩ (fun hw ↦ h4 (R.wm _ hw)) h5, hvt.1.2⟩, hvt.2.1, by
        rw [hr]; exact hvt.2.2.1, fun i hi ↦ by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hvb _ (inRange_off0 hi)
        exact hno h1 h2 h5⟩
    tableOff := ⟨by have := P.tableOff.1; unfold TableOffStack at this ⊢; rwa [hr],
      fun h e b hb ↦ by have := P.tableOff.2 h e b hb; rwa [hr]⟩
    stack := fun r h' ↦ by
      rw [hr]
      rcases hmem h' with h' | h'
      · exact P.stack r (R.keep_mem h')
      · exact R.new_apart h' P.stack_noWrap (by omega) fun p hp ↦ hstk p hp
    emptyStack := fun h0 ↦ by
      obtain ⟨h0', hc⟩ := hE h0
      rw [hr, hc]; exact P.emptyStack h0'
    mapped := fun i hi ↦
      have hp := Hints.inRange_off0 (b := ma) hi
      R.mapped_at ⟨(P.region_ok List.mem_cons_self hp).1, P.mapped i hi, R.not_old P List.mem_cons_self hp⟩
    live := fun b hb ↦ by
      rcases hblk hb with hb | hb
      · exact R.new_live hb
      · obtain ⟨-, hmap, hnw⟩ := P.live b (hkb hb)
        exact ⟨(R.keep_live P hb).2.2, fun i hi ↦
          have hp := Hints.inRange_off0 (b := b.1) hi
          R.mapped_at ⟨(P.region_ok (List.mem_cons_of_mem _ (hkb hb)) hp).1, hmap i hi,
            R.not_old P (List.mem_cons_of_mem _ hb) hp⟩, hnw⟩
    table := R.table P
    disj := by
      refine ⟨fun r h' ↦ (hmem h').elim (fun h' ↦ P.disj.1 r (R.keep_mem h')) fun h' ↦
        (R.new_live h').2.2, ?_⟩
      refine (List.Perm.cons (ma, memBytes) hperm.symm).pairwise ?_ fun hab ↦ apart_symm hab
      have hk := List.pairwise_cons.1 (R.pairwise P)
      refine List.pairwise_cons.2 ⟨fun r h' ↦ ?_, List.pairwise_append.2 ⟨R.apart,
        (List.pairwise_append.1 hk.2).2.1, fun b hb r h' ↦
          R.new_keep P hb (List.mem_cons_of_mem _ h')⟩⟩
      rcases List.mem_append.1 h' with h' | h'
      · exact apart_symm (R.new_keep P h' List.mem_cons_self)
      · exact hk.1 r (List.mem_append_right _ h')
    notOwned := fun p ⟨r, h', hp⟩ ↦ by
      rcases hmem h' with h' | h'
      · have h := P.region_ok (R.keep_mem h') hp
        exact hno h.1 h.2.2 (R.not_old P h' hp)
      · intro ho
        exact R.rt.2.2.1.1 r (R.new_live h').1 _ hp (by rwa [add_sub_toNat'])
    got := fun r h' ↦ (hmem h').elim (fun h' ↦ P.got r (R.keep_mem h')) fun h' ↦
      R.rt.2.2.2.2.2.1.2.1 r (R.new_live h').1
    offTable := fun r h' ↦ (hmem h').elim (fun h' ↦ P.offTable r (R.keep_mem h'))
      (R.new_offTable P r)
    constsOff := fun r h' ↦ (hmem h').elim (fun h' ↦ P.constsOff r (R.keep_mem h'))
      (R.new_consts P r)
    vtableOff := fun r h' ↦ (hmem h').elim (fun h' ↦ P.vtableOff r (R.keep_mem h')) (R.new_vtable P)
    pos := fun b hb ↦ (hblk hb).elim (R.pos b) fun hb ↦ P.pos b (hkb hb)
    liveOff := fun b hb p hpb hpm ↦ by
      rcases (R.swap b).1 hb with ⟨hl, -⟩ | hb
      · exact P.liveOff b hl p hpb hpm
      · exact not_inRange_of_apart' (R.new_live hb).2.2 P.noWrap
          (R.new_keep P hb List.mem_cons_self) hpb hpm
    empty := ⟨fun ctrl hc h0 ↦ by
        have hl := hfull.mem.links.hdr
        have hw2 := hl.mask
        rw [show ma + 696#64 + 8#64 = ma + 704#64 by rw [BitVec.add_assoc]; rfl] at hw2
        obtain ⟨h0', hctl⟩ := hE (wordAt_eq hw2 h0)
        have hc' : ctrl = hm'.ctrl := (BitVec.eq_of_toNat_eq (wordAt_eq hl.ptr hc)).symm
        rw [hc', hctl]; exact hempty h0', fun h0 ↦ by
        obtain ⟨h0', hctl⟩ := hE h0
        rw [hctl]; exact P.empty.2 h0'⟩ }

/-- **A run after a first one taken as a whole** (all the blocks swapped), at the same RSP. -/
theorem SwapRun.trans (P : MemCallPre0 rt n σ ma hm x tb m)
    (R1 : SwapRun rt n σ σ1 ma hm x Wm (hm.blocks x) (h1.blocks x1) [] m m1)
    (P1 : MemCallPre0 rt n σ1 ma h1 x1 tb m1)
    (R2 : SwapRun rt n σ1 σ2 ma h1 x1 Wm2 old new keep m1 m2) (hW : ∀ p, Wm2 p → Wm p)
    (hr : rspOf m1 = rspOf m) (hperm : (h2.blocks x2).Perm (new ++ keep)) :
    SwapRun rt n σ σ2 ma hm x Wm (hm.blocks x) (h2.blocks x2) [] m m2 := by
  have hsub : ∀ {p}, InRegions old p → InRegions (h1.blocks x1) p := fun ⟨b, hb, hp⟩ ↦
    ⟨b, R2.perm.mem_iff.2 (List.mem_append_left _ hb), hp⟩
  have hsubK : ∀ {b}, b ∈ keep → b ∈ h1.blocks x1 := fun hb ↦
    R2.perm.mem_iff.2 (List.mem_append_right _ hb)
  -- What the first run's end could give away, the start could.
  have back : ∀ p, σ1.own p ∨ (m1.dmem.get? p).isNone ∨ InRegions (h1.blocks x1) p →
      σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions (hm.blocks x) p := fun p hp ↦ by
    rcases hp with hp | hp | hp
    · exact R1.own hp
    · exact R1.none_at hp
    · exact R1.src p hp
  have hblk : ∀ {b}, b ∈ h2.blocks x2 ↔ b ∈ new ∨ b ∈ keep := by
    intro b; rw [hperm.mem_iff, List.mem_append]
  have hR2 : ∀ {p}, σ2.own p → σ1.own p ∨ (m1.dmem.get? p).isNone ∨ InRegions (h1.blocks x1) p :=
    fun hp ↦ (R2.own hp).imp_right (Or.imp_right hsub)
  refine {
    df := R2.df
    rt := ⟨⟨fun r hr ↦ (R2.rt.1.1 r hr).trans (R1.rt.1.1 r hr), fun p hp hm ↦
        R2.rt.1.2 p (fun h ↦ ?_) (R1.rt.1.2 p hp hm)⟩, R2.rt.2.1, R2.rt.2.2.1, fun p hp ↦ ?_, fun p hp ↦ ?_,
      R2.rt.got, R1.rt.threads.trans R2.rt.threads⟩
    wm := R1.wm
    site := R1.site
    wmOwn := fun p hp ho ↦ ?_
    perm := by rw [List.append_nil]
    swap := fun b ↦ ?_
    src := fun p ⟨b, hb, hp⟩ ↦ ?_
    pos := fun b hb ↦ (hblk.1 hb).elim (R2.pos b) fun hb ↦ P1.pos b (hsubK hb)
    apart := hperm.symm.pairwise (List.pairwise_append.2 ⟨R2.apart, (List.pairwise_append.1
        (List.pairwise_cons.1 (R2.pairwise P1)).2).2.1, fun b hb r hr ↦
          R2.new_keep P1 hb (List.mem_cons_of_mem _ hr)⟩) fun hab ↦ apart_symm hab }
  · rcases back p (h.imp_right fun h ↦ .inr (hsub h)) with h | h | h
    · exact hp (.inl h)
    · exact not_isNone_of_isSome hm h
    · exact hp (.inr h)
  · have hn : ¬ (σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions (hm.blocks x) p) := by
      rintro (h | h | h)
      · exact hp (.inl h)
      · exact hp (.inr (.inr (.inr h)))
      · exact hp (.inr (.inr (.inl (.inr h))))
    have hs : ¬ scratch m n p := fun h ↦ hp (.inr (.inl h))
    have hw : ¬ Wm p := fun h ↦ hp (.inr (.inr (.inl (.inl h))))
    rw [R2.rt.2.2.2.1 p ?_, R1.rt.2.2.2.1 p hp]
    rintro (h | h | (h | h) | h)
    · exact hn (back p (.inl h))
    · exact hs (by unfold scratch at h ⊢; rwa [hr] at h)
    · exact hw (hW p h)
    · exact hn (back p (.inr (.inr (hsub h))))
    · exact hn (back p (.inr (.inl h)))
  · rcases back p (hR2 hp) with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
  · rcases R2.own ho with h | h | h
    · exact R1.wmOwn p hp h
    · exact not_isNone_of_isSome (isSome_of_mapped' P1.mapped (R1.wm p hp)) h
    · exact R2.not_old P1 List.mem_cons_self (R1.wm p hp) h
  · rw [R2.swap b, R1.swap b, hblk]
    constructor
    · rintro (⟨⟨h1, h2⟩ | h1, h3⟩ | h)
      · exact .inl ⟨h1, h2⟩
      · exact .inr (.inr ((List.mem_append.1 (R2.perm.mem_iff.1 h1)).resolve_left h3))
      · exact .inr (.inl h)
    · rintro (⟨h1, h2⟩ | h | h)
      · refine .inl ⟨.inl ⟨h1, h2⟩, fun hb1 ↦ ?_⟩
        have hla := P.rt.2.2.1
        obtain ⟨hmap, hnw, -, -, hpos, -⟩ := hla.2.2 b h1
        have h0 : InRange b.1 b.2 b.1 := by
          show (b.1 - b.1).toNat < b.2
          rw [BitVec.sub_self]; exact hpos
        rcases R1.src b.1 ⟨b, R2.perm.mem_iff.2 (List.mem_append_left _ hb1), h0⟩ with
          h | h | ⟨r, hr, h⟩
        · exact hla.1 b h1 _ h0 (by rwa [add_sub_toNat'])
        · exact not_isNone_of_isSome (isSome_of_mapped' hmap h0) h
        · have hne : b ≠ r := fun e ↦ h2 (e ▸ hr)
          exact not_inRange_of_apart' hnw (P.live r hr).2.2
            (apart_of_pairwise hla.2.1 h1 (P.live r hr).1 hne) h0 h
      · exact .inr h
      · exact .inl ⟨.inr (hsubK h), (R2.keep_live P1 h).2.1⟩
  · rcases hblk.1 hb with hb | hb
    · exact back p ((R2.src p ⟨b, hb, hp⟩).imp_right (Or.imp_right hsub))
    · exact back p (.inr (.inr ⟨b, hsubK hb, hp⟩))

/-- **A callee's run as one from its caller's state** `m`, the callee's entry `m1` reached with
writes on the caller's stack only, which holds the callee's. -/
theorem SwapRun.rebase (R : SwapRun rt n' σ σ' ma hm x Wm old new keep m1 m2)
    (hk : Kept m.dmem m1.dmem) (hw : SameOutside m.dmem m1.dmem (scratch m n))
    (hs : ∀ p, scratch m1 n' p → scratch m n p) (hd : m'.dmem = m2.dmem)
    (hsv : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r)
    (hdf : m'.df = false) : SwapRun rt n σ σ' ma hm x Wm old new keep m m' where
  df := hdf
  rt := ⟨⟨hsv, fun p hn hp ↦ hd ▸ R.rt.1.2 p hn (hk p hp)⟩, hd ▸ R.rt.2.1, hd ▸ R.rt.2.2.1, fun p hp ↦ by
      rw [hd, R.rt.2.2.2.1 p ?_, hw p fun h ↦ hp (.inr (.inl h))]
      rintro (h | h | h | h)
      · exact hp (.inl h)
      · exact hp (.inr (.inl (hs p h)))
      · exact hp (.inr (.inr (.inl h)))
      · exact hp (.inr (.inr (.inr (isNone_of_kept hk h)))), fun p hp ↦
      (R.rt.2.2.2.2.1 p hp).imp_right (Or.imp_left (isNone_of_kept hk)), hd ▸ R.rt.2.2.2.2.2⟩
  wm := R.wm
  site := R.site
  wmOwn := R.wmOwn
  perm := R.perm
  swap := R.swap
  src := fun p hp ↦ (R.src p hp).imp_right (Or.imp_left (isNone_of_kept hk))
  pos := R.pos
  apart := R.apart

/-- **Writes in the blocks `old` and on the stack**, the runtime idle. -/
theorem SwapRun.writes (P : MemCallPre0 rt n σ ma hm x tb m)
    (hperm : (hm.blocks x).Perm (old ++ keep)) (hk : Kept m.dmem m'.dmem)
    (hw : SameOutside m.dmem m'.dmem fun p ↦ InRegions old p ∨ scratch m n p) (hsv : Saved m m')
    (hdf : m'.df = false) : SwapRun rt n σ σ ma hm x (fun _ ↦ False) old old keep m m' := by
  have hob : ∀ {b}, b ∈ old → b ∈ hm.blocks x := fun hb ↦
    hperm.mem_iff.2 (List.mem_append_left _ hb)
  have hsr : ∀ {p}, scratch m n p → scratchRet m n p := fun hp ↦ by
    unfold scratch scratchRet InRange at *; omega
  have hown : ∀ p, InRegions old p ∨ scratch m n p → ¬ σ.own p := by
    rintro p (⟨b, hb, hp⟩ | hp)
    · exact (P.region_ok (List.mem_cons_of_mem _ (hob hb)) hp).1
    · exact P.rt.2.2.2.1 p (hsr hp)
  exact {
    df := hdf
    rt := ⟨⟨hsv.1, fun p _ ↦ hsv.2 p⟩, rt.inv_frame σ _ _ P.rt.2.1 fun p hp ↦ hw p fun h ↦ hown p h hp,
      ProverX64V3Clmul.Runtime.LiveApart.of_kept P.rt.2.2.1 hk, fun p hp ↦ hw p fun h ↦ hp
        (h.elim (fun h ↦ .inr (.inr (.inl (.inr h)))) fun h ↦ .inr (.inl h)), fun p hp ↦ .inl hp,
      ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside P.rt.2.2.2.2.1 hw fun l hl i hi h ↦
        h.elim (fun ⟨b, hb, hp⟩ ↦ P.got b (List.mem_cons_of_mem _ (hob hb)) l hl i hi hp)
          fun h ↦ P.rt.2.2.2.2.2 l hl i hi (hsr h), rfl, rfl⟩
    wm := fun _ h ↦ h.elim
    site := fun _ _ h ↦ h
    wmOwn := fun _ h ↦ h.elim
    perm := hperm
    swap := fun b ↦ by
      by_cases hb : b ∈ old
      · exact ⟨fun _ ↦ .inr hb, fun _ ↦ (P.live b (hob hb)).1⟩
      · exact ⟨fun h ↦ .inl ⟨h, hb⟩, fun h ↦ h.elim (·.1) (absurd · hb)⟩
    src := fun p hp ↦ .inr (.inr hp)
    pos := fun b hb ↦ P.pos b (hob hb)
    apart := (List.pairwise_append.1 (hperm.pairwise (List.pairwise_cons.1 P.disj.2).2
      fun hab ↦ apart_symm hab)).1 }

/-- **At a call, lower on the stack**: `j` bytes lower, memory changed only in those `j` bytes, on
the same `Mem` with `n` of the `n + j` bytes of stack. -/
theorem MemCallPre0.descend {j : Nat} (P : MemCallPre0 rt (n + j) σ ma hm x tb m)
    (hr : rspOf m1 = rspOf m - BitVec.ofNat 64 j) (hdf : m1.df = false) (hk : Kept m.dmem m1.dmem)
    (hw : SameOutside m.dmem m1.dmem (InRange (rspOf m - BitVec.ofNat 64 j) j)) :
    MemCallPre0 rt n σ ma hm x tb m1 := by
  have hT := P.rt.1.1
  have htop := P.rt.1.2.1
  have hnwj : NoWrap (rspOf m - BitVec.ofNat 64 j) j := by
    unfold NoWrap; rw [toNat_sub_of_le (by omega)]; omega
  have hin : ∀ p, InRange (rspOf m - BitVec.ofNat 64 j) j p → scratchRet m (n + j) p := fun p hp ↦ by
    rw [scratchRet_iff hT htop]
    rw [SegWalk.inRange_toNat hnwj, toNat_sub_of_le (by omega)] at hp
    omega
  have hag : ∀ p, ¬ scratchRet m (n + j) p → m1.dmem.get? p = m.dmem.get? p := fun p hp ↦
    hw p fun h ↦ hp (hin p h)
  have hfr : Frame rt σ σ (InRange (rspOf m - BitVec.ofNat 64 j) j) (fun _ ↦ False) m m1 :=
    SegWalk.Frame.of_safe P.rt.2.1 P.rt.2.2.1 P.rt.2.2.2.2.1 hk hw
      (fun p hp ↦ P.rt.2.2.2.1 p (hin p hp)) fun l hl i hi hp ↦ P.rt.2.2.2.2.2 l hl i hi (hin _ hp)
  have h1 : (rspOf m1).toNat = (rspOf m).toNat - j := by rw [hr, toNat_sub_of_le (by omega)]
  have hwin : ∀ {a : BitVec 64} {k : Nat},
      Apart a k (rspOf m - BitVec.ofNat 64 (n + j)) (n + j + 8) →
      Apart a k (rspOf m1 - BitVec.ofNat 64 n) (n + 8) := fun hap ↦ by
    rw [hr]; exact SegWalk.apart_lower hT hap
  have hvt := P.vtable
  have hfoot : ∀ p, memFoot ma hm x p → m1.dmem.get? p = m.dmem.get? p := fun p hp ↦ hag p (by
    rcases hp with ⟨r, h', hp⟩ | ⟨h0, hp⟩
    · exact (P.region_ok h' hp).2.1
    · exact (P.empty_ok h0 hp).2.1)
  exact {
    full := P.full_agree hfoot
    rt := KeccakGkr.RtPre.at_frame P.rt hfr (fun _ h ↦ h.elim) hr
    df := hdf
    consts := P.consts.of_agree (fun p hp ↦ hag p
      (LogMissProof.HintsConsts.solid P.consts P.stack_noWrap hp).2.2) hT (by omega) (by omega)
        (by omega)
    vtable := ⟨⟨hvt.1.1.of_agree fun i hi ↦ hag _ (not_in_of_apart hvt.1.2 P.stack_noWrap hvt.2.2.1
      (inRange_off0 hi)), hvt.1.2⟩, hvt.2.of_stack hT (by omega) (by omega) (by omega)⟩
    tableOff := ⟨hwin P.tableOff.1, fun h e b hb ↦ hwin (P.tableOff.2 h e b hb)⟩
    stack := fun r h' ↦ hwin (P.stack r h')
    emptyStack := fun h0 ↦ hwin (P.emptyStack h0)
    mapped := fun i hi ↦ hk _ (P.mapped i hi)
    live := fun b hb ↦ ⟨(P.live b hb).1, fun i hi ↦ hk _ ((P.live b hb).2.1 i hi), (P.live b hb).2.2⟩
    table := Hints.DlogTableAt.of_agree P.table fun p hp ↦ hag p (P.table_ok hp).2.1
    disj := P.disj
    notOwned := P.notOwned
    got := P.got
    offTable := P.offTable
    constsOff := P.constsOff
    vtableOff := P.vtableOff
    pos := P.pos
    liveOff := P.liveOff
    empty := ⟨fun ctrl hc h0 ↦ by
      have hl := P.full.mem.links.hdr
      have ag : AgreeAt m.dmem m1.dmem ma memBytes := AgreeAt.of_inRange fun p hp ↦
        hfoot p (.inl ⟨_, List.mem_cons_self, hp⟩)
      have hp1 : WordAt m1.dmem (ma + 696#64) 8 hm.ctrl.toNat :=
        WordAt.of_agree hl.ptr (ag.sub (o := 696) (k := 8) (by decide))
      have hw2 := hl.mask
      rw [show ma + 696#64 + 8#64 = ma + 704#64 by rw [BitVec.add_assoc]; rfl] at hw2
      have hp2 : WordAt m1.dmem (ma + 704#64) 8 hm.t.mask :=
        WordAt.of_agree hw2 (ag.sub (o := 704) (k := 8) (by decide))
      have h0' : hm.t.mask = 0 := wordAt_eq hp2 h0
      have hc' : ctrl = hm.ctrl := (BitVec.eq_of_toNat_eq (wordAt_eq hp1 hc)).symm
      obtain ⟨hnw, hby, hno, hgot, hap⟩ := P.emptyGroup h0'
      rw [hc']
      exact ⟨hnw, SegWalk.BytesAt.agree hby (AgreeAt.of_inRange fun p hp ↦
        hfoot p (.inr ⟨h0', by simpa using hp⟩)), hno, hgot, hap⟩, P.empty.2⟩ }

/-- **A function's run, taken as a whole, is a call on the `Mem`**: from `MemCallPre0` at its entry
and at its end, the links bounded again. -/
theorem SwapRun.post (P : MemCallPre0 rt n σ ma hm x tb m)
    (R : SwapRun rt n σ σ' ma hm x Wm (hm.blocks x) (hm'.blocks x') [] m m')
    (P' : MemCallPre0 rt n σ' ma hm' x' tb m2) (hd : m2.dmem = m'.dmem)
    (hlt : ∀ c, ∀ p ∈ x'.links c, p < x'.used)
    (hE : hm'.t.mask = 0 → hm.t.mask = 0 ∧ hm'.ctrl = hm.ctrl)
    {ret : MemHdrs → MachineData → Prop} (hret : ret hm' m') :
    MemCallPost rt n σ ma hm x tb x' (fun _ ↦ False) [] ret m m' := by
  refine ⟨R.df, σ', hm', tb, rtPost_mono R.rt (fun p hp ↦ .inl ?_) fun _ ↦ id,
    fun i hi ↦ R.struct_same P (by unfold memBytes; omega) (R.site i hi), fun p ho ↦ R.own ho,
    hd ▸ P'.held hlt, fun _ ↦ rfl, hE, fun b ↦ ?_, fun b hb ↦ .inr ?_, fun b hb ↦ ?_, hret⟩
  · rcases hp with hp | ⟨o, h, hp⟩
    · exact ⟨_, List.mem_cons_self, R.wm p hp⟩
    · exact ⟨o, List.mem_cons_of_mem _ h, hp⟩
  · rw [R.swap b, WalkMem.tableNew_self]
    simp only [List.append_nil]
  · rw [List.append_nil] at hb
    exact R.new_handed P hb
  · rw [WalkMem.tableNew_self] at hb
    exact absurd hb List.not_mem_nil

end

end ProverX64V3Clmul.Execute.WalkMem.Swap
