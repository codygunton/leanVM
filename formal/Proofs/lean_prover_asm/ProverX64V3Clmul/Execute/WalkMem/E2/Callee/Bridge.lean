module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Pre
public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Full

/-!
# From a `GPow` callee's contract to a call on the `Mem` (x86-64)

The `GPow` callees (`GPow::log_miss`, `GPow::extend`, `heap_base::<Mem>`) state their effect on the
g-power table (`GPowPost`, `HeapRun`): the table from `t` to `t'` in the blocks `h'`, memory changed
in the table, its old blocks, `W` and `TABLE`'s memory. `walk::<Mem>`'s handlers take them as calls on
the `Mem` (`MemCallPost`). The bridge:

- `GPowStep`: what such a contract gives, for the table at `ma + 48` (`GPowStep.of_post`);
- `MemCallPost.of_gpow`: from a call on the `Mem` (`MemCallPre`) and a `GPowStep` with extra writes
  `Wo` off the `Mem`'s footprint, `MemCallPost` into the `Mem` with the new table, in the headers
  with the table's blocks `h'`.

The precondition's way (`MemCallPre` to `GPowPre`) is `Pre.lean`'s.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Callee

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome not_inRange_of_apart')
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange wAgree0)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **A call that stepped the `Mem`'s g-power table** (at `ma + 48`) from `x.g` in `hm.gh` to `t'`
in `h'`, from `m` to `m'` with `n` bytes of stack, `bounded_dlog`'s table from `tb` to `tb'`: the
callee's `GPowPost`, memory written in the table, its blocks, `Wo` and `TABLE`'s memory; `t'`
sound; `TABLE` held, apart from the new table; the runtime owning only what it owned, what was
unmapped and the table's old blocks. -/
structure GPowStep [Kraken.Labels] (rt : Runtime) (n : Nat) (σ σ' : RtState) (ma : BitVec 64)
    (hm : MemHdrs) (x : Mem GPow) (tb tb' : Option GPowHdr) (h' : GPowHdr) (t' : GPow)
    (Wo : BitVec 64 → Prop) (m m' : MachineData) : Prop where
  df : m'.df = false
  rt : RtPostRel rt n σ σ' (fun p ↦ InRange (ma + 48#64) gpowBytes p ∨
    InRegions (hm.gh.blocks x.g) p ∨ (Wo p ∨ TableMem tb' p)) (InRegions (hm.gh.blocks x.g)) m m'
  notOwned : NotOwned σ' [gpowReg ma]
  gpow : GPowAt m'.dmem (ma + 48#64) h' t'
  inv : t'.Inv
  swap : LiveSwap σ σ' (hm.gh.blocks x.g) (h'.blocks t' ++ tableNew tb tb')
  moved : Moved n σ σ' m m' (hm.gh.blocks x.g) (h'.blocks t')
  handed : HandedAll n σ σ' m m' (tableNew tb tb')
  consts : ConstsOff (h'.blocks t')
  disj : Disjoint (h'.blocks t')
  table : DlogTableAt σ' m'.dmem tb'
  step : TableStep tb tb'
  offTable : OffTable tb' (gpowReg ma :: h'.blocks t')
  own : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions (hm.gh.blocks x.g) p

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {n : Nat} {σ σ' : RtState} {m m' : MachineData}

/-- `RtPostRel` with more given to the runtime, and more that it may release. -/
theorem rtPost_mono {G G' R R' : BitVec 64 → Prop} (h : RtPostRel rt n σ σ' G R m m')
    (hG : ∀ p, G p → G' p) (hR : ∀ p, R p → R' p) : RtPostRel rt n σ σ' G' R' m m' := by
  obtain ⟨⟨hs, hk⟩, hinv, hla, hso, ho, hgs⟩ := h
  refine ⟨⟨hs, fun p hp ↦ hk p fun h ↦ hp (h.imp_right (hR p))⟩, hinv, hla, fun p hp ↦ hso p fun h ↦ hp ?_,
    fun p hp ↦ ?_, hgs⟩
  · rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (hG p h)))
    · exact .inr (.inr (.inr h))
  · rcases ho p hp with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (hG p h))

/-- **What the runtime comes to own** across a call on a `GPow` at `a` in the blocks `bs`, whose
other writes `W` it does not own after: what it owned, what was unmapped, the old blocks. -/
theorem own_of_rt {a : BitVec 64} {bs : List Region} {W R : BitVec 64 → Prop}
    (hrt : RtPostRel rt n σ σ' (fun p ↦ InRange a gpowBytes p ∨ InRegions bs p ∨ W p) R m m')
    (hno : NotOwned σ' [(a, gpowBytes)]) (hW : ∀ p, W p → ¬ σ'.own p) :
    ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions bs p := by
  intro p ho
  rcases hrt.2.2.2.2.1 p ho with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact absurd ho (hno p ⟨_, List.mem_singleton_self _, h⟩)
  · exact .inr (.inr h)
  · exact absurd ho (hW p h)

/-- **`TABLE`'s memory is not the runtime's**: its bytes, and its blocks once built, live. -/
theorem tableMem_not_own {d : DataMem} {tb : Option GPowHdr} (htab : DlogTableAt σ d tb)
    (hla : LiveApart σ d) : ∀ p, TableMem tb p → ¬ σ.own p := by
  rintro p (hT | ⟨g, rfl, b, hb, hpb⟩) ho
  · exact htab.2.2.1 p ⟨_, List.mem_singleton_self _, hT⟩ ho
  · obtain ⟨-, -, -, -, -, hbuilt⟩ := htab
    have := hla.1 b (hbuilt.2.2.1 b hb).1 _ hpb
    rw [add_sub_toNat'] at this
    exact this ho

end

variable [Kraken.Labels] {rt : Runtime} {n : Nat} {σ σ' : RtState} {ma : BitVec 64}
  {hm : MemHdrs} {x : Mem GPow} {tb tb' : Option GPowHdr} {h' : GPowHdr} {t' : GPow}
  {Wo : BitVec 64 → Prop} {m m' : MachineData}

/-- **A `GPowStep` from a callee's `GPowPost`**, its writes `W` in `Wo` and `TABLE`'s memory. -/
theorem GPowStep.of_post {W : BitVec 64 → Prop}
    (hP : GPowPost rt n σ σ' (ma + 48#64) hm.gh h' x.g t' W tb tb' m m')
    (hW : ∀ p, W p → Wo p ∨ TableMem tb' p) (hinv : t'.Inv) (htab : DlogTableAt σ' m'.dmem tb')
    (hstep : TableStep tb tb') (hoff : OffTable tb' (gpowReg ma :: h'.blocks t'))
    (hown : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions (hm.gh.blocks x.g) p) :
    GPowStep rt n σ σ' ma hm x tb tb' h' t' Wo m m' := by
  obtain ⟨hdf, hrt, hno, hg, hsw, hmv, hh, hc, hd, -⟩ := hP
  exact ⟨hdf, rtPost_mono hrt (fun p hp ↦ hp.imp_right (Or.imp_right (hW p))) fun _ ↦ id, hno, hg, hinv, hsw,
    hmv, hh, hc, hd, htab, hstep, hoff, hown⟩

/-- **The bridge: a call on the `Mem`'s g-power table is a call on the `Mem`.** From a call on the
`Mem` at `ma` and a `GPowStep` whose other writes `Wo` miss the `Mem`'s footprint, the call's
`MemCallPost` into the `Mem` with the new table, in the headers with its blocks `h'`, no block of
an error, the call's own result `ret`. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemCallPost.of_gpow (P : MemCallPre rt n σ ma hm x tb m)
    (G : GPowStep rt n σ σ' ma hm x tb tb' h' t' Wo m m')
    (hWo : ∀ p, Wo p → ¬ memFoot ma hm x p) {ret : MemHdrs → MachineData → Prop}
    (hret : ret { hm with gh := h' } m') :
    MemCallPost rt n σ ma hm x tb { x with g := t' } Wo [] ret m m' := by
  have H := P.held
  have hnwM : NoWrap ma memBytes := (show NoWrap ma memBytes from H.disj.1 _ List.mem_cons_self)
  have hsc : ∀ p, scratch m n p → scratchRet m n p := fun p hp ↦ by
    unfold scratch scratchRet InRange at *
    omega
  -- The `Mem`'s regions but the table's blocks.
  have hR0 : ∀ {r}, r ∈ (ma, memBytes) :: hm.base x → r ∈ memRegions ma hm x := fun hr ↦ by
    rcases List.mem_cons.1 hr with rfl | hr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_blocks_base hr)
  have hR0nw : ∀ r ∈ (ma, memBytes) :: hm.base x, NoWrap r.1 r.2 := fun r hr ↦ H.disj.1 r (hR0 hr)
  have hR0pos : ∀ r ∈ (ma, memBytes) :: hm.base x, 0 < r.2 := fun r hr ↦ by
    rcases List.mem_cons.1 hr with rfl | hr
    · show 0 < memBytes
      decide
    · exact H.pos r (mem_blocks_base hr)
  have hR0ok : ∀ r ∈ (ma, memBytes) :: hm.base x, ∀ p, InRange r.1 r.2 p →
      ¬ σ.own p ∧ (m.dmem.get? p).isSome := fun r hr p hp ↦
    have h := P.foot_ok (.inl (.inl ⟨r, hR0 hr, hp⟩))
    ⟨h.1, h.2.2⟩
  have hgh : ∀ {b}, b ∈ hm.gh.blocks x.g → b ∈ memRegions ma hm x := fun hb ↦
    List.mem_cons_of_mem _ (mem_blocks_gh hb)
  have hghnw : ∀ b ∈ hm.gh.blocks x.g, NoWrap b.1 b.2 := fun b hb ↦ H.disj.1 b (hgh hb)
  -- A byte of the footprint off the table is kept.
  have keep : ∀ p, memFoot ma hm x p → ¬ InRange (ma + 48#64) gpowBytes p →
      ¬ InRegions (hm.gh.blocks x.g) p → m'.dmem.get? p = m.dmem.get? p := by
    intro p hp hA hB
    obtain ⟨ho, hs, hmap⟩ := P.foot_ok (.inl hp)
    refine G.rt.2.2.2.1 p fun hc ↦ ?_
    rcases hc with hc | hc | (hc | hc | hc | hc) | hc
    · exact ho hc
    · exact hs (hsc p hc)
    · exact hA hc
    · exact hB hc
    · exact hWo p hc hp
    · exact tableMem_step G.step G.handed ho hmap (H.foot_offTable hp) hc
    · exact not_isNone_of_isSome hmap hc
  have hkeepM : ∀ i < memBytes, (i < 48 ∨ 696 ≤ i) →
      m'.dmem.get? (ma + BitVec.ofNat 64 i) = m.dmem.get? (ma + BitVec.ofNat 64 i) :=
    fun i hi hio ↦ keep _ (.inl ⟨_, List.mem_cons_self, inRange_add_ofNat hi⟩)
      (H.struct_off hi hio).1 (H.struct_off hi hio).2
  have hkeepB : ∀ r ∈ hm.base x, AgreeAt m.dmem m'.dmem r.1 r.2 := fun r hr ↦
    AgreeAt.of_inRange fun p hp ↦
      have hoff := H.gpow_off (hR0nw r (List.mem_cons_of_mem _ hr))
        ((List.pairwise_cons.1 H.disj.2).1 r (mem_blocks_base hr))
        (H.base_gh (List.mem_cons_of_mem _ hr)) hp
      keep p (.inl ⟨r, hR0 (List.mem_cons_of_mem _ hr), hp⟩) hoff.1 hoff.2
  -- The links' static empty group.
  have hE0 : hm.t.mask = 0 → NoWrap hm.ctrl 16 ∧ BytesAt m.dmem hm.ctrl (List.replicate 16 0xFF) ∧
      NotOwned σ [(hm.ctrl, 16)] ∧ (GotApart hm.ctrl 16 ∧ hm.ctrl = addrOf SegRun.Args.emptyGroupLabel) ∧
      ∀ r ∈ memRegions ma hm x, Apart hm.ctrl 16 r.1 r.2 := fun h0 ↦ by
    obtain ⟨hw1, hw2⟩ := links_words H.full
    exact H.empty.1 hm.ctrl hw1 (by rw [← h0]; exact hw2)
  have hEok : hm.t.mask = 0 → ∀ p, InRange hm.ctrl 16 p → ¬ σ.own p ∧ (m.dmem.get? p).isSome :=
    fun h0 p hp ↦ have h := P.foot_ok (.inl (.inr ⟨h0, hp⟩)); ⟨h.1, h.2.2⟩
  have hkeepS : hm.t.mask = 0 → AgreeAt m.dmem m'.dmem hm.ctrl 16 := fun h0 ↦
    AgreeAt.of_inRange fun p hp ↦
      have hoff := H.gpow_off (hE0 h0).1 ((hE0 h0).2.2.2.2 _ List.mem_cons_self).symm
        (fun b hb ↦ ((hE0 h0).2.2.2.2 b (hgh hb)).symm) hp
      keep p (.inr ⟨h0, hp⟩) hoff.1 hoff.2
  have hfull : MemFullAt m'.dmem ma { hm with gh := h' } { x with g := t' } :=
    H.full.withG (fun h0 ↦ (hE0 h0).2.1) hkeepM hkeepB hkeepS G.gpow G.inv
  -- A byte of the `Mem`'s regions but the table's blocks stays mapped.
  have hR0map : ∀ r ∈ (ma, memBytes) :: hm.base x, Mapped m'.dmem r.1 r.2 := fun r hr i hi ↦
    have hp := Hints.inRange_off0 (b := r.1) hi
    G.rt.1.2 _ (fun h ↦ h.elim (hR0ok r hr _ hp).1 fun ⟨b, hb, hpb⟩ ↦
      not_inRange_of_apart' (hghnw b hb) (hR0nw r hr) (H.base_gh hr b hb) hpb hp) (hR0ok r hr _ hp).2
  -- The table's new blocks.
  have hLM := G.rt.2.2.1.2.2
  have hnewLive : ∀ b ∈ h'.blocks t', b ∈ σ'.live := fun b hb ↦
    (G.swap b).2 (.inr (List.mem_append_left _ hb))
  have hnewPos : ∀ b ∈ h'.blocks t', 0 < b.2 := fun b hb ↦ G.gpow.blocks_pos G.inv hb
  have hnewApart : ∀ b ∈ h'.blocks t', ∀ r ∈ (ma, memBytes) :: hm.base x,
      Apart b.1 b.2 r.1 r.2 := fun b hb r hr ↦
    G.moved.apart hb (hnewPos b hb) (hR0nw r hr) (hR0pos r hr) (fun b0 hb0 ↦ H.base_gh hr b0 hb0)
      hghnw (hR0ok r hr)
  have hmemR : ∀ {r}, r ∈ memRegions ma { hm with gh := h' } { x with g := t' } →
      r ∈ (ma, memBytes) :: hm.base x ∨ r ∈ h'.blocks t' := fun {r} hr ↦
    List.mem_append.1 (show r ∈ ((ma, memBytes) :: hm.base x) ++ h'.blocks t' from hr)
  have hnew0 : ∀ {b}, b ∈ ({ hm with gh := h' } : MemHdrs).blocks { x with g := t' } →
      b ∈ hm.base x ∨ b ∈ h'.blocks t' := fun {b} hb ↦
    List.mem_append.1 (show b ∈ hm.base x ++ h'.blocks t' from hb)
  have hlive : ∀ b ∈ ({ hm with gh := h' } : MemHdrs).blocks { x with g := t' },
      b ∈ σ'.live ∧ Mapped m'.dmem b.1 b.2 ∧ NoWrap b.1 b.2 := fun b hb ↦ by
    rcases hnew0 hb with hb | hb
    · obtain ⟨hl, -, hnw⟩ := H.live b (mem_blocks_base hb)
      exact ⟨(G.swap b).2 (.inl ⟨hl, H.base_not_gh hb⟩), hR0map b (List.mem_cons_of_mem _ hb), hnw⟩
    · exact ⟨hnewLive b hb, (hLM b (hnewLive b hb)).1, (hLM b (hnewLive b hb)).2.1⟩
  have hoffOld : ∀ r ∈ (ma, memBytes) :: hm.base x, OffTable tb' [r] := fun r hr ↦
    offTable_step G.step G.handed G.table (hR0nw r hr) (hR0pos r hr) (hR0ok r hr)
      fun r' hr' ↦ by
        rw [List.mem_singleton] at hr'
        subst hr'
        exact H.offTable r (hR0 hr)
  have hvtNew : ∀ r ∈ h'.blocks t', Apart (addrOf vtableLabel + 32#64) 8 r.1 r.2 := fun r hr ↦ by
    have hvt := P.vtable
    refine (G.moved.apart hr (hnewPos r hr) hvt.1.2 (by decide)
      (fun b0 hb0 ↦ (H.vtable b0 (hgh hb0)).symm) hghnw fun p hp ↦ ⟨?_, ?_⟩).symm
    · have := hvt.2.2.2 _ hp
      rwa [add_sub_toNat'] at this
    · have := hvt.1.1.1 _ hp
      rwa [add_sub_toNat'] at this
  have held : MemHeld σ' m'.dmem ma { hm with gh := h' } { x with g := t' } tb' := by
    refine {
      full := hfull
      mapped := hR0map _ List.mem_cons_self
      live := hlive
      table := G.table
      disj := ⟨fun r hr ↦ (hmemR hr).elim (hR0nw r) fun hr ↦ G.disj.1 r hr, ?_⟩
      notOwned := ?_
      got := fun r hr ↦ (hmemR hr).elim (fun hr ↦ H.got r (hR0 hr))
        fun hr ↦ G.rt.2.2.2.2.2.1.2.1 r (hnewLive r hr)
      offTable := fun r hr ↦ (hmemR hr).elim (fun hr ↦ hoffOld r hr _ (List.mem_singleton_self _))
        fun hr ↦ G.offTable r (List.mem_cons_of_mem _ hr)
      consts := fun r hr ↦ (hmemR hr).elim (fun hr ↦ H.consts r (hR0 hr)) fun hr ↦ G.consts r hr
      vtable := fun r hr ↦ (hmemR hr).elim (fun hr ↦ H.vtable r (hR0 hr)) (hvtNew r)
      pos := fun b hb ↦ (hnew0 hb).elim (fun hb ↦ H.pos b (mem_blocks_base hb)) (hnewPos b)
      liveOff := ?_
      empty := ⟨?_, ?_⟩ }
    · -- Pairwise apart: the old regions, the new blocks, across.
      show List.Pairwise _ (((ma, memBytes) :: hm.base x) ++ h'.blocks t')
      have h0 : List.Pairwise (fun a b : Region ↦ Apart a.1 a.2 b.1 b.2)
          (((ma, memBytes) :: hm.base x) ++ hm.gh.blocks x.g) := H.disj.2
      exact List.pairwise_append.2 ⟨(List.pairwise_append.1 h0).1, G.disj.2,
        fun r hr b hb ↦ (hnewApart b hb r hr).symm⟩
    · -- None of the runtime's.
      rintro p ⟨r, hr, hp⟩ ho
      rcases hmemR hr with hr | hr
      · rcases G.own p ho with h | h | ⟨b0, hb0, hpb⟩
        · exact (hR0ok r hr p hp).1 h
        · exact not_isNone_of_isSome (hR0ok r hr p hp).2 h
        · exact not_inRange_of_apart' (hghnw b0 hb0) (hR0nw r hr) (H.base_gh hr b0 hb0) hpb hp
      · have := G.rt.2.2.1.1 r (hnewLive r hr) _ hp
        rw [add_sub_toNat'] at this
        exact this ho
    · -- A live block holds no byte of the `Mem`.
      intro b hb p hpb hpm
      obtain ⟨hpo, hpmap⟩ := hR0ok _ List.mem_cons_self p hpm
      rcases (G.swap b).1 hb with ⟨hl, -⟩ | hn
      · exact H.liveOff b hl p hpb hpm
      rcases List.mem_append.1 hn with hn | hn
      · exact not_inRange_of_apart' (G.disj.1 b hn) hnwM (hnewApart b hn _ List.mem_cons_self)
          hpb hpm
      · have hq := ((G.handed b hn).2.2 _ hpb).1
        rw [add_sub_toNat'] at hq
        rcases hq with h | h | h
        · exact hpo h
        · exact not_isNone_of_isSome hpmap h
        · exact h
    · -- The empty group: the header's words are the `Mem`'s, so the group is `hm`'s.
      intro ctrl hc h0
      have hc' : WordAt m.dmem (ma + 696#64) 8 ctrl.toNat :=
        wAgree0 hc (fun i hi ↦ (agree_off hkeepM 696 8 (by decide) (.inr le_rfl) i hi).symm) le_rfl
      have h0' : WordAt m.dmem (ma + 704#64) 8 0 :=
        wAgree0 h0 (fun i hi ↦ (agree_off hkeepM 704 8 (by decide) (.inr (by decide)) i hi).symm)
          le_rfl
      obtain ⟨hw1, hw2⟩ := links_words H.full
      have hmask : hm.t.mask = 0 := wordAt_eq hw2 h0'
      have hctrl : ctrl = hm.ctrl := (BitVec.eq_of_toNat_eq (wordAt_eq hw1 hc')).symm
      subst hctrl
      obtain ⟨hnw, hby, hno0, hgot, hap⟩ := hE0 hmask
      refine ⟨hnw, SegWalk.BytesAt.agree hby (hkeepS hmask), ?_, hgot, fun r hr ↦ ?_⟩
      · rintro p ⟨r, hr, hp⟩ ho
        rw [List.mem_singleton] at hr
        subst hr
        rcases G.own p ho with h | h | ⟨b0, hb0, hpb⟩
        · exact hno0 p ⟨_, List.mem_singleton_self _, hp⟩ h
        · exact not_isNone_of_isSome (hEok hmask p hp).2 h
        · exact not_inRange_of_apart' hnw (hghnw b0 hb0) (hap b0 (hgh hb0)) hp hpb
      · rcases hmemR hr with hr | hr
        · exact hap r (hR0 hr)
        · exact (G.moved.apart hr (hnewPos r hr) hnw (by decide)
            (fun b0 hb0 ↦ (hap b0 (hgh hb0)).symm) hghnw (hEok hmask)).symm
    · intro h0
      exact offTable_step G.step G.handed G.table (hE0 h0).1 (by decide) (hEok h0) (H.empty.2 h0)
  refine ⟨G.df, σ', { hm with gh := h' }, tb', ?_, fun i hi ↦ ?_, fun p ho ↦ ?_, held, G.step,
    fun h ↦ ⟨h, rfl⟩, fun b ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, hret⟩
  · -- What the call writes: the `Mem`'s regions, `Wo` and `TABLE`'s memory.
    refine rtPost_mono G.rt (fun p hp ↦ ?_) fun p ⟨b, hb, hpb⟩ ↦ ⟨b, mem_blocks_gh hb, hpb⟩
    rcases hp with hp | ⟨b, hb, hpb⟩ | hp | hp
    · exact .inl ⟨_, List.mem_cons_self, H.gpow_sub hp⟩
    · exact .inl ⟨b, hgh hb, hpb⟩
    · exact .inr (.inl hp)
    · exact .inr (.inr hp)
  · exact hkeepM i (by unfold memBytes; omega) (.inr (by omega))
  · exact (G.own p ho).imp_right (Or.imp_right fun ⟨b, hb, hpb⟩ ↦ ⟨b, mem_blocks_gh hb, hpb⟩)
  · -- The live blocks: the table's swapped.
    rw [G.swap b]
    have e1 : b ∈ hm.blocks x ↔ b ∈ hm.base x ∨ b ∈ hm.gh.blocks x.g := by
      rw [MemHdrs.blocks_eq]; exact List.mem_append
    have e2 : b ∈ ({ hm with gh := h' } : MemHdrs).blocks { x with g := t' } ++ tableNew tb tb' ++ []
        ↔ b ∈ hm.base x ∨ b ∈ h'.blocks t' ++ tableNew tb tb' := by
      show b ∈ hm.base x ++ h'.blocks t' ++ tableNew tb tb' ++ [] ↔ _
      simp only [List.append_nil, List.mem_append, or_assoc]
    rw [e1, e2]
    by_cases hB : b ∈ hm.base x
    · have hl := (H.live b (mem_blocks_base hB)).1
      have hg := H.base_not_gh hB
      simp only [hB, hl, hg, true_or, or_true, not_false_eq_true, and_self]
    · simp only [hB, false_or]
  · -- The table's new blocks: old or handed out.
    rw [List.append_nil] at hb
    rcases hnew0 hb with hb | hb
    · exact .inl (mem_blocks_base hb)
    · rcases G.moved with he | hall
      · rw [he] at hb
        exact .inl (mem_blocks_gh hb)
      · exact .inr (Handed.mono (hall b hb) fun p ⟨b0, hb0, hp⟩ ↦ ⟨b0, mem_blocks_gh hb0, hp⟩)
  · exact ⟨Handed.mono (G.handed b hb) fun _ h ↦ h.elim, List.not_mem_nil⟩

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Callee
