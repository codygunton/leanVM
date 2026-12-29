module

public import ProverX64V3Clmul.Execute.WalkMem.Callees
public import ProverX64V3Clmul.Execute.WalkMem.E2.Put

/-!
# The `Mem` held, across a run that leaves it (x86-64)

What the callees' proofs (`Execute/WalkMem/Callee/*`) need of `MemHeld` beyond its fields:

- `MemFullAt.agree`: the `Mem` where memory agrees on its footprint (`memFoot`);
- `DlogTableAt.of_rt`: `TABLE` with the runtime in a later state that keeps its blocks live and
  does not own its bytes;
- `MemHeld.frame`: the `Mem` held after a run that changed no byte of its footprint or of
  `TABLE`'s memory, kept every live block live, and gave the runtime only bytes `G` off them.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr pageCells)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome)
open ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels] {σ σ' : RtState} {d d' : DataMem} {ma : BitVec 64} {hm : MemHdrs}
  {x : Mem GPow} {tb : Option GPowHdr}

omit [Kraken.Labels] in
/-- The byte `p` of a range from `b`, as an offset from `b`. -/
theorem add_sub_toNat' (b p : BitVec 64) : b + BitVec.ofNat 64 (p - b).toNat = p := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

omit [Kraken.Labels] in
/-- Two words at one place are one. -/
theorem wordAt_eq {a : BitVec 64} {n v v' : Nat} (h : WordAt d a n v) (h' : WordAt d a n v') :
    v = v' := h.2.symm.trans h'.2

omit [Kraken.Labels] in
/-- **The `Mem` where memory agrees on its footprint.** -/
theorem MemFullAt.agree (H : MemFullAt d ma hm x) (hD : Disjoint ((ma, memBytes) :: hm.blocks x))
    (hE : hm.t.mask = 0 → NoWrap hm.ctrl 16 ∧ BytesAt d hm.ctrl (List.replicate 16 0xFF))
    (hEp : hm.t.mask = 0 → ∀ q ∈ (ma, memBytes) :: pageRegs hm.pg x.pages, Apart hm.ctrl 16 q.1 q.2)
    (hag : ∀ p, memFoot ma hm x p → d'.get? p = d.get? p) : MemFullAt d' ma hm x := by
  have hcells : ∀ k < pageCells * x.pages, CellAt d' (cellAddr hm.pg k) (x.cells k) := fun k hk ↦
    SegWalk.CellAt.agree (H.mem.pages.cell k hk) (AgreeAt.of_inRange fun p hp ↦ by
      have hq := page_mem (pg := hm.pg) hk
      have hq' := (hm.blocks_perm x).mem_iff.mpr (List.mem_append_left _ hq)
      exact hag p (.inl ⟨_, List.mem_cons_of_mem _ hq',
        cell_in_page (hD.1 _ (List.mem_cons_of_mem _ hq')) hp⟩))
  have hcnt : WordAt d' (ma + 760#64) 4 x.counts :=
    SegWalk.wAgreeLit 760 H.mem.counts (N := memBytes) (AgreeAt.of_inRange fun p hp ↦
      hag p (.inl ⟨_, List.mem_cons_self, hp⟩)) (by decide)
  exact MemFullAt.agree_cells H hD hE hEp (fun p hp _ _ ↦ hag p hp) hcells H.fresh hcnt

omit [Kraken.Labels] in
/-- The links' header words, at the `Mem`'s `696` and `704`. -/
theorem links_words (H : MemFullAt d ma hm x) :
    WordAt d (ma + 696#64) 8 hm.ctrl.toNat ∧ WordAt d (ma + 704#64) 8 hm.t.mask := by
  have hl := H.mem.links.hdr
  refine ⟨hl.ptr, ?_⟩
  have e : ma + 696#64 + 8#64 = ma + 704#64 := by rw [BitVec.add_assoc]; rfl
  have := hl.mask
  rwa [e] at this

/-- **`TABLE` with the runtime in a later state**: its bytes not the runtime's, its blocks, once
built, live. -/
theorem DlogTableAt.of_rt (h : DlogTableAt σ d tb) (hno : NotOwned σ' [(addrOf tableLabel, tableBytes)])
    (hlive : ∀ g, tb = some g → ∀ b ∈ g.blocks ProverAsm.Model.Hints.babyTable, b ∈ σ'.live) : DlogTableAt σ' d tb := by
  obtain ⟨hmap, hnw, -, hgot, hw⟩ := h
  refine ⟨hmap, hnw, hno, hgot, ?_⟩
  cases tb with
  | none => exact hw
  | some g =>
    obtain ⟨hw0, hg, hgi, hbl, hdj⟩ := hw
    exact ⟨hw0, hg, hgi, fun b hb ↦ ⟨hlive g rfl b hb, (hbl b hb).2⟩, hdj⟩

omit [Kraken.Labels] in
/-- A byte of the `Mem`'s regions is on its footprint. -/
theorem memFoot_of_regions {p : BitVec 64} (hp : InRegions (memRegions ma hm x) p) :
    memFoot ma hm x p := .inl hp

/-- **The `Mem` held after a run that left it**: memory the same on the `Mem`'s
footprint and `TABLE`'s memory; the `Mem`'s and `TABLE`'s blocks still live, a new live block
holding no byte of the `Mem`; the runtime owning only what it owned, what was unmapped and `G`, which misses the footprint
and `TABLE`'s memory. -/
theorem MemHeld.frame (H : MemHeld σ d ma hm x tb)
    (hag : ∀ p, memFoot ma hm x p ∨ TableMem tb p → d'.get? p = d.get? p)
    (hlive : ∀ b ∈ hm.blocks x, b ∈ σ'.live)
    (hlivet : ∀ g, tb = some g → ∀ b ∈ g.blocks ProverAsm.Model.Hints.babyTable, b ∈ σ'.live)
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ p, InRange b.1 b.2 p → ¬ InRange ma memBytes p)
    {G : BitVec 64 → Prop}
    (hown : ∀ p, σ'.own p → σ.own p ∨ (d.get? p).isNone ∨ G p)
    (hG : ∀ p, G p → ¬ memFoot ma hm x p ∧ ¬ TableMem tb p) : MemHeld σ' d' ma hm x tb := by
  -- A byte the runtime did not own, mapped and off `G`, it does not own now.
  have hno : ∀ p, ¬ σ.own p → (d.get? p).isSome → ¬ G p → ¬ σ'.own p := fun p h1 h2 h3 ho ↦ by
    rcases hown p ho with h | h | h
    · exact h1 h
    · exact not_isNone_of_isSome h2 h
    · exact h3 h
  have hDj : Disjoint ((ma, memBytes) :: hm.blocks x) := by
    have := H.disj
    unfold memRegions at this
    exact this
  -- The links' static empty group, when the table is empty.
  have hEmpty : hm.t.mask = 0 → NoWrap hm.ctrl 16 ∧ BytesAt d hm.ctrl (List.replicate 16 0xFF) ∧
      NotOwned σ [(hm.ctrl, 16)] ∧ (GotApart hm.ctrl 16 ∧ hm.ctrl = addrOf SegRun.Args.emptyGroupLabel) ∧
      ∀ r ∈ memRegions ma hm x, Apart hm.ctrl 16 r.1 r.2 := fun h0 ↦ by
    obtain ⟨hw1, hw2⟩ := links_words H.full
    exact H.empty.1 hm.ctrl hw1 (by rw [← h0]; exact hw2)
  have hEp : hm.t.mask = 0 → ∀ q ∈ (ma, memBytes) :: pageRegs hm.pg x.pages,
      Apart hm.ctrl 16 q.1 q.2 := fun h0 q hq ↦ by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (hEmpty h0).2.2.2.2 _ List.mem_cons_self
    · exact (hEmpty h0).2.2.2.2 q (List.mem_cons_of_mem _ ((hm.blocks_perm x).mem_iff.mpr
        (List.mem_append_left _ hq)))
  have hfull : MemFullAt d' ma hm x :=
    H.full.agree hDj (fun h0 ↦ ⟨(hEmpty h0).1, (hEmpty h0).2.1⟩) hEp fun p hp ↦ hag p (.inl hp)
  -- A byte of the regions: mapped, not the runtime's, off `G`.
  have hreg : ∀ p, InRegions (memRegions ma hm x) p → ¬ σ'.own p := fun p hp ↦ by
    obtain ⟨r, hr, hpr⟩ := hp
    have hmap : (d.get? p).isSome := by
      rcases List.mem_cons.mp hr with rfl | hr'
      · have := H.mapped _ hpr
        rwa [add_sub_toNat'] at this
      · have := (H.live r hr').2.1 _ hpr
        rwa [add_sub_toNat'] at this
    exact hno p (H.notOwned p ⟨r, hr, hpr⟩) hmap fun hg ↦ (hG p hg).1 (.inl ⟨r, hr, hpr⟩)
  refine {
    full := hfull
    mapped := fun i hi ↦ by
      rw [hag _ (.inl (.inl ⟨_, List.mem_cons_self, Hints.inRange_off0 hi⟩))]; exact H.mapped i hi
    live := fun b hb ↦ ⟨hlive b hb, fun i hi ↦ by
      rw [hag _ (.inl (.inl ⟨b, List.mem_cons_of_mem _ hb, Hints.inRange_off0 hi⟩))]; exact (H.live b hb).2.1 i hi,
      (H.live b hb).2.2⟩
    table := ?_
    disj := H.disj
    notOwned := hreg
    got := H.got
    offTable := H.offTable
    consts := H.consts
    vtable := H.vtable
    pos := H.pos
    liveOff := fun b hb ↦ if h : b ∈ σ.live then H.liveOff b h else hnew b hb h
    empty := ⟨fun ctrl hc h0 ↦ ?_, H.empty.2⟩ }
  · -- `TABLE`: its bytes agree, are not the runtime's; its blocks stay live.
    refine DlogTableAt.of_rt (Hints.DlogTableAt.of_agree H.table fun p hp ↦ hag p (.inr hp)) ?_ ?_
    · rintro p ⟨r, hr, hpr⟩
      rw [List.mem_singleton] at hr
      subst hr
      refine hno p (H.table.2.2.1 p ⟨_, List.mem_singleton_self _, hpr⟩) ?_ fun hg ↦
        (hG p hg).2 (.inl hpr)
      have := H.table.1 _ hpr
      rwa [add_sub_toNat'] at this
    · exact hlivet
  · -- The empty group: the header's words are the `Mem`'s, so the group is `hm`'s.
    have hagM : AgreeAt d d' ma memBytes := AgreeAt.of_inRange fun p hp ↦
      hag p (.inl (.inl ⟨_, List.mem_cons_self, hp⟩))
    have hc' : WordAt d (ma + 696#64) 8 ctrl.toNat :=
      SegWalk.wAgreeLit 696 hc (fun i hi ↦ (hagM i hi).symm) (by decide)
    have h0' : WordAt d (ma + 704#64) 8 0 :=
      SegWalk.wAgreeLit 704 h0 (fun i hi ↦ (hagM i hi).symm) (by decide)
    obtain ⟨hw1, hw2⟩ := links_words H.full
    have hmask : hm.t.mask = 0 := wordAt_eq hw2 h0'
    have hctrl : ctrl = hm.ctrl := (BitVec.eq_of_toNat_eq (wordAt_eq hw1 hc')).symm
    subst hctrl
    obtain ⟨hnw, hby, hno0, hgot, hap⟩ := hEmpty hmask
    refine ⟨hnw, SegWalk.BytesAt.agree hby (AgreeAt.of_inRange fun p hp ↦
      hag p (.inl (.inr ⟨hmask, hp⟩))), ?_, hgot, hap⟩
    rintro p ⟨r, hr, hpr⟩
    rw [List.mem_singleton] at hr
    subst hr
    refine hno p (hno0 p ⟨_, List.mem_singleton_self _, hpr⟩) ?_ fun hg ↦
      (hG p hg).1 (.inr ⟨hmask, hpr⟩)
    have := hby (p - hm.ctrl).toNat (by simpa [InRange] using hpr)
    rw [add_sub_toNat'] at this
    rw [this]
    rfl

end

/-! ## A call that leaves the `Mem` -/

public section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {ma : BitVec 64} {hm : MemHdrs}
  {x : Mem GPow} {tb : Option GPowHdr} {m m' : MachineData}

omit [Kraken.Labels] in
/-- A byte of a range apart from another is not in the other. -/
theorem not_in_of_apart {a b p : BitVec 64} {n n' : Nat} (ha : NoWrap a n) (hb : NoWrap b n')
    (h : Apart a n b n') (hp : InRange a n p) : ¬ InRange b n' p :=
  not_inRange_of_apart' ha hb h hp

omit [Kraken.Labels] in
/-- A byte of a mapped range is mapped. -/
theorem isSome_of_mapped' {d : DataMem} {a p : BitVec 64} {n : Nat} (h : Mapped d a n)
    (hp : InRange a n p) : (d.get? p).isSome := by
  have := h _ hp
  rwa [add_sub_toNat'] at this

/-- **A byte the `Mem`'s representation or `TABLE` reads**, at a call on the `Mem`: not the
runtime's, off the call's stack and return slot, mapped. -/
theorem MemCallPre.foot_ok (P : MemCallPre rt S σ ma hm x tb m) {p : BitVec 64}
    (hp : memFoot ma hm x p ∨ TableMem tb p) :
    ¬ σ.own p ∧ ¬ scratchRet m S p ∧ (m.dmem.get? p).isSome := by
  have H := P.held
  have hsnw : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8) := Calib.frame_noWrap P.rt.1
  rcases hp with (⟨r, hr, hpr⟩ | ⟨h0, hpr⟩) | hpr
  · have hnw : NoWrap r.1 r.2 := H.disj.1 r hr
    refine ⟨H.notOwned p ⟨r, hr, hpr⟩, not_in_of_apart hnw hsnw (P.stack r hr) hpr, ?_⟩
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact isSome_of_mapped' H.mapped hpr
    · exact isSome_of_mapped' (H.live r hr').2.1 hpr
  · obtain ⟨hw1, hw2⟩ := links_words H.full
    obtain ⟨hnw, hby, hno, -, -⟩ := H.empty.1 hm.ctrl hw1 (by rw [← h0]; exact hw2)
    refine ⟨hno p ⟨_, List.mem_singleton_self _, hpr⟩,
      not_in_of_apart hnw hsnw (P.emptyStack h0) hpr, ?_⟩
    have := hby (p - hm.ctrl).toNat (by simpa [InRange] using hpr)
    rw [add_sub_toNat'] at this
    rw [this]
    rfl
  · have ht := H.table
    rcases hpr with hpr | ⟨g, rfl, b, hb, hpb⟩
    · exact ⟨ht.2.2.1 p ⟨_, List.mem_singleton_self _, hpr⟩,
        not_in_of_apart ht.2.1 hsnw P.tableOff.1 hpr, isSome_of_mapped' ht.1 hpr⟩
    · obtain ⟨hl, hbm, hbnw⟩ := ht.2.2.2.2.2.2.2.1 b hb
      refine ⟨fun ho ↦ P.rt.2.2.1.1 b hl _ hpb (by rwa [add_sub_toNat']),
        not_in_of_apart hbnw hsnw (P.tableOff.2 g rfl b hb) hpb, isSome_of_mapped' hbm hpb⟩

/-- **A result apart from the `Mem` and `TABLE`**: the `n` bytes at `out`, apart from the `Mem`'s
regions, its links' static empty group and `TABLE` and its blocks, miss the `Mem`'s footprint and
`TABLE`'s memory. -/
theorem MemHeld.out_off {d : DataMem} (H : MemHeld σ d ma hm x tb) {out : BitVec 64} {n : Nat}
    (hnw : NoWrap out n) (hreg : ∀ r ∈ memRegions ma hm x, Apart out n r.1 r.2)
    (hemp : hm.t.mask = 0 → Apart hm.ctrl 16 out n) (hoff : OffTable tb [(out, n)]) :
    ∀ p, InRange out n p → ¬ memFoot ma hm x p ∧ ¬ TableMem tb p := by
  intro p hp
  refine ⟨?_, ?_⟩
  · rintro (⟨r, hr, hpr⟩ | ⟨h0, hpr⟩)
    · exact not_in_of_apart hnw (H.disj.1 r hr) (hreg r hr) hp hpr
    · obtain ⟨hw1, hw2⟩ := links_words H.full
      obtain ⟨hnwc, -⟩ := H.empty.1 hm.ctrl hw1 (by rw [← h0]; exact hw2)
      exact not_in_of_apart hnwc hnw (hemp h0) hpr hp
  · have ht := H.table
    rcases hoff _ List.mem_cons_self with ⟨hT, hB⟩
    rintro (hpr | ⟨g, rfl, b, hb, hpb⟩)
    · exact not_in_of_apart hnw ht.2.1 hT hp hpr
    · exact not_in_of_apart hnw (ht.2.2.2.2.2.2.2.1 b hb).2.2 (hB g rfl b hb) hp hpb

omit [Kraken.Labels] in
theorem tableNew_self (tb : Option GPowHdr) : tableNew tb tb = [] := by
  cases tb <;> rfl

/-- **A call that leaves the `Mem`**, writing only the bytes `W` besides its stack (off the
`Mem`'s footprint and `TABLE`'s memory), none the runtime's after. -/
theorem MemCallPost.of_keepW (P : MemCallPre rt S σ ma hm x tb m) {W : BitVec 64 → Prop}
    {eb : List Region} {ret : MemHdrs → MachineData → Prop}
    (hout : ∀ p, W p → ¬ memFoot ma hm x p ∧ ¬ TableMem tb p)
    (hF : KeccakGkr.Frame rt σ σ' (scratch m S) W m m') (hsv : SavedOff σ.own m m')
    (hdf : m'.df = false) (hno : ∀ p, W p → ¬ σ'.own p) (hswap : LiveSwap σ σ' [] eb)
    (hhand : ∀ b ∈ eb, Handed S σ σ' (fun _ ↦ False) m m' b.1 b.2) (hret : ret hm m') :
    MemCallPost rt S σ ma hm x tb x W eb ret m m' := by
  have H := P.held
  have hsc : ∀ p, scratch m S p → scratchRet m S p := fun p hp ↦ by
    unfold scratch scratchRet InRange at *
    omega
  have hkeep : ∀ p, memFoot ma hm x p ∨ TableMem tb p → m'.dmem.get? p = m.dmem.get? p := by
    intro p hp
    obtain ⟨ho, hs, hm'⟩ := P.foot_ok hp
    refine hF.get_eq ho (fun h ↦ hs (hsc p h)) (fun h ↦ ?_) hm'
    rcases hp with hp | hp
    · exact (hout p h).1 hp
    · exact (hout p h).2 hp
  have hown : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone := fun p ho ↦ by
    rcases hF.2.2.2.2.1 p ho with h | h | h
    · exact .inl h
    · exact .inr h
    · exact absurd ho (hno p h)
  have hlive : ∀ b ∈ σ.live, b ∈ σ'.live := fun b hb ↦ (hswap b).2 (.inl ⟨hb, by simp⟩)
  -- A new block was the runtime's or unmapped: none of the `Mem`'s bytes, mapped and not the
  -- runtime's.
  have hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ p, InRange b.1 b.2 p → ¬ InRange ma memBytes p := by
    intro b hb hb0 p hp hpm
    have heb : b ∈ eb := by
      rcases (hswap b).1 hb with ⟨h, -⟩ | h
      · exact absurd h hb0
      · exact h
    obtain ⟨-, -, h3⟩ := hhand b heb
    have hpq := (h3 (p - b.1).toNat hp).1
    rw [add_sub_toNat'] at hpq
    have hok := P.foot_ok (p := p) (.inl (.inl ⟨_, List.mem_cons_self, hpm⟩))
    rcases hpq with h | h | h
    · exact hok.1 h
    · exact not_isNone_of_isSome hok.2.2 h
    · exact h
  refine ⟨hdf, σ', hm, tb, ?_, ?_, fun p ho ↦ (hown p ho).elim .inl fun h ↦ .inr (.inl h),
    H.frame hkeep (fun b hb ↦ hlive b (H.live b hb).1) (fun g hg b hb ↦ by
      have ht := H.table
      subst hg
      exact hlive b (ht.2.2.2.2.2.2.2.1 b hb).1) hnew (G := fun _ ↦ False) (fun p ho ↦ (hown p ho).elim .inl
      fun h ↦ .inr (.inl h)) (fun _ h ↦ h.elim), fun _ ↦ rfl, fun h ↦ ⟨h, rfl⟩, ?_, ?_,
    by simp [tableNew_self], hret⟩
  · exact ⟨⟨hsv.1, fun p hp ↦ hsv.2 p fun h ↦ hp (.inl h)⟩,
      (hF.mono (fun _ h ↦ h) fun _ h ↦ .inr (.inl h)).2⟩
  · intro i hi
    exact hkeep _ (.inl (.inl ⟨_, List.mem_cons_self, by
      show (ma + BitVec.ofNat 64 i - ma).toNat < memBytes
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      unfold memBytes
      rcases hi with h | h | h <;> omega⟩))
  · intro b
    rw [hswap b, tableNew_self]
    simp only [List.not_mem_nil, not_false_eq_true, and_true, List.append_nil, List.mem_append]
    constructor
    · rintro (h | h)
      · by_cases hb : b ∈ hm.blocks x
        · exact .inr (.inl hb)
        · exact .inl ⟨h, hb⟩
      · exact .inr (.inr h)
    · rintro (⟨h, -⟩ | h | h)
      · exact .inl h
      · exact .inl (H.live b h).1
      · exact .inr h
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact .inl hb
    · obtain ⟨h1, h2, h3⟩ := hhand b hb
      exact .inr ⟨h1, h2, fun i hi ↦ ⟨(h3 i hi).1.imp_right (Or.imp_right False.elim),
        (h3 i hi).2⟩⟩


/-- **A call that leaves the `Mem`**, writing only the `n` bytes at `out` (off the `Mem`'s
footprint and `TABLE`'s memory, which the runtime does not take) besides its stack, and handing out
the blocks `eb`: `MemCallPost` with the `Mem` unchanged (`of_keepW` at `InRange out n`). -/
theorem MemCallPost.of_keep (P : MemCallPre rt S σ ma hm x tb m) {out : BitVec 64} {n : Nat}
    {eb : List Region} {ret : MemHdrs → MachineData → Prop}
    (hout : ∀ p, InRange out n p → ¬ memFoot ma hm x p ∧ ¬ TableMem tb p)
    (hF : KeccakGkr.Frame rt σ σ' (scratch m S) (InRange out n) m m') (hsv : SavedOff σ.own m m')
    (hdf : m'.df = false) (hno : NotOwned σ' [(out, n)]) (hswap : LiveSwap σ σ' [] eb)
    (hhand : ∀ b ∈ eb, Handed S σ σ' (fun _ ↦ False) m m' b.1 b.2) (hret : ret hm m') :
    MemCallPost rt S σ ma hm x tb x (InRange out n) eb ret m m' :=
  MemCallPost.of_keepW P hout hF hsv hdf (fun p hp ↦ hno p ⟨_, List.mem_singleton_self _, hp⟩)
    hswap hhand hret

end

end ProverX64V3Clmul.Execute.WalkMem
