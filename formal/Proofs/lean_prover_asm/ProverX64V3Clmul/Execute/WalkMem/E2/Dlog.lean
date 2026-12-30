module

public import ProverX64V3Clmul.Execute.WalkMem.ErrCall
public import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s handlers: the loop's state after `bounded_dlog` (x86-64)

`BitDecomposeExp` and `DigitDecomposeExp` call `bounded_dlog(out, x, nbits)` (`Hints.DlogSpec`)
with `out` the frame's `752(%rsp)`. The call writes `out` and may build `TABLE` (`TableMem`); it
leaves the `Mem`. `MemHeld.frame_tab`: `MemHeld.frame` with `TABLE` changed. `MemCallPost.of_table`:
such a call as a call on the `Mem` (`MemCallPost`), the `Mem` unchanged, which `On.of_memCall`
then puts back in the loop.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange)
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)
open ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow babyTable)

public section

variable [Kraken.Labels] {σ σ' : RtState} {d d' : DataMem} {ma : BitVec 64} {hm : MemHdrs}
  {x : Mem GPow} {tb : Option GPowHdr}

/-- **The `Mem` held after a run that left it, `TABLE` changed** (`MemHeld.frame`, `TABLE` now
`tb'`, held and off the `Mem`'s regions): memory the same on the `Mem`'s footprint;
every live block still live, a new one holding no byte of the `Mem`; the runtime owning only what
it owned, what was unmapped and `G`, which misses the footprint. -/
theorem MemHeld.frame_tab (H : MemHeld σ d ma hm x tb)
    (hag : ∀ p, memFoot ma hm x p → d'.get? p = d.get? p)
    (hlive : ∀ b ∈ σ.live, b ∈ σ'.live)
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ p, InRange b.1 b.2 p → ¬ InRange ma memBytes p)
    {G : BitVec 64 → Prop}
    (hown : ∀ p, σ'.own p → σ.own p ∨ (d.get? p).isNone ∨ G p)
    (hG : ∀ p, G p → ¬ memFoot ma hm x p) {tb' : Option GPowHdr} (htab : DlogTableAt σ' d' tb')
    (hoff : OffTable tb' (memRegions ma hm x))
    (hemp : hm.t.mask = 0 → OffTable tb' [(hm.ctrl, 16)]) : MemHeld σ' d' ma hm x tb' := by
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
      NotOwned σ [(hm.ctrl, 16)] ∧ ∀ r ∈ memRegions ma hm x, Apart hm.ctrl 16 r.1 r.2 := fun h0 ↦ by
    obtain ⟨hw1, hw2⟩ := links_words H.full
    obtain ⟨hnw, hbt, hown, -, hap⟩ := H.empty.1 hm.ctrl hw1 (by rw [← h0]; exact hw2)
    exact ⟨hnw, hbt, hown, hap⟩
  have hEp : hm.t.mask = 0 → ∀ q ∈ (ma, memBytes) :: pageRegs hm.pg x.pages,
      Apart hm.ctrl 16 q.1 q.2 := fun h0 q hq ↦ by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (hEmpty h0).2.2.2 _ List.mem_cons_self
    · exact (hEmpty h0).2.2.2 q (List.mem_cons_of_mem _ ((hm.blocks_perm x).mem_iff.mpr
        (List.mem_append_left _ hq)))
  have hfull : MemFullAt d' ma hm x :=
    H.full.agree hDj (fun h0 ↦ ⟨(hEmpty h0).1, (hEmpty h0).2.1⟩) hEp fun p hp ↦ hag p hp
  -- A byte of the regions: mapped, not the runtime's, off `G`.
  have hreg : ∀ p, InRegions (memRegions ma hm x) p → ¬ σ'.own p := fun p hp ↦ by
    obtain ⟨r, hr, hpr⟩ := hp
    have hmap : (d.get? p).isSome := by
      rcases List.mem_cons.mp hr with rfl | hr'
      · have := H.mapped _ hpr
        rwa [add_sub_toNat'] at this
      · have := (H.live r hr').2.1 _ hpr
        rwa [add_sub_toNat'] at this
    exact hno p (H.notOwned p ⟨r, hr, hpr⟩) hmap fun hg ↦ (hG p hg) (.inl ⟨r, hr, hpr⟩)
  refine {
    full := hfull
    mapped := fun i hi ↦ by
      rw [hag _ (.inl ⟨_, List.mem_cons_self, Hints.inRange_off0 hi⟩)]; exact H.mapped i hi
    live := fun b hb ↦ ⟨hlive b (H.live b hb).1, fun i hi ↦ by
      rw [hag _ (.inl ⟨b, List.mem_cons_of_mem _ hb, Hints.inRange_off0 hi⟩)]; exact (H.live b hb).2.1 i hi,
      (H.live b hb).2.2⟩
    table := htab
    disj := H.disj
    notOwned := hreg
    got := H.got
    offTable := hoff
    consts := H.consts
    vtable := H.vtable
    pos := H.pos
    liveOff := fun b hb ↦ if h : b ∈ σ.live then H.liveOff b h else hnew b hb h
    empty := ⟨fun ctrl hc h0 ↦ ?_, hemp⟩ }
  · -- The empty group: the header's words are the `Mem`'s, so the group is `hm`'s.
    have hagM : AgreeAt d d' ma memBytes := AgreeAt.of_inRange fun p hp ↦
      hag p (.inl ⟨_, List.mem_cons_self, hp⟩)
    have hc' : WordAt d (ma + 696#64) 8 ctrl.toNat :=
      SegWalk.wAgreeLit 696 hc (fun i hi ↦ (hagM i hi).symm) (by decide)
    have h0' : WordAt d (ma + 704#64) 8 0 :=
      SegWalk.wAgreeLit 704 h0 (fun i hi ↦ (hagM i hi).symm) (by decide)
    obtain ⟨hw1, hw2⟩ := links_words H.full
    have hmask : hm.t.mask = 0 := wordAt_eq hw2 h0'
    have hctrl : ctrl = hm.ctrl := (BitVec.eq_of_toNat_eq (wordAt_eq hw1 hc')).symm
    subst hctrl
    obtain ⟨hnw, hby, hno0, hap⟩ := hEmpty hmask
    refine ⟨hnw, SegWalk.BytesAt.agree hby (AgreeAt.of_inRange fun p hp ↦
      hag p (.inr ⟨hmask, hp⟩)), ?_, (H.empty.1 hm.ctrl hw1 (by rw [← hmask]; exact hw2)).2.2.2.1, hap⟩
    rintro p ⟨r, hr, hpr⟩
    rw [List.mem_singleton] at hr
    subst hr
    refine hno p (hno0 p ⟨_, List.mem_singleton_self _, hpr⟩) ?_ fun hg ↦
      (hG p hg) (.inr ⟨hmask, hpr⟩)
    have := hby (p - hm.ctrl).toNat (by simpa [InRange] using hpr)
    rw [add_sub_toNat'] at this
    rw [this]
    rfl

/-! ## A call that builds `TABLE` and leaves the `Mem` -/

variable {rt : Runtime} {S : Nat} {m m' : MachineData}

/-- **`TABLE` after a call**, off the `Mem`'s footprint: the old one, or one built of blocks the
call handed out (each byte the runtime's or unmapped). -/
theorem MemCallPre.foot_not_table (P : MemCallPre rt S σ ma hm x tb m) {h : GPowHdr}
    (hts : TableStep tb (some h)) (hhand : HandedAll S σ σ' m m' (tableNew tb (some h)))
    {p : BitVec 64} (hp : memFoot ma hm x p) : ¬ TableMem (some h) p := by
  have H := P.held
  obtain ⟨hno, -, hmap⟩ := P.foot_ok (.inl hp)
  have ht := H.table
  rintro (hT | ⟨g, hg, b, hb, hpb⟩)
  · rcases hp with ⟨r, hr, hpr⟩ | ⟨h0, hpr⟩
    · exact not_in_of_apart (H.disj.1 r hr) ht.2.1 (H.offTable r hr).1 hpr hT
    · obtain ⟨hw1, hw2⟩ := links_words H.full
      obtain ⟨hnw, -⟩ := H.empty.1 hm.ctrl hw1 (by rw [← h0]; exact hw2)
      exact not_in_of_apart hnw ht.2.1 ((H.empty.2 h0) _ List.mem_cons_self).1 hpr hT
  · cases hg
    cases htb : tb with
    | some g0 =>
      have e : some h = some g0 := hts (by rw [htb]; rfl) ▸ htb
      cases e
      rw [htb] at ht
      have hbnw := (ht.2.2.2.2.2.2.2.1 b hb).2.2
      rcases hp with ⟨r, hr, hpr⟩ | ⟨h0, hpr⟩
      · exact not_in_of_apart (H.disj.1 r hr) hbnw ((H.offTable r hr).2 _ htb b hb) hpr hpb
      · obtain ⟨hw1, hw2⟩ := links_words H.full
        obtain ⟨hnw, -⟩ := H.empty.1 hm.ctrl hw1 (by rw [← h0]; exact hw2)
        exact not_in_of_apart hnw hbnw (((H.empty.2 h0) _ List.mem_cons_self).2 _ htb b hb) hpr hpb
    | none =>
      have hbn : b ∈ tableNew tb (some h) := by rw [htb]; exact hb
      have hf := ((hhand b hbn).2.2 (p - b.1).toNat hpb).1
      rw [add_sub_toNat'] at hf
      rcases hf with hf | hf | hf
      · exact hno hf
      · exact not_isNone_of_isSome hmap hf
      · exact hf

/-- **A region safe from a call's new blocks**: data memory, positive, not wrapping, none of its
bytes the runtime's, is apart from `TABLE`'s new blocks. -/
theorem off_new_table {h : GPowHdr} (hbaby : BabyBlocksPos) (htab : DlogTableAt σ' d' (some h))
    (hhand : HandedAll S σ σ' m m' (tableNew tb (some h))) {r : Region}
    (hr : Safe σ m.dmem (fun _ ↦ False) r) :
    ∀ b ∈ tableNew tb (some h), Apart r.1 r.2 b.1 b.2 := by
  intro b hbn
  have hb : b ∈ h.blocks babyTable := by
    cases tb with
    | none => exact hbn
    | some _ => simp [tableNew] at hbn
  exact (apart_of_fresh (fun i hi ↦ ((hhand b hbn).2.2 i hi).1)
    (hbaby h htab.2.2.2.2.2.1.2.1 b hb) hr).symm

/-- **A call that writes `out` and builds `TABLE`, the `Mem` left**: `MemCallPost` with the `Mem`
unchanged, from the call's runtime postcondition (writes in `out` and `TABLE`'s memory), `out` off
the `Mem`'s footprint and not the runtime's, `TABLE` held after, its new blocks handed out. -/
theorem MemCallPost.of_table (P : MemCallPre rt S σ ma hm x tb m) {out : BitVec 64} {n : Nat}
    {h : GPowHdr} {ret : MemHdrs → MachineData → Prop}
    (hout : ∀ p, InRange out n p → ¬ memFoot ma hm x p)
    (hrp : RtPost rt S σ σ' (fun p ↦ InRange out n p ∨ TableMem (some h) p) m m')
    (hdf : m'.df = false) (hno : NotOwned σ' [(out, n)])
    (htab : DlogTableAt σ' m'.dmem (some h)) (hts : TableStep tb (some h))
    (hswap : LiveSwap σ σ' [] (tableNew tb (some h)))
    (hhand : HandedAll S σ σ' m m' (tableNew tb (some h))) (hbaby : BabyBlocksPos)
    (hret : ret hm m') :
    MemCallPost rt S σ ma hm x tb x (InRange out n) [] ret m m' := by
  have H := P.held
  have hF := KeccakGkr.Frame.of_post hrp
  have hsc : ∀ p, scratch m S p → scratchRet m S p := fun p hp ↦ by
    unfold scratch scratchRet InRange at *
    omega
  have hkeep : ∀ p, memFoot ma hm x p → m'.dmem.get? p = m.dmem.get? p := by
    intro p hp
    obtain ⟨ho, hs, hm'⟩ := P.foot_ok (.inl hp)
    refine hF.get_eq ho (fun h ↦ hs (hsc p h)) (fun hg ↦ ?_) hm'
    rcases hg with hg | hg
    · exact hout p hg hp
    · exact P.foot_not_table hts hhand hp hg
  -- What the runtime owns after: what it owned or what was unmapped.
  have hown : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone := fun p ho ↦ by
    rcases hrp.2.2.2.2.1 p ho with h | h | (h | hT)
    · exact .inl h
    · exact .inr h
    · exact absurd ho (hno p ⟨_, List.mem_singleton_self _, h⟩)
    · rcases hT with hT | ⟨g, hg, b, hb, hpb⟩
      · exact absurd ho (htab.2.2.1 p ⟨_, List.mem_singleton_self _, hT⟩)
      · cases hg
        have hl := (htab.2.2.2.2.2.2.2.1 b hb).1
        have := hrp.2.2.1.1 b hl (p - b.1).toNat hpb
        rw [add_sub_toNat'] at this
        exact absurd ho this
  have hlive : ∀ b ∈ σ.live, b ∈ σ'.live := fun b hb ↦ (hswap b).2 (.inl ⟨hb, by simp⟩)
  have hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ p, InRange b.1 b.2 p → ¬ InRange ma memBytes p := by
    intro b hb hb0 p hp hpm
    have heb : b ∈ tableNew tb (some h) := by
      rcases (hswap b).1 hb with ⟨h, -⟩ | h
      · exact absurd h hb0
      · exact h
    have hpq := ((hhand b heb).2.2 (p - b.1).toNat hp).1
    rw [add_sub_toNat'] at hpq
    have hok := P.foot_ok (p := p) (.inl (.inl ⟨_, List.mem_cons_self, hpm⟩))
    rcases hpq with h | h | h
    · exact hok.1 h
    · exact not_isNone_of_isSome hok.2.2 h
    · exact h
  -- `TABLE` after is off the `Mem`'s regions and its empty group.
  have hoffR : OffTable (some h) (memRegions ma hm x) := by
    intro r hr
    refine ⟨(H.offTable r hr).1, fun g hg b hb ↦ ?_⟩
    cases hg
    cases htb : tb with
    | some g0 =>
      have e : some h = some g0 := hts (by rw [htb]; rfl) ▸ htb
      cases e
      exact (H.offTable r hr).2 _ htb b hb
    | none =>
      refine off_new_table hbaby htab hhand ⟨H.disj.1 r hr, ?_, fun q hq ↦ ?_⟩ b
        (by rw [htb]; exact hb)
      · rcases List.mem_cons.mp hr with rfl | hr'
        · show 0 < memBytes; decide
        · exact H.pos r hr'
      · obtain ⟨ho, -, hmq⟩ := P.foot_ok (.inl (.inl ⟨r, hr, hq⟩))
        exact ⟨hmq, ho, id⟩
  have hoffE : hm.t.mask = 0 → OffTable (some h) [(hm.ctrl, 16)] := by
    intro h0 r hr
    rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨hw1, hw2⟩ := links_words H.full
    obtain ⟨hnw, -⟩ := H.empty.1 hm.ctrl hw1 (by rw [← h0]; exact hw2)
    refine ⟨((H.empty.2 h0) _ List.mem_cons_self).1, fun g hg b hb ↦ ?_⟩
    cases hg
    cases htb : tb with
    | some g0 =>
      have e : some h = some g0 := hts (by rw [htb]; rfl) ▸ htb
      cases e
      exact ((H.empty.2 h0) _ List.mem_cons_self).2 _ htb b hb
    | none =>
      refine off_new_table hbaby htab hhand ⟨hnw, Nat.succ_pos 15, fun q hq ↦ ?_⟩ b
        (by rw [htb]; exact hb)
      obtain ⟨ho, -, hmq⟩ := P.foot_ok (.inl (.inr ⟨h0, hq⟩))
      exact ⟨hmq, ho, id⟩
  refine ⟨hdf, σ', hm, some h, ?_, ?_, fun p ho ↦ (hown p ho).elim .inl fun h ↦ .inr (.inl h),
    H.frame_tab hkeep hlive hnew (G := fun _ ↦ False) (fun p ho ↦ (hown p ho).elim .inl
      fun h ↦ .inr (.inl h)) (fun _ h ↦ h.elim) htab hoffR hoffE, hts, fun h ↦ ⟨h, rfl⟩, ?_, ?_,
    ?_, hret⟩
  · exact ⟨⟨hrp.1.1, fun p hp ↦ hrp.1.2 p fun h ↦ hp (.inl (h.resolve_right id))⟩,
      (hF.mono (fun _ h ↦ h) fun _ h ↦ .inr h).2⟩
  · intro i hi
    exact hkeep _ (.inl ⟨_, List.mem_cons_self, by
      show (ma + BitVec.ofNat 64 i - ma).toNat < memBytes
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      unfold memBytes
      rcases hi with h | h | h <;> omega⟩)
  · intro b
    rw [hswap b]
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
    rw [List.append_nil] at hb
    exact .inl hb
  · intro b hb
    obtain ⟨h1, h2, h3⟩ := hhand b hb
    exact ⟨⟨h1, h2, fun i hi ↦ ⟨(h3 i hi).1.imp_right (Or.imp_right False.elim), (h3 i hi).2⟩⟩,
      List.not_mem_nil⟩

#guard_axioms MemCallPost.of_table


end

/-! ## `bounded_dlog` from the loop -/

public section
variable [Host] {c : Ctx} {s : LS} {L : Nat}

/-- `bounded_dlog`'s result `r` at `out`: the tag word, and the `u128` at `16` for `Some`. -/
@[expose] def DlogOut (d : DataMem) (out : BitVec 64) (r : Option Nat) : Prop :=
  WordAt d out 8 (if r.isSome then 1 else 0) ∧ ∀ k, r = some k → WordAt d (out + 16#64) 16 k

omit [Host] in
/-- Apart, for a sub-range. -/
theorem apart_sub {a a' b : BitVec 64} {n n' k : Nat} (h : Apart a n b k)
    (h1 : a.toNat ≤ a'.toNat) (h2 : a'.toNat + n' ≤ a.toNat + n) : Apart a' n' b k := by
  unfold Apart at h ⊢; omega

/-- **`bounded_dlog`'s precondition from the loop**: from the loop's state `s` at `m0`, the handler
spills frame bytes (`W0`, off what `Held` reads) and calls `bounded_dlog` (RSP `R - 8`) with `out`
(RDI) the frame slot `oo` (32 bytes), the callee's stack `Sd + dlogFrame` the loop's `S`. -/
theorem On.dlogPre {m0 m : MachineData} (h : On c s L m0)
    (hrsp : rspOf m = c.R - 8#64) (hdf : m.df = false) (hk0 : Kept m0.dmem m.dmem)
    {W0 : BitVec 64 → Prop} (hs0 : SameOutside m0.dmem m.dmem W0)
    (hW0 : ∀ p, W0 p → (InRange (c.R - 8#64) frameBytes p ∨ c.memScratch p) ∧
      ¬ HeldReads c s p)
    {oo : Nat} (hrdi : reg m .rdi = c.slot oo) (hoo : oo + 8 + 32 ≤ frameBytes) {Sd : Nat}
    (hSd : Sd + dlogFrame = c.S) : DlogPre c.rt Sd s.σ s.tb m := by
  have P := h.memCallPre hrsp hdf hk0 hs0 hW0
  have hnw := h.frame_noWrap
  obtain ⟨hS, hR⟩ := h.stackN
  have hF : frameBytes = 2696 := rfl
  have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hFr : c.frameReg ∈ s.regions c := List.mem_append_left _ (by simp [Ctx.fixedRegs])
  have hto := slot_toNat hnw (o := oo) (by omega)
  have hstk : (rspOf m - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
    rw [hrsp, KeccakGkr.toNat_sub_of_le (by rw [hR8]; omega), hR8]
  have inF : ∀ p, InRange (c.slot oo) 32 p → InRange (c.R - 8#64) frameBytes p := by
    intro p hp
    have hnw' := hnw
    unfold NoWrap at hnw'
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hto]; omega), hto] at hp
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw']
    omega
  have hsub : ∀ {b : BitVec 64} {k : Nat}, Apart (c.R - 8#64) frameBytes b k →
      Apart (c.slot oo) 32 b k := fun hb ↦ apart_sub hb (by rw [hto]; omega) (by rw [hto]; omega)
  rw [← hSd] at P
  refine ⟨P.rt, hdf, P.align, P.consts, ⟨fun _ hb ↦ absurd hb List.not_mem_nil, ?_, ⟨?_, ?_⟩, ?_,
    ?_⟩, ?_, P.held.table, P.tableOff.1, P.vtable.1, P.vtable.2, P.constsOff, P.tableOff.2⟩
  · rw [hrdi]
    intro i hi
    rw [c.slot_add]
    exact hk0 _ (h.held.mapped c.frameReg (by simp [Ctx.fixedRegs]) _ (by
      show oo + 8 + i < frameBytes; omega))
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Calib.frame_noWrap P.rt.1
    · rw [hrdi]; unfold NoWrap at hnw ⊢; rw [hto]; omega
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    unfold stackRegion Apart
    rw [hrdi, hto, hSd, hstk]
    omega
  · rintro p ⟨r, hr, hp⟩
    simp only [List.mem_singleton] at hr
    subst hr
    rw [hrdi] at hp
    exact h.held.notOwned p ⟨c.frameReg, hFr, inF p hp⟩
  · intro l hl i hi hp
    rw [hrdi] at hp
    exact h.held.got c.frameReg hFr l hl i hi (inF _ hp)
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    rw [hrdi]
    obtain ⟨hT, hB⟩ := h.held.offTable _ hFr
    exact ⟨hsub hT, fun g hg b hb ↦ hsub (hB g hg b hb)⟩

/-- **The loop after `bounded_dlog`**: from the loop's state `s` at `m0`, the handler spills frame
bytes (`W0`, off what `Held` reads and the fixed locals) and calls `bounded_dlog` (RSP `R - 8`)
into `out`, the frame slot `oo` off what `Held` reads and the fixed locals; it returns in
`DlogPost`, RSP back at `R`. Then the loop holds the state with the callee's runtime and `TABLE`,
a `Step` from `m0`; `out` holds `bounded_dlog`'s result, and the rest of the frame is as at the
call. -/
theorem On.of_dlog {m0 m m' : MachineData} (h : On c s L m0)
    (hrsp : rspOf m = c.R - 8#64) (hdf : m.df = false) (hk0 : Kept m0.dmem m.dmem)
    {W0 : BitVec 64 → Prop} (hs0 : SameOutside m0.dmem m.dmem W0)
    (hW0 : ∀ p, W0 p → (InRange (c.R - 8#64) frameBytes p ∨ c.memScratch p) ∧
      ¬ HeldReads c s p ∧ ¬ slotBytes c p)
    {oo : Nat} (hrdi : reg m .rdi = c.slot oo) (hoo : oo + 8 + 32 ≤ frameBytes)
    (hout : ∀ p, InRange (c.slot oo) 32 p → ¬ HeldReads c s p ∧ ¬ slotBytes c p) {Sd : Nat}
    (hSd : Sd + dlogFrame = c.S) (hpost : DlogPost c.rt Sd s.σ s.tb m m')
    (hrsp' : rspOf m' = c.R) (hbaby : BabyBlocksPos) :
    ∃ (σ' : RtState) (tb' : Option GPowHdr),
      On c { s with σ := σ', tb := tb' } L m' ∧ Step c s { s with σ := σ', tb := tb' } [] m0 m' ∧
      DlogOut m'.dmem (c.slot oo)
        (ProverAsm.Model.Hints.boundedDlog ⟨UInt64.ofBitVec (reg m .rsi)⟩ ((reg m .rdx).setWidth 32).toNat) ∧
      ∀ p, InRange (c.R - 8#64) frameBytes p → ¬ InRange (c.slot oo) 32 p →
        m'.dmem.get? p = m.dmem.get? p := by
  obtain ⟨hdf', σ', g, hrp, htab, hts, hswap, hhand, hno, hw0, -, hwk⟩ := hpost
  have P := h.memCallPre hrsp hdf hk0 hs0 fun p hp ↦ ⟨(hW0 p hp).1, (hW0 p hp).2.1⟩
  rw [← hSd] at P
  have H1 : Held c s m.dmem := h.held.of_agree hk0 fun p hp ↦ hs0 p fun hw ↦ (hW0 p hw).2.1 hp
  have hnwF : NoWrap (c.R - 8#64) frameBytes := h.frame_noWrap
  have hFr : c.frameReg ∈ s.regions c := by rw [regions_cons]; exact List.mem_cons_self
  have hto := slot_toNat hnwF (o := oo) (by omega)
  have inF : ∀ p, InRange (c.slot oo) 32 p → InRange (c.R - 8#64) frameBytes p := by
    intro p hp
    have hnw' := hnwF
    unfold NoWrap at hnw'
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hto]; omega), hto] at hp
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw']
    omega
  -- `out` is in the frame: off the `Mem`'s footprint.
  have hfoot : ∀ p, InRange (reg m .rdi) 32 p → ¬ memFoot c.ma s.hm s.mem p := by
    intro p hp
    rw [hrdi] at hp
    have hf := inF p hp
    rintro (⟨r, hr, hpr⟩ | ⟨h0, hpc⟩)
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact not_inRange_of_apart
          (h.fixed_apart (i := 0) (j := 2) (a := c.frameReg) (b := (c.ma, memBytes)) (by decide)
            rfl rfl) hnwF (h.fixed_noWrap (r := (c.ma, memBytes)) (by simp [Ctx.fixedRegs])) hf hpr
      · exact H1.frame_not_block hf ⟨r, LS.mem_blocks.1 hr, hpr⟩
    · have hmask : WordAt m.dmem (c.ma + 704#64) 8 0 := by
        have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hm := H1.mem.mem.links.hdr.mask
        rwa [e, h0] at hm
      have hE := H1.empty.1 _ H1.mem.mem.links.hdr.ptr hmask
      exact not_inRange_of_apart (hE.2.2.2.2 _ hFr) hE.1 hnwF hpc hf
  have hmc := MemCallPost.of_table P (out := reg m .rdi) (n := 32)
    (ret := fun hm' _ ↦ hm' = s.hm) hfoot hrp hdf' hno htab hts hswap hhand hbaby rfl
  rw [hSd] at hmc
  -- A frame byte off `out` is kept: not the runtime's, mapped, above the callee's stack, off
  -- `TABLE`.
  have hkeep : ∀ p, InRange (c.R - 8#64) frameBytes p → ¬ InRange (c.slot oo) 32 p →
      m'.dmem.get? p = m.dmem.get? p := by
    intro p hp hno'
    obtain ⟨hmap, hnown⟩ := H1.frame_mapped hp
    obtain ⟨hS, hR⟩ := h.stackN
    have hfb : frameBytes = 2696 := rfl
    have hN2 : (c.R - 8#64).toNat = c.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
    refine hrp.2.2.2.1 p fun h' ↦ ?_
    rcases h' with h' | h' | (h' | h') | h'
    · exact hnown h'
    · unfold scratch at h'
      rw [hrsp, hSd] at h'
      have hN3 : (c.R - 8#64 - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
        rw [KeccakGkr.toNat_sub_of_le (by rw [hN2]; omega), hN2]
      rw [KeccakGkr.inRange_num hN3 (by omega)] at h'
      rw [KeccakGkr.inRange_num (n := frameBytes) hN2 (by omega)] at hp
      omega
    · rw [hrdi] at h'; exact hno' h'
    · rcases h' with hT | ⟨g', hg', b, hb, hpb⟩
      · exact not_inRange_of_apart (H1.offTable _ hFr).1 hnwF htab.2.1 hp hT
      · cases hg'
        cases htb : s.tb with
        | some g0 =>
          have e : some g = some g0 := hts (by rw [htb]; rfl) ▸ htb
          cases e
          have ht := H1.table
          unfold Hints.DlogTableAt at ht
          rw [htb] at ht
          exact not_inRange_of_apart ((H1.offTable _ hFr).2 _ htb b hb) hnwF
            (ht.2.2.2.2.2.2.2.2.1.1 b (List.mem_cons_of_mem _ hb)) hp hpb
        | none =>
          have hbn : b ∈ tableNew s.tb (some g) := by rw [htb]; exact hb
          have hf := ((hhand b hbn).2.2 (p - b.1).toNat hpb).1
          rw [add_sub_toNat'] at hf
          rcases hf with hf | hf | hf
          · exact hnown hf
          · exact not_isNone_of_isSome hmap hf
          · exact hf
    · exact not_isNone_of_isSome hmap h'
  obtain ⟨σ'', hm', tb', hon, hstep, rfl, -⟩ :=
    h.of_memCall hrsp hk0 hs0 hW0 hmc (fun p hp ↦ by
      rw [hrdi] at hp; exact ⟨inF p hp, hout p hp⟩) hrsp' hbaby
  refine ⟨σ'', tb', hon, hstep, ⟨?_, fun k hk ↦ ?_⟩, hkeep⟩
  · rw [← hrdi]; exact hw0
  · rw [← hrdi]; exact hwk.1 k hk

#guard_axioms On.of_dlog

end


end ProverX64V3Clmul.Execute.WalkMem
